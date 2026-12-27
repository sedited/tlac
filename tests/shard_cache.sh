#!/usr/bin/env bash
set -euo pipefail

D=$(cd "$(dirname "$0")" && pwd)
R=$(dirname "$D")
T=$R/tlac.sh
CC=${CC:-cc}
RT_ORIG=$R/rt

W=$(mktemp -d)
cleanup() {
  local p
  for p in $(ps -eo pid=,args= | awk -v w="$W/" 'index($0, w) && !/awk/ {print $1}'); do
    kill -9 "$p" 2>/dev/null || true
  done
  rm -rf "$W"
}
trap cleanup EXIT

fail() { echo "FAIL: $*" >&2; exit 1; }

CCV=$($CC --version 2>&1 | head -n 1)
IS_CLANG=0
case "$CCV" in *[Cc]lang*) IS_CLANG=1 ;; esac

# Build production tlac_client binary cleanly with -Wall -Wextra -Werror
SRCH=$(sha256sum "$R/tlac_client.c" | cut -c1-64)
CLIENT=$W/tlac_client
$CC -O2 -std=gnu11 -Wall -Wextra -Werror -DTLAC_CLIENT_SRC_HASH="\"$SRCH\"" "$R/tlac_client.c" -o "$CLIENT"

# Copy rt/ into a mutable local dir for rt/tlac.h invalidation tests
mkdir -p "$W/rt_mut"
cp "$RT_ORIG"/*.h "$W/rt_mut/"

# Helper: generate a synthetic 10-shard C project in $1
# $2 = optional extra value for shard 5 (default 5)
# $3 = optional header macro value (default 100)
# $4 = optional manifest FLAGS= (default empty)
# $5 = optional sites.h value (default 7)
gen_synth_shards() {
  local dir=$1 s5=${2:-5} hval=${3:-100} mflags=${4:-} sval=${5:-7}
  mkdir -p "$dir"
  cat > "$dir/common.h" <<EOF
#ifndef SYNTH_COMMON_H
#define SYNTH_COMMON_H
#include <stdio.h>
#include <stdint.h>
#include "tlac.h"
#define SYNTH_HVAL ($hval)
#ifndef SYNTH_RT_BONUS
#define SYNTH_RT_BONUS 0
#endif
int shard_fn_0(void);
int shard_fn_1(void);
int shard_fn_2(void);
int shard_fn_3(void);
int shard_fn_4(void);
int shard_fn_5(void);
int shard_fn_6(void);
int shard_fn_7(void);
int shard_fn_8(void);
int shard_fn_9(void);
#endif
EOF
  cat > "$dir/sites.h" <<EOF
#define SYNTH_SITE_VAL ($sval)
EOF
  cat > "$dir/manifest.txt" <<EOF
SHARD_V1
FLAGS=$mflags
HEADER=common.h
SHARD=s_0.c
SHARD=s_1.c
SHARD=s_2.c
SHARD=s_3.c
SHARD=s_4.c
SHARD=s_5.c
SHARD=s_6.c
SHARD=s_7.c
SHARD=s_8.c
SHARD=s_9.c
EOF
  local i val
  for i in 0 1 2 3 4 5 6 7 8 9; do
    val=$i
    [ "$i" = 5 ] && val=$s5
    if [ "$i" = 0 ]; then
      cat > "$dir/s_0.c" <<EOF
#if defined(TLAC_COUNT) || defined(TLAC_FUZZ)
#include "sites.h"
#else
#define SYNTH_SITE_VAL 0
#endif
int shard_fn_0(void) {
  int bonus = 0;
#ifdef TLAC_LAZY_FCN
  bonus += 1000;
#endif
#ifdef TLAC_ANY
  bonus += 2000;
#endif
  return SYNTH_HVAL + SYNTH_RT_BONUS + SYNTH_SITE_VAL + bonus + $val;
}
int main(void) {
  int sum = shard_fn_0() + shard_fn_1() + shard_fn_2() + shard_fn_3() + shard_fn_4()
          + shard_fn_5() + shard_fn_6() + shard_fn_7() + shard_fn_8() + shard_fn_9();
  printf("SUM=%d\n", sum);
  return 0;
}
EOF
    else
      cat > "$dir/s_${i}.c" <<EOF
#if defined(TLAC_COUNT) || defined(TLAC_FUZZ)
#include "sites.h"
#endif
int shard_fn_${i}(void) {
  return $val;
}
EOF
    fi
  done
}

MF="-O1 -std=gnu11 -pthread -w"
CACHE=$W/cache
mkdir -p "$CACHE"

# Parse stats line: "shards=N hits=H misses=M pch_hit=P"
assert_stats() {
  local label=$1 line=$2 exp_n=$3 exp_h=$4 exp_m=$5 exp_p=$6
  [ "$IS_CLANG" = 0 ] && exp_p=0
  local want="shards=$exp_n hits=$exp_h misses=$exp_m pch_hit=$exp_p"
  [ "$line" = "$want" ] || fail "$label: expected '$want', got '$line'"
}

# =========================================================================
# Test 1: Cold parallel compile + link + run
# =========================================================================
gen_synth_shards "$W/o1/shards" 5 100 "" 7
t0=$(date +%s%N)
st1=$(TLAC_SHARD_STATS=1 "$CLIENT" --build-shards \
  "$W/o1/shards/manifest.txt" "$W/o1/prog" bin "$CACHE" "$CCV" "$MF" "$W/rt_mut" "" "" "" "$W/o1/cc.log" 8 2>&1)
t1=$(date +%s%N)
COLD_MS=$(( (t1 - t0) / 1000000 ))
assert_stats "test1_cold" "$st1" 10 0 10 0
out1=$("$W/o1/prog")
# sum = 100 + (0+1+2+3+4+5+6+7+8+9) = 145
[ "$out1" = "SUM=145" ] || fail "test1 output mismatch: $out1"
echo "ok   1. cold_parallel_build ($st1, ${COLD_MS}ms, $out1)"

# =========================================================================
# Test 2: Delete $O1, build identical config in $O2 -> pch_hit=1 & hits=10, misses=0
# =========================================================================
rm -rf "$W/o1"
gen_synth_shards "$W/o2/shards" 5 100 "" 7
t0=$(date +%s%N)
st2=$(TLAC_SHARD_STATS=1 "$CLIENT" --build-shards \
  "$W/o2/shards/manifest.txt" "$W/o2/prog" bin "$CACHE" "$CCV" "$MF" "$W/rt_mut" "" "" "" "$W/o2/cc.log" 8 2>&1)
t1=$(date +%s%N)
WARM_ALL_MS=$(( (t1 - t0) / 1000000 ))
assert_stats "test2_warm_after_rm_o1" "$st2" 10 10 0 1
out2=$("$W/o2/prog")
[ "$out2" = "SUM=145" ] || fail "test2 output mismatch: $out2"
echo "ok   2. warm_after_o1_deleted ($st2, ${WARM_ALL_MS}ms, $out2)"

# =========================================================================
# Test 3: Mutate 1 of 10 shards in $O3 (with $O1 STILL deleted!) -> pch_hit=1, hits=9, misses=1
# =========================================================================
gen_synth_shards "$W/o3/shards" 55 100 "" 7
t0=$(date +%s%N)
st3=$(TLAC_SHARD_STATS=1 "$CLIENT" --build-shards \
  "$W/o3/shards/manifest.txt" "$W/o3/prog" bin "$CACHE" "$CCV" "$MF" "$W/rt_mut" "" "" "" "$W/o3/cc.log" 8 2>&1)
t1=$(date +%s%N)
WARM90_MS=$(( (t1 - t0) / 1000000 ))
assert_stats "test3_1shard_mutated" "$st3" 10 9 1 1
out3=$("$W/o3/prog")
# 145 - 5 + 55 = 195
[ "$out3" = "SUM=195" ] || fail "test3 output mismatch: $out3"
echo "ok   3. single_shard_mutation ($st3, ${WARM90_MS}ms, $out3; cold=${COLD_MS}ms -> 90%warm=${WARM90_MS}ms)"

# =========================================================================
# Test 4: Mutate common.h -> pch_hit=0, hits=0, misses=10
# =========================================================================
gen_synth_shards "$W/o4/shards" 5 200 "" 7
st4=$(TLAC_SHARD_STATS=1 "$CLIENT" --build-shards \
  "$W/o4/shards/manifest.txt" "$W/o4/prog" bin "$CACHE" "$CCV" "$MF" "$W/rt_mut" "" "" "" "$W/o4/cc.log" 8 2>&1)
assert_stats "test4_common_h_mutated" "$st4" 10 0 10 0
out4=$("$W/o4/prog")
[ "$out4" = "SUM=245" ] || fail "test4 output mismatch: $out4"
echo "ok   4. common_h_invalidation ($st4, $out4)"

# =========================================================================
# Test 5: Mutate rt/tlac.h -> pch_hit=0, hits=0, misses=10
# =========================================================================
printf '\n#define SYNTH_RT_BONUS 77\n' >> "$W/rt_mut/tlac.h"
gen_synth_shards "$W/o5/shards" 5 100 "" 7
st5=$(TLAC_SHARD_STATS=1 "$CLIENT" --build-shards \
  "$W/o5/shards/manifest.txt" "$W/o5/prog" bin "$CACHE" "$CCV" "$MF" "$W/rt_mut" "" "" "" "$W/o5/cc.log" 8 2>&1)
assert_stats "test5_rt_tlac_h_mutated" "$st5" 10 0 10 0
out5=$("$W/o5/prog")
# 145 + 77 = 222
[ "$out5" = "SUM=222" ] || fail "test5 output mismatch: $out5"
# Restore rt/tlac.h and verify touching it with reverted content still works via -fno-validate-pch
cp "$RT_ORIG/tlac.h" "$W/rt_mut/tlac.h"
touch "$W/rt_mut/tlac.h"
gen_synth_shards "$W/o5b/shards" 56 100 "" 7
st5b=$(TLAC_SHARD_STATS=1 "$CLIENT" --build-shards \
  "$W/o5b/shards/manifest.txt" "$W/o5b/prog" bin "$CACHE" "$CCV" "$MF" "$W/rt_mut" "" "" "" "$W/o5b/cc.log" 8 2>&1)
assert_stats "test5b_rt_restored_pch_reuse" "$st5b" 10 9 1 1
out5b=$("$W/o5b/prog")
[ "$out5b" = "SUM=196" ] || fail "test5b output mismatch: $out5b"
echo "ok   5. rt_tlac_h_invalidation ($st5 -> $out5; restored+touched PCH reuse: $st5b)"

# =========================================================================
# Test 6: Mutate every flag -> zero stale .o / .pch reuse + sites.h isolation
# =========================================================================
CACHE_F=$W/cache_flags
mkdir -p "$CACHE_F"
gen_synth_shards "$W/of_base/shards" 5 100 "" 7
stf0=$(TLAC_SHARD_STATS=1 "$CLIENT" --build-shards \
  "$W/of_base/shards/manifest.txt" "$W/of_base/prog" bin "$CACHE_F" "$CCV" "$MF" "$W/rt_mut" "" "" "" "$W/of_base/cc.log" 4 2>&1)
assert_stats "test6_base" "$stf0" 10 0 10 0

# Verify mutating sites.h does NOT invalidate normal (non-COUNT, non-FUZZ) build!
gen_synth_shards "$W/of_sites_ignored/shards" 5 100 "" 999
stf_si=$(TLAC_SHARD_STATS=1 "$CLIENT" --build-shards \
  "$W/of_sites_ignored/shards/manifest.txt" "$W/of_sites_ignored/prog" bin "$CACHE_F" "$CCV" "$MF" "$W/rt_mut" "" "" "" "$W/of_sites_ignored/cc.log" 4 2>&1)
assert_stats "test6_sites_ignored_normal" "$stf_si" 10 10 0 1

# Every single flag variant MUST miss both PCH and all 10 .o files!
check_flag_miss() {
  local label=$1 mf_v=$2 mflags_v=$3; shift 3
  local od="$W/of_$label"
  gen_synth_shards "$od/shards" 5 100 "$mflags_v" 7
  local st
  st=$(env "$@" TLAC_SHARD_STATS=1 "$CLIENT" --build-shards \
    "$od/shards/manifest.txt" "$od/prog" bin "$CACHE_F" "$CCV" "$mf_v" "$W/rt_mut" "" "" "" "$od/cc.log" 4 2>&1)
  assert_stats "test6_$label" "$st" 10 0 10 0
}

check_flag_miss cflags "$MF" "" CFLAGS="-DTEST_FLAG_1"
check_flag_miss nofast "$MF -DTLAC_NOFAST" "" TLAC_NOFAST=1
check_flag_miss count "$MF -DTLAC_COUNT" "" TLAC_COUNT=1
check_flag_miss assert_lazy "$MF -DTLAC_ASSERT_LAZY" "" TLAC_ASSERT_LAZY=1
check_flag_miss lazy_fcn "$MF" "-DTLAC_LAZY_FCN=1"
check_flag_miss any_flag "$MF" "-DTLAC_ANY=1"
check_flag_miss lto "-O3 -std=gnu11 -pthread -w -flto=auto" "" TLAC_LTO=1
check_flag_miss fuzz_cflags "$MF -DTLAC_FUZZ_TEST_X" "" TLAC_FUZZ_CFLAGS="-DTLAC_FUZZ_TEST_X"
check_flag_miss nix_cf "$MF" "" NIX_CFLAGS_COMPILE="${NIX_CFLAGS_COMPILE:-} -DTEST_NIX_CF_ISO=1"

# Verify TLAC_LAZY_FCN and TLAC_ANY actually took effect in the built binaries
[ "$("$W/of_lazy_fcn/prog")" = "SUM=1145" ] || fail "test6 lazy_fcn value wrong: $("$W/of_lazy_fcn/prog")"
[ "$("$W/of_any_flag/prog")" = "SUM=2145" ] || fail "test6 any_flag value wrong: $("$W/of_any_flag/prog")"
[ "$("$W/of_lto/prog")" = "SUM=145" ] || fail "test6 lto binary failed: $("$W/of_lto/prog")"

# Verify sites.h DOES invalidate .o (while preserving PCH!) when TLAC_COUNT=1
gen_synth_shards "$W/of_count_sites2/shards" 5 100 "" 42
st_cs2=$(TLAC_COUNT=1 TLAC_SHARD_STATS=1 "$CLIENT" --build-shards \
  "$W/of_count_sites2/shards/manifest.txt" "$W/of_count_sites2/prog" bin "$CACHE_F" "$CCV" "$MF -DTLAC_COUNT" "$W/rt_mut" "" "" "" "$W/of_count_sites2/cc.log" 4 2>&1)
assert_stats "test6_count_sites_mutated" "$st_cs2" 10 0 10 1
# 100 + 45 + 42 = 187
[ "$("$W/of_count_sites2/prog")" = "SUM=187" ] || fail "test6 count sites2 value wrong: $("$W/of_count_sites2/prog")"
echo "ok   6. flag_and_sites_isolation (9 flags + TLAC_LTO + sites.h active/inactive verified)"

# =========================================================================
# Test 7: TLAC_NO_CACHE=1 & non-cacheable wrapper CC -> ZERO pch-*/obj-* in $CACHE
# =========================================================================
CACHE_NC=$W/cache_nc
mkdir -p "$CACHE_NC"
gen_synth_shards "$W/onc/shards" 5 100 "" 7
st_nc=$(TLAC_NO_CACHE=1 TLAC_SHARD_STATS=1 "$CLIENT" --build-shards \
  "$W/onc/shards/manifest.txt" "$W/onc/prog" bin "$CACHE_NC" "$CCV" "$MF" "$W/rt_mut" "" "" "" "$W/onc/cc.log" 4 2>&1)
assert_stats "test7_no_cache" "$st_nc" 10 0 10 0
[ "$("$W/onc/prog")" = "SUM=145" ] || fail "test7 no_cache output wrong"
[ "$(ls "$CACHE_NC"/pch-* "$CACHE_NC"/obj-* 2>/dev/null | wc -l)" -eq 0 ] || fail "test7 TLAC_NO_CACHE wrote cache entries!"
[ "$(ls "$W/onc"/*.tmp* 2>/dev/null | wc -l)" -eq 0 ] || fail "test7 TLAC_NO_CACHE leaked temp files!"

REAL_CC=$(command -v "$CC")
cat > "$W/fakecc" <<EOF
#!/usr/bin/env bash
exec "$REAL_CC" "\$@"
EOF
chmod +x "$W/fakecc"
gen_synth_shards "$W/ofake/shards" 5 100 "" 7
st_fk=$(CC="$W/fakecc" TLAC_SHARD_STATS=1 "$CLIENT" --build-shards \
  "$W/ofake/shards/manifest.txt" "$W/ofake/prog" bin "$CACHE_NC" "$CCV" "$MF" "$W/rt_mut" "" "" "" "$W/ofake/cc.log" 4 2>&1)
assert_stats "test7_fakecc" "$st_fk" 10 0 10 0
[ "$("$W/ofake/prog")" = "SUM=145" ] || fail "test7 fakecc output wrong"
[ "$(ls "$CACHE_NC"/pch-* "$CACHE_NC"/obj-* 2>/dev/null | wc -l)" -eq 0 ] || fail "test7 non-cacheable wrapper CC wrote cache entries!"
echo "ok   7. no_cache_and_wrapper_cc (0 pch-*/obj-* written, 0 leaked .tmp)"

# =========================================================================
# Test 8: Real sharded TLA+ runtime fixture (bin with tlac.o+bfs.o AND fuzz_lib with tlac.o+fuzz_rt.o)
# =========================================================================
mkdir -p "$W/rt_objs" "$W/real_sh/shards" "$W/real_cache"
$CC -O3 -std=gnu11 -pthread -w -I "$RT_ORIG" -c "$RT_ORIG/tlac.c" -o "$W/rt_objs/tlac.o"
$CC -O3 -std=gnu11 -pthread -w -I "$RT_ORIG" -c "$RT_ORIG/bfs.c" -o "$W/rt_objs/bfs.o"
$CC -O3 -std=gnu11 -pthread -w -DTLAC_FUZZ -I "$RT_ORIG" -c "$RT_ORIG/tlac.c" -o "$W/rt_objs/tlac_f.o"
$CC -O3 -std=gnu11 -pthread -w -DTLAC_FUZZ -I "$RT_ORIG" -c "$RT_ORIG/fuzz_rt.c" -o "$W/rt_objs/fuzz_rt.o"

cat > "$W/real_sh/shards/common.h" <<'EOF'
#ifndef REAL_SH_COMMON_H
#define REAL_SH_COMMON_H
#include "tlac.h"
extern const char *const sh_vnames[1];
extern const char *const sh_inames[1];
void sh_consts(void);
void sh_init(V *s0);
void sh_next(V *s0, V *s1);
int sh_inv(V *s0);
#endif
EOF
cat > "$W/real_sh/shards/sites.h" <<'EOF'
#define SH_NSITES 2
static const char *const sh_snames[2] = { "Init", "Next" };
EOF
cat > "$W/real_sh/shards/manifest.txt" <<'EOF'
SHARD_V1
FLAGS=
HEADER=common.h
SHARD=globals.c
SHARD=consts.c
SHARD=init_inv.c
SHARD=next.c
EOF
cat > "$W/real_sh/shards/globals.c" <<'EOF'
#if defined(TLAC_COUNT) || defined(TLAC_FUZZ)
#include "sites.h"
#endif
const char *const sh_vnames[1] = { "x" };
const char *const sh_inames[1] = { "Inv" };
static const char *const sh_nulls[1] = { NULL };
static const unsigned char sh_typed[1] = { 0 };
static int sh_act(V *s0, V *s1) { (void)s0; (void)s1; return -1; }
static int sh_initprop(V *s0) { (void)s0; return -1; }
const tl_model tl_spec = {
  .nvars = 1,
  .varnames = sh_vnames,
  .ninv = 1,
  .invnames = sh_inames,
  .actnames = sh_nulls,
  .initnames = sh_nulls,
  .deadlock = 0,
  .consts = sh_consts,
  .init = sh_init,
  .next = sh_next,
  .inv = sh_inv,
  .act = sh_act,
  .initprop = sh_initprop,
  .nslots = 1,
  .nwords = 1,
  .slotnames = sh_vnames,
  .typed = sh_typed,
  .maxnames = sh_nulls,
#if defined(TLAC_COUNT) || defined(TLAC_FUZZ)
  .nsites = SH_NSITES,
  .sitenames = sh_snames,
#endif
};
EOF
cat > "$W/real_sh/shards/consts.c" <<'EOF'
void sh_consts(void) {}
EOF
cat > "$W/real_sh/shards/init_inv.c" <<'EOF'
#if defined(TLAC_COUNT) || defined(TLAC_FUZZ)
#include "sites.h"
#endif
void sh_init(V *s0) {
  TL_SITE(0);
  s0[0] = v_int(0);
  tl_emit_init(s0);
}
int sh_inv(V *s0) {
  return int_of(s0[0]) <= 4 ? -1 : 0;
}
EOF
cat > "$W/real_sh/shards/next.c" <<'EOF'
#if defined(TLAC_COUNT) || defined(TLAC_FUZZ)
#include "sites.h"
#endif
void sh_next(V *s0, V *s1) {
  TL_SITE(1);
  int64_t x = int_of(s0[0]);
  if (x < 4) {
    s1[0] = v_int(x + 1);
    tl_emit(s0, s1);
  }
}
EOF

# 8a: Build real sharded BFS binary
st_rbin=$(TLAC_SHARD_STATS=1 "$CLIENT" --build-shards \
  "$W/real_sh/shards/manifest.txt" "$W/real_sh/model" bin "$W/real_cache" "$CCV" "$MF" "$RT_ORIG" "" "$W/rt_objs/tlac.o" "$W/rt_objs/bfs.o" "$W/real_sh/cc.log" 4 2>&1)
assert_stats "test8_real_bin" "$st_rbin" 4 0 4 0
rbin_out=$("$W/real_sh/model" 2>&1)
echo "$rbin_out" | grep -q "Model checking completed. No error has been found." || fail "test8 BFS verdict wrong: $rbin_out"
echo "$rbin_out" | grep -q "5 distinct states found" || fail "test8 BFS states wrong: $rbin_out"

# 8b: Build real sharded fuzz_lib archive & link with C driver
st_rfz=$(TLAC_FUZZ_LIB=1 TLAC_SHARD_STATS=1 "$CLIENT" --build-shards \
  "$W/real_sh/shards/manifest.txt" "$W/real_sh/libtlac_model.a" fuzz_lib "$W/real_cache" "$CCV" "$MF -DTLAC_FUZZ" "$RT_ORIG" "" "$W/rt_objs/tlac_f.o" "$W/rt_objs/fuzz_rt.o" "$W/real_sh/fuzz.log" 4 2>&1)
assert_stats "test8_real_fuzz" "$st_rfz" 4 0 4 0
[ -s "$W/real_sh/libtlac_model.a" ] || fail "test8 missing libtlac_model.a"
cat > "$W/real_sh/drv.c" <<'EOF'
#include "fuzz_rt.h"
#include <stdio.h>
int main(void) {
  if (tlac_fuzz_init_model() != TLAC_OK) return 1;
  if (tlac_fuzz_reset(0) != TLAC_OK) return 2;
  if (tlac_fuzz_enumerate_next() != TLAC_OK) return 3;
  printf("nvars=%d inits=%zu nexts=%zu\n", tlac_fuzz_nvars(), tlac_fuzz_init_count(), tlac_fuzz_next_count());
  return 0;
}
EOF
$CC -O1 -std=gnu11 -I "$RT_ORIG" "$W/real_sh/drv.c" "$W/real_sh/libtlac_model.a" -pthread -o "$W/real_sh/drv"
drv_out=$("$W/real_sh/drv")
[ "$drv_out" = "nvars=1 inits=1 nexts=1" ] || fail "test8 fuzz driver output wrong: $drv_out"
echo "ok   8. real_sharded_bin_and_fuzz_lib (BFS 5 states + libtlac_model.a driver: $drv_out)"

# =========================================================================
# Test 9: SIGTERM mid-compile -> kills all child $CC process trees & leaves ZERO .tmp files
# =========================================================================
mkdir -p "$W/sig_cache" "$W/osig"
gen_synth_shards "$W/osig/shards" 5 100 "" 7
SIG_MARKER="tlac_sig_child_$$"
cat > "$W/$SIG_MARKER" <<'EOF'
#!/usr/bin/env bash
sleep 30
EOF
chmod +x "$W/$SIG_MARKER"
cat > "$W/slowcc" <<EOF
#!/usr/bin/env bash
for a in "\$@"; do
  if [ "\$a" = "--version" ]; then
    echo "slowcc 1.0"
    exit 0
  fi
done
"$W/$SIG_MARKER" &
wait \$!
EOF
chmod +x "$W/slowcc"

CC="$W/slowcc" "$CLIENT" --build-shards \
  "$W/osig/shards/manifest.txt" "$W/osig/prog" bin "$W/sig_cache" "slowcc 1.0" "$MF" "$W/rt_mut" "" "" "" "$W/osig/cc.log" 4 >"$W/osig/out" 2>&1 &
CPID=$!
# Wait until at least one slowcc grandchild is spawned
SPAWNED=0
for _ in $(seq 1 60); do
  if pgrep -f "$SIG_MARKER" >/dev/null 2>&1; then SPAWNED=1; break; fi
  sleep 0.05
done
[ "$SPAWNED" = 1 ] || fail "test9 slowcc grandchild never spawned"
kill -TERM "$CPID" 2>/dev/null || true
SIG_RC=0
wait "$CPID" || SIG_RC=$?
[ "$SIG_RC" -eq 143 ] || fail "test9 expected SIGTERM exit 143, got $SIG_RC"
sleep 0.1
if pgrep -f "$SIG_MARKER" >/dev/null 2>&1; then
  fail "test9 orphan child process survived SIGTERM!"
fi
LEAKED=$(find "$W/sig_cache" "$W/osig" -name '*.tmp*' 2>/dev/null | wc -l)
[ "$LEAKED" -eq 0 ] || fail "test9 leaked $LEAKED .tmp files!"
echo "ok   9. sigterm_cleanup (rc=$SIG_RC, 0 orphan processes, 0 leaked .tmp files)"

# =========================================================================
# Test 10: Path-traversal & malformed manifest rejection
# =========================================================================
check_bad_manifest() {
  local label=$1 body=$2
  local d="$W/bad_$label"
  mkdir -p "$d"
  printf 'int x;\n' > "$d/common.h"
  printf 'int f(void){return 0;}\n' > "$d/s.c"
  printf '%s\n' "$body" > "$d/manifest.txt"
  local rc=0
  "$CLIENT" --build-shards "$d/manifest.txt" "$d/out" bin "$CACHE" "$CCV" "$MF" "$W/rt_mut" "" "" "" "$d/cc.log" 2 >/dev/null 2>&1 || rc=$?
  [ "$rc" -ne 0 ] || fail "test10 ($label): malformed manifest unexpectedly succeeded!"
}

check_bad_manifest trav_shard $'SHARD_V1\nFLAGS=\nHEADER=common.h\nSHARD=../evil.c'
check_bad_manifest slash_shard $'SHARD_V1\nFLAGS=\nHEADER=common.h\nSHARD=sub/evil.c'
check_bad_manifest trav_hdr $'SHARD_V1\nFLAGS=\nHEADER=../evil.h\nSHARD=s.c'
check_bad_manifest bad_ver $'SHARD_V99\nFLAGS=\nHEADER=common.h\nSHARD=s.c'
check_bad_manifest bad_flag $'SHARD_V1\nFLAGS=-O3 --evil\nHEADER=common.h\nSHARD=s.c'
check_bad_manifest dash_shard $'SHARD_V1\nFLAGS=\nHEADER=common.h\nSHARD=-evil.c'
check_bad_manifest dup_shard $'SHARD_V1\nFLAGS=\nHEADER=common.h\nSHARD=s.c\nSHARD=s.c'
echo "ok   10. manifest_validation (7 malformed/path-traversal manifests rejected)"

# =========================================================================
# Test 11: ASan + LSan + UBSan (-Wall -Wextra -Werror) on tlac_client.c --build-shards
# =========================================================================
SAN_FLAGS="-fsanitize=address,undefined -fno-sanitize-recover=all -Wall -Wextra -Werror -g -O1"
$CC $SAN_FLAGS -std=gnu11 -DTLAC_CLIENT_SRC_HASH="\"$SRCH\"" "$R/tlac_client.c" -o "$W/client_san"
export ASAN_OPTIONS=detect_leaks=1
export UBSAN_OPTIONS=print_stacktrace=1:halt_on_error=1

mkdir -p "$W/c_san" "$W/o_san1" "$W/o_san2" "$W/o_san3" "$W/o_san_nc" "$W/o_san_err"
gen_synth_shards "$W/o_san1/shards" 5 100 "" 7
# Cold
TLAC_SHARD_STATS=1 "$W/client_san" --build-shards \
  "$W/o_san1/shards/manifest.txt" "$W/o_san1/prog" bin "$W/c_san" "$CCV" "$MF" "$W/rt_mut" "" "" "" "$W/o_san1/cc.log" 4 >/dev/null 2>&1
# Warm after deleting o_san1
rm -rf "$W/o_san1"
gen_synth_shards "$W/o_san2/shards" 5 100 "" 7
TLAC_SHARD_STATS=1 "$W/client_san" --build-shards \
  "$W/o_san2/shards/manifest.txt" "$W/o_san2/prog" bin "$W/c_san" "$CCV" "$MF" "$W/rt_mut" "" "" "" "$W/o_san2/cc.log" 4 >/dev/null 2>&1
# 1 shard mutated
gen_synth_shards "$W/o_san3/shards" 88 100 "" 7
TLAC_SHARD_STATS=1 "$W/client_san" --build-shards \
  "$W/o_san3/shards/manifest.txt" "$W/o_san3/prog" bin "$W/c_san" "$CCV" "$MF" "$W/rt_mut" "" "" "" "$W/o_san3/cc.log" 4 >/dev/null 2>&1
[ "$("$W/o_san3/prog")" = "SUM=228" ] || fail "test11 san prog output wrong"
# fuzz_lib under ASan
"$W/client_san" --build-shards \
  "$W/real_sh/shards/manifest.txt" "$W/o_san3/libtlac_model.a" fuzz_lib "$W/c_san" "$CCV" "$MF -DTLAC_FUZZ" "$RT_ORIG" "" "$W/rt_objs/tlac_f.o" "$W/rt_objs/fuzz_rt.o" "$W/o_san3/fuzz.log" 4 >/dev/null 2>&1
# TLAC_NO_CACHE under ASan
gen_synth_shards "$W/o_san_nc/shards" 5 100 "" 7
TLAC_NO_CACHE=1 "$W/client_san" --build-shards \
  "$W/o_san_nc/shards/manifest.txt" "$W/o_san_nc/prog" bin "$W/c_san" "$CCV" "$MF" "$W/rt_mut" "" "" "" "$W/o_san_nc/cc.log" 4 >/dev/null 2>&1
# Compile error path under ASan (verify clean cleanup & 0 leaks on error!)
gen_synth_shards "$W/o_san_err/shards" 5 100 "" 7
printf 'THIS IS INVALID C SYNTAX !!!\n' > "$W/o_san_err/shards/s_3.c"
err_rc=0
"$W/client_san" --build-shards \
  "$W/o_san_err/shards/manifest.txt" "$W/o_san_err/prog" bin "$W/c_san" "$CCV" "$MF" "$W/rt_mut" "" "" "" "$W/o_san_err/cc.log" 4 >/dev/null 2>&1 || err_rc=$?
[ "$err_rc" -eq 5 ] || fail "test11 compile error expected rc=5, got $err_rc"
[ -s "$W/o_san_err/cc.log" ] || fail "test11 compile error did not write cc.log"
# Path-traversal error path under ASan (verify 0 leaks!)
pt_rc=0
"$W/client_san" --build-shards \
  "$W/bad_trav_shard/manifest.txt" "$W/bad_trav_shard/out" bin "$W/c_san" "$CCV" "$MF" "$W/rt_mut" "" "" "" "$W/bad_trav_shard/cc.log" 2 >/dev/null 2>&1 || pt_rc=$?
[ "$pt_rc" -eq 5 ] || fail "test11 path traversal expected rc=5, got $pt_rc"
echo "ok   11. asan_lsan_ubsan (0 warnings, 0 ASan/LSan/UBSan findings across all paths)"

# =========================================================================
# Test 12: gc_cache paired pch-*.pch / pch-*.h & obj-* eviction
# =========================================================================
GC_C=$W/c_gc
mkdir -p "$GC_C" "$W/o_gc"
for k in 1 2 3 4 5 6; do
  printf 'p' > "$GC_C/pch-0000000000000000000000000000000$k.pch"
  printf 'h' > "$GC_C/pch-0000000000000000000000000000000$k.h"
  touch -d "$((10 + k)) minutes ago" "$GC_C/pch-0000000000000000000000000000000$k.pch"
  touch -d "30 minutes ago" "$GC_C/pch-0000000000000000000000000000000$k.h"
  printf 'o' > "$GC_C/obj-0000000000000000000000000000000$k.o"
  touch -d "$((10 + k)) minutes ago" "$GC_C/obj-0000000000000000000000000000000$k.o"
done
# Keep pch-1 fresh via .pch mtime even though its .h is 30 min old!
touch "$GC_C/pch-00000000000000000000000000000001.pch"
# Orphan .h (no matching .pch) older than grace
printf 'x' > "$GC_C/pch-deadbeefdeadbeefdeadbeefdeadbeef.h"
touch -d "20 minutes ago" "$GC_C/pch-deadbeefdeadbeefdeadbeefdeadbeef.h"

# Trigger gc_cache via a normal tlac.sh build with tight caps
TLA_OUT="$W/o_gc" TLAC_CACHE="$GC_C" TLAC_CACHE_MAX_PCH=3 TLAC_CACHE_MAX_OBJ=3 TLAC_CACHE_GRACE_SEC=300 TLAC_NO_DAEMON=1 TLAC_BUILD_ONLY=1 \
  "$T" "$R/tests/specs/examples/transaction_commit" TwoPhase TwoPhase >/dev/null 2>&1

[ -f "$GC_C/pch-00000000000000000000000000000001.pch" ] || fail "test12 fresh pch-1.pch was evicted"
[ -f "$GC_C/pch-00000000000000000000000000000001.h" ] || fail "test12 paired pch-1.h was evicted despite fresh .pch"
[ ! -e "$GC_C/pch-deadbeefdeadbeefdeadbeefdeadbeef.h" ] || fail "test12 orphaned old pch-*.h was not evicted"
[ "$(ls "$GC_C"/pch-*.pch 2>/dev/null | wc -l)" -le 3 ] || fail "test12 pch-*.pch not pruned to cap 3"
[ "$(ls "$GC_C"/pch-*.h 2>/dev/null | wc -l)" -le 3 ] || fail "test12 paired pch-*.h not pruned along with .pch"
[ "$(ls "$GC_C"/obj-*.o 2>/dev/null | wc -l)" -le 3 ] || fail "test12 obj-*.o not pruned to cap 3"
echo "ok   12. gc_cache_pch_and_obj (paired pch .pch/.h + orphan cleanup + obj cap verified)"

echo "ALL SHARD CACHE TESTS PASSED (12/12)"
