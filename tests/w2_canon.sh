#!/usr/bin/env bash
set -euo pipefail

D=$(cd "$(dirname "$0")" && pwd)
R=$(dirname "$D")
T=$R/tlac.sh
RT=$R/rt
FM=${FM:-/home/dev/bitcoin-core-formal-methods}
TLA2TOOLS=${TLA2TOOLS:-}
if [ -z "$TLA2TOOLS" ]; then
  for _j in "$R/tla2tools.jar" "$R/../tla2tools.jar"; do
    [ -f "$_j" ] && { TLA2TOOLS=$_j; break; }
  done
fi
[ -f "$TLA2TOOLS" ] || { echo "FAIL: no tla2tools.jar: set TLA2TOOLS or place tla2tools.jar in $R" >&2; exit 2; }
export TLA2TOOLS

W=$(mktemp -d)
cleanup() {
  local p
  for p in $(ps -eo pid=,comm=,args= | awk -v w="$W/" '$2 == "java" && index($0, "TlacDaemon " w) {print $1}'); do
    kill -9 "$p" 2>/dev/null || true
  done
  rm -rf "$W"
}
trap cleanup EXIT

fail() { echo "FAIL: $*" >&2; exit 1; }
out_dir() { find "$1/tlac" -mindepth 2 -maxdepth 2 -type d -name "$2" | head -1; }

# Compile shards independently using clang -O1 -include-pch + lld (or gcc) and link with runtime
# Usage: compile_sharded <shards_dir> <out_bin> <extra_cflags> [fuzz_lib_out] [strict_werror]
compile_sharded() {
  local sdir=$1 dst=$2 xflags=${3:-} fuzz_lib=${4:-} strict=${5:-0}
  [ -f "$sdir/manifest.txt" ] || fail "missing manifest.txt in $sdir"
  local v1 flags hdr
  v1=$(head -n1 "$sdir/manifest.txt")
  [ "$v1" = "SHARD_V1" ] || fail "unexpected manifest header: $v1"
  flags=$(awk -F= '/^FLAGS=/{print $2}' "$sdir/manifest.txt")
  hdr=$(awk -F= '/^HEADER=/{print $2}' "$sdir/manifest.txt")
  [ "$hdr" = "common.h" ] || fail "unexpected HEADER=$hdr"
  local odir="$W/shobj_$(echo "$sdir|$xflags|$fuzz_lib|$strict" | sha256sum | cut -c1-12)"
  mkdir -p "$odir"
  local wflags="-Wall -Wextra -Wno-unused-parameter -Wno-unused-variable"
  if [ "$strict" = "1" ]; then
    wflags="-Wall -Wextra -Werror -Wno-unused-parameter -Wno-unused-variable"
  fi
  # shellcheck disable=SC2086
  clang -O1 -std=gnu11 $flags $xflags $wflags -I "$RT" -x c-header "$sdir/$hdr" -o "$odir/$hdr.pch" \
    || fail "PCH compile failed for $sdir ($xflags strict=$strict)"
  local -a objs=()
  local sh
  while IFS= read -r sh; do
    [ -n "$sh" ] || continue
    # shellcheck disable=SC2086
    clang -O1 -std=gnu11 $flags $xflags $wflags \
      -I "$RT" -include-pch "$odir/$hdr.pch" -c "$sdir/$sh" -o "$odir/${sh%.c}.o" \
      || fail "shard compile failed: $sdir/$sh ($xflags strict=$strict)"
    objs+=("$odir/${sh%.c}.o")
  done < <(awk -F= '/^SHARD=/{print $2}' "$sdir/manifest.txt")
  [ "${#objs[@]}" -ge 3 ] || fail "expected >= 3 shards in $sdir, got ${#objs[@]}"
  # shellcheck disable=SC2086
  clang -O2 -std=gnu11 $flags $xflags -I "$RT" -c "$RT/tlac.c" -o "$odir/tlac.o" \
    || fail "rt/tlac.c compile failed ($flags $xflags)"
  if [ -n "$fuzz_lib" ]; then
    # shellcheck disable=SC2086
    clang -O2 -std=gnu11 $flags $xflags -I "$RT" -c "$RT/fuzz_rt.c" -o "$odir/fuzz_rt.o" \
      || fail "rt/fuzz_rt.c compile failed ($flags $xflags)"
    ar rcs "$fuzz_lib" "${objs[@]}" "$odir/tlac.o" "$odir/fuzz_rt.o" \
      || fail "ar failed for $fuzz_lib"
  else
    # shellcheck disable=SC2086
    clang -O2 -std=gnu11 $flags $xflags -I "$RT" -c "$RT/bfs.c" -o "$odir/bfs.o" \
      || fail "rt/bfs.c compile failed ($flags $xflags)"
    clang -fuse-ld=lld -pthread "${objs[@]}" "$odir/tlac.o" "$odir/bfs.o" -o "$dst" \
      || fail "lld link failed for $dst"
  fi
}

# Also verify strict -Wall -Wextra -Werror compilation with BOTH Clang and GCC (catches AIX NMV=0/NSTR=0 warnings!)
verify_strict_clang_gcc() {
  local sdir=$1 label=$2
  local flags hdr sh
  flags=$(awk -F= '/^FLAGS=/{print $2}' "$sdir/manifest.txt")
  hdr=$(awk -F= '/^HEADER=/{print $2}' "$sdir/manifest.txt")
  local odir="$W/strict_$(echo "$sdir|$label" | sha256sum | cut -c1-12)"
  mkdir -p "$odir/clang" "$odir/gcc"
  # shellcheck disable=SC2086
  clang -O1 -std=gnu11 $flags -Wall -Wextra -Werror -Wno-unused-parameter -Wno-unused-variable -I "$RT" -x c-header "$sdir/$hdr" -o "$odir/clang/$hdr.pch" \
    || fail "strict clang PCH failed for $label"
  while IFS= read -r sh; do
    [ -n "$sh" ] || continue
    # shellcheck disable=SC2086
    clang -O1 -std=gnu11 $flags -Wall -Wextra -Werror -Wno-unused-parameter -Wno-unused-variable -I "$RT" -include-pch "$odir/clang/$hdr.pch" -c "$sdir/$sh" -o "$odir/clang/${sh%.c}.o" \
      || fail "strict clang -Wall -Wextra -Werror failed on $label/$sh"
    if command -v gcc >/dev/null 2>&1; then
      # shellcheck disable=SC2086
      gcc -O1 -std=gnu11 $flags -Wall -Wextra -Werror -Wno-unused-parameter -Wno-unused-variable -I "$RT" -include "$sdir/$hdr" -c "$sdir/$sh" -o "$odir/gcc/${sh%.c}.o" \
        || fail "strict gcc -Wall -Wextra -Werror failed on $label/$sh"
    fi
  done < <(awk -F= '/^SHARD=/{print $2}' "$sdir/manifest.txt")
}

mkdir -p "$W/c" "$W/o" "$W/sp"
export TLAC_CACHE="$W/c"
export TLAC_CC_JOBS=8

# Reuse pre-built client from default cache if available
BASE_CACHE=${XDG_CACHE_HOME:-$HOME/.cache}/tlac
if [ -d "$BASE_CACHE" ]; then
  for p in "$BASE_CACHE"/client-*; do
    [ -e "$p" ] && ln -s "$p" "$W/c/" 2>/dev/null || true
  done
fi

# ============================================================================
# 1. ConnectPipe (5 NS=57 siblings) + Serve (2 NS=43 siblings)
#    + real TLAC_COUNT counter check + real TLAC_FUZZ driver link+run
#    + sharded TLAC_FP, TLAC_NOFAST, TLAC_ASSERT_LAZY, TLAC_STATS, TLAC_DUMP_DOT
# ============================================================================
if [ -d "$FM/models/connectpipe/specs" ] && [ -d "$FM/models/serve/specs" ]; then
  CP_LIB="$FM/lib:$FM/components/coinscache/specs:$FM/components/blockcheck/specs:$FM/components/msgflow/specs"
  for c in basic_f2c0 no_input_filter non_atomic_claim no_ready_wait block_freed_early; do
    TLA_LIBRARY="$CP_LIB" TLA_OUT="$W/o/cp_$c" TLAC_BUILD_ONLY=1 "$T" "$FM/models/connectpipe/specs" ConnectPipe "$c" 60 >/dev/null
  done
  BASE_OD=$(out_dir "$W/o/cp_basic_f2c0" basic_f2c0)
  BASE_SD="$BASE_OD/shards"
  [ -f "$BASE_SD/manifest.txt" ] || fail "ConnectPipe basic_f2c0 was not sharded"
  grep -q 'FLAGS=-DTLAC_LAZY_FCN=1' "$BASE_SD/manifest.txt" || fail "ConnectPipe manifest missing -DTLAC_LAZY_FCN=1"

  # Verify common.h byte-for-byte identity & >= 85% shard reuse across NS=57 siblings
  tot_all=0; same_all=0
  for c in no_input_filter non_atomic_claim no_ready_wait block_freed_early; do
    CUR_SD="$(out_dir "$W/o/cp_$c" "$c")/shards"
    cmp -s "$BASE_SD/common.h" "$CUR_SD/common.h" || {
      diff -u "$BASE_SD/common.h" "$CUR_SD/common.h" | head -30 >&2
      fail "ConnectPipe $c common.h differs from basic_f2c0!"
    }
    tot=0; same=0
    for f in "$CUR_SD"/*.c; do
      bn=$(basename "$f"); sz=$(wc -c < "$f"); tot=$((tot + sz))
      if [ -f "$BASE_SD/$bn" ] && cmp -s "$BASE_SD/$bn" "$f"; then
        same=$((same + sz))
      fi
    done
    tot_all=$((tot_all + tot)); same_all=$((same_all + same))
    pct=$((same * 1000 / tot))
    echo "ok   connectpipe_$c: common.h=IDENTICAL, shard_reuse=$((pct/10)).$((pct%10))% ($same/$tot bytes)"
  done
  avg_pct=$((same_all * 1000 / tot_all))
  echo "ok   connectpipe_avg_reuse: $((avg_pct/10)).$((avg_pct%10))% ($same_all/$tot_all bytes)"
  [ "$avg_pct" -ge 850 ] || fail "ConnectPipe average cross-config shard reuse $((avg_pct/10)).$((avg_pct%10))% < 85.0%"

  # Compile ConnectPipe basic_f2c0 independently with clang -include-pch + lld & compare to monolithic
  compile_sharded "$BASE_SD" "$W/cp_sharded" ""
  mono_out=$(TLAC_THREADS=4 "$BASE_OD/model" 2>&1)
  shrd_out=$(TLAC_THREADS=4 "$W/cp_sharded" 2>&1)
  echo "$mono_out" | grep -q "1219 distinct states found" || fail "ConnectPipe monolithic unexpected: $mono_out"
  echo "$shrd_out" | grep -q "1219 distinct states found" || fail "ConnectPipe sharded unexpected: $shrd_out"
  echo "ok   connectpipe_basic_f2c0 (monolithic + sharded PCH+lld both report 1219 distinct states)"

  # Sharded TLAC_FP=1 run on ConnectPipe
  fp_out=$(TLAC_FP=1 TLAC_THREADS=4 "$W/cp_sharded" 2>&1)
  echo "$fp_out" | grep -q "1219 distinct states found" || fail "ConnectPipe sharded TLAC_FP=1 unexpected: $fp_out"
  echo "ok   connectpipe_sharded_TLAC_FP (1219 distinct states)"

  # Sharded TLAC_ASSERT_LAZY=1
  compile_sharded "$BASE_SD" "$W/cp_assert_lazy" "-DTLAC_ASSERT_LAZY"
  al_out=$(TLAC_THREADS=4 "$W/cp_assert_lazy" 2>&1)
  echo "$al_out" | grep -q "1219 distinct states found" || fail "ConnectPipe sharded TLAC_ASSERT_LAZY unexpected: $al_out"
  echo "ok   connectpipe_sharded_TLAC_ASSERT_LAZY (1219 distinct states)"

  # Sharded TLAC_STATS + TLAC_DUMP_DOT
  compile_sharded "$BASE_SD" "$W/cp_stats_dot" "-DTLAC_STATS -DTLAC_DUMP_DOT"
  st_out=$(TLAC_DUMP_DOT="$W/cp.dot" TLAC_THREADS=4 "$W/cp_stats_dot" 2>&1)
  echo "$st_out" | grep -q "1219 distinct states found" || fail "ConnectPipe sharded TLAC_STATS+DUMP_DOT unexpected: $st_out"
  [ -s "$W/cp.dot" ] && grep -q "digraph" "$W/cp.dot" || fail "ConnectPipe sharded TLAC_DUMP_DOT did not write valid dot file"
  echo "ok   connectpipe_sharded_TLAC_STATS_AND_DUMP_DOT (1219 states + valid dot output)"

  # Sharded TLAC_NOFAST=1
  TLA_LIBRARY="$CP_LIB" TLA_OUT="$W/o/cp_nf" TLAC_NOFAST=1 TLAC_BUILD_ONLY=1 "$T" "$FM/models/connectpipe/specs" ConnectPipe basic_f2c0 60 >/dev/null
  NFOD=$(out_dir "$W/o/cp_nf" basic_f2c0)
  [ -f "$NFOD/shards/manifest.txt" ] || fail "ConnectPipe TLAC_NOFAST=1 was not sharded"
  compile_sharded "$NFOD/shards" "$W/cp_nf_sharded" ""
  nf_out=$(TLAC_THREADS=4 "$W/cp_nf_sharded" 2>&1)
  echo "$nf_out" | grep -q "1219 distinct states found" || fail "ConnectPipe sharded TLAC_NOFAST=1 unexpected: $nf_out"
  echo "ok   connectpipe_sharded_TLAC_NOFAST (1219 distinct states)"

  # Real TLAC_COUNT counter-output verification
  compile_sharded "$BASE_SD" "$W/cp_count" "-DTLAC_COUNT"
  cnt_out=$(TLAC_THREADS=2 "$W/cp_count" 2>&1)
  echo "$cnt_out" | grep -q "1219 distinct states found" || fail "ConnectPipe TLAC_COUNT sharded unexpected: $cnt_out"
  echo "$cnt_out" | grep -qE 'set_mem|fcn_apply|transient|intern' || fail "ConnectPipe TLAC_COUNT missing counter report: $cnt_out"
  echo "ok   connectpipe_sharded_TLAC_COUNT (sites.h + non-zero counter report verified)"

  # Real TLAC_FUZZ link + run driver calling tlac_fuzz_init_model/reset/step
  compile_sharded "$BASE_SD" "" "-DTLAC_FUZZ" "$W/libcp_fuzz.a"
  [ -s "$W/libcp_fuzz.a" ] || fail "ConnectPipe TLAC_FUZZ sharded archive empty"
  cat > "$W/fuzz_drv.c" <<'EOF'
#include "fuzz_rt.h"
#include <stdio.h>
int main(void) {
  int rc = tlac_fuzz_init_model();
  if (rc != TLAC_OK) { fprintf(stderr, "init_model rc=%d\n", rc); return 1; }
  if (tlac_fuzz_init_count() == 0) { fprintf(stderr, "init_count=0\n"); return 2; }
  rc = tlac_fuzz_reset(0);
  if (rc != TLAC_OK) { fprintf(stderr, "reset rc=%d\n", rc); return 3; }
  int steps = 0;
  for (int i = 0; i < 8; i++) {
    rc = tlac_fuzz_step((uint64_t)(i * 131 + 7));
    if (rc == TLAC_ERR_DEADLOCK) break;
    if (rc != TLAC_OK) { fprintf(stderr, "step %d rc=%d\n", i, rc); return 4; }
    steps++;
  }
  if (steps == 0) { fprintf(stderr, "0 steps taken\n"); return 5; }
  printf("fuzz_ok init=%zu steps=%d last=%s\n", tlac_fuzz_init_count(), steps,
         tlac_fuzz_last_act_name() ? tlac_fuzz_last_act_name() : "(none)");
  return 0;
}
EOF
  clang -O1 -std=gnu11 -I "$RT" "$W/fuzz_drv.c" "$W/libcp_fuzz.a" -pthread -o "$W/fuzz_drv" \
    || fail "TLAC_FUZZ driver link failed"
  fz_out=$("$W/fuzz_drv" 2>&1) || fail "TLAC_FUZZ driver execution failed: $fz_out"
  echo "$fz_out" | grep -q "fuzz_ok" || fail "TLAC_FUZZ driver unexpected output: $fz_out"
  echo "ok   connectpipe_sharded_TLAC_FUZZ ($fz_out)"

  # Serve (2 NS=43 siblings)
  for pair in "MC_all_messages_full all_messages_full" "MC_limited_serving limited_serving"; do
    set -- $pair
    TLA_LIBRARY="$CP_LIB" TLA_OUT="$W/o/sv_$2" TLAC_BUILD_ONLY=1 "$T" "$FM/models/serve/specs" "$1" "$2" 60 >/dev/null
    sod=$(out_dir "$W/o/sv_$2" "$2")
    [ -f "$sod/shards/manifest.txt" ] || fail "Serve $2 was not sharded"
    compile_sharded "$sod/shards" "$W/sv_sharded_$2" ""
    m_st=$(TLAC_THREADS=4 "$sod/model" 2>&1 | grep -oE '[0-9,]+ distinct states found' || true)
    s_st=$(TLAC_THREADS=4 "$W/sv_sharded_$2" 2>&1 | grep -oE '[0-9,]+ distinct states found' || true)
    [ -n "$m_st" ] && [ "$m_st" = "$s_st" ] || fail "Serve $2 mismatch: mono='$m_st' sharded='$s_st'"
    echo "ok   serve_$2 (monolithic + sharded PCH+lld both report: $m_st)"
  done
else
  echo "skip bitcoin-core-formal-methods models not found at $FM"
fi

# ============================================================================
# 2. Liveness >= 40 KB (AllocatorImplementation) + Split Liveness (>80 KB -> live_0..L.c)
# ============================================================================
TLA_OUT="$W/o/alloc" TLAC_BUILD_ONLY=1 "$T" "$D/specs/examples/allocator" AllocatorImplementation AllocatorImplementation 60 >/dev/null
AOD=$(out_dir "$W/o/alloc" AllocatorImplementation)
[ -f "$AOD/shards/manifest.txt" ] || fail "AllocatorImplementation was not sharded"
grep -q 'SHARD=live\.c' "$AOD/shards/manifest.txt" || fail "AllocatorImplementation manifest missing live.c"
compile_sharded "$AOD/shards" "$W/alloc_sharded" ""
am_out=$(TLAC_THREADS=4 "$AOD/model" 2>&1)
as_out=$(TLAC_THREADS=4 "$W/alloc_sharded" 2>&1)
am_st=$(echo "$am_out" | grep -oE '[0-9,]+ distinct states found')
as_st=$(echo "$as_out" | grep -oE '[0-9,]+ distinct states found')
[ -n "$am_st" ] && [ "$am_st" = "$as_st" ] || fail "AllocatorImplementation mismatch: mono='$am_st' sharded='$as_st'"
echo "ok   liveness_AllocatorImplementation (monolithic + sharded PCH+lld both report: $am_st)"

# Split liveness (>80 KB of liveDefs -> live_0.c, live_1.c, ...)
mkdir -p "$W/sp/biglive"
{
  cat <<'EOF'
---- MODULE BigLive ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == /\ x' = (x + 1) % 3
        /\ y' = (y + 1) % 2
Spec == Init /\ [][Next]_<<x, y>> /\ WF_<<x, y>>(Next)
EOF
  for ((i = 1; i <= 160; i++)); do
    cat <<EOF
P${i} == <>((x = 0 /\ (x + ${i} > 0) /\ (x + $((i+1)) > 0) /\ (x + $((i+2)) > 0) /\ (x + $((i+3)) > 0) /\ (x + $((i+4)) > 0) /\ (x + $((i+5)) > 0) /\ (x + $((i+6)) > 0) /\ (x + $((i+7)) > 0) /\ (x + $((i+8)) > 0) /\ (x + $((i+9)) > 0) /\ (x + $((i+10)) > 0) /\ (x + $((i+11)) > 0) /\ (x + $((i+12)) > 0) /\ (x + $((i+13)) > 0) /\ (x + $((i+14)) > 0) /\ (x + $((i+15)) > 0)))
EOF
  done
  printf 'Prop == P1'
  for ((i = 2; i <= 160; i++)); do printf ' /\\ P%d' "$i"; done
  printf '\n====\n'
} > "$W/sp/biglive/BigLive.tla"
cat > "$W/sp/biglive/BigLive.cfg" <<'EOF'
SPECIFICATION Spec
PROPERTY Prop
CHECK_DEADLOCK FALSE
EOF
TLA_OUT="$W/o/biglive" TLAC_BUILD_ONLY=1 "$T" "$W/sp/biglive" BigLive BigLive 60 >/dev/null
BLOD=$(out_dir "$W/o/biglive" BigLive)
[ -f "$BLOD/shards/manifest.txt" ] || fail "BigLive was not sharded"
grep -q 'SHARD=live_0\.c' "$BLOD/shards/manifest.txt" || fail "BigLive did not split liveness into live_0..L.c: $(cat "$BLOD/shards/manifest.txt")"
grep -q 'SHARD=live_1\.c' "$BLOD/shards/manifest.txt" || fail "BigLive missing live_1.c"
compile_sharded "$BLOD/shards" "$W/biglive_sh" ""
"$BLOD/model" 2>&1 | grep -q "No error has been found" || fail "BigLive mono failed"
"$W/biglive_sh" 2>&1 | grep -q "No error has been found" || fail "BigLive sharded failed"
echo "ok   split_liveness_live_0_1 (multi-bucket liveness verified in mono + sharded PCH+lld)"

# ============================================================================
# 3. Red-Team Round-1 Regressions: C1, C2, H1, M1, M2, m1 (-Wall -Wextra -Werror)
# ============================================================================
gen_pad_actions() {
  local n=${1:-80}
  local i
  for ((i = 1; i <= n; i++)); do
    cat <<EOF
PadAct${i} ==
  /\ x = ${i} /\ y \in {"alpha", "beta", "gamma"}
  /\ (x + 1 > 0) /\ (x + 2 > 0) /\ (x + 3 > 0) /\ (x + 4 > 0)
  /\ (x + 5 > 0) /\ (x + 6 > 0) /\ (x + 7 > 0) /\ (x + 8 > 0)
  /\ (x + 9 > 0) /\ (x + 10 > 0) /\ (x + 11 > 0) /\ (x + 12 > 0)
  /\ (x + 13 > 0) /\ (x + 14 > 0) /\ (x + 15 > 0) /\ (x + 16 > 0)
  /\ x' = x /\ y' = y
EOF
  done
  printf 'PadNext == FALSE'
  for ((i = 1; i <= n; i++)); do printf ' \\/ PadAct%d' "$i"; done
  printf '\n'
}

# 3a. C1: CHOOSE inside BOTH lzf AND lzt referencing captured variable _c0 (must NOT shadow!)
mkdir -p "$W/sp/c1"
cat > "$W/sp/c1/C1LazyChoose.tla" <<'EOF'
---- MODULE C1LazyChoose ----
EXTENDS Naturals, TLC
VARIABLES x, r1, r2
MakeLazy(v) == [k \in Nat |-> CHOOSE z \in 1..5 : z = v]
UseThunk(f, b) == IF b THEN f[1] ELSE 0
Init == x = 1 /\ r1 = 0 /\ r2 = 0
Step ==
  /\ x < 4
  /\ x' = x + 1
  /\ LET v == x + 0
         f == MakeLazy(v)
         t == IF (CHOOSE z \in 1..5 : z = v) = v THEN [k \in Nat |-> v] ELSE [k \in Nat |-> 0]
     IN /\ r1' = UseThunk(f, TRUE)
        /\ r2' = UseThunk(t, TRUE)
Next == Step
InvC1 == (x > 1) => (r1 = x - 1 /\ r2 = x - 1)
====
EOF
cat > "$W/sp/c1/C1LazyChoose.cfg" <<'EOF'
INIT Init
NEXT Next
INVARIANT InvC1
CHECK_DEADLOCK FALSE
EOF
TLA_OUT="$W/o/c1" TLAC_BUILD_ONLY=1 "$T" "$W/sp/c1" C1LazyChoose C1LazyChoose 60 >/dev/null
C1OD=$(out_dir "$W/o/c1" C1LazyChoose)
grep -q 'lzf_a_' "$C1OD/model.c" || fail "C1LazyChoose did not emit lzf_a_*"
grep -q 'lzt_' "$C1OD/model.c" || fail "C1LazyChoose did not emit lzt_*"
"$C1OD/model" 2>&1 | grep -q "4 distinct states found" || fail "C1LazyChoose failed (captured _c0 shadowed?)"
echo "ok   reg_C1_lzf_lzt_choose_capture (both lzf_a_* and lzt_* emitted with CHOOSE+_c0, 4 states, InvC1 holds)"

# 3a2. R2-H: Two variables sharing a non-exact LET-based layout (buildLayBodies must reset fresh = 0)
mkdir -p "$W/sp/r2lay"
cat > "$W/sp/r2lay/SharedLetLay.tla" <<'EOF'
---- MODULE SharedLetLay ----
EXTENDS Naturals
VARIABLES x, y
TypeOK == x \in [a : LET S == {1, 3, 5} IN S] /\ y \in [a : LET S == {1, 3, 5} IN S]
Init == x = [a |-> 1] /\ y = [a |-> 3]
Next == /\ x' = [a |-> IF x.a = 1 THEN 3 ELSE 5]
        /\ y' = [a |-> IF y.a = 3 THEN 5 ELSE 1]
====
EOF
cat > "$W/sp/r2lay/SharedLetLay.cfg" <<'EOF'
INIT Init
NEXT Next
INVARIANT TypeOK
CHECK_DEADLOCK FALSE
EOF
TLA_OUT="$W/o/r2lay" TLAC_BUILD_ONLY=1 "$T" "$W/sp/r2lay" SharedLetLay SharedLetLay 60 >/dev/null
R2LOD=$(out_dir "$W/o/r2lay" SharedLetLay)
"$R2LOD/model" 2>&1 | grep -q "3 distinct states found" || fail "SharedLetLay default failed"
TLA_OUT="$W/o/r2lay_nf" TLAC_NOFAST=1 TLAC_BUILD_ONLY=1 "$T" "$W/sp/r2lay" SharedLetLay SharedLetLay 60 >/dev/null
R2LNF=$(out_dir "$W/o/r2lay_nf" SharedLetLay)
"$R2LNF/model" 2>&1 | grep -q "3 distinct states found" || fail "SharedLetLay TLAC_NOFAST=1 failed"
echo "ok   reg_R2_shared_let_layout (buildLayBodies resets fresh=0, default + TLAC_NOFAST=1 both report 3 states)"

# 3a3. R2-M: Order-independent recursive self-placeholders with nested rk_*/k_*/lzf_* across Act1\/Act2 vs Act2\/Act1
mkdir -p "$W/sp/r2self"
cat > "$W/sp/r2self/SelfPhOrd.tla" <<'EOF'
---- MODULE SelfPhOrd ----
EXTENDS Naturals
VARIABLES x, y
RECURSIVE StepRec(_)
StepRec(n) ==
  IF n = 0 THEN (x < 3 /\ (x' = x + 1 \/ x' = x + 2))
  ELSE StepRec(n - 1)
OpWithLz(v) ==
  LET RECURSIVE F(_)
      F(n) == IF n = 0 THEN v ELSE [[k \in Nat |-> F(n - 1)] EXCEPT ![2] = 0][1]
  IN F(2)
TypeOK == x \in 0..5 /\ y \in 0..5
Init == x = 0 /\ y = 0
Act1 == StepRec(2) /\ y' = OpWithLz(x)
Act2 == StepRec(2) /\ y' = OpWithLz(x + 1)
NextAB == Act1 \/ Act2
NextBA == Act2 \/ Act1
====
EOF
cat > "$W/sp/r2self/ord_ab.cfg" <<'EOF'
INIT Init
NEXT NextAB
INVARIANT TypeOK
CHECK_DEADLOCK FALSE
EOF
cat > "$W/sp/r2self/ord_ba.cfg" <<'EOF'
INIT Init
NEXT NextBA
INVARIANT TypeOK
CHECK_DEADLOCK FALSE
EOF
TLA_OUT="$W/o/r2self_ab" TLAC_BUILD_ONLY=1 "$T" "$W/sp/r2self" SelfPhOrd ord_ab 60 >/dev/null
TLA_OUT="$W/o/r2self_ba" TLAC_BUILD_ONLY=1 "$T" "$W/sp/r2self" SelfPhOrd ord_ba 60 >/dev/null
R2AB=$(out_dir "$W/o/r2self_ab" ord_ab)
R2BA=$(out_dir "$W/o/r2self_ba" ord_ba)
# Extract canonical helper names (ra_*, rk_*, k_*, lr_*, lzf_a_*) — must match identically between Act1\/Act2 and Act2\/Act1!
grep -oE '\b(ra|rk|k|lr|lzf_a)_[A-Za-z0-9_]+\b' "$R2AB/model.c" | sort -u > "$W/r2ab_syms"
grep -oE '\b(ra|rk|k|lr|lzf_a)_[A-Za-z0-9_]+\b' "$R2BA/model.c" | sort -u > "$W/r2ba_syms"
grep -q '^ra_StepRec_' "$W/r2ab_syms" || fail "SelfPhOrd missing ra_StepRec_*"
grep -q '^rk_' "$W/r2ab_syms" || fail "SelfPhOrd missing rk_*"
grep -q '^lr_F_' "$W/r2ab_syms" || fail "SelfPhOrd missing lr_F_*"
grep -q '^lzf_a_' "$W/r2ab_syms" || fail "SelfPhOrd missing lzf_a_*"
diff -u "$W/r2ab_syms" "$W/r2ba_syms" || fail "R2-M regression: Act1\\/Act2 vs Act2\\/Act1 produced different canonical symbols!"
# Also ensure NO unpatched __SELF_ placeholder leaked into generated C
! grep -q '__SELF_' "$R2AB/model.c" || fail "Unpatched __SELF_ placeholder leaked into ord_ab/model.c"
! grep -q '__SELF_' "$R2BA/model.c" || fail "Unpatched __SELF_ placeholder leaked into ord_ba/model.c"
r2ab_st=$("$R2AB/model" 2>&1 | grep -oE '[0-9,]+ distinct states found')
r2ba_st=$("$R2BA/model" 2>&1 | grep -oE '[0-9,]+ distinct states found')
[ -n "$r2ab_st" ] && [ "$r2ab_st" = "$r2ba_st" ] || fail "SelfPhOrd state count mismatch: ab='$r2ab_st' ba='$r2ba_st'"
echo "ok   reg_R2_self_ph_order_invariance (Act1\\/Act2 vs Act2\\/Act1 identical ra_*/rk_*/k_*/lr_*/lzf_a_* syms, $r2ab_st)"

# 3a4. R3 + R4 regressions:
#   (1) Two ENABLED(...) calling same recursive action AND mutually recursive A<->B with swapped abstract var slot order
#   (2) Swapped formal params F(a, b) vs F(b, a) in LET RECURSIVE (defKey includes params)
#   (3) \E k \in DOMAIN f vs \E k \in DOMAIN g calling LET RECURSIVE R(n) reading f[k] (bindKey BVal domFn/domV)
#   (4) recFn domain bound referencing typed state var called at s0Unsure==0 AND s0Unsure>0
#   (5) Depth-2 nested recursive LET inside recursive LET (inlined at BOTH Act1 & Act2 via HO Id(_)) across Act1\/Act2 vs Act2\/Act1
#   (6) R4-1: Parameterized INSTANCE I(1)!RActC(2) \/ I(2)!RActC(2) (canonEnvKey on BSubst.env)
#   (7) R4-3: inHoist true vs false on LET RECURSIVE with hoistable constant subexpr + nested lzf_a_*
mkdir -p "$W/sp/r3"
cat > "$W/sp/r3/R3Sub.tla" <<'EOF'
---- MODULE R3Sub ----
EXTENDS Naturals
CONSTANT C
VARIABLES a, b
RECURSIVE RAct(_), MutA(_), MutB(_), RActC(_)
RAct(n) == IF n = 0 THEN (a' = a + 1 /\ b' = b + 2) ELSE RAct(n - 1)
MutA(n) == IF n = 0 THEN (a' = a + 1 /\ b' = b + 2) ELSE MutB(n - 1)
MutB(n) == IF n = 0 THEN (a' = a + 1 /\ b' = b + 2) ELSE MutA(n - 1)
RActC(n) == IF n = 0 THEN (a' = C /\ b' = b) ELSE (RActC(n - 1) /\ RActC(n - 1))
En1 == ENABLED (RAct(2)) /\ ENABLED (MutA(2))
En2 == ENABLED (b' = 10 /\ RAct(2)) /\ ENABLED (b' = 10 /\ MutA(2))
====
EOF
cat > "$W/sp/r3/R3Main.tla" <<'EOF'
---- MODULE R3Main ----
EXTENDS Naturals
VARIABLES x, y, f, g
I(p, q, c) == INSTANCE R3Sub WITH a <- p, b <- q, C <- c
J(c) == INSTANCE R3Sub WITH a <- x, b <- y, C <- c

\* (2) Swapped formal params (a, b) vs (b, a) with identical body AST
\*     SwapAB(2, 5) = 5; SwapBA(2, 0) = 2 (would return 0 if collided with SwapAB!)
SwapAB == LET RECURSIVE F(_, _) F(a, b) == IF a = 0 THEN b ELSE F(a - 1, b) IN F(2, 5)
SwapBA == LET RECURSIVE F(_, _) F(b, a) == IF a = 0 THEN b ELSE F(a - 1, b) IN F(2, 0)

\* (3) \E k \in DOMAIN f vs \E k \in DOMAIN g calling LET RECURSIVE R reading f[k]
DomF == \E k \in DOMAIN f : LET RECURSIVE R(_) R(n) == IF n = 0 THEN f[k] ELSE R(n - 1) IN R(1) = 10
DomG == \E k \in DOMAIN g : LET RECURSIVE R(_) R(n) == IF n = 0 THEN f[k] ELSE R(n - 1) IN R(1) = 10

\* (4) recFn domain bound referencing typed var x, called at s0Unsure==0 and inside non-inlined opFn (s0Unsure>0)
RfState[n \in 0..x] == IF n = 0 THEN 1 ELSE RfState[n - 1] + 1
CallRfViaOp(k) ==
  LET t1 == k + 1
      t2 == t1 + 1
      t3 == t2 + 1
      t4 == t3 + 1
      t5 == t4 + 1
  IN RfState[x] + t5 - t5

\* (5) Depth-2 nested recursive LET with nested lzf_a_*, higher-order param forces inlining at BOTH Act1 and Act2!
Id(z) == z
Depth2(Op(_), v) ==
  LET RECURSIVE F(_)
      F(n) == IF n = 0 THEN Op(v)
              ELSE LET RECURSIVE G(_)
                       G(m) == IF m = 0 THEN F(n - 1) ELSE [[k \in Nat |-> G(m - 1)] EXCEPT ![2] = 0][1]
                   IN G(1)
  IN F(2)

\* (7) inHoist true vs false: higher-order param forces inlining, no lazy fcn so c actually hoists (ch_*),
\*     and H contains nested recursive G calling H(n - 1) alongside hoistable {i \in 1..5 : i > 1}
HoistRec(Op(_), v) ==
  LET RECURSIVE H(_)
      H(n) == IF n = 0 THEN (IF 2 \in {i \in 1..5 : i > 1} THEN Op(v) ELSE 0)
              ELSE LET RECURSIVE G(_)
                       G(m) == IF m = 0 THEN H(n - 1) ELSE G(m - 1)
                   IN G(1)
  IN H(1)
HoistOuter(v) ==
  LET c == {n \in 1..2 : HoistRec(Id, n) = n}
  IN (1 \in c) /\ (HoistRec(Id, v) = v)

TypeOK == x \in 0..3 /\ y \in 6..8 /\ f \in [1..2 -> {10, 20}] /\ g \in [1..2 -> {90, 99}]
Init == x = 1 /\ y = 6 /\ f = [i \in 1..2 |-> 10] /\ g = [i \in 1..2 |-> 99]
Act1 == x < 3 /\ x' = x + 1 /\ y' = (IF y < 8 THEN y + 1 ELSE y) /\ UNCHANGED <<f, g>> /\ Depth2(Id, x) = x /\ HoistOuter(x)
Act2 == y < 8 /\ y' = y + 1 /\ UNCHANGED <<x, f, g>> /\ Depth2(Id, x) = x /\ Depth2(Id, x + 1) = x + 1 /\ HoistOuter(x)
ActInst == (J(1)!RActC(2) \/ J(2)!RActC(2)) /\ UNCHANGED <<f, g>>
NextAB == Act1 \/ Act2 \/ ActInst
NextBA == Act2 \/ Act1 \/ ActInst
InvR3 ==
  /\ I(x + 1, y + 1, 1)!En1
  /\ ((y = 7) <=> I(x + 1, y + 1, 1)!En2)
  /\ SwapAB = 5 /\ SwapBA = 2
  /\ DomF /\ DomG
  /\ RfState[x] = x + 1 /\ CallRfViaOp(x) = x + 1
====
EOF
cat > "$W/sp/r3/r3_ab.cfg" <<'EOF'
INIT Init
NEXT NextAB
INVARIANTS TypeOK InvR3
CHECK_DEADLOCK FALSE
EOF
cat > "$W/sp/r3/r3_ba.cfg" <<'EOF'
INIT Init
NEXT NextBA
INVARIANTS TypeOK InvR3
CHECK_DEADLOCK FALSE
EOF
TLA_OUT="$W/o/r3_ab" TLAC_BUILD_ONLY=1 "$T" "$W/sp/r3" R3Main r3_ab 60 >/dev/null
TLA_OUT="$W/o/r3_ba" TLAC_BUILD_ONLY=1 "$T" "$W/sp/r3" R3Main r3_ba 60 >/dev/null
R3AB=$(out_dir "$W/o/r3_ab" r3_ab)
R3BA=$(out_dir "$W/o/r3_ba" r3_ba)
r3ab_files=("$R3AB/model.c"); [ -d "$R3AB/shards" ] && r3ab_files=("$R3AB/shards"/*.c)
r3ba_files=("$R3BA/model.c"); [ -d "$R3BA/shards" ] && r3ba_files=("$R3BA/shards"/*.c)
# Verify ALL ENABLED functions allocated 2 abstract slots (V s1b[2 * NS + 2]) AND emit TL_ENTER/TL_LEAVE!
en_slots_cnt=$(grep -h '2 \* NS + 2' "${r3ab_files[@]}" | wc -l)
[ "$en_slots_cnt" -ge 4 ] || fail "R3-1/R4-2: expected >=4 ENABLED functions with 2*NS+2 abstract slots (RAct + MutA in En1/En2), got $en_slots_cnt"
en_enter_cnt=$(grep -h -A2 '^int en_[0-9a-f]' "${r3ab_files[@]}" | grep -c 'TL_ENTER(' || true)
en_leave_cnt=$(grep -h 'tl_en_flag = saved; TL_LEAVE(); return r;' "${r3ab_files[@]}" | wc -l)
[ "$en_enter_cnt" -ge 4 ] && [ "$en_leave_cnt" -ge 4 ] || fail "R5-1: en_* missing TL_ENTER/TL_LEAVE (enter=$en_enter_cnt leave=$en_leave_cnt)"
! grep -q 'op_Depth2' "${r3ab_files[@]}" || fail "R4-5: Depth2 was NOT inlined (op_Depth2 found)"
! grep -q 'op_HoistRec' "${r3ab_files[@]}" || fail "R5-2: HoistRec was NOT inlined (op_HoistRec found)"
grep -q 'ch_' "${r3ab_files[@]}" || fail "R5-2: HoistOuter did not emit hoisted ch_* (inHoist=true path not exercised)"
grep -h -A12 '^void rk_[0-9a-f]' "${r3ab_files[@]}" | grep -q 'ra_RActC_' || fail "R5-2: no rk_* calls ra_RActC_* (nested ph in parameterized INSTANCE not exercised)"
! grep -q '__SELF_' "${r3ab_files[@]}" || fail "R3: unpatched __SELF_ leaked in r3_ab"
! grep -q '__SELF_' "${r3ba_files[@]}" || fail "R3: unpatched __SELF_ leaked in r3_ba"
grep -hoE '\b(ra|rk|k|lr|rf|lzf_a|en)_[A-Za-z0-9_]+\b' "${r3ab_files[@]}" | sort -u > "$W/r3ab_syms"
grep -hoE '\b(ra|rk|k|lr|rf|lzf_a|en)_[A-Za-z0-9_]+\b' "${r3ba_files[@]}" | sort -u > "$W/r3ba_syms"
diff -u "$W/r3ab_syms" "$W/r3ba_syms" || fail "R3-5: depth-2 nested rec symbols differed between Act1\\/Act2 and Act2\\/Act1!"
r3ab_st=$("$R3AB/model" 2>&1 | grep -oE '[0-9,]+ distinct states found')
r3ba_st=$("$R3BA/model" 2>&1 | grep -oE '[0-9,]+ distinct states found')
[ -n "$r3ab_st" ] && [ "$r3ab_st" = "$r3ba_st" ] || fail "R3Main state count mismatch: ab='$r3ab_st' ba='$r3ba_st'"
# Also verify R3Main compiles & runs cleanly under sharded TLAC_COUNT (exercises en_* TL_ENTER/TL_LEAVE!)
if [ -d "$R3AB/shards" ]; then
  compile_sharded "$R3AB/shards" "$W/r3_count" "-DTLAC_COUNT"
  "$W/r3_count" 2>&1 | grep -q "$r3ab_st" || fail "R3Main sharded TLAC_COUNT failed"
fi
echo "ok   reg_R3_R4_R5_recContextKey (en_* TL_ENTER/TL_LEAVE + MutA/MutB + rk->ra_RActC + inHoist ch_* + inlined depth-2: $r3ab_st)"

# 3b. C2: Sound deduplication across lr_*, rf_*, ra_*, ENABLED(boxedMode=true) vs Next(boxedMode=false),
#         and >80-node ops/layouts sharing an identical >80-node prefix
mkdir -p "$W/sp/c2"
{
  cat <<'EOF'
---- MODULE C2Dedup ----
EXTENDS Naturals, TLC
VARIABLES x, y, a, b

\* C2(a): lr_* with identical AST but different outer LET bindings c == 1 vs c == 2
Op1 == LET c == 1 RECURSIVE F(_) F(n) == IF n = 0 THEN c ELSE F(n - 1) IN F(2)
Op2 == LET c == 2 RECURSIVE F(_) F(n) == IF n = 0 THEN c ELSE F(n - 1) IN F(2)

\* C2(b): rf_* with identical AST but different outer LET bindings c == 1 vs c == 2
Rf1 == LET c == 1 f[n \in 0..2] == IF n = 0 THEN c ELSE f[n - 1] IN f[2]
Rf2 == LET c == 2 f[n \in 0..2] == IF n = 0 THEN c ELSE f[n - 1] IN f[2]

\* C2(c): ra_* with identical AST but different outer LET bindings c == 1 vs c == 2
Ra1 == LET c == 1 RECURSIVE Step(_) Step(n) == IF n = 0 THEN x' = c ELSE Step(n - 1) IN Step(2)
Ra2 == LET c == 2 RECURSIVE Step(_) Step(n) == IF n = 0 THEN x' = c ELSE Step(n - 1) IN Step(2)

\* C2(d): recursive action called in BOTH Next (boxedMode=false) and ENABLED in Inv (boxedMode=true via tl_invb)
RECURSIVE DecAct(_)
DecAct(n) == IF n = 0 THEN (y < 2 /\ y' = y + 1 /\ UNCHANGED <<x, a, b>>) ELSE DecAct(n - 1)

\* C2(e): two >80-node ops AND two >80-node Lay.src expressions sharing identical >80-node prefix
EOF
  printf 'LongOp1(v) == ('
  for ((i = 1; i <= 50; i++)); do printf '(v + %d) + ' "$i"; done
  printf '1)\n'
  printf 'LongOp2(v) == ('
  for ((i = 1; i <= 50; i++)); do printf '(v + %d) + ' "$i"; done
  printf '2)\n'
  printf 'LongSet1 == {n \\in 0..10 : '
  for ((i = 1; i <= 45; i++)); do printf '(n + %d > 0) /\\ ' "$i"; done
  printf '(n <= 2)}\n'
  printf 'LongSet2 == {n \\in 0..10 : '
  for ((i = 1; i <= 45; i++)); do printf '(n + %d > 0) /\\ ' "$i"; done
  printf '(n <= 4)}\n'
  cat <<'EOF'
TypeOK == x \in 0..99 /\ y \in 0..2 /\ a \in [k1 : LongSet1] /\ b \in [k1 : LongSet2]
Init == x = 0 /\ y = 0 /\ a = [k1 |-> 1] /\ b = [k1 |-> 3]
ActA == x = 0 /\ (Ra1 \/ Ra2) /\ UNCHANGED <<y, a, b>>
ActB == DecAct(2)
ActOot == x = 1 /\ y = 2 /\ x' = 99 /\ UNCHANGED <<y, a, b>>
EOF
  for ((i = 1; i <= 75; i++)); do
    cat <<EOF
PadAct${i} ==
  /\ x = $((i + 10)) /\ y = 0
  /\ (x + 1 > 0) /\ (x + 2 > 0) /\ (x + 3 > 0) /\ (x + 4 > 0)
  /\ (x + 5 > 0) /\ (x + 6 > 0) /\ (x + 7 > 0) /\ (x + 8 > 0)
  /\ (x + 9 > 0) /\ (x + 10 > 0) /\ (x + 11 > 0) /\ (x + 12 > 0)
  /\ UNCHANGED <<x, y, a, b>>
EOF
  done
  printf 'PadNext == FALSE'
  for ((i = 1; i <= 75; i++)); do printf ' \\/ PadAct%d' "$i"; done
  cat <<'EOF'

Next == ActA \/ ActB \/ ActOot \/ PadNext
InvC2 ==
  /\ Op1 = 1 /\ Op2 = 2
  /\ Rf1 = 1 /\ Rf2 = 2
  /\ LongOp2(0) - LongOp1(0) = 1
  /\ a.k1 \in LongSet1 /\ b.k1 \in LongSet2
  /\ (y < 2 => ENABLED DecAct(2))
  /\ (y = 2 => ~ENABLED DecAct(2))
====
EOF
} > "$W/sp/c2/C2Dedup.tla"
cat > "$W/sp/c2/C2Dedup.cfg" <<'EOF'
INIT Init
NEXT Next
INVARIANTS TypeOK InvC2
CHECK_DEADLOCK FALSE
EOF
TLA_OUT="$W/o/c2" TLAC_BUILD_ONLY=1 "$T" "$W/sp/c2" C2Dedup C2Dedup 60 >/dev/null
C2OD=$(out_dir "$W/o/c2" C2Dedup)
[ -f "$C2OD/shards/manifest.txt" ] || fail "C2Dedup was not sharded"
grep -q 'tl_invb' "$C2OD/shards/init_inv.c" || fail "C2Dedup did not emit tl_invb (boxedMode=true path not exercised!)"
ra_dec_cnt=$(grep -hE '^void ra_DecAct_[0-9a-f]+' "$C2OD/shards"/s_ops_*.c | wc -l)
[ "$ra_dec_cnt" -ge 2 ] || fail "C2Dedup expected >=2 distinct ra_DecAct_* (typed vs boxedMode), got $ra_dec_cnt"
compile_sharded "$C2OD/shards" "$W/c2_sh" ""
c2m=$("$C2OD/model" 2>&1)
c2s=$("$W/c2_sh" 2>&1)
# Reachable states: x in {0,1,2} x y in {0,1,2} = 9 states, plus OOT (x=99, y=2) = 10 distinct states!
echo "$c2m" | grep -q "10 distinct states found" || fail "C2Dedup mono unexpected (expected 10 states, InvC2 passing): $c2m"
echo "$c2s" | grep -q "10 distinct states found" || fail "C2Dedup sharded unexpected: $c2s"
echo "ok   reg_C2_dedup_lr_rf_ra_boxed_long80 (10 states incl. OOT tl_invb+ENABLED+ra_*, mono+sharded)"

# 3c. H1: CHOOSE tie-breaking + TS + PackU + Lay (fcn & rec) + K_* (set/rec/fcn) + RS_*
#         common.h MUST be 100% byte-for-byte identical across order1.cfg and order2.cfg!
mkdir -p "$W/sp/choose"
{
  cat <<'EOF'
---- MODULE BigChoose ----
EXTENDS Naturals, TLC
CONSTANTS A, B, M1, M2, M3
VARIABLES x, y, s, p, p2, f, r
CS == {"alpha", "zeta"}
CR == [alpha |-> 1, zeta |-> 2]
CF == [k \in {"alpha", "zeta"} |-> IF k = "alpha" THEN 1 ELSE 2]
TypeOK ==
  /\ x \in 0..90
  /\ y \in {"alpha", "beta", "gamma", "zeta"}
  /\ s \in SUBSET {"alpha", "zeta"}
  /\ p \in {0, M1, M2, M3}
  /\ p2 \in {0, M1, M2}
  /\ f \in [{"alpha", "zeta"} -> 0..1]
  /\ r \in [alpha : 0..1, zeta : 0..1]
Pick == CHOOSE q \in {A, B} : TRUE
Init ==
  /\ x = 0
  /\ y = Pick
  /\ s = {"alpha"}
  /\ p = M1
  /\ p2 = M2
  /\ f = [k \in {"alpha", "zeta"} |-> 0]
  /\ r = [alpha |-> 0, zeta |-> 1]
Step ==
  /\ x = 0
  /\ y \in CS
  /\ CR.alpha = 1 /\ CF["zeta"] = 2
  /\ [alpha |-> x, zeta |-> 1].zeta = 1
  /\ x' = 1 /\ y' = Pick /\ s' = s \cup {"zeta"} /\ p' = 0 /\ p2' = 0
  /\ f' = [f EXCEPT !["zeta"] = 1]
  /\ r' = [r EXCEPT !.alpha = 1]
EOF
  for ((i = 1; i <= 80; i++)); do
    cat <<EOF
PadAct${i} ==
  /\ x = ${i} /\ y \in {"alpha", "beta", "gamma"}
  /\ (x + 1 > 0) /\ (x + 2 > 0) /\ (x + 3 > 0) /\ (x + 4 > 0)
  /\ (x + 5 > 0) /\ (x + 6 > 0) /\ (x + 7 > 0) /\ (x + 8 > 0)
  /\ (x + 9 > 0) /\ (x + 10 > 0) /\ (x + 11 > 0) /\ (x + 12 > 0)
  /\ (x + 13 > 0) /\ (x + 14 > 0) /\ (x + 15 > 0) /\ (x + 16 > 0)
  /\ UNCHANGED <<x, y, s, p, p2, f, r>>
EOF
  done
  printf 'PadNext == FALSE'
  for ((i = 1; i <= 80; i++)); do printf ' \\/ PadAct%d' "$i"; done
  cat <<'EOF'

Next == Step \/ PadNext
InvPick == (x = 1) => (y = A)
====
EOF
} > "$W/sp/choose/BigChoose.tla"

cat > "$W/sp/choose/order1.cfg" <<'EOF'
CONSTANTS
  A = "zeta"
  B = "alpha"
  M1 = m1
  M2 = m2
  M3 = m3
INIT Init
NEXT Next
INVARIANTS TypeOK InvPick
CHECK_DEADLOCK FALSE
EOF

cat > "$W/sp/choose/order2.cfg" <<'EOF'
CONSTANTS
  B = "alpha"
  A = "zeta"
  M3 = m3
  M2 = m2
  M1 = m1
INIT Init
NEXT Next
INVARIANTS TypeOK InvPick
CHECK_DEADLOCK FALSE
EOF

TLA_OUT="$W/o/ch1" TLAC_BUILD_ONLY=1 "$T" "$W/sp/choose" BigChoose order1 60 >/dev/null
TLA_OUT="$W/o/ch2" TLAC_BUILD_ONLY=1 "$T" "$W/sp/choose" BigChoose order2 60 >/dev/null
CH1=$(out_dir "$W/o/ch1" order1)
CH2=$(out_dir "$W/o/ch2" order2)
[ -f "$CH1/shards/manifest.txt" ] && [ -f "$CH2/shards/manifest.txt" ] || fail "BigChoose not sharded"
# Verify common.h is 100% byte-for-byte identical despite TS, PackU, Lay(fcn/rec), K_*, RS_* and opposite cfg tok order!
cmp -s "$CH1/shards/common.h" "$CH2/shards/common.h" || {
  diff -u "$CH1/shards/common.h" "$CH2/shards/common.h" | head -40 >&2
  fail "H1 regression: BigChoose common.h differed when cfg constant order changed!"
}
grep -q 'PU_' "$CH1/shards/common.h" || fail "BigChoose did not exercise PackU (PU_)"
grep -q 'LB_' "$CH1/shards/common.h" || fail "BigChoose did not exercise Lay (LB_)"
compile_sharded "$CH1/shards" "$W/ch1_sh" ""
compile_sharded "$CH2/shards" "$W/ch2_sh" ""
verify_strict_clang_gcc "$CH1/shards" "BigChoose_PackU"
rc1m=0; rc1s=0; rc2m=0; rc2s=0
"$CH1/model" >/dev/null 2>&1 || rc1m=$?
"$W/ch1_sh" >/dev/null 2>&1 || rc1s=$?
"$CH2/model" >/dev/null 2>&1 || rc2m=$?
"$W/ch2_sh" >/dev/null 2>&1 || rc2s=$?
[ "$rc1m" = 0 ] && [ "$rc1s" = 0 ] || fail "BigChoose order1 expected rc=0, got mono=$rc1m sharded=$rc1s"
[ "$rc2m" = 12 ] && [ "$rc2s" = 12 ] || fail "BigChoose order2 expected rc=12, got mono=$rc2m sharded=$rc2s"
echo "ok   reg_H1_choose_TS_PackU_Lay_K_RS (common.h IDENTICAL across cfg orders; Clang+GCC -Werror clean; CHOOSE follows TLC rank)"

# 3d. m1: Strict -Wall -Wextra -Werror on BOTH Clang and GCC when NSTR == 0 (only integers & MVs, zero strings!)
mkdir -p "$W/sp/nostr"
{
  cat <<'EOF'
---- MODULE BigNoStr ----
EXTENDS Naturals
CONSTANTS M
VARIABLES x, m
TypeOK == x \in 0..90 /\ m \in M
Init == x = 0 /\ m = CHOOSE v \in M : TRUE
Step == x < 3 /\ x' = x + 1 /\ m' = m
EOF
  for ((i = 1; i <= 80; i++)); do
    cat <<EOF
PadAct${i} ==
  /\ x = ${i}
  /\ (x + 1 > 0) /\ (x + 2 > 0) /\ (x + 3 > 0) /\ (x + 4 > 0)
  /\ (x + 5 > 0) /\ (x + 6 > 0) /\ (x + 7 > 0) /\ (x + 8 > 0)
  /\ (x + 9 > 0) /\ (x + 10 > 0) /\ (x + 11 > 0) /\ (x + 12 > 0)
  /\ (x + 13 > 0) /\ (x + 14 > 0) /\ (x + 15 > 0) /\ (x + 16 > 0)
  /\ x' = x /\ m' = m
EOF
  done
  printf 'PadNext == FALSE'
  for ((i = 1; i <= 80; i++)); do printf ' \\/ PadAct%d' "$i"; done
  printf '\nNext == Step \\/ PadNext\n====\n'
} > "$W/sp/nostr/BigNoStr.tla"
cat > "$W/sp/nostr/BigNoStr.cfg" <<'EOF'
CONSTANTS M = {m1, m2}
INIT Init
NEXT Next
INVARIANT TypeOK
CHECK_DEADLOCK FALSE
EOF
TLA_OUT="$W/o/nostr" TLAC_BUILD_ONLY=1 "$T" "$W/sp/nostr" BigNoStr BigNoStr 60 >/dev/null
NSOD=$(out_dir "$W/o/nostr" BigNoStr)
[ -f "$NSOD/shards/manifest.txt" ] || fail "BigNoStr not sharded"
grep -q '#define NSTR 0u' "$NSOD/shards/common.h" || fail "BigNoStr expected NSTR == 0u"
verify_strict_clang_gcc "$NSOD/shards" "BigNoStr_NSTR0"
echo "ok   reg_m1_strict_Werror_clang_gcc (NMV=0 AND NSTR=0 compile cleanly with -Wall -Wextra -Werror on Clang+GCC)"

# 3e. M2: Two separate JVM invocations on spec with 3+ uncaptured BLet bindings in a lazy function
mkdir -p "$W/sp/m2"
{
  cat <<'EOF'
---- MODULE BigM2Det ----
EXTENDS Naturals
VARIABLES x, y
MakeF(v) ==
  LET a == v + 1
      b == v + 2
      c == v + 3
      d == v + 4
  IN [k \in 1..20 |-> IF k = 1 THEN a + b + c + d ELSE k]
TypeOK == x \in 0..90 /\ y \in {"alpha", "beta", "gamma"}
Init == x = 0 /\ y = "alpha"
Step == x < 3 /\ MakeF(x)[1] = 4 * x + 10 /\ x' = x + 1 /\ y' = y
EOF
  gen_pad_actions 80
  printf 'Next == Step \\/ PadNext\n====\n'
} > "$W/sp/m2/BigM2Det.tla"
cat > "$W/sp/m2/BigM2Det.cfg" <<'EOF'
INIT Init
NEXT Next
INVARIANT TypeOK
CHECK_DEADLOCK FALSE
EOF
TLA_OUT="$W/o/m2_a" TLAC_NO_DAEMON=1 TLAC_NO_CACHE=1 TLAC_BUILD_ONLY=1 "$T" "$W/sp/m2" BigM2Det BigM2Det 60 >/dev/null
TLA_OUT="$W/o/m2_b" TLAC_NO_DAEMON=1 TLAC_NO_CACHE=1 TLAC_BUILD_ONLY=1 "$T" "$W/sp/m2" BigM2Det BigM2Det 60 >/dev/null
M2A=$(out_dir "$W/o/m2_a" BigM2Det)
M2B=$(out_dir "$W/o/m2_b" BigM2Det)
[ -f "$M2A/shards/manifest.txt" ] && [ -f "$M2B/shards/manifest.txt" ] || fail "BigM2Det not sharded"
diff -ru "$M2A/shards" "$M2B/shards" || fail "M2 regression: two JVM runs produced different shards!"
cmp -s "$M2A/model.c" "$M2B/model.c" || fail "M2 regression: two JVM runs produced different model.c!"
echo "ok   reg_M2_deterministic_BLet_lzf (two fresh JVMs byte-for-byte identical across common.h + all shards)"

# 3f. TLAC_ANY >= 40 KB
mkdir -p "$W/sp/any"
{
  cat <<'EOF'
---- MODULE BigAny ----
EXTENDS Naturals, TLC
VARIABLES x, y
TypeOK == x \in 0..90 /\ y \in {"alpha", "beta", "gamma"}
Init == x = 0 /\ y = "alpha"
Step == x < 3 /\ y \in Any /\ x' = x + 1 /\ y' = y
EOF
  gen_pad_actions 80
  cat <<'EOF'
Next == Step \/ PadNext
====
EOF
} > "$W/sp/any/BigAny.tla"
cat > "$W/sp/any/BigAny.cfg" <<'EOF'
INIT Init
NEXT Next
INVARIANT TypeOK
CHECK_DEADLOCK FALSE
EOF
TLA_OUT="$W/o/any" TLAC_BUILD_ONLY=1 "$T" "$W/sp/any" BigAny BigAny 60 >/dev/null
ANYD=$(out_dir "$W/o/any" BigAny)
[ -f "$ANYD/shards/manifest.txt" ] || fail "BigAny not sharded"
grep -q -- '-DTLAC_ANY=1' "$ANYD/shards/manifest.txt" || fail "BigAny manifest missing -DTLAC_ANY=1"
grep -q '#define NMV 0u' "$ANYD/shards/common.h" || fail "BigAny expected NMV == 0u"
verify_strict_clang_gcc "$ANYD/shards" "BigAny_NMV0"
compile_sharded "$ANYD/shards" "$W/any_sh" ""
"$ANYD/model" 2>&1 | grep -q "4 distinct states found" || fail "BigAny mono failed"
"$W/any_sh" 2>&1 | grep -q "4 distinct states found" || fail "BigAny sharded failed"
echo "ok   sharded_TLAC_ANY (FLAGS=-DTLAC_ANY=1, mono + sharded PCH+lld both report 4 states)"

# 3g. TLAC_MAX + TLAC_WORK + VIEW >= 40 KB
mkdir -p "$W/sp/feats"
{
  cat <<'EOF'
---- MODULE BigFeats ----
EXTENDS Naturals
VARIABLES x, y
TypeOK == x \in 0..90 /\ y \in {"alpha", "beta", "gamma"}
Init == x = 0 /\ y = "alpha"
Step == x < 5 /\ x' = x + 1 /\ y' = IF y = "alpha" THEN "beta" ELSE "alpha"
EOF
  gen_pad_actions 80
  cat <<'EOF'
Next == Step \/ PadNext
MyMax == x
MyView == x
MyWork == x' - x
MyCost == 1
MyIdle == x = 0
====
EOF
} > "$W/sp/feats/BigFeats.tla"
cat > "$W/sp/feats/BigFeats.cfg" <<'EOF'
INIT Init
NEXT Next
INVARIANT TypeOK
CHECK_DEADLOCK FALSE
EOF
cat > "$W/sp/feats/BigFeatsView.cfg" <<'EOF'
INIT Init
NEXT Next
INVARIANT TypeOK
VIEW MyView
CHECK_DEADLOCK FALSE
EOF

# TLAC_MAX
TLA_OUT="$W/o/max" TLAC_MAX=MyMax TLAC_BUILD_ONLY=1 "$T" "$W/sp/feats" BigFeats BigFeats 60 >/dev/null
MAXD=$(out_dir "$W/o/max" BigFeats)
[ -f "$MAXD/shards/manifest.txt" ] || fail "BigFeats MAX not sharded"
compile_sharded "$MAXD/shards" "$W/max_sh" ""
"$MAXD/model" 2>&1 | grep -q "MyMax" || fail "BigFeats MAX mono failed"
"$W/max_sh" 2>&1 | grep -q "MyMax" || fail "BigFeats MAX sharded failed"
echo "ok   sharded_TLAC_MAX (mono + sharded PCH+lld both report max MyMax)"

# TLAC_WORK
TLA_OUT="$W/o/work" TLAC_WORK_CYCLE="MyWork/MyCost" TLAC_WORK_MACRO="MyWork:MyIdle" TLAC_WORK_ACTION="MyWork:4" TLAC_BUILD_ONLY=1 "$T" "$W/sp/feats" BigFeats BigFeats 60 >/dev/null
WRKD=$(out_dir "$W/o/work" BigFeats)
[ -f "$WRKD/shards/manifest.txt" ] || fail "BigFeats WORK not sharded"
compile_sharded "$WRKD/shards" "$W/work_sh" "-DTLAC_WORK"
"$WRKD/model" 2>&1 | grep -q "6 distinct states found" || fail "BigFeats WORK mono failed"
"$W/work_sh" 2>&1 | grep -q "6 distinct states found" || fail "BigFeats WORK sharded failed"
echo "ok   sharded_TLAC_WORK (cycle+macro+action, mono + sharded PCH+lld both pass)"

# VIEW
TLA_OUT="$W/o/view" TLAC_BUILD_ONLY=1 "$T" "$W/sp/feats" BigFeats BigFeatsView 60 >/dev/null
VWD=$(out_dir "$W/o/view" BigFeatsView)
[ -f "$VWD/shards/manifest.txt" ] || fail "BigFeats VIEW not sharded"
compile_sharded "$VWD/shards" "$W/view_sh" ""
"$VWD/model" 2>&1 | grep -q "6 distinct states found" || fail "BigFeats VIEW mono failed"
"$W/view_sh" 2>&1 | grep -q "6 distinct states found" || fail "BigFeats VIEW sharded failed"
echo "ok   sharded_VIEW (mono + sharded PCH+lld both report 6 states)"

# 3h. SYMMETRY >= 40 KB (typed variables + tl_sym_tables + tl_canon_t/pack)
mkdir -p "$W/sp/sym"
{
  cat <<'EOF'
---- MODULE BigSym ----
EXTENDS Naturals, TLC
CONSTANTS P
VARIABLES x, y, m
TypeOK == x \in 0..90 /\ y \in {"alpha", "beta", "gamma"} /\ m \in [P -> 0..1]
Sym == Permutations(P)
Init == x = 0 /\ y = "alpha" /\ m = [p \in P |-> 0]
Step == \E p \in P : m[p] = 0 /\ m' = [m EXCEPT ![p] = 1] /\ x' = x /\ y' = y
EOF
  for ((i = 1; i <= 80; i++)); do
    cat <<EOF
PadAct${i} ==
  /\ x = ${i} /\ y \in {"alpha", "beta", "gamma"}
  /\ (x + 1 > 0) /\ (x + 2 > 0) /\ (x + 3 > 0) /\ (x + 4 > 0)
  /\ (x + 5 > 0) /\ (x + 6 > 0) /\ (x + 7 > 0) /\ (x + 8 > 0)
  /\ (x + 9 > 0) /\ (x + 10 > 0) /\ (x + 11 > 0) /\ (x + 12 > 0)
  /\ (x + 13 > 0) /\ (x + 14 > 0) /\ (x + 15 > 0) /\ (x + 16 > 0)
  /\ x' = x /\ y' = y /\ m' = m
EOF
  done
  printf 'PadNext == FALSE'
  for ((i = 1; i <= 80; i++)); do printf ' \\/ PadAct%d' "$i"; done
  printf '\nNext == Step \\/ PadNext\n====\n'
} > "$W/sp/sym/BigSym.tla"
cat > "$W/sp/sym/BigSym.cfg" <<'EOF'
CONSTANTS P = {p1, p2, p3}
SYMMETRY Sym
INIT Init
NEXT Next
INVARIANT TypeOK
CHECK_DEADLOCK FALSE
EOF
TLA_OUT="$W/o/sym" TLAC_BUILD_ONLY=1 "$T" "$W/sp/sym" BigSym BigSym 60 >/dev/null
SYMD=$(out_dir "$W/o/sym" BigSym)
[ -f "$SYMD/shards/manifest.txt" ] || fail "BigSym not sharded"
compile_sharded "$SYMD/shards" "$W/sym_sh" ""
"$SYMD/model" 2>&1 | grep -q "4 distinct states found" || fail "BigSym mono failed"
"$W/sym_sh" 2>&1 | grep -q "4 distinct states found" || fail "BigSym sharded failed"
echo "ok   sharded_SYMMETRY (typed + tl_sym_tables + tl_canon_t/pack, mono + sharded PCH+lld both report 4 states)"

# 3i. M1: TLAC_NO_SHARD=1 (both with and without TlacDaemon + cache invalidation), --no-shard CLI flag, AND TlacDaemon no-shard request
TLA_OUT="$W/o/sym" TLAC_NO_DAEMON=1 TLAC_NO_SHARD=1 TLAC_NO_CACHE=1 TLAC_BUILD_ONLY=1 "$T" "$W/sp/sym" BigSym BigSym 60 >/dev/null
[ ! -f "$SYMD/shards/manifest.txt" ] || fail "TLAC_NO_SHARD=1 (no-daemon) left shards/manifest.txt behind"
"$SYMD/model" 2>&1 | grep -q "4 distinct states found" || fail "TLAC_NO_SHARD=1 (no-daemon) binary failed"

# Also verify TLAC_NO_SHARD=1 via tlac.sh WITH TlacDaemon and cache enabled (switching sharded <-> monolithic on same TLA_OUT)
TLA_OUT="$W/o/sym_dm" TLAC_DAEMON_IDLE=10 TLAC_BUILD_ONLY=1 "$T" "$W/sp/sym" BigSym BigSym 60 >/dev/null
SYMD_DM=$(out_dir "$W/o/sym_dm" BigSym)
[ -f "$SYMD_DM/shards/manifest.txt" ] || fail "BigSym via TlacDaemon did not shard initially"
TLA_OUT="$W/o/sym_dm" TLAC_DAEMON_IDLE=10 TLAC_NO_SHARD=1 TLAC_BUILD_ONLY=1 "$T" "$W/sp/sym" BigSym BigSym 60 >/dev/null
[ ! -f "$SYMD_DM/shards/manifest.txt" ] || fail "TLAC_NO_SHARD=1 via TlacDaemon left shards/manifest.txt behind"
[ -s "$SYMD_DM/model.c" ] && ! grep -q '^/\* SHARD_V1' "$SYMD_DM/model.c" || fail "TLAC_NO_SHARD=1 via TlacDaemon did not emit monolithic model.c"
"$SYMD_DM/model" 2>&1 | grep -q "4 distinct states found" || fail "TLAC_NO_SHARD=1 via TlacDaemon binary failed"
TLA_OUT="$W/o/sym_dm" TLAC_DAEMON_IDLE=10 TLAC_NO_SHARD=0 TLAC_BUILD_ONLY=1 "$T" "$W/sp/sym" BigSym BigSym 60 >/dev/null
[ -f "$SYMD_DM/shards/manifest.txt" ] || fail "TLAC_NO_SHARD=0 via TlacDaemon did not re-enable sharding"
"$SYMD_DM/model" 2>&1 | grep -q "4 distinct states found" || fail "TLAC_NO_SHARD=0 via TlacDaemon binary failed"

CLS_DIR=$(find "$W/c" -maxdepth 1 -type d -name 'classes-*' | head -1)
[ -n "$CLS_DIR" ] || fail "could not locate compiled classes dir in $W/c"
mkdir -p "$W/o/cli_ns"
java -cp "$CLS_DIR:$TLA2TOOLS" Tlac --no-shard "$W/sp/sym" BigSym BigSym "$W/o/cli_ns/model.c"
[ -s "$W/o/cli_ns/model.c" ] && [ ! -f "$W/o/cli_ns/shards/manifest.txt" ] || fail "Tlac --no-shard CLI did not suppress sharding"

# Also verify TlacDaemon honors no-shard via 5th \x1f-delimited field in f6
mkdir -p "$W/o/dm_ns" "$W/dm_std"
SOCK="$W/dm_ns.sock"
java -cp "$CLS_DIR:$TLA2TOOLS" TlacDaemon "$SOCK" "$W/dm_std" 30 >/dev/null 2>&1 &
DM_PID=$!
for _ in $(seq 1 50); do [ -S "$SOCK" ] && break; sleep 0.1; done
[ -S "$SOCK" ] || fail "TlacDaemon socket did not appear"
python3 - "$SOCK" "$W/sp/sym" "BigSym" "BigSym" "$W/o/dm_ns/model.c" <<'PY'
import socket, struct, sys
sock_path, sdir, mod, cfg, outc = sys.argv[1:6]
fields = [sdir, mod, cfg, outc, "", "", "\x1f\x1f\x1f\x1f1"]
payload = b"".join(f.encode() + b"\x00" for f in fields)
s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
s.connect(sock_path)
s.sendall(struct.pack("!I", len(payload)) + payload)
hdr = s.recv(4)
rc = struct.unpack("!i", hdr)[0]
assert rc == 0, f"daemon rc={rc}"
s.close()
PY
kill "$DM_PID" 2>/dev/null || true
wait "$DM_PID" 2>/dev/null || true
[ -s "$W/o/dm_ns/model.c" ] && [ ! -f "$W/o/dm_ns/shards/manifest.txt" ] || fail "TlacDaemon no-shard did not suppress sharding"
echo "ok   reg_M1_no_shard (TLAC_NO_SHARD=1, --no-shard CLI, AND TlacDaemon no-shard all emit monolithic model.c)"

# 3j. Regression: atTx / usedAt must be scoped per excInto & C function (fresh = 0 reset must never leak _gN into another function's OPCODE_exc fallback)
mkdir -p "$W/sp/attx"
cat > "$W/sp/attx/AtTxLeak.tla" <<'EOF'
---- MODULE AtTxLeak ----
EXTENDS Naturals, FiniteSets
VARIABLES d, phase

TypeOK ==
  /\ d \in [a : SUBSET {1, 2}, b : SUBSET {1, 2}, c : SUBSET {1, 2}, k : 0..2]
  /\ phase \in {"p0", "p1"}

Init ==
  /\ d = [a |-> {1}, b |-> {2}, c |-> {1, 2}, k |-> 0]
  /\ phase = "p0"

Step1 ==
  /\ phase = "p0"
  /\ d' = [d EXCEPT !.a = @ \cup {2}, !.b = @ \ {2}, !.c = @ \ {1}, !.k = (@ + 1) % 3]
  /\ phase' = "p1"

Step2 ==
  /\ phase = "p1"
  /\ d' = [d EXCEPT !.a = {1}, !.b = {2}, !.c = IF d.k = 99 THEN @ \ {2} ELSE @, !.k = 0]
  /\ phase' = "p0"

Next == Step1 \/ Step2
Spec == Init /\ [][Next]_<<d, phase>> /\ WF_<<d, phase>>(Step2)
Live == <>(phase = "p0")
====
EOF
cat > "$W/sp/attx/AtTxLeak.cfg" <<'EOF'
SPECIFICATION Spec
INVARIANT TypeOK
PROPERTY Live
CHECK_DEADLOCK FALSE
EOF
TLA_OUT="$W/o/attx" "$T" "$W/sp/attx" AtTxLeak AtTxLeak 60 > "$W/attx.out" 2>&1 || { cat "$W/attx.out"; fail "AtTxLeak failed to compile/run"; }
grep -q "3 distinct states found" "$W/attx.out" || { cat "$W/attx.out"; fail "AtTxLeak wrong state count"; }
echo "ok   reg_atTx_scope (excInto/OPCODE_exc atTx & usedAt cleanly scoped across fresh=0 functions and liveness)"

# 3k. Regression: calcOpDefLevel must memoize under INSTANCE (subst != null) and LET so deep DAGs don't blow up 2^N
mkdir -p "$W/sp/lvldag"
cat > "$W/sp/lvldag/DagSub.tla" <<'EOF'
---- MODULE DagSub ----
EXTENDS Naturals
CONSTANT K
VARIABLE x
D0 == x + K
D1 == D0 + D0
D2 == D1 + D1
D3 == D2 + D2
D4 == D3 + D3
D5 == D4 + D4
D6 == D5 + D5
D7 == D6 + D6
D8 == D7 + D7
D9 == D8 + D8
D10 == D9 + D9
D11 == D10 + D10
D12 == D11 + D11
D13 == D12 + D12
D14 == D13 + D13
D15 == D14 + D14
D16 == D15 + D15
D17 == D16 + D16
D18 == D17 + D17
D19 == D18 + D18
D20 == D19 + D19
D21 == D20 + D20
D22 == D21 + D21
D23 == D22 + D22
D24 == D23 + D23
D25 == D24 + D24
Inv == D25 >= 0
Init == x = 0
Next == x' = 1 - x
====
EOF
cat > "$W/sp/lvldag/DagMain.tla" <<'EOF'
---- MODULE DagMain ----
VARIABLE x
I == INSTANCE DagSub WITH K <- 1, x <- x
Init == I!Init
Next == I!Next
Inv == I!Inv
====
EOF
cat > "$W/sp/lvldag/DagMain.cfg" <<'EOF'
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
EOF
timeout 30 env TLA_OUT="$W/o/lvldag" "$T" "$W/sp/lvldag" DagMain DagMain 30 > "$W/lvldag.out" 2>&1 || { cat "$W/lvldag.out"; fail "DagMain timed out or failed"; }
grep -q "2 distinct states found" "$W/lvldag.out" || { cat "$W/lvldag.out"; fail "DagMain wrong state count"; }
echo "ok   reg_calcLevel_instance_dag (25-deep diamond DAG under INSTANCE compiled cleanly in <30s)"

echo "ALL W2 CANONICAL + SHARDING TESTS PASSED!"
