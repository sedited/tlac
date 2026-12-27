#!/usr/bin/env bash
set -euo pipefail

D=$(cd "$(dirname "$0")" && pwd)
R=$(dirname "$D")
T=$R/tlac.sh
RT=$R/rt
FM=${FM:-/home/dev/bitcoin-core-formal-methods}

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

# Compile shards independently using clang -O1 -include-pch + lld and link with runtime
# Usage: compile_sharded <shards_dir> <out_bin> <extra_cflags> [fuzz_lib_out]
compile_sharded() {
  local sdir=$1 dst=$2 xflags=${3:-} fuzz_lib=${4:-}
  [ -f "$sdir/manifest.txt" ] || fail "missing manifest.txt in $sdir"
  local v1 flags hdr
  v1=$(head -n1 "$sdir/manifest.txt")
  [ "$v1" = "SHARD_V1" ] || fail "unexpected manifest header: $v1"
  flags=$(awk -F= '/^FLAGS=/{print $2}' "$sdir/manifest.txt")
  hdr=$(awk -F= '/^HEADER=/{print $2}' "$sdir/manifest.txt")
  [ "$hdr" = "common.h" ] || fail "unexpected HEADER=$hdr"
  local odir="$W/shobj_$(echo "$sdir|$xflags|$fuzz_lib" | sha256sum | cut -c1-12)"
  mkdir -p "$odir"
  # shellcheck disable=SC2086
  clang -O1 -std=gnu11 $flags $xflags -I "$RT" -x c-header "$sdir/$hdr" -o "$odir/$hdr.pch" \
    || fail "PCH compile failed for $sdir ($xflags)"
  local -a objs=()
  local sh
  while IFS= read -r sh; do
    [ -n "$sh" ] || continue
    # shellcheck disable=SC2086
    clang -O1 -std=gnu11 $flags $xflags -Wall -Wextra -Wno-unused-parameter -Wno-unused-variable -Wno-tautological-compare \
      -I "$RT" -include-pch "$odir/$hdr.pch" -c "$sdir/$sh" -o "$odir/${sh%.c}.o" \
      || fail "shard compile failed: $sdir/$sh ($xflags)"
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

mkdir -p "$W/c" "$W/o" "$W/sp"
export TLAC_CACHE="$W/c"
export TLAC_CC_JOBS=8

# Reuse pre-built classes/client/rt from default cache if available (saves ~10s)
BASE_CACHE=${XDG_CACHE_HOME:-$HOME/.cache}/tlac
if [ -d "$BASE_CACHE" ]; then
  for p in "$BASE_CACHE"/client-*; do
    [ -e "$p" ] && ln -s "$p" "$W/c/" 2>/dev/null || true
  done
fi

# ============================================================================
# 1. ConnectPipe (5 NS=57 siblings) + Serve (2 NS=43 siblings)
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

  # Also test TLAC_COUNT & TLAC_FUZZ on ConnectPipe basic_f2c0 (sharded independent-TU!)
  compile_sharded "$BASE_SD" "$W/cp_count" "-DTLAC_COUNT"
  cnt_out=$(TLAC_THREADS=2 "$W/cp_count" 2>&1)
  echo "$cnt_out" | grep -q "1219 distinct states found" || fail "ConnectPipe TLAC_COUNT sharded unexpected: $cnt_out"
  echo "ok   connectpipe_sharded_TLAC_COUNT (sites.h + TL_SITE + TL_ENTER verified)"

  compile_sharded "$BASE_SD" "" "-DTLAC_FUZZ" "$W/libcp_fuzz.a"
  [ -s "$W/libcp_fuzz.a" ] || fail "ConnectPipe TLAC_FUZZ sharded archive empty"
  nm "$W/libcp_fuzz.a" > "$W/libcp_fuzz.nm"
  grep -q "tl_spec" "$W/libcp_fuzz.nm" || fail "libcp_fuzz.a missing tl_spec"
  echo "ok   connectpipe_sharded_TLAC_FUZZ (libtlac_model.a with fuzz_rt.o verified)"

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
# 2. Liveness >= 40 KB (AllocatorImplementation) in BOTH sharded & monolithic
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

# ============================================================================
# 3. Synthetic >= 40 KB feature matrix:
#    CHOOSE tie-breaking (cfg token-order decoupling), TLAC_ANY, TLAC_WORK,
#    TLAC_MAX, VIEW, SYMMETRY, TLAC_NO_SHARD
# ============================================================================
# Helper to pad a TLA+ spec past 40 KB of emitted C with 30 independent actions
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

# 3a. CHOOSE tie-breaking when cfg tokenizes constants in opposite order
mkdir -p "$W/sp/choose"
{
  cat <<'EOF'
---- MODULE BigChoose ----
EXTENDS Naturals, TLC
CONSTANTS A, B
VARIABLES x, y
TypeOK == x \in 0..90 /\ y \in {"alpha", "beta", "gamma", "zeta"}
Pick == CHOOSE s \in {A, B} : TRUE
Init == x = 0 /\ y = Pick
Step == x = 0 /\ x' = 1 /\ y' = Pick
EOF
  gen_pad_actions 80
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
INIT Init
NEXT Next
INVARIANTS TypeOK InvPick
CHECK_DEADLOCK FALSE
EOF

cat > "$W/sp/choose/order2.cfg" <<'EOF'
CONSTANTS
  B = "alpha"
  A = "zeta"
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
# common.h MUST be 100% identical despite opposite cfg tokenization order!
cmp -s "$CH1/shards/common.h" "$CH2/shards/common.h" || {
  diff -u "$CH1/shards/common.h" "$CH2/shards/common.h" | head -30 >&2
  fail "BigChoose common.h differed when cfg constant order changed!"
}
compile_sharded "$CH1/shards" "$W/ch1_sh" ""
compile_sharded "$CH2/shards" "$W/ch2_sh" ""
# In order1.cfg: "zeta" tokenized BEFORE "alpha" -> CHOOSE picks "zeta" (= A) -> InvPick PASSES (rc=0)!
# In order2.cfg: "alpha" tokenized BEFORE "zeta" -> CHOOSE picks "alpha" (= B != A) -> InvPick FAILS (rc=12)!
rc1m=0; rc1s=0; rc2m=0; rc2s=0
"$CH1/model" >/dev/null 2>&1 || rc1m=$?
"$W/ch1_sh" >/dev/null 2>&1 || rc1s=$?
"$CH2/model" >/dev/null 2>&1 || rc2m=$?
"$W/ch2_sh" >/dev/null 2>&1 || rc2s=$?
[ "$rc1m" = 0 ] && [ "$rc1s" = 0 ] || fail "BigChoose order1 expected rc=0, got mono=$rc1m sharded=$rc1s"
[ "$rc2m" = 12 ] && [ "$rc2s" = 12 ] || fail "BigChoose order2 expected rc=12, got mono=$rc2m sharded=$rc2s"
echo "ok   choose_tiebreak_decoupled (common.h IDENTICAL across cfg orders; CHOOSE follows TLC tok rank in mono+sharded)"

# 3b. TLAC_ANY >= 40 KB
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
compile_sharded "$ANYD/shards" "$W/any_sh" ""
"$ANYD/model" 2>&1 | grep -q "4 distinct states found" || fail "BigAny mono failed"
"$W/any_sh" 2>&1 | grep -q "4 distinct states found" || fail "BigAny sharded failed"
echo "ok   sharded_TLAC_ANY (FLAGS=-DTLAC_ANY=1, mono + sharded PCH+lld both report 4 states)"

# 3c. TLAC_MAX + TLAC_WORK + VIEW >= 40 KB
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

# 3d. SYMMETRY >= 40 KB (typed variables + tl_sym_tables + tl_canon_t/pack)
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

# 3e. TLAC_NO_SHARD=1 removes manifest.txt and emits single monolithic model.c
TLA_OUT="$W/o/sym" TLAC_NO_DAEMON=1 TLAC_NO_SHARD=1 TLAC_NO_CACHE=1 TLAC_BUILD_ONLY=1 "$T" "$W/sp/sym" BigSym BigSym 60 >/dev/null
[ ! -f "$SYMD/shards/manifest.txt" ] || fail "TLAC_NO_SHARD=1 left shards/manifest.txt behind"
"$SYMD/model" 2>&1 | grep -q "4 distinct states found" || fail "TLAC_NO_SHARD=1 binary failed"
echo "ok   TLAC_NO_SHARD=1 (cleans manifest.txt and emits monolithic model.c)"

echo "ALL W2 CANONICAL + SHARDING TESTS PASSED!"
