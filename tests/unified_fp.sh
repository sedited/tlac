#!/usr/bin/env bash
set -euo pipefail

D=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$D/.." && pwd)
T=$ROOT/tlac.sh
BASE_T=${TLAC_BASE_SH:-/home/dev/tlac/tlac.sh}
HAS_BASE=0
[ -x "$BASE_T" ] && HAS_BASE=1

W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
mkdir -p "$W/specs" "$W/out" "$W/base" "$W/notmp"

P=0
F=0
ok() { P=$((P + 1)); echo "ok   $1"; }
fail() { F=$((F + 1)); echo "FAIL $1: $2"; }

check_eq() {
  local name=$1 got=$2 exp=$3
  if [ "$got" = "$exp" ]; then ok "$name"
  else fail "$name" "expected [$exp], got [$got]"
  fi
}

check_re() {
  local name=$1 text=$2 pat=$3
  if printf '%s\n' "$text" | grep -qE "$pat"; then ok "$name"
  else fail "$name" "pattern [$pat] not found"
  fi
}

run_tlac() {
  local script=$1 outd=$2 sd=$3 mod=$4 cfg=$5
  shift 5
  local rc=0
  env TMPDIR="$W/notmp" TLA_OUT="$outd" TLAC_CC_JOBS=1 "$@" "$script" "$sd" "$mod" "$cfg" 60 > "$W/last.line" 2>&1 || rc=$?
  local sn
  sn=$(basename "$(realpath "$sd")")
  [ "$sn" = specs ] && sn=$(basename "$(dirname "$(realpath "$sd")")")
  LAST_RC=$rc
  LAST_OUT="$outd/tlac/$sn/$cfg/$cfg.out"
  LAST_MOD="$outd/tlac/$sn/$cfg/model"
}

extract_trace() {
  awk '/^State [0-9]+:/{p=1} /^Finished in |^[0-9,]+ states generated|^TLAC_WORK_JSON:/{p=0} p{print}' "$1"
}

extract_distinct() {
  { grep -oE '[0-9,]+ distinct states found' "$1" 2>/dev/null || true; } | head -n1 | tr -d ',' | awk '{print $1}'
}

compare_with_base() {
  local label=$1 sd=$2 mod=$3 cfg=$4 check_trace=$5
  shift 5
  run_tlac "$T" "$W/out/$label" "$sd" "$mod" "$cfg" "$@"
  local rc_new=$LAST_RC out_new=$LAST_OUT
  LAST_NEW_OUT=$out_new
  local d_new
  d_new=$(extract_distinct "$out_new")
  if [ "$HAS_BASE" = 1 ]; then
    run_tlac "$BASE_T" "$W/base/$label" "$sd" "$mod" "$cfg" "$@"
    local rc_base=$LAST_RC out_base=$LAST_OUT
    local d_base
    d_base=$(extract_distinct "$out_base")
    if [ "$rc_new" != "$rc_base" ]; then
      fail "$label (rc parity)" "new=$rc_new base=$rc_base"
      return
    fi
    if [ "$d_new" != "$d_base" ]; then
      fail "$label (distinct parity)" "new=$d_new base=$d_base"
      return
    fi
    if [ "$check_trace" = 1 ]; then
      if ! diff -u <(extract_trace "$out_base") <(extract_trace "$out_new") > "$W/diff.$label"; then
        fail "$label (trace parity)" "$(head -n 20 "$W/diff.$label")"
        return
      fi
    fi
    ok "$label (parity vs exact baseline: rc=$rc_new distinct=$d_new)"
  else
    ok "$label (rc=$rc_new distinct=$d_new)"
  fi
}

echo "=== 1. Differential parity: safety, VIEW, SYMMETRY, LIVE ==="
compare_with_base "safety_TwoPhase" "$D/specs/examples/transaction_commit" TwoPhase TwoPhase 0 TLAC_THREADS=4
compare_with_base "safety_DieHard_inv" "$D/specs/examples/DieHard" DieHard DieHard 1 TLAC_THREADS=1
compare_with_base "safety_Deadlock" "$D/specs/examples/byihive" VoucherLifeCycle VoucherLifeCycleDeadlock 1 TLAC_THREADS=1
compare_with_base "safety_ActProp" "$D/specs/sharp" SAct ac_propbad_w1 1 TLAC_THREADS=1

compare_with_base "view_vw_init" "$D/specs/sharp" SView vw_init 0 TLAC_THREADS=4
compare_with_base "view_vw_inv" "$D/specs/sharp" SView vw_inv 1 TLAC_THREADS=1
compare_with_base "view_vw_act" "$D/specs/sharp" SView vw_act 1 TLAC_THREADS=1
compare_with_base "view_vw_cons" "$D/specs/sharp" SView vw_cons 0 TLAC_THREADS=4
compare_with_base "view_vr_ab" "$D/specs/sharp" SViewRep vr_ab 0 TLAC_THREADS=4
compare_with_base "view_vr_ba" "$D/specs/sharp" SViewRep vr_ba 1 TLAC_THREADS=1
compare_with_base "view_LazyValue" "$D/specs/tlcsuite" LazyValueDiskStateQueue LazyValueDiskStateQueue 0 TLAC_THREADS=4
compare_with_base "view_Github1487" "$D/specs/tlcsuite" Github1487 Github1487 0 TLAC_THREADS=4
compare_with_base "view_LazySetPred" "$D/specs/tlcsuite" LazySetPredDiskStateQueue LazySetPredDiskStateQueue 0 TLAC_THREADS=4

compare_with_base "sym_SymT" "$D/specs" SymT SymT 0 TLAC_THREADS=4

compare_with_base "live_EWD998" "$D/specs/examples/ewd998" AsyncTerminationDetection AsyncTerminationDetection 0 TLAC_THREADS=4
compare_with_base "live_Allocator" "$D/specs/examples/allocator" AllocatorImplementation AllocatorImplementation 0 TLAC_THREADS=4
compare_with_base "live_j_live_viol" "$D/specs" j_live j_live 1 TLAC_THREADS=1
compare_with_base "live_j_live2_pass" "$D/specs" j_live j_live2 0 TLAC_THREADS=1
compare_with_base "live_s_live1_viol" "$D/specs" s_live s_live1 1 TLAC_THREADS=1
compare_with_base "live_s_live3_pass" "$D/specs" s_live s_live3 0 TLAC_THREADS=1
compare_with_base "live_sf_prune_pass" "$D/specs/sharp" SSfPrune sf_prune_pass 0 TLAC_THREADS=4
compare_with_base "live_sf_prune_viol" "$D/specs/sharp" SSfPrune sf_prune_viol 1 TLAC_THREADS=1
compare_with_base "live_le_sl1inv" "$D/specs/le" LeSucc le_sl1inv 1 TLAC_THREADS=1
compare_with_base "live_le_sl1_w1" "$D/specs/le" LeSucc le_sl1_w1 0 TLAC_THREADS=1

echo "=== 2. Custom veq-equivalent VIEW ==="
cat > "$W/specs/ViewEquiv.tla" << 'EOF'
---- MODULE ViewEquiv ----
EXTENDS Integers, Sequences
VARIABLES tag, x
Init == tag = 0 /\ x = 0
Next ==
  \/ (tag = 0 /\ tag' = 1 /\ x' = 1)
  \/ (tag = 0 /\ tag' = 2 /\ x' = 1)
  \/ (tag = 0 /\ tag' = 3 /\ x' = 2)
  \/ (tag = 0 /\ tag' = 4 /\ x' = 2)
  \/ (tag = 0 /\ tag' = 5 /\ x' = 3)
  \/ (tag = 0 /\ tag' = 6 /\ x' = 3)
  \/ (tag = 0 /\ tag' = 7 /\ x' = 4)
  \/ (tag = 0 /\ tag' = 8 /\ x' = 4)
  \/ (tag = 0 /\ tag' = 9 /\ x' = 5)
  \/ (tag = 0 /\ tag' = 10 /\ x' = 5)
  \/ (tag = 0 /\ tag' = 11 /\ x' = 6)
  \/ (tag = 0 /\ tag' = 12 /\ x' = 6)
\* Pairs (1,2), (3,4), (5,6), (7,8), (9,10), (11,12) produce veq-equal views via distinct representations!
V ==
  IF tag = 0 THEN 0
  ELSE IF tag = 1 THEN <<10, 20>>
  ELSE IF tag = 2 THEN [i \in 1..2 |-> i * 10]
  ELSE IF tag = 3 THEN [a |-> 1, b |-> 2]
  ELSE IF tag = 4 THEN [k \in {"a", "b"} |-> IF k = "a" THEN 1 ELSE 2]
  ELSE IF tag = 5 THEN <<{1, 2, 3}>>
  ELSE IF tag = 6 THEN <<({1} \cup {2, 3})>>
  ELSE IF tag = 7 THEN <<SUBSET {1, 2}>>
  ELSE IF tag = 8 THEN <<{{}, {1}, {2}, {1, 2}}>>
  ELSE IF tag = 9 THEN [k \in {1, 2} |-> k + 100]
  ELSE IF tag = 10 THEN [k \in 1..2 |-> (k + 50) + 50]
  ELSE IF tag = 11 THEN <<>>
  ELSE [k \in {} |-> 0]
====
EOF
cat > "$W/specs/ViewEquiv.cfg" << 'EOF'
INIT Init
NEXT Next
VIEW V
CHECK_DEADLOCK FALSE
EOF
run_tlac "$T" "$W/out/veq" "$W/specs" ViewEquiv ViewEquiv TLAC_THREADS=4
check_eq "view_veq_equiv (1+6=7 distinct states)" "$(extract_distinct "$LAST_OUT")" "7"
compare_with_base "view_veq_equiv_parity" "$W/specs" ViewEquiv ViewEquiv 0 TLAC_THREADS=4

echo "=== 3. Custom LIVE: stuttering cycle, init-state cycle, multi-action edges ==="
cat > "$W/specs/LiveCycles.tla" << 'EOF'
---- MODULE LiveCycles ----
EXTENDS Naturals
VARIABLES x, mode
vars == <<x, mode>>
Init == x = 0 /\ mode = 0
ActA == x = 0 /\ x' = 1 /\ mode' = 1
ActB == x = 0 /\ x' = 1 /\ mode' = 1
Back0 == x = 1 /\ x' = 0 /\ mode' = 0
Next == ActA \/ ActB \/ Back0
SpecNoFair == Init /\ [][Next]_vars
SpecInitCyc == Init /\ [][Next]_vars /\ WF_vars(Next)
PropReach2 == <>(x = 2)
====
EOF
cat > "$W/specs/LiveStut.cfg" << 'EOF'
SPECIFICATION SpecNoFair
PROPERTY PropReach2
CHECK_DEADLOCK FALSE
EOF
cat > "$W/specs/LiveInitCyc.cfg" << 'EOF'
SPECIFICATION SpecInitCyc
PROPERTY PropReach2
CHECK_DEADLOCK FALSE
EOF
compare_with_base "live_stuttering_cycle" "$W/specs" LiveCycles LiveStut 1 TLAC_THREADS=1
check_re "live_stuttering_text" "$(cat "$LAST_NEW_OUT")" "State 2: Stuttering"
compare_with_base "live_init_cycle" "$W/specs" LiveCycles LiveInitCyc 1 TLAC_THREADS=1
check_re "live_init_cycle_back1" "$(cat "$LAST_NEW_OUT")" "Back to state 1"

echo "=== 4. NW = 0, 1, 2, 3, 4, 5, 20 (tiny bijective fast path + wide states) ==="
cat > "$W/specs/NW0.tla" << 'EOF'
---- MODULE NW0 ----
VARIABLE x
Init == x = 0
Next == x' = 0
Inv == x = 0
====
EOF
cat > "$W/specs/NW0.cfg" << 'EOF'
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
EOF

make_nw_spec() {
  local name=$1 nvars=$2 maxv=$3 inv_lim=$4
  {
    echo "---- MODULE $name ----"
    echo "EXTENDS Naturals"
    printf "VARIABLES "
    for ((i=0; i<nvars; i++)); do [ $i -gt 0 ] && printf ", "; printf "v%d" "$i"; done
    echo ""
    printf "Init == "
    for ((i=0; i<nvars; i++)); do [ $i -gt 0 ] && printf " /\\\\ "; printf "v%d = 0" "$i"; done
    echo ""
    echo "Next =="
    for ((i=0; i<nvars; i++)); do
      printf "  \\\\/ (v%d < %d /\\\\ v%d' = v%d + 1" "$i" "$maxv" "$i" "$i"
      for ((j=0; j<nvars; j++)); do
        [ $j -ne $i ] && printf " /\\\\ v%d' = v%d" "$j" "$j"
      done
      echo ")"
    done
    echo "Inv == v0 <= $inv_lim"
    echo "===="
  } > "$W/specs/$name.tla"
  cat > "$W/specs/$name.cfg" << EOF
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
EOF
}

# Use untyped/set variables or sufficient range so NW hits exact widths 1, 2, 3, 4, 5, 20
make_nw_wide() {
  local name=$1 nwords=$2
  {
    echo "---- MODULE $name ----"
    echo "EXTENDS Naturals"
    printf "VARIABLES "
    for ((i=0; i<nwords; i++)); do [ $i -gt 0 ] && printf ", "; printf "v%d" "$i"; done
    echo ""
    printf "Init == "
    for ((i=0; i<nwords; i++)); do [ $i -gt 0 ] && printf " /\\\\ "; printf "v%d = {0}" "$i"; done
    echo ""
    echo "Next =="
    echo "  \\/ (v0 = {0} /\\ v0' = {1} $(for ((j=1; j<nwords; j++)); do printf '/\\ v%d'\'' = v%d ' "$j" "$j"; done))"
    echo "  \\/ (v0 = {1} /\\ v0' = {2} $(for ((j=1; j<nwords; j++)); do printf '/\\ v%d'\'' = v%d ' "$j" "$j"; done))"
    echo "  \\/ (v0 = {2} /\\ v0' = {3} $(for ((j=1; j<nwords; j++)); do printf '/\\ v%d'\'' = v%d ' "$j" "$j"; done))"
    echo "Inv == 3 \\notin v0"
    echo "===="
  } > "$W/specs/$name.tla"
  cat > "$W/specs/$name.cfg" << EOF
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
EOF
}

compare_with_base "nw_0" "$W/specs" NW0 NW0 0 TLAC_THREADS=2
for nw in 1 2 3 4 5 20; do
  make_nw_wide "NW${nw}" "$nw"
  compare_with_base "nw_${nw}_inv_trace" "$W/specs" "NW${nw}" "NW${nw}" 1 TLAC_THREADS=1
  run_tlac "$T" "$W/out/nw_${nw}_mt" "$W/specs" "NW${nw}" "NW${nw}" TLAC_THREADS=4
  check_eq "nw_${nw}_mt_rc" "$LAST_RC" "12"
done

echo "=== 5. TLAC_WORK, TLAC_DUMP_DOT, TLAC_MAX, TLAC_STATS, TLAC_ORACLE ==="
cat > "$W/specs/WorkAll.tla" << 'EOF'
---- MODULE WorkAll ----
EXTENDS Naturals
VARIABLES s, w, c
vars == <<s, w, c>>
Init == s = 0 /\ w = 0 /\ c = 0
Go == s = 0 /\ s' = 1 /\ w' = 2 /\ c' = 1
Loop == s = 1 /\ s' = 2 /\ w' = 5 /\ c' = 1
Back == s = 2 /\ s' = 1 /\ w' = 3 /\ c' = 1
Done == s = 2 /\ s' = 0 /\ w' = 1 /\ c' = 1
Next == Go \/ Loop \/ Back \/ Done
Spec == Init /\ [][Next]_vars
WorkOp == w'
CostOp == c'
Idle == s = 0
====
EOF
cat > "$W/specs/WorkAll.cfg" << 'EOF'
SPECIFICATION Spec
CHECK_DEADLOCK FALSE
EOF
compare_with_base "work_all_modes" "$W/specs" WorkAll WorkAll 0 \
  TLAC_WORK_CYCLE="WorkOp/CostOp" TLAC_WORK_MACRO="WorkOp:Idle" TLAC_WORK_ACTION="WorkOp" TLAC_THREADS=4
check_re "work_all_cycle" "$(cat "$LAST_NEW_OUT")" "TLAC_WORK_CYCLE: 4\.000000"
check_re "work_all_macro" "$(cat "$LAST_NEW_OUT")" "TLAC_WORK_MACRO: UNBOUNDED"
check_re "work_all_action" "$(cat "$LAST_NEW_OUT")" "TLAC_WORK_SUMMARY: max=5"

run_tlac "$T" "$W/out/dot_test" "$W/specs" WorkAll WorkAll TLAC_DUMP_DOT="$W/work.dot" TLAC_DUMP_ACTIONLABELS=1 TLAC_THREADS=4
check_eq "dot_rc" "$LAST_RC" "0"
check_re "dot_valid_header" "$(head -n1 "$W/work.dot")" "strict digraph DiskGraph"
check_re "dot_action_label" "$(cat "$W/work.dot")" 'label="Loop"'

compare_with_base "max_m_max" "$D/specs" m_max m_max 0 TLAC_MAX="Load,Neg" TLAC_THREADS=4
compare_with_base "stats_TwoPhase" "$D/specs/examples/transaction_commit" TwoPhase TwoPhase 0 TLAC_STATS=1 TLAC_THREADS=4
compare_with_base "stats_ViewEquiv" "$W/specs" ViewEquiv ViewEquiv 0 TLAC_STATS=1 TLAC_THREADS=4

for oc in "examples/transaction_commit TwoPhase TwoPhase" "examples/DieHard DieHard DieHard" "sharp SView vw_init" "sharp SView vw_inv" ". SymT SymT"; do
  read -r sub mod cfg <<< "$oc"
  sd="$D/specs/$sub"
  [ "$sub" = "." ] && sd="$D/specs"
  run_tlac "$T" "$W/out/ora_$cfg" "$sd" "$mod" "$cfg" TLAC_ORACLE=200 TLAC_THREADS=4
  if [ "$LAST_RC" != 7 ] && grep -q "^Oracle: .*no mismatch" "$LAST_OUT"; then
    ok "oracle_$cfg"
  else
    fail "oracle_$cfg" "rc=$LAST_RC $(tail -n 10 "$LAST_OUT")"
  fi
done
run_tlac "$T" "$W/out/ora_max" "$D/specs" m_max m_max TLAC_MAX="Load,Neg" TLAC_ORACLE=200 TLAC_THREADS=4
if [ "$LAST_RC" != 7 ] && grep -q "^Oracle: .*maxima, no mismatch" "$LAST_OUT"; then
  ok "oracle_m_max"
else
  fail "oracle_m_max" "rc=$LAST_RC $(tail -n 10 "$LAST_OUT")"
fi

echo "=== 6. Zero /tmp/tlac-fp-* trace files check ==="
shopt -s nullglob
fp_files=("$W/notmp"/tlac-fp-* /tmp/tlac-fp-*)
shopt -u nullglob
check_eq "zero_tmp_fp_files" "${#fp_files[@]}" "0"

echo "=== 7. C unit test: NW<=4 bijectivity + h0==0 sentinel (ASan+UBSan & TSan) ==="
cat > "$W/test_h0_zero.c" << 'EOF'
#define _GNU_SOURCE
#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static inline uint64_t mix64(uint64_t k) {
  k ^= k >> 30;
  k *= 0xbf58476d1ce4e5b9ull;
  k ^= k >> 27;
  k *= 0x94d049bb133111ebull;
  return k ^ (k >> 31);
}

static inline void biject128(uint64_t a, uint64_t b, uint64_t *h0_out, uint64_t *h1_out) {
  a ^= 0x84222325cbf29ce4ull;
  b ^= 0x2d358dccaa6c78a5ull;
  a = (a ^ (a >> 30)) * 0xbf58476d1ce4e5b9ull;
  b ^= a;
  b = (b ^ (b >> 27)) * 0x94d049bb133111ebull;
  a ^= b ^ (b >> 31);
  a = (a ^ (a >> 27)) * 0x94d049bb133111ebull;
  a ^= a >> 31;
  b ^= a;
  *h0_out = a;
  *h1_out = b;
}

static inline uint64_t inv_xorshift_r(uint64_t y, int s) {
  uint64_t x = y;
  for (int sh = s; sh < 64; sh *= 2) x ^= x >> sh;
  return x;
}

static inline uint64_t inv_mul64(uint64_t a) {
  uint64_t x = 1;
  for (int i = 0; i < 6; i++) x *= 2ull - a * x;
  return x;
}

static void inv_biject128(uint64_t h0, uint64_t h1, uint64_t *a_out, uint64_t *b_out) {
  uint64_t a = h0;
  uint64_t b = h1 ^ a;
  a = inv_xorshift_r(a, 31);
  a *= inv_mul64(0x94d049bb133111ebull);
  a = inv_xorshift_r(a, 27);
  a ^= b ^ (b >> 31);
  b *= inv_mul64(0x94d049bb133111ebull);
  b = inv_xorshift_r(b, 27);
  b ^= a;
  a *= inv_mul64(0xbf58476d1ce4e5b9ull);
  a = inv_xorshift_r(a, 30);
  *a_out = a ^ 0x84222325cbf29ce4ull;
  *b_out = b ^ 0x2d358dccaa6c78a5ull;
}

/* Replicate exact fp_zero_tab + fpi_zero_tab logic from rt/bfs.c for concurrency testing */
typedef struct { uint64_t h1; uint32_t id; } fp_zero_ent_t;
static atomic_int fp_zero_lk;
static fp_zero_ent_t *fp_zero_ents;
static size_t fp_zero_n, fp_zero_cap;
static _Atomic uint64_t fp_gid;

static inline void lock(atomic_int *l) {
  while (atomic_exchange_explicit(l, 1, memory_order_acquire)) {}
}
static inline void unlock(atomic_int *l) {
  atomic_store_explicit(l, 0, memory_order_release);
}

static int64_t fpi_zero_insert(uint64_t h1, int *isnew) {
  lock(&fp_zero_lk);
  for (size_t i = 0; i < fp_zero_n; i++) {
    if (fp_zero_ents[i].h1 == h1) {
      int64_t r = (int64_t)fp_zero_ents[i].id;
      unlock(&fp_zero_lk);
      *isnew = 0;
      return r;
    }
  }
  uint64_t nid = atomic_fetch_add_explicit(&fp_gid, 1, memory_order_relaxed);
  if (fp_zero_n == fp_zero_cap) {
    size_t nc = fp_zero_cap ? fp_zero_cap * 2 : 4;
    fp_zero_ents = realloc(fp_zero_ents, nc * sizeof(fp_zero_ent_t));
    assert(fp_zero_ents);
    fp_zero_cap = nc;
  }
  fp_zero_ents[fp_zero_n++] = (fp_zero_ent_t){.h1 = h1, .id = (uint32_t)nid};
  unlock(&fp_zero_lk);
  *isnew = 1;
  return (int64_t)nid;
}

static int64_t fpi_zero_lookup(uint64_t h1) {
  lock(&fp_zero_lk);
  for (size_t i = 0; i < fp_zero_n; i++) {
    if (fp_zero_ents[i].h1 == h1) {
      int64_t r = (int64_t)fp_zero_ents[i].id;
      unlock(&fp_zero_lk);
      return r;
    }
  }
  unlock(&fp_zero_lk);
  return -1;
}

#define NKEYS 512
static _Atomic uint32_t new_cnt[NKEYS];
static _Atomic int64_t seen_id[NKEYS];

static void *zero_worker(void *arg) {
  int tid = (int)(intptr_t)arg;
  for (int rep = 0; rep < 4; rep++) {
    for (int i = 0; i < NKEYS; i++) {
      int k = (i + tid * 37) % NKEYS;
      uint64_t a, b, h0, h1;
      /* Craft exact preimage whose biject128 yields h0 == 0 and h1 == (uint64_t)k! */
      inv_biject128(0ull, (uint64_t)k, &a, &b);
      biject128(a, b, &h0, &h1);
      assert(h0 == 0ull && h1 == (uint64_t)k);
      int isnew = 0;
      int64_t id = fpi_zero_insert(h1, &isnew);
      if (isnew) atomic_fetch_add(&new_cnt[k], 1);
      int64_t prev = atomic_exchange(&seen_id[k], id);
      if (prev >= 0) assert(prev == id);
      assert(fpi_zero_lookup(h1) == id);
    }
  }
  return NULL;
}

int main(void) {
  /* 1. Verify exact bijectivity of biject128 on 100k random/structured inputs */
  uint64_t s = 0x123456789abcdef0ull;
  for (int i = 0; i < 100000; i++) {
    s = mix64(s + 1);
    uint64_t a = s;
    s = mix64(s + 1);
    uint64_t b = s;
    uint64_t h0, h1, ra, rb;
    biject128(a, b, &h0, &h1);
    inv_biject128(h0, h1, &ra, &rb);
    assert(ra == a && rb == b);
  }
  /* 2. Verify exact h0 == 0 preimage for NW=2 and NW=4 */
  {
    uint64_t h0 = mix64(0x84222325cbf29ce4ull ^ 0x84222325cbf29ce4ull);
    assert(h0 == 0ull);
    uint64_t b0, b1;
    biject128(0x84222325cbf29ce4ull, 0x2d358dccaa6c78a5ull, &b0, &b1);
    assert(b0 == 0ull && b1 == 0ull);
  }
  /* 3. Concurrent 8-thread h0 == 0 stress test */
  for (int i = 0; i < NKEYS; i++) atomic_store(&seen_id[i], -1);
  pthread_t th[8];
  for (int t = 0; t < 8; t++) assert(pthread_create(&th[t], NULL, zero_worker, (void *)(intptr_t)t) == 0);
  for (int t = 0; t < 8; t++) assert(pthread_join(th[t], NULL) == 0);
  assert(atomic_load(&fp_gid) == NKEYS);
  for (int i = 0; i < NKEYS; i++) {
    assert(atomic_load(&new_cnt[i]) == 1);
    assert(fpi_zero_lookup((uint64_t)i) == atomic_load(&seen_id[i]));
  }
  free(fp_zero_ents);
  printf("h0_zero_unit_ok\n");
  return 0;
}
EOF

clang -O2 -std=gnu11 -Wall -Wextra -Werror -fsanitize=address,undefined -fno-omit-frame-pointer -pthread "$W/test_h0_zero.c" -o "$W/test_h0_zero_asan"
if "$W/test_h0_zero_asan" | grep -q "h0_zero_unit_ok"; then ok "h0_zero_biject_asan_ubsan"; else fail "h0_zero_biject_asan_ubsan" "failed"; fi

clang -O2 -std=gnu11 -Wall -Wextra -Werror -fsanitize=thread -fno-omit-frame-pointer -pthread "$W/test_h0_zero.c" -o "$W/test_h0_zero_tsan"
if "$W/test_h0_zero_tsan" | grep -q "h0_zero_unit_ok"; then ok "h0_zero_biject_tsan_8t"; else fail "h0_zero_biject_tsan_8t" "failed"; fi

echo "=== 8. Sanitizer end-to-end runs (ASan+LSan+UBSan & TSan TLAC_THREADS=8) ==="
run_san() {
  local label=$1 san=$2 sd=$3 mod=$4 cfg=$5 exp_rc=$6
  shift 6
  local san_flags
  if [ "$san" = asan ]; then
    san_flags="-fsanitize=address,undefined -fno-omit-frame-pointer -g"
  else
    san_flags="-fsanitize=thread -fno-omit-frame-pointer -g"
  fi
  local od="$W/san_${san}_${label}"
  local rc=0
  env TMPDIR="$W/notmp" TLA_OUT="$od" TLAC_NO_CACHE=1 TLAC_NO_SHARD=1 TLAC_CC_JOBS=1 \
    CC=clang CFLAGS="$san_flags" \
    ASAN_OPTIONS="detect_leaks=1:halt_on_error=1" \
    UBSAN_OPTIONS="print_stacktrace=1:halt_on_error=1" \
    TSAN_OPTIONS="halt_on_error=1" \
    "$@" "$T" "$sd" "$mod" "$cfg" 90 > "$W/san.line" 2>&1 || rc=$?
  local sn
  sn=$(basename "$(realpath "$sd")")
  [ "$sn" = specs ] && sn=$(basename "$(dirname "$(realpath "$sd")")")
  local outf="$od/tlac/$sn/$cfg/$cfg.out"
  if [ "$rc" = "$exp_rc" ] && ! grep -qE "ERROR: (Address|Leak|Thread)Sanitizer|runtime error:|SUMMARY: .*Sanitizer" "$outf" 2>/dev/null; then
    ok "san_${san}_${label} (rc=$rc)"
  else
    fail "san_${san}_${label}" "rc=$rc (exp $exp_rc) $(tail -n 25 "$outf" 2>/dev/null || cat "$W/san.line")"
  fi
}

for san in asan tsan; do
  run_san "safety_TwoPhase" "$san" "$D/specs/examples/transaction_commit" TwoPhase TwoPhase 0 TLAC_THREADS=8
  run_san "safety_DieHard_inv" "$san" "$D/specs/examples/DieHard" DieHard DieHard 12 TLAC_THREADS=8
  run_san "view_ViewEquiv" "$san" "$W/specs" ViewEquiv ViewEquiv 0 TLAC_THREADS=8
  run_san "live_EWD998" "$san" "$D/specs/examples/ewd998" AsyncTerminationDetection AsyncTerminationDetection 0 TLAC_THREADS=8
  run_san "live_viol_lasso" "$san" "$D/specs" s_live s_live1 13 TLAC_THREADS=8
  run_san "work_all" "$san" "$W/specs" WorkAll WorkAll 0 TLAC_WORK_CYCLE="WorkOp/CostOp" TLAC_WORK_MACRO="WorkOp:Idle" TLAC_WORK_ACTION="WorkOp" TLAC_THREADS=8
  run_san "dump_dot" "$san" "$W/specs" WorkAll WorkAll 0 TLAC_DUMP_DOT="$W/san_${san}.dot" TLAC_THREADS=8
done

echo "=== 9. Round-2 Audit Regressions ==="

# R2-1: Dynamic K_STR under VIEW (C11 data race regression) + zero-static-string ToString(x)
cat > "$W/specs/ViewDynStrRace.tla" << 'EOF'
---- MODULE ViewDynStrRace ----
EXTENDS Sequences, Naturals
VARIABLE s
Init == s = ""
Next == Len(s) < 6 /\ (s' = s \o "a" \/ s' = s \o "b")
V == s
====
EOF
cat > "$W/specs/ViewDynStrRace.cfg" << 'EOF'
INIT Init
NEXT Next
VIEW V
CHECK_DEADLOCK FALSE
EOF

cat > "$W/specs/ViewZeroStaticStr.tla" << 'EOF'
---- MODULE ViewZeroStaticStr ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 60 /\ (x' = x + 1 \/ x' = x + 2)
V == ToString(x)
====
EOF
cat > "$W/specs/ViewZeroStaticStr.cfg" << 'EOF'
INIT Init
NEXT Next
VIEW V
CHECK_DEADLOCK FALSE
EOF

compare_with_base "r2_view_dyn_str" "$W/specs" ViewDynStrRace ViewDynStrRace 0 TLAC_THREADS=8
compare_with_base "r2_view_zero_static_str" "$W/specs" ViewZeroStaticStr ViewZeroStaticStr 0 TLAC_THREADS=8
for san in asan tsan; do
  run_san "r2_view_dyn_str" "$san" "$W/specs" ViewDynStrRace ViewDynStrRace 0 TLAC_THREADS=8
  run_san "r2_view_zero_static_str" "$san" "$W/specs" ViewZeroStaticStr ViewZeroStaticStr 0 TLAC_THREADS=8
done

# R2-2 / R3: Non-vacuous 3-cycle fp_print_gid_path under VIEW (non-canonical edge 2->1 followed by 1->3 that crashes on non-canonical y=2)
cat > "$W/specs/ViewWorkCrash.tla" << 'EOF'
---- MODULE ViewWorkCrash ----
EXTENDS Naturals, Sequences
VARIABLES x, y
vars == <<x, y>>
Init == (x = 2 /\ y = 0) \/ (x = 1 /\ y = 1)
Step21 == x = 2 /\ y = 0 /\ x' = 1 /\ y' = 2
Step13 == x = 1 /\ y \in {1, 2} /\ x' = 3 /\ y' = <<0>>[y]
Step32 == x = 3 /\ y = 0 /\ x' = 2 /\ y' = 0
Next == Step21 \/ Step13 \/ Step32
Spec == Init /\ [][Next]_vars
V == x
WorkOp == 1
CostOp == 1
====
EOF
cat > "$W/specs/ViewWorkCrash.cfg" << 'EOF'
SPECIFICATION Spec
VIEW V
CHECK_DEADLOCK FALSE
EOF
compare_with_base "r2_view_work_crash" "$W/specs" ViewWorkCrash ViewWorkCrash 1 \
  TLAC_WORK_CYCLE="WorkOp/CostOp" TLAC_THREADS=1
check_re "r2_view_work_cycle_ok" "$(cat "$LAST_NEW_OUT")" "TLAC_WORK_CYCLE: 1\.000000"
check_re "r3_view_work_nonvacuous_state2" "$(awk '/^State 2:/{f=1} /^State 3:/{f=0} f{print}' "$LAST_NEW_OUT")" "y = 1"

# R2-3: VIEW error inside v_norm / lazy forcing reports PH_VIEW cleanly
cat > "$W/specs/ViewLazyErr.tla" << 'EOF'
---- MODULE ViewLazyErr ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
V == IF x = 0 THEN 0 ELSE Nat
====
EOF
cat > "$W/specs/ViewLazyErr.cfg" << 'EOF'
INIT Init
NEXT Next
VIEW V
CHECK_DEADLOCK FALSE
EOF
compare_with_base "r2_view_norm_err" "$W/specs" ViewLazyErr ViewLazyErr 0 TLAC_THREADS=1

cat > "$W/specs/ViewLazyThunkErr.tla" << 'EOF'
---- MODULE ViewLazyThunkErr ----
EXTENDS Naturals, Sequences
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
V == IF x = 0 THEN [i \in {1} |-> 0] ELSE [i \in {1} |-> <<10>>[2]]
====
EOF
cat > "$W/specs/ViewLazyThunkErr.cfg" << 'EOF'
INIT Init
NEXT Next
VIEW V
CHECK_DEADLOCK FALSE
EOF
compare_with_base "r2_view_lazy_thunk_err" "$W/specs" ViewLazyThunkErr ViewLazyThunkErr 0 TLAC_THREADS=1

# R2-4: veq-equivalence in tl_vhash128 (L_ENUM vs K_SET, L_CAP(inf, fin), SUBSET(1..7), [1..7 -> {0}], {} \X Nat, large diffs/cups, L_ENUM n>32)
cat > "$W/specs/ViewEnumHashMismatch.tla" << 'EOF'
---- MODULE ViewEnumHashMismatch ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 1 /\ x' = x + 1
V == IF x = 0 THEN {"b", <<"a">>} ELSE ({<<"a">>} \cup (SUBSET {1} \ SUBSET {1})) \cup {"b"}
====
EOF
cat > "$W/specs/ViewEnumHashMismatch.cfg" << 'EOF'
INIT Init
NEXT Next
VIEW V
CHECK_DEADLOCK FALSE
EOF
run_tlac "$T" "$W/out/r2_enum_mismatch" "$W/specs" ViewEnumHashMismatch ViewEnumHashMismatch TLAC_THREADS=2
check_eq "r2_enum_hash_mismatch_rc" "$LAST_RC" "0"
check_eq "r2_enum_hash_mismatch_distinct" "$(extract_distinct "$LAST_OUT")" "1"

cat > "$W/specs/ViewSetEquiv.tla" << 'EOF'
---- MODULE ViewSetEquiv ----
EXTENDS Integers
VARIABLE t
Init == t = 0
Next == t = 0 /\ t' \in 1..14
V ==
  IF t = 0 THEN 0
  ELSE IF t = 1 THEN <<1, SUBSET (1..7)>>
  ELSE IF t = 2 THEN <<1, {s \in SUBSET (1..7) : TRUE}>>
  ELSE IF t = 3 THEN <<2, [1..7 -> {0}]>>
  ELSE IF t = 4 THEN <<2, {[i \in 1..7 |-> 0]}>>
  ELSE IF t = 5 THEN <<3, {} \X Nat>>
  ELSE IF t = 6 THEN <<3, {}>>
  ELSE IF t = 7 THEN <<4, (1..2000) \ (1..2000)>>
  ELSE IF t = 8 THEN <<4, {}>>
  ELSE IF t = 9 THEN <<5, (1..1025) \cup {}>>
  ELSE IF t = 10 THEN <<5, 1..1025>>
  ELSE IF t = 11 THEN <<6, Nat \cap ({-1, 0, 1} \cup (SUBSET {1} \ SUBSET {1}))>>
  ELSE IF t = 12 THEN <<6, {0, 1}>>
  ELSE IF t = 13 THEN <<7, Nat \cap (SUBSET {1} \ SUBSET {1})>>
  ELSE <<7, {}>>
====
EOF
cat > "$W/specs/ViewSetEquiv.cfg" << 'EOF'
INIT Init
NEXT Next
VIEW V
CHECK_DEADLOCK FALSE
EOF
run_tlac "$T" "$W/out/r2_set_equiv" "$W/specs" ViewSetEquiv ViewSetEquiv TLAC_THREADS=4
check_eq "r2_view_set_equiv_rc" "$LAST_RC" "0"
check_eq "r2_view_set_equiv_distinct (1+7=8)" "$(extract_distinct "$LAST_OUT")" "8"

cat > "$W/specs/ViewBigEnum.tla" << 'EOF'
---- MODULE ViewBigEnum ----
EXTENDS Naturals
VARIABLE t
Init == t = 0
Next == t < 1 /\ t' = t + 1
S1 == {"s01", "s02", "s03", "s04", "s05", "s06", "s07", "s08", "s09", "s10",
       "s11", "s12", "s13", "s14", "s15", "s16", "s17", "s18", "s19", "s20",
       "s21", "s22", "s23", "s24", "s25", "s26", "s27", "s28", "s29", "s30",
       "s31", "s32", "s33", "s34", "s35", "s36", "s37", "s38", "s39", "s40", <<"a">>}
S2 == ({<<"a">>} \cup (SUBSET {1} \ SUBSET {1})) \cup
      {"s40", "s39", "s38", "s37", "s36", "s35", "s34", "s33", "s32", "s31",
       "s30", "s29", "s28", "s27", "s26", "s25", "s24", "s23", "s22", "s21",
       "s20", "s19", "s18", "s17", "s16", "s15", "s14", "s13", "s12", "s11",
       "s10", "s09", "s08", "s07", "s06", "s05", "s04", "s03", "s02", "s01"}
V == IF t = 0 THEN S1 ELSE S2
====
EOF
cat > "$W/specs/ViewBigEnum.cfg" << 'EOF'
INIT Init
NEXT Next
VIEW V
CHECK_DEADLOCK FALSE
EOF
run_tlac "$T" "$W/out/r2_big_enum" "$W/specs" ViewBigEnum ViewBigEnum TLAC_THREADS=2
check_eq "r2_view_big_enum_rc" "$LAST_RC" "0"
check_eq "r2_view_big_enum_distinct" "$(extract_distinct "$LAST_OUT")" "1"
run_san "r2_view_big_enum" asan "$W/specs" ViewBigEnum ViewBigEnum 0 TLAC_THREADS=4

# R2-5: Concurrent mid-level on_fail() -> lvl_viol_report() + finish() race (LIVE + safety) under ASan & TSan
cat > "$W/specs/MtRaceFail.tla" << 'EOF'
---- MODULE MtRaceFail ----
EXTENDS Naturals, Sequences
VARIABLES x, y
vars == <<x, y>>
Init == x \in 0..63 /\ y = 0
Next ==
  IF y = 0 THEN
    \/ (x = 7 /\ x' = 7 /\ y' = 1)
    \/ (x = 23 /\ x' = 23 /\ y' = <<1>>[2])
    \/ (x /= 7 /\ x /= 23 /\ x' = x /\ y' = 2)
  ELSE FALSE
Spec == Init /\ [][Next]_vars
Inv == y /= 1
LiveProp == <>(y = 99)
====
EOF
cat > "$W/specs/MtRaceSafety.cfg" << 'EOF'
SPECIFICATION Spec
INVARIANT Inv
CHECK_DEADLOCK FALSE
EOF
cat > "$W/specs/MtRaceLive.cfg" << 'EOF'
SPECIFICATION Spec
INVARIANT Inv
PROPERTY LiveProp
CHECK_DEADLOCK FALSE
EOF
for san in asan tsan; do
  # Either Inv (12) or runtime error (75) may fire depending on thread schedule, but ZERO sanitizer errors allowed!
  for cfg in MtRaceSafety MtRaceLive; do
    od="$W/san_${san}_${cfg}"
    san_flags="-fsanitize=thread -fno-omit-frame-pointer -g"
    [ "$san" = asan ] && san_flags="-fsanitize=address,undefined -fno-omit-frame-pointer -g"
    rc=0
    env TMPDIR="$W/notmp" TLA_OUT="$od" TLAC_NO_CACHE=1 TLAC_NO_SHARD=1 TLAC_CC_JOBS=1 \
      CC=clang CFLAGS="$san_flags" \
      ASAN_OPTIONS="detect_leaks=1:halt_on_error=1" \
      UBSAN_OPTIONS="print_stacktrace=1:halt_on_error=1" \
      TSAN_OPTIONS="halt_on_error=1" \
      TLAC_THREADS=8 "$T" "$W/specs" MtRaceFail "$cfg" 90 > "$W/san.line" 2>&1 || rc=$?
    outf="$od/tlac/specs/$cfg/$cfg.out"
    if { [ "$rc" = 12 ] || [ "$rc" = 75 ]; } && ! grep -qE "ERROR: (Address|Leak|Thread)Sanitizer|runtime error:|SUMMARY: .*Sanitizer" "$outf" 2>/dev/null; then
      ok "san_${san}_r2_${cfg} (rc=$rc)"
    else
      fail "san_${san}_r2_${cfg}" "rc=$rc $(tail -n 25 "$outf" 2>/dev/null || cat "$W/san.line")"
    fi
  done
done

# R2-6: TLAC_STATS + TLAC_OBS_VARS + VIEW canonical representative projection
cat > "$W/specs/ViewObsStats.tla" << 'EOF'
---- MODULE ViewObsStats ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
A == x = 0 /\ y = 0 /\ x' = 1 /\ y' = 1
B == x = 0 /\ y = 0 /\ x' = 2 /\ y' = 0
C == x = 2 /\ y = 0 /\ x' = 1 /\ y' = 99
Next == A \/ B \/ C
V == x
====
EOF
cat > "$W/specs/ViewObsStats.cfg" << 'EOF'
INIT Init
NEXT Next
VIEW V
CHECK_DEADLOCK FALSE
EOF
compare_with_base "r2_view_obs_stats" "$W/specs" ViewObsStats ViewObsStats 0 \
  TLAC_STATS=1 TLAC_OBS_VARS=y TLAC_THREADS=4
check_re "r2_view_obs_2_states" "$(cat "$LAST_NEW_OUT")" "2 obs states"
run_san "r2_view_obs_stats" tsan "$W/specs" ViewObsStats ViewObsStats 0 TLAC_STATS=1 TLAC_OBS_VARS=y TLAC_THREADS=8
run_san "r2_view_obs_stats" asan "$W/specs" ViewObsStats ViewObsStats 0 TLAC_STATS=1 TLAC_OBS_VARS=y TLAC_THREADS=8

# R2-7: TLAC_WORK_MACRO macro_idle error vs safety violation precedence
cat > "$W/specs/WorkMacroPrec.tla" << 'EOF'
---- MODULE WorkMacroPrec ----
EXTENDS Naturals, Sequences
VARIABLE x
vars == <<x>>
Init == x = 0
Next == x < 2 /\ x' = x + 1
Spec == Init /\ [][Next]_vars
Inv == x < 1
WorkOp == 1
Idle == IF x = 0 THEN (<<1>>[2] = 0) ELSE TRUE
====
EOF
cat > "$W/specs/WorkMacroPrecInv.cfg" << 'EOF'
SPECIFICATION Spec
INVARIANT Inv
CHECK_DEADLOCK FALSE
EOF
cat > "$W/specs/WorkMacroPrecErr.cfg" << 'EOF'
SPECIFICATION Spec
CHECK_DEADLOCK FALSE
EOF
compare_with_base "r2_work_macro_prec_inv" "$W/specs" WorkMacroPrec WorkMacroPrecInv 1 \
  TLAC_WORK_MACRO="WorkOp:Idle" TLAC_THREADS=4
check_eq "r2_work_macro_prec_inv_rc" "$LAST_RC" "12"
run_tlac "$T" "$W/out/r2_work_macro_prec_err" "$W/specs" WorkMacroPrec WorkMacroPrecErr \
  TLAC_WORK_MACRO="WorkOp:Idle" TLAC_THREADS=4
check_eq "r2_work_macro_prec_err_rc" "$LAST_RC" "75"
check_re "r2_work_macro_prec_err_msg" "$(cat "$LAST_OUT")" "Error:"

# R2-8: Exact queued() at TLAC_THREADS=8 (no 63*NT chunk-padding overcount)
cat > "$W/specs/QueuedExact.tla" << 'EOF'
---- MODULE QueuedExact ----
EXTENDS Naturals
VARIABLES a, b
Init == a = 0 /\ b = 0
Next ==
  \/ (a < 20 /\ a' = a + 1 /\ b' = b)
  \/ (b < 20 /\ b' = b + 1 /\ a' = a)
Inv == a + b < 5
====
EOF
cat > "$W/specs/QueuedExact.cfg" << 'EOF'
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
EOF
run_tlac "$T" "$W/out/r2_queued_viol" "$W/specs" QueuedExact QueuedExact TLAC_THREADS=8
check_eq "r2_queued_viol_rc" "$LAST_RC" "12"
q_val=$(grep -oE '[0-9,]+ states left on queue' "$LAST_OUT" | head -n1 | tr -d ',' | awk '{print $1}')
d_val=$(extract_distinct "$LAST_OUT")
# Level 0..4 = 1+2+3+4+5 = 15 expanded, level 5 = 6 newly queued!
check_eq "r2_queued_viol_exact (6)" "$q_val" "6"

run_tlac "$T" "$W/out/r2_queued_lim" "$W/specs" QueuedExact QueuedExact TLAC_MAX_DEPTH=3 TLAC_THREADS=8
check_eq "r2_queued_depth_rc" "$LAST_RC" "0"
q_val=$(grep -oE '[0-9,]+ states left on queue' "$LAST_OUT" | head -n1 | tr -d ',' | awk '{print $1}')
# Depth 3 stops before expanding level 3: levels 0..2 expanded (1+2+3=6), level 3 queued (4)
check_eq "r2_queued_depth_exact (4)" "$q_val" "4"

# R2-9: Multi-threaded TLAC_DUMP_DOT violation flush + TLAC_DISK modes + limits + SIGTERM + TLAC_MAX lvl>0 early stop
cat > "$W/specs/DotViol.tla" << 'EOF'
---- MODULE DotViol ----
EXTENDS Naturals
VARIABLE x
Init == x \in 0..15
Next == x' = x + 1
Inv == x < 17
====
EOF
cat > "$W/specs/DotViol.cfg" << 'EOF'
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
EOF
run_tlac "$T" "$W/out/r2_dot_viol" "$W/specs" DotViol DotViol TLAC_DUMP_DOT="$W/viol.dot" TLAC_THREADS=8
check_eq "r2_dot_viol_rc" "$LAST_RC" "12"
edge_cnt=$(grep -c ' -> ' "$W/viol.dot" || true)
if [ "$edge_cnt" -ge 16 ]; then ok "r2_dot_viol_flushed ($edge_cnt edges)"; else fail "r2_dot_viol_flushed" "only $edge_cnt edges"; fi

# TLAC_DISK: plain, +VIEW, +TLAC_MAX, +TLAC_ORACLE, +NW=0
mkdir -p "$W/disk"
run_tlac "$T" "$W/out/r2_disk_plain" "$D/specs/examples/transaction_commit" TwoPhase TwoPhase TLAC_DISK="$W/disk" TLAC_THREADS=4
check_eq "r2_disk_plain_rc" "$LAST_RC" "0"
check_eq "r2_disk_plain_distinct" "$(extract_distinct "$LAST_OUT")" "288"

run_tlac "$T" "$W/out/r2_disk_view" "$W/specs" ViewEquiv ViewEquiv TLAC_DISK="$W/disk" TLAC_THREADS=4
check_eq "r2_disk_view_rc" "$LAST_RC" "0"
check_eq "r2_disk_view_distinct" "$(extract_distinct "$LAST_OUT")" "7"

run_tlac "$T" "$W/out/r2_disk_max" "$D/specs" m_max m_max TLAC_DISK="$W/disk" TLAC_MAX="Load,Neg" TLAC_THREADS=4
check_eq "r2_disk_max_rc" "$LAST_RC" "0"
check_re "r2_disk_max_val" "$(cat "$LAST_OUT")" "Maximum of Load: 14"

run_tlac "$T" "$W/out/r2_disk_oracle" "$D/specs/examples/transaction_commit" TwoPhase TwoPhase TLAC_DISK="$W/disk" TLAC_ORACLE=100 TLAC_THREADS=4
if [ "$LAST_RC" = 0 ] && grep -q "^Oracle: .*no mismatch" "$LAST_OUT"; then ok "r2_disk_oracle"; else fail "r2_disk_oracle" "rc=$LAST_RC"; fi

run_tlac "$T" "$W/out/r2_disk_nw0" "$W/specs" NW0 NW0 TLAC_DISK="$W/disk" TLAC_THREADS=2
check_eq "r2_disk_nw0_rc" "$LAST_RC" "0"
check_eq "r2_disk_nw0_distinct" "$(extract_distinct "$LAST_OUT")" "1"

# Limits: TLAC_MAX_STATES, TLAC_TIMEOUT_SEC, SIGTERM, and TLAC_MAX on lvl>0 with early stop
cat > "$W/specs/LimitsMax.tla" << 'EOF'
---- MODULE LimitsMax ----
EXTENDS Naturals
VARIABLES a, b
Init == a = 0 /\ b = 0
Next ==
  \/ (a < 200 /\ a' = a + 1 /\ b' = b)
  \/ (b < 200 /\ b' = b + 1 /\ a' = a)
Score == a + b
====
EOF
cat > "$W/specs/LimitsMax.cfg" << 'EOF'
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
EOF
run_tlac "$T" "$W/out/r2_lim_states" "$W/specs" LimitsMax LimitsMax TLAC_MAX_STATES=50 TLAC_THREADS=4
check_eq "r2_lim_states_rc" "$LAST_RC" "0"
check_re "r2_lim_states_msg" "$(cat "$LAST_OUT")" "Stopped at state limit"

run_tlac "$T" "$W/out/r2_lim_max_lb" "$W/specs" LimitsMax LimitsMax TLAC_MAX=Score TLAC_MAX_DEPTH=3 TLAC_THREADS=4
check_eq "r2_lim_max_lb_rc" "$LAST_RC" "0"
check_re "r2_lim_max_lb_msg" "$(cat "$LAST_OUT")" "Maximum of Score: 3 \(lower bound\)"

run_tlac "$T" "$W/out/r2_lim_timeout" "$W/specs" LimitsMax LimitsMax TLAC_TIMEOUT_SEC=0.001 TLAC_THREADS=2
check_eq "r2_lim_timeout_rc" "$LAST_RC" "0"
check_re "r2_lim_timeout_msg" "$(cat "$LAST_OUT")" "Stopped at timeout|Model checking completed"

# SIGTERM handling on built model binary with TLAC_MAX
cat > "$W/specs/TermTest.tla" << 'EOF'
---- MODULE TermTest ----
EXTENDS Naturals
VARIABLES a, b, c
Init == a = 0 /\ b = 0 /\ c = 0
Next ==
  \/ (a < 250 /\ a' = a + 1 /\ b' = b /\ c' = c)
  \/ (b < 250 /\ b' = b + 1 /\ a' = a /\ c' = c)
  \/ (c < 250 /\ c' = c + 1 /\ a' = a /\ b' = b)
Score == a + b + c
====
EOF
cat > "$W/specs/TermTest.cfg" << 'EOF'
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
EOF
run_tlac "$T" "$W/out/r2_term_build" "$W/specs" TermTest TermTest TLAC_MAX=Score TLAC_MAX_DEPTH=1 TLAC_THREADS=2
term_rc=0
TLAC_THREADS=2 "$LAST_MOD" > "$W/term.out" 2>&1 &
term_pid=$!
sleep 0.1
kill -TERM "$term_pid" 2>/dev/null || true
wait "$term_pid" || term_rc=$?
if [ "$term_rc" = 143 ] && grep -q "Terminated\." "$W/term.out" && grep -q "Maximum of Score:" "$W/term.out"; then
  ok "r2_sigterm_max (rc=143)"
else
  fail "r2_sigterm_max" "rc=$term_rc $(tail -n 10 "$W/term.out")"
fi

echo "=== 10. Round-3 Audit Regressions ==="

# R3-1: MtRaceFail with TLAC_DUMP_DOT (8t ASan+TSan) and TLAC_STATS=1 (8t ASan+TSan)
for san in asan tsan; do
  san_flags="-fsanitize=thread -fno-omit-frame-pointer -g"
  [ "$san" = asan ] && san_flags="-fsanitize=address,undefined -fno-omit-frame-pointer -g"

  od="$W/san_${san}_r3_mt_dot"
  rc=0
  env TMPDIR="$W/notmp" TLA_OUT="$od" TLAC_NO_CACHE=1 TLAC_NO_SHARD=1 TLAC_CC_JOBS=1 \
    CC=clang CFLAGS="$san_flags" \
    ASAN_OPTIONS="detect_leaks=1:halt_on_error=1" \
    UBSAN_OPTIONS="print_stacktrace=1:halt_on_error=1" \
    TSAN_OPTIONS="halt_on_error=1" \
    TLAC_DUMP_DOT="$W/mt_${san}.dot" TLAC_THREADS=8 \
    "$T" "$W/specs" MtRaceFail MtRaceSafety 90 > "$W/san.line" 2>&1 || rc=$?
  outf="$od/tlac/specs/MtRaceSafety/MtRaceSafety.out"
  if { [ "$rc" = 12 ] || [ "$rc" = 75 ]; } && ! grep -qE "ERROR: (Address|Leak|Thread)Sanitizer|runtime error:|SUMMARY: .*Sanitizer" "$outf" 2>/dev/null; then
    ok "san_${san}_r3_MtRaceDot (rc=$rc)"
  else
    fail "san_${san}_r3_MtRaceDot" "rc=$rc $(tail -n 25 "$outf" 2>/dev/null || cat "$W/san.line")"
  fi

  od="$W/san_${san}_r3_mt_stats"
  rc=0
  env TMPDIR="$W/notmp" TLA_OUT="$od" TLAC_NO_CACHE=1 TLAC_NO_SHARD=1 TLAC_CC_JOBS=1 \
    CC=clang CFLAGS="$san_flags" \
    ASAN_OPTIONS="detect_leaks=1:halt_on_error=1" \
    UBSAN_OPTIONS="print_stacktrace=1:halt_on_error=1" \
    TSAN_OPTIONS="halt_on_error=1" \
    TLAC_STATS=1 TLAC_THREADS=8 \
    "$T" "$W/specs" MtRaceFail MtRaceSafety 90 > "$W/san.line" 2>&1 || rc=$?
  outf="$od/tlac/specs/MtRaceSafety/MtRaceSafety.out"
  if { [ "$rc" = 12 ] || [ "$rc" = 75 ]; } && ! grep -qE "ERROR: (Address|Leak|Thread)Sanitizer|runtime error:|SUMMARY: .*Sanitizer" "$outf" 2>/dev/null; then
    ok "san_${san}_r3_MtRaceStats (rc=$rc)"
  else
    fail "san_${san}_r3_MtRaceStats" "rc=$rc $(tail -n 25 "$outf" 2>/dev/null || cat "$W/san.line")"
  fi
done

# R3-2: vhash_try_force & set_force_raw nested lazy/empty/nonempty equivalences (no crashes, full veq parity)
cat > "$W/specs/ViewForceEdge.tla" << 'EOF'
---- MODULE ViewForceEdge ----
EXTENDS Integers
VARIABLE t
Init == t = 0
Next == t = 0 /\ t' \in 1..20
EmptyCap == ({1} \X {2}) \cap ({3} \X {4})
V ==
  IF t = 0 THEN 0
  ELSE IF t = 1 THEN <<1, [{} -> Nat] \X {1}>>
  ELSE IF t = 2 THEN <<1, {<<<<>>, 1>>}>>
  ELSE IF t = 3 THEN <<2, [a : [{} -> Nat], b : {1}]>>
  ELSE IF t = 4 THEN <<2, {[a |-> <<>>, b |-> 1]}>>
  ELSE IF t = 5 THEN <<3, [{1} -> [{} -> Nat]]>>
  ELSE IF t = 6 THEN <<3, {[i \in {1} |-> <<>>]}>>
  ELSE IF t = 7 THEN <<4, SUBSET (Nat \X EmptyCap)>>
  ELSE IF t = 8 THEN <<4, {{}}>>
  ELSE IF t = 9 THEN <<5, SUBSET [EmptyCap -> Nat]>>
  ELSE IF t = 10 THEN <<5, {{}, {<<>>}}>>
  ELSE IF t = 11 THEN <<6, [Nat -> {}]>>
  ELSE IF t = 12 THEN <<6, {}>>
  ELSE IF t = 13 THEN <<7, [{1, "a"} -> {}]>>
  ELSE IF t = 14 THEN <<7, {}>>
  ELSE IF t = 15 THEN <<8, [1..268435457 -> {}]>>
  ELSE IF t = 16 THEN <<8, {}>>
  ELSE IF t = 17 THEN <<9, [SUBSET (1..21) -> {}]>>
  ELSE IF t = 18 THEN <<9, {}>>
  ELSE IF t = 19 THEN <<10, [Nat -> {}] \X {1}>>
  ELSE <<10, {}>>
====
EOF
cat > "$W/specs/ViewForceEdge.cfg" << 'EOF'
INIT Init
NEXT Next
VIEW V
CHECK_DEADLOCK FALSE
EOF
run_tlac "$T" "$W/out/r3_force_edge" "$W/specs" ViewForceEdge ViewForceEdge TLAC_THREADS=4
check_eq "r3_vhash_force_edge_rc" "$LAST_RC" "0"
check_eq "r3_vhash_force_edge_distinct (1+10=11)" "$(extract_distinct "$LAST_OUT")" "11"

# Direct raw-K_LAZY C unit test exercising tl_vhash128() / vhash_try_force() / vhash_nonempty()
# WITHOUT top-level v_norm() masking anything (compiled against rt/tlac.c with ASan+UBSan)
cat > "$W/test_vhash128.c" << 'EOF'
#define _GNU_SOURCE
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "tlac.h"

const tl_model tl_spec = {0};

static void assert_same_hash(const char *label, V a, V b) {
  uint64_t a0 = 0, a1 = 0, b0 = 0, b1 = 0;
  tl_vhash128(a, &a0, &a1);
  tl_vhash128(b, &b0, &b1);
  if (a0 != b0 || a1 != b1) {
    fprintf(stderr, "HASH MISMATCH for %s: (%llx,%llx) != (%llx,%llx)\n",
            label, (unsigned long long)a0, (unsigned long long)a1,
            (unsigned long long)b0, (unsigned long long)b1);
    assert(0);
  }
}

int main(void) {
  tl_rt_init();
  tl_transient = 1;
  V s_a = v_str(0, "a"), s_b = v_str(1, "b");
  V nat = mk_lazy(L_NAT, NULL, 0);
  V v1 = v_int(1), v2 = v_int(2), v3 = v_int(3), v4 = v_int(4);
  V set1 = mk_set(&v1, 1), set2 = mk_set(&v2, 1), set3 = mk_set(&v3, 1), set4 = mk_set(&v4, 1);
  V p12_a[2] = {set1, set2}, p34_a[2] = {set3, set4};
  V cap_a[2] = {mk_lazy(L_PROD, p12_a, 2), mk_lazy(L_PROD, p34_a, 2)};
  V empty_cap = mk_lazy(L_CAP, cap_a, 2);

  /* 1. Raw L_PROD([{} -> Nat], {1}) == {<<<<>>, 1>>} */
  V f0n_a[2] = {VEMPTY_SET, nat};
  V f0n = mk_lazy(L_FCNS, f0n_a, 2);
  V prod1_a[2] = {f0n, set1};
  V raw_prod1 = mk_lazy(L_PROD, prod1_a, 2);
  V tup_e[2] = {VEMPTY_SEQ, v1};
  V t1 = mk_seq(tup_e, 2);
  assert_same_hash("[{}->Nat] \\X {1}", raw_prod1, mk_set(&t1, 1));

  /* 2. Raw L_RCDS([a : [{} -> Nat], b : {1}]) == {[a |-> <<>>, b |-> 1]} */
  V rcd_a[4] = {s_a, s_b, f0n, set1};
  V raw_rcd = mk_lazy(L_RCDS, rcd_a, 4);
  V rk[2] = {s_a, s_b}, rv[2] = {VEMPTY_SEQ, v1};
  V rec1 = mk_rec_kv(rk, rv, 2);
  assert_same_hash("[a:[{}->Nat], b:{1}]", raw_rcd, mk_set(&rec1, 1));

  /* 3. Raw L_FCNS({1}, [{} -> Nat]) == {[i \in {1} |-> <<>>]} */
  V f1_a[2] = {set1, f0n};
  V raw_f1 = mk_lazy(L_FCNS, f1_a, 2);
  V fk[1] = {v1}, fv[1] = {VEMPTY_SEQ};
  V fcn1 = mk_fcn(fk, fv, 1);
  assert_same_hash("[{1} -> [{}->Nat]]", raw_f1, mk_set(&fcn1, 1));

  /* 4. Raw L_SUBSET(L_PROD(Nat, empty_cap)) == {{}} */
  V np_a[2] = {nat, empty_cap};
  V np = mk_lazy(L_PROD, np_a, 2);
  V raw_sub1 = mk_lazy(L_SUBSET, &np, 1);
  V es = VEMPTY_SET;
  assert_same_hash("SUBSET (Nat \\X EmptyCap)", raw_sub1, mk_set(&es, 1));

  /* 5. Raw L_SUBSET(L_FCNS(empty_cap, Nat)) == {{}, {<<>>}} */
  V ef_a[2] = {empty_cap, nat};
  V ef = mk_lazy(L_FCNS, ef_a, 2);
  V raw_sub2 = mk_lazy(L_SUBSET, &ef, 1);
  V e2[2] = {VEMPTY_SET, mk_set(&fv[0], 1)};
  assert_same_hash("SUBSET [EmptyCap -> Nat]", raw_sub2, mk_set(e2, 2));

  /* 6. Raw L_FCNS(Nat, {}), L_FCNS(L_ENUM({1,"a"}), {}), L_FCNS(L_INTV(1,268435457), {}), L_FCNS(SUBSET(1..21), {}) == {} */
  V fn0_a[2] = {nat, VEMPTY_SET};
  V raw_fn0 = mk_lazy(L_FCNS, fn0_a, 2);
  assert_same_hash("[Nat -> {}]", raw_fn0, VEMPTY_SET);

  V mix_e[2] = {v1, s_a};
  V mix_enum = mk_lazy(L_ENUM, mix_e, 2);
  V fm0_a[2] = {mix_enum, VEMPTY_SET};
  assert_same_hash("[{1, \"a\"} -> {}]", mk_lazy(L_FCNS, fm0_a, 2), VEMPTY_SET);

  V big_i_a[2] = {v_int(1), v_int(268435457)};
  V big_intv = mk_lazy(L_INTV, big_i_a, 2);
  V fi0_a[2] = {big_intv, VEMPTY_SET};
  assert_same_hash("[1..268435457 -> {}]", mk_lazy(L_FCNS, fi0_a, 2), VEMPTY_SET);

  V s1_21 = v_interval(1, 21);
  V sub21 = mk_lazy(L_SUBSET, &s1_21, 1);
  V fs0_a[2] = {sub21, VEMPTY_SET};
  assert_same_hash("[SUBSET (1..21) -> {}]", mk_lazy(L_FCNS, fs0_a, 2), VEMPTY_SET);

  /* 7. Raw L_PROD(L_FCNS(Nat, {}), {1}) == {} */
  V pn_a[2] = {raw_fn0, set1};
  assert_same_hash("[Nat -> {}] \\X {1}", mk_lazy(L_PROD, pn_a, 2), VEMPTY_SET);

  printf("vhash128_raw_ok\n");
  return 0;
}
EOF
clang -O2 -std=gnu11 -Wall -Wextra -Werror -fsanitize=address,undefined -fno-omit-frame-pointer -pthread \
  -I"$ROOT/rt" "$W/test_vhash128.c" "$ROOT/rt/tlac.c" -o "$W/test_vhash128"
if ASAN_OPTIONS="detect_leaks=1:halt_on_error=1" UBSAN_OPTIONS="print_stacktrace=1:halt_on_error=1" \
   "$W/test_vhash128" | grep -q "vhash128_raw_ok"; then
  ok "r3_vhash128_raw_lazy_asan_ubsan"
else
  fail "r3_vhash128_raw_lazy_asan_ubsan" "failed"
fi

# R3-3: WorkMacroSO (macro_idle StackOverflowError vs Inv precedence + replay) & deep u >= ninit (plain + VIEW)
cat > "$W/specs/WorkMacroSO.tla" << 'EOF'
---- MODULE WorkMacroSO ----
EXTENDS Naturals
VARIABLE x
vars == <<x>>
RECURSIVE Inf(_)
Inf(n) == IF n = 0 THEN 1 + Inf(0) ELSE 0
Init == x = 0
Next == x < 2 /\ x' = x + 1
Spec == Init /\ [][Next]_vars
Inv == x < 1
WorkOp == 1
Idle == IF x = 0 THEN (Inf(0) = 0) ELSE TRUE
====
EOF
cat > "$W/specs/WorkMacroSOInv.cfg" << 'EOF'
SPECIFICATION Spec
INVARIANT Inv
CHECK_DEADLOCK FALSE
EOF
cat > "$W/specs/WorkMacroSOErr.cfg" << 'EOF'
SPECIFICATION Spec
CHECK_DEADLOCK FALSE
EOF
run_tlac "$T" "$W/out/r3_macro_so_inv" "$W/specs" WorkMacroSO WorkMacroSOInv TLAC_WORK_MACRO="WorkOp:Idle" TLAC_THREADS=4
check_eq "r3_work_macro_so_inv_rc (Inv wins over SO)" "$LAST_RC" "12"
run_tlac "$T" "$W/out/r3_macro_so_err" "$W/specs" WorkMacroSO WorkMacroSOErr TLAC_WORK_MACRO="WorkOp:Idle" TLAC_THREADS=4
check_eq "r3_work_macro_so_err_rc (deferred SO reported)" "$LAST_RC" "75"

cat > "$W/specs/WorkMacroDeepErr.tla" << 'EOF'
---- MODULE WorkMacroDeepErr ----
EXTENDS Naturals, Sequences
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0
Next ==
  \/ (x = 0 /\ x' = 1 /\ y' = 0)
  \/ (x = 1 /\ x' = 2 /\ y' = 1)
  \/ (x = 2 /\ x' = 2 /\ y' = 2)
Spec == Init /\ [][Next]_vars
V == x
WorkOp == 1
Idle == IF x = 2 THEN (<<1>>[2] = 0) ELSE (x = 0)
====
EOF
cat > "$W/specs/WorkMacroDeepPlain.cfg" << 'EOF'
SPECIFICATION Spec
CHECK_DEADLOCK FALSE
EOF
cat > "$W/specs/WorkMacroDeepView.cfg" << 'EOF'
SPECIFICATION Spec
VIEW V
CHECK_DEADLOCK FALSE
EOF
run_tlac "$T" "$W/out/r3_macro_deep_plain" "$W/specs" WorkMacroDeepErr WorkMacroDeepPlain TLAC_WORK_MACRO="WorkOp:Idle" TLAC_THREADS=4
check_eq "r3_work_macro_deep_plain_rc (u>=ninit)" "$LAST_RC" "75"
run_tlac "$T" "$W/out/r3_macro_deep_view" "$W/specs" WorkMacroDeepErr WorkMacroDeepView TLAC_WORK_MACRO="WorkOp:Idle" TLAC_THREADS=4
check_eq "r3_work_macro_deep_view_rc (u>=ninit+VIEW)" "$LAST_RC" "75"

# R3-4: Same-level multi-threaded VIEW collision under TLAC_STATS=1 TLAC_OBS_VARS=y (8t TSan & ASan)
cat > "$W/specs/ViewObsRace.tla" << 'EOF'
---- MODULE ViewObsRace ----
EXTENDS Naturals
VARIABLES a, x, y
Init == a \in 0..63 /\ x = 0 /\ y = 0
Step == x = 0 /\ x' = (a % 4) + 1 /\ y' = a /\ a' = a
Next == Step
V == IF x = 0 THEN a ELSE 100 + x
====
EOF
cat > "$W/specs/ViewObsRace.cfg" << 'EOF'
INIT Init
NEXT Next
VIEW V
CHECK_DEADLOCK FALSE
EOF
run_san "r3_view_obs_race" tsan "$W/specs" ViewObsRace ViewObsRace 0 TLAC_STATS=1 TLAC_OBS_VARS=y TLAC_THREADS=8
run_san "r3_view_obs_race" asan "$W/specs" ViewObsRace ViewObsRace 0 TLAC_STATS=1 TLAC_OBS_VARS=y TLAC_THREADS=8

echo "=== 11. Round-4 Audit Regressions (set_force_raw Pass-0 & L_FCNS EmptyCap) ==="
cat > "$W/specs/ViewForceR4.tla" << 'EOF'
---- MODULE ViewForceR4 ----
EXTENDS Integers
VARIABLE t
Init == t = 0
Next == t = 0 /\ t' \in 1..16
EmptyCap == ({1} \X {2}) \cap ({3} \X {4})
V ==
  IF t = 0 THEN 0
  ELSE IF t = 1 THEN <<1, {1, "a"} \X {}>>
  ELSE IF t = 2 THEN <<1, {}>>
  ELSE IF t = 3 THEN <<2, (SUBSET (1..29)) \X {}>>
  ELSE IF t = 4 THEN <<2, {}>>
  ELSE IF t = 5 THEN <<3, [a : {1, "a"}, b : {}]>>
  ELSE IF t = 6 THEN <<3, {}>>
  ELSE IF t = 7 THEN <<4, [a : SUBSET (1..29), b : {}]>>
  ELSE IF t = 8 THEN <<4, {}>>
  ELSE IF t = 9 THEN <<5, {1, "a"} \X EmptyCap>>
  ELSE IF t = 10 THEN <<5, {}>>
  ELSE IF t = 11 THEN <<6, [1..268435457 -> EmptyCap]>>
  ELSE IF t = 12 THEN <<6, {}>>
  ELSE IF t = 13 THEN <<7, [{1, "a"} -> EmptyCap]>>
  ELSE IF t = 14 THEN <<7, {}>>
  ELSE IF t = 15 THEN <<8, [SUBSET (1..29) -> EmptyCap]>>
  ELSE <<8, {}>>
====
EOF
cat > "$W/specs/ViewForceR4.cfg" << 'EOF'
INIT Init
NEXT Next
VIEW V
CHECK_DEADLOCK FALSE
EOF
run_tlac "$T" "$W/out/r4_force_tuple" "$W/specs" ViewForceR4 ViewForceR4 TLAC_THREADS=4
check_eq "r4_force_tuple_rc" "$LAST_RC" "0"
check_eq "r4_force_tuple_distinct (1+8=9)" "$(extract_distinct "$LAST_OUT")" "9"

# Top-level (non-tuple) VIEW == [1..268435457 -> EmptyCap], [{1,"a"} -> EmptyCap], [SUBSET (1..29) -> EmptyCap]
cat > "$W/specs/ViewForceTopR4.tla" << 'EOF'
---- MODULE ViewForceTopR4 ----
EXTENDS Integers
VARIABLE t
Init == t = 0
Next == t = 0 /\ t' \in 1..5
EmptyCap == ({1} \X {2}) \cap ({3} \X {4})
V ==
  IF t = 0 THEN {}
  ELSE IF t = 1 THEN [1..268435457 -> EmptyCap]
  ELSE IF t = 2 THEN [{1, "a"} -> EmptyCap]
  ELSE IF t = 3 THEN [SUBSET (1..29) -> EmptyCap]
  ELSE IF t = 4 THEN {1, "a"} \X EmptyCap
  ELSE (SUBSET (1..29)) \X EmptyCap
====
EOF
cat > "$W/specs/ViewForceTopR4.cfg" << 'EOF'
INIT Init
NEXT Next
VIEW V
CHECK_DEADLOCK FALSE
EOF
run_tlac "$T" "$W/out/r4_force_top" "$W/specs" ViewForceTopR4 ViewForceTopR4 TLAC_THREADS=4
check_eq "r4_force_top_rc" "$LAST_RC" "0"
check_eq "r4_force_top_distinct (all == {}, 1 distinct)" "$(extract_distinct "$LAST_OUT")" "1"

echo "=== 12. Round-5 Audit Regressions (try_force_cap huge/nested lazy sets) ==="
cat > "$W/specs/ViewForceR5.tla" << 'EOF'
---- MODULE ViewForceR5 ----
EXTENDS Integers
VARIABLE t
Init == t = 0
Next == t = 0 /\ t' \in 1..7
EmptyCap == ({1} \X {2}) \cap ({3} \X {4})
BigProd == (1..100000) \X (1..100000)
V ==
  IF t = 0 THEN <<0, {}>>
  ELSE IF t = 1 THEN <<0, BigProd \X EmptyCap>>
  ELSE IF t = 2 THEN <<0, [a : BigProd, b : EmptyCap]>>
  ELSE IF t = 3 THEN <<0, [BigProd -> EmptyCap]>>
  ELSE IF t = 4 THEN <<0, [1..30 -> {0, 1}] \X EmptyCap>>
  ELSE IF t = 5 THEN <<0, ((1..268435457) \X {1}) \X EmptyCap>>
  ELSE IF t = 6 THEN <<1, (SUBSET (1..29)) \cap (SUBSET {1})>>
  ELSE <<1, {{}, {1}}>>
====
EOF
cat > "$W/specs/ViewForceR5.cfg" << 'EOF'
INIT Init
NEXT Next
VIEW V
CHECK_DEADLOCK FALSE
EOF
run_tlac "$T" "$W/out/r5_force_nested" "$W/specs" ViewForceR5 ViewForceR5 TLAC_THREADS=4
check_eq "r5_force_nested_rc" "$LAST_RC" "0"
check_eq "r5_force_nested_distinct (2 distinct)" "$(extract_distinct "$LAST_OUT")" "2"

echo "=== 13. Round-6 Audit Regressions (100% non-throwing try_force_cap) ==="
cat > "$W/specs/ViewForceR6.tla" << 'EOF'
---- MODULE ViewForceR6 ----
EXTENDS Integers
VARIABLE t
Init == t = 0
Next == t = 0 /\ t' \in 1..11
EmptyCap == ({1} \X {2}) \cap ({3} \X {4})
RTProd == ({t} \X {2})
V ==
  IF t = 0 THEN <<0, {}>>
  ELSE IF t = 1 THEN <<0, ([{1} -> {1}] \cap [1..268435457 -> {1}]) \X EmptyCap>>
  ELSE IF t = 2 THEN <<0, ([{1} -> {1}] \ [1..268435457 -> {1}]) \X EmptyCap>>
  ELSE IF t = 3 THEN <<0, ([{{1}} -> {1}] \cap [SUBSET (1..29) -> {1}]) \X EmptyCap>>
  ELSE IF t = 4 THEN <<0, ([{1} -> {1}] \cap [Nat -> {1}]) \X EmptyCap>>
  ELSE IF t = 5 THEN <<0, (RTProd \cup {1}) \X EmptyCap>>
  ELSE IF t = 6 THEN <<0, (RTProd \cup [a : {1}]) \X EmptyCap>>
  ELSE IF t = 7 THEN <<0, (RTProd \ {1}) \X EmptyCap>>
  ELSE IF t = 8 THEN <<0, (RTProd \cap (1..268435457)) \X EmptyCap>>
  ELSE IF t = 9 THEN <<0, [RTProd \cup {1} -> {}]>>
  ELSE IF t = 10 THEN <<0, ((1..100000) \X {0}) \cap EmptyCap>>
  ELSE <<0, (SUBSET ((1..1000) \X (1..1000))) \X EmptyCap>>
====
EOF
cat > "$W/specs/ViewForceR6.cfg" << 'EOF'
INIT Init
NEXT Next
VIEW V
CHECK_DEADLOCK FALSE
EOF
run_tlac "$T" "$W/out/r6_nonthrow_tuple" "$W/specs" ViewForceR6 ViewForceR6 TLAC_THREADS=4
check_eq "r6_nonthrow_tuple_rc" "$LAST_RC" "0"
check_eq "r6_nonthrow_tuple_distinct (1 distinct)" "$(extract_distinct "$LAST_OUT")" "1"

# Top-level (non-tuple) VIEW regressions + direct raw-K_LAZY non-throwing tl_vhash128 unit test
cat > "$W/specs/ViewForceTopR6.tla" << 'EOF'
---- MODULE ViewForceTopR6 ----
EXTENDS Integers
VARIABLE t
Init == t = 0
Next == t = 0 /\ t' \in 1..7
EmptyCap == ({1} \X {2}) \cap ({3} \X {4})
RTProd == ({t} \X {2})
V ==
  IF t = 0 THEN {}
  ELSE IF t = 1 THEN ([{1} -> {1}] \cap [1..268435457 -> {1}]) \X EmptyCap
  ELSE IF t = 2 THEN ([{{1}} -> {1}] \cap [SUBSET (1..29) -> {1}]) \X EmptyCap
  ELSE IF t = 3 THEN ([{1} -> {1}] \cap [Nat -> {1}]) \X EmptyCap
  ELSE IF t = 4 THEN (RTProd \cup {1}) \X EmptyCap
  ELSE IF t = 5 THEN (RTProd \cup [a : {1}]) \X EmptyCap
  ELSE IF t = 6 THEN (RTProd \ {1}) \X EmptyCap
  ELSE (RTProd \cap (1..268435457)) \X EmptyCap
====
EOF
cat > "$W/specs/ViewForceTopR6.cfg" << 'EOF'
INIT Init
NEXT Next
VIEW V
CHECK_DEADLOCK FALSE
EOF
run_tlac "$T" "$W/out/r6_nonthrow_top" "$W/specs" ViewForceTopR6 ViewForceTopR6 TLAC_THREADS=4
check_eq "r6_nonthrow_top_rc" "$LAST_RC" "0"
check_eq "r6_nonthrow_top_distinct (1 distinct)" "$(extract_distinct "$LAST_OUT")" "1"

# Also verify tl_vhash128 directly on raw unforced throwing-operand L_CUP/L_DIFF/L_CAP never throws!
cat > "$W/test_vhash_nonthrow.c" << 'EOF'
#define _GNU_SOURCE
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include "tlac.h"

const tl_model tl_spec = {0};

int main(void) {
  tl_rt_init();
  tl_transient = 1;
  V s_a = v_str(0, "a");
  V nat = mk_lazy(L_NAT, NULL, 0);
  V v1 = v_int(1), v2 = v_int(2);
  V set1 = mk_set(&v1, 1), set2 = mk_set(&v2, 1);
  V set_set1 = mk_set(&set1, 1);
  V p12_a[2] = {set1, set2};
  V p12 = mk_lazy(L_PROD, p12_a, 2);
  V rcd_a[2] = {s_a, set1};
  V rcd = mk_lazy(L_RCDS, rcd_a, 2);
  V big_i_a[2] = {v_int(1), v_int(268435457)};
  V big_intv = mk_lazy(L_INTV, big_i_a, 2);
  V s1_29 = v_interval(1, 29);
  V sub29 = mk_lazy(L_SUBSET, &s1_29, 1);
  V f11_a[2] = {set1, set1}, f11 = mk_lazy(L_FCNS, f11_a, 2);
  V fbi_a[2] = {big_intv, set1}, fbi = mk_lazy(L_FCNS, fbi_a, 2);
  V fs1_a[2] = {set_set1, set1}, fs1 = mk_lazy(L_FCNS, fs1_a, 2);
  V fs29_a[2] = {sub29, set1}, fs29 = mk_lazy(L_FCNS, fs29_a, 2);
  V fnat_a[2] = {nat, set1}, fnat = mk_lazy(L_FCNS, fnat_a, 2);

  V cases[] = {
    mk_lazy(L_CAP, (V[]){f11, fbi}, 2),
    mk_lazy(L_DIFF, (V[]){f11, fbi}, 2),
    mk_lazy(L_CAP, (V[]){fs1, fs29}, 2),
    mk_lazy(L_CAP, (V[]){f11, fnat}, 2),
    mk_lazy(L_CUP, (V[]){p12, set1}, 2),
    mk_lazy(L_CUP, (V[]){p12, rcd}, 2),
    mk_lazy(L_DIFF, (V[]){p12, set1}, 2),
    mk_lazy(L_CAP, (V[]){p12, big_intv}, 2),
  };
  for (size_t i = 0; i < sizeof cases / sizeof cases[0]; i++) {
    uint64_t h0 = 0, h1 = 0;
    tl_vhash128(cases[i], &h0, &h1);
    assert(h0 != 0 || h1 != 0);
  }
  /* Round 7: symmetric L_CUP(rcd, p12) vs L_CUP(p12, rcd) + SUBSET(L_CUP) + typed/untyped MV */
  {
    V s_b = v_str(1, "b"), s_c = v_str(2, "c");
    V v3 = v_int(3), set3 = mk_set(&v3, 1);
    V r3_a[6] = {s_a, s_b, s_c, set1, set2, set3};
    V rcd3 = mk_lazy(L_RCDS, r3_a, 6);
    V c_pr = mk_lazy(L_CUP, (V[]){p12, rcd3}, 2);
    V c_rp = mk_lazy(L_CUP, (V[]){rcd3, p12}, 2);
    V sub_pr = mk_lazy(L_SUBSET, &c_pr, 1);
    V sub_rp = mk_lazy(L_SUBSET, &c_rp, 1);
    uint64_t a0 = 0, a1 = 0, b0 = 0, b1 = 0;
    tl_vhash128(sub_pr, &a0, &a1);
    tl_vhash128(sub_rp, &b0, &b1);
    assert(a0 == b0 && a1 == b1);
    /* Direct L_CUP(rcd, p12) vs L_CUP(p12, rcd) exact 128-bit hash equality */
    V e_pr = mk_lazy(L_CUP, (V[]){p12, rcd}, 2);
    V e_rp = mk_lazy(L_CUP, (V[]){rcd, p12}, 2);
    uint64_t p0 = 0, p1 = 0, q0 = 0, q1 = 0;
    tl_vhash128(e_pr, &p0, &p1);
    tl_vhash128(e_rp, &q0, &q1);
    assert(p0 == q0 && p1 == q1);
    /* Verify 5+ nested SUBSET doesn't crash when cap hits 0 */
    V sn = set1;
    for (int d = 0; d < 6; d++) sn = mk_lazy(L_SUBSET, &sn, 1);
    uint64_t n0 = 0, n1 = 0;
    tl_vhash128(sn, &n0, &n1);
    assert(n0 != 0 || n1 != 0);
    /* Typed + untyped MV L_CUP & SUBSET never throws or builds mixed K_SET */
    V mv_u = v_mv(0, "u"), mv_a = v_mv(1, "a_1"), mv_b = v_mv(2, "b_1");
    V sm_u = mk_set(&mv_u, 1), sm_a = mk_set(&mv_a, 1), sm_b = mk_set(&mv_b, 1);
    V mv_cup1 = mk_lazy(L_CUP, (V[]){sm_a, sm_b}, 2);
    V mv_cup2 = mk_lazy(L_CUP, (V[]){sm_a, set1}, 2);
    V mv_cup3 = mk_lazy(L_CUP, (V[]){sm_u, sm_a}, 2);
    V mv_sub1 = mk_lazy(L_SUBSET, &mv_cup1, 1);
    V mv_sub2 = mk_lazy(L_SUBSET, &mv_cup2, 1);
    V mv_sub3 = mk_lazy(L_SUBSET, &mv_cup3, 1);
    V mv_cases[] = {mv_cup1, mv_cup2, mv_cup3, mv_sub1, mv_sub2, mv_sub3};
    for (size_t i = 0; i < sizeof mv_cases / sizeof mv_cases[0]; i++) {
      uint64_t m0 = 0, m1 = 0;
      tl_vhash128(mv_cases[i], &m0, &m1);
      assert(m0 != 0 || m1 != 0);
    }
  }
  printf("vhash_nonthrow_ok\n");
  return 0;
}
EOF
clang -O2 -std=gnu11 -Wall -Wextra -Werror -fsanitize=address,undefined -fno-omit-frame-pointer -pthread \
  -I"$ROOT/rt" "$W/test_vhash_nonthrow.c" "$ROOT/rt/tlac.c" -o "$W/test_vhash_nonthrow"
if ASAN_OPTIONS="detect_leaks=1:halt_on_error=1" UBSAN_OPTIONS="print_stacktrace=1:halt_on_error=1" \
   "$W/test_vhash_nonthrow" | grep -q "vhash_nonthrow_ok"; then
  ok "r6_vhash128_nonthrow_raw_asan_ubsan"
else
  fail "r6_vhash128_nonthrow_raw_asan_ubsan" "failed"
fi

echo "=== 14. Round-7 Audit Regressions (symmetric vcmp_safe, sound L_CUP, top-level L_CAP) ==="
cat > "$W/specs/ViewForceR7.tla" << 'EOF'
---- MODULE ViewForceR7 ----
EXTENDS Integers
CONSTANTS a_1, b_1, u
VARIABLE t
Init == t = 0
Next == t = 0 /\ t' \in 1..6
EmptyCap == ({1} \X {2}) \cap ({3} \X {4})
RTProd == ({t} \X {2})
V ==
  IF t = 0 THEN {}
  ELSE IF t = 1 THEN (SUBSET (RTProd \cup [a : {1}, b : {2}, c : {3}])) \X EmptyCap
  ELSE IF t = 2 THEN (SUBSET (([{2} -> {1}]) \cup [a : {1}, b : {2}])) \X EmptyCap
  ELSE IF t = 3 THEN (SUBSET (({a_1} \cup EmptyCap) \cup {b_1})) \X EmptyCap
  ELSE IF t = 4 THEN (SUBSET (({a_1} \cup EmptyCap) \cup {1})) \X EmptyCap
  ELSE IF t = 5 THEN (SUBSET (({u} \cup EmptyCap) \cup {a_1})) \X EmptyCap
  ELSE ((1..5000) \X {0}) \cap EmptyCap
====
EOF
cat > "$W/specs/ViewForceR7.cfg" << 'EOF'
INIT Init
NEXT Next
CONSTANTS a_1 = a_1 b_1 = b_1 u = u
VIEW V
CHECK_DEADLOCK FALSE
EOF
run_tlac "$T" "$W/out/r7_force_top" "$W/specs" ViewForceR7 ViewForceR7 TLAC_THREADS=4
check_eq "r7_force_top_rc" "$LAST_RC" "0"
check_eq "r7_force_top_distinct (all == {}, 1 distinct)" "$(extract_distinct "$LAST_OUT")" "1"

echo "=== 15. Wave 2 Seam Regressions (try_force_cap & tl_vhash128 with VLAZYF) ==="
# 15a. Direct raw-K_LAZY + VLAZYF C unit test under -DTLAC_LAZY_FCN -DTLAC_ASSERT_LAZY + ASan+UBSan
cat > "$W/test_vhash_lazy.c" << 'EOF'
#define _GNU_SOURCE
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include "tlac.h"

const tl_model tl_spec = {0};

static V lzf_fin_apply(V f, V arg, int sel) {
  (void)f; (void)sel;
  return v_int(int_of(arg) + 10);
}
static V lzf_fin_force(V f) {
  (void)f;
  V k[2] = {v_int(1), v_int(2)};
  V v[2] = {v_int(11), v_int(12)};
  return mk_fcn(k, v, 2);
}
static V lzf_inf_apply(V f, V arg, int sel) {
  (void)f; (void)sel;
  return arg;
}
static V lzf_inf_force(V f) {
  (void)f;
  tl_fail(75, "non-enumerable");
  return VNONE;
}
static V lzf_div0_apply(V f, V arg, int sel) {
  (void)f; (void)arg; (void)sel;
  tl_fail(75, "division by zero");
  return VNONE;
}
static V lzf_div0_force(V f) {
  (void)f;
  tl_fail(75, "division by zero");
  return VNONE;
}

static V lzf_fd_apply(V f, V arg, int sel) {
  (void)f; (void)arg; (void)sel;
  return v_int(1);
}
static V lzf_fd_force(V f) {
  (void)f;
  V k[1] = {v_int(2)}, v[1] = {v_int(1)};
  return mk_fcn(k, v, 1);
}
#ifdef TLAC_ANY
static V lzf_any_apply(V f, V arg, int sel) {
  (void)f; (void)arg; (void)sel;
  return mk_lazy(L_ANY, NULL, 0);
}
static V lzf_any_force(V f) {
  (void)f;
  V k[1] = {v_int(1)}, v[1] = {mk_lazy(L_ANY, NULL, 0)};
  return mk_fcn(k, v, 1);
}
#endif

const tl_lzf_desc tl_lzfs[] = {
  {lzf_fin_apply,  lzf_fin_force,  0u, 1u},
  {lzf_inf_apply,  lzf_inf_force,  0u, 1u},
  {lzf_div0_apply, lzf_div0_force, 0u, 0u},
  {lzf_fd_apply,   lzf_fd_force,   0u, 1u},
#ifdef TLAC_ANY
  {lzf_any_apply,  lzf_any_force,  0u, 1u},
#endif
};
const tl_lzt_fn tl_lzts[] = {NULL};

static void assert_same_hash(const char *label, V a, V b) {
  uint64_t a0 = 0, a1 = 0, b0 = 0, b1 = 0;
  tl_vhash128(a, &a0, &a1);
  tl_vhash128(b, &b0, &b1);
  if (a0 != b0 || a1 != b1) {
    fprintf(stderr, "HASH MISMATCH for %s: (%llx,%llx) != (%llx,%llx)\n",
            label, (unsigned long long)a0, (unsigned long long)a1,
            (unsigned long long)b0, (unsigned long long)b1);
    assert(0);
  }
}

int main(void) {
  tl_rt_init();
  tl_transient = 1;
  V s_a = v_str(0, "a"), s_b = v_str(1, "b");
  V v1 = v_int(1);
  V set1 = mk_set(&v1, 1);
  V dom12 = v_interval(1, 2);
  V nat = mk_lazy(L_NAT, NULL, 0);

  V lf = mk_lzf(0u, 1, NULL, NULL, dom12, NULL, 0u);
  V ef = lzf_fin_force(lf);
  V ef2 = mk_fcn((V[]){v_int(1), v_int(2)}, (V[]){v_int(21), v_int(22)}, 2);
  V f_nat = mk_lzf(1u, 1, NULL, NULL, nat, NULL, 0u);
  V f_div0 = mk_lzf(2u, 1, NULL, NULL, dom12, NULL, 0u);

  V set_lf = mk_set(&lf, 1);
  V set_ef = mk_set(&ef, 1);
  V set_ef2 = mk_set(&ef2, 1);
  V set_ef12 = mk_set((V[]){ef, ef2}, 2);
  V set_fnat = mk_set(&f_nat, 1);
  V set_fdiv0 = mk_set(&f_div0, 1);
  assert(VHASLAZY(set_lf));

  /* 1. Raw L_SUBSET({lf}) == {{}, {ef}} */
  V sub_lf = mk_lazy(L_SUBSET, &set_lf, 1);
  V sub_ef_el[2] = {VEMPTY_SET, set_ef};
  assert_same_hash("L_SUBSET({lf})", sub_lf, mk_set(sub_ef_el, 2));

  /* 2. Raw L_PROD({lf}, {1}) == {<<ef, 1>>} */
  V prod_lf = mk_lazy(L_PROD, (V[]){set_lf, set1}, 2);
  V tup_ef = mk_seq((V[]){ef, v1}, 2);
  assert_same_hash("L_PROD({lf}, {1})", prod_lf, mk_set(&tup_ef, 1));

  /* 3. Raw L_RCDS([a:{lf}, b:{1}]) == {[a |-> ef, b |-> 1]} */
  V rcd_lf = mk_lazy(L_RCDS, (V[]){s_a, s_b, set_lf, set1}, 4);
  V rec_ef = mk_rec_kv((V[]){s_a, s_b}, (V[]){ef, v1}, 2);
  assert_same_hash("L_RCDS([a:{lf}, b:{1}])", rcd_lf, mk_set(&rec_ef, 1));

  /* 4. Raw L_FCNS({1}, {lf}) == {[i \in {1} |-> ef]} */
  V fcns_lf = mk_lazy(L_FCNS, (V[]){set1, set_lf}, 2);
  V f1_ef = mk_fcn((V[]){v1}, (V[]){ef}, 1);
  assert_same_hash("L_FCNS({1}, {lf})", fcns_lf, mk_set(&f1_ef, 1));

  /* 5. Empty short-circuits MUST NOT force infinite-domain or div0 VLAZYF */
  assert_same_hash("L_PROD({f_nat}, {})", mk_lazy(L_PROD, (V[]){set_fnat, VEMPTY_SET}, 2), VEMPTY_SET);
  assert_same_hash("L_PROD({f_div0}, {})", mk_lazy(L_PROD, (V[]){set_fdiv0, VEMPTY_SET}, 2), VEMPTY_SET);
  assert_same_hash("L_RCDS([a:{}, b:{f_nat}])", mk_lazy(L_RCDS, (V[]){s_a, s_b, VEMPTY_SET, set_fnat}, 4), VEMPTY_SET);
  V empty_fcn = VEMPTY_SEQ;
  assert_same_hash("L_FCNS({}, {f_nat})", mk_lazy(L_FCNS, (V[]){VEMPTY_SET, set_fnat}, 2), mk_set(&empty_fcn, 1));
  assert_same_hash("L_FCNS({f_nat}, {})", mk_lazy(L_FCNS, (V[]){set_fnat, VEMPTY_SET}, 2), VEMPTY_SET);
  assert_same_hash("L_CAP({}, {f_nat})", mk_lazy(L_CAP, (V[]){VEMPTY_SET, set_fnat}, 2), VEMPTY_SET);
  assert_same_hash("L_DIFF({}, {f_nat})", mk_lazy(L_DIFF, (V[]){VEMPTY_SET, set_fnat}, 2), VEMPTY_SET);

  /* 6. Fresh unforced VLAZYF in L_CUP/L_DIFF/L_CAP match veq-equivalent K_SETs & never throw */
  V lf_fresh0 = mk_lzf(0u, 1, NULL, NULL, dom12, NULL, 0u);
  assert_same_hash("L_CUP({}, {lf})", mk_lazy(L_CUP, (V[]){VEMPTY_SET, mk_set(&lf_fresh0, 1)}, 2), set_ef);
  V lf_fresh0b = mk_lzf(0u, 1, NULL, NULL, dom12, NULL, 0u);
  assert_same_hash("L_DIFF({lf}, {})", mk_lazy(L_DIFF, (V[]){mk_set(&lf_fresh0b, 1), VEMPTY_SET}, 2), set_ef);
  V lf_fresh = mk_lzf(0u, 1, NULL, NULL, dom12, NULL, 0u);
  assert_same_hash("L_CUP({lf}, {ef})", mk_lazy(L_CUP, (V[]){mk_set(&lf_fresh, 1), set_ef}, 2), set_ef);
  V lf_fresh2 = mk_lzf(0u, 1, NULL, NULL, dom12, NULL, 0u);
  V set_lf_fresh2 = mk_set(&lf_fresh2, 1);
  assert_same_hash("L_CUP({lf}, {ef2})", mk_lazy(L_CUP, (V[]){set_lf_fresh2, set_ef2}, 2), set_ef12);
  V lf_fresh3 = mk_lzf(0u, 1, NULL, NULL, dom12, NULL, 0u);
  V set_lf_fresh3 = mk_set(&lf_fresh3, 1);
  assert_same_hash("L_DIFF({lf}, {ef})", mk_lazy(L_DIFF, (V[]){set_lf_fresh3, set_ef}, 2), VEMPTY_SET);
  V lf_fresh4 = mk_lzf(0u, 1, NULL, NULL, dom12, NULL, 0u);
  V set_lf_fresh4 = mk_set(&lf_fresh4, 1);
  assert_same_hash("L_CAP({lf}, {ef})", mk_lazy(L_CAP, (V[]){set_lf_fresh4, set_ef}, 2), set_ef);
  V lf_fresh5 = mk_lzf(0u, 1, NULL, NULL, dom12, NULL, 0u);
  V set_lf_fresh5 = mk_set(&lf_fresh5, 1);
  assert_same_hash("L_CAP({lf}, {ef2})", mk_lazy(L_CAP, (V[]){set_lf_fresh5, set_ef2}, 2), VEMPTY_SET);
  V cup_ef_nat = mk_lazy(L_CUP, (V[]){set_ef, nat}, 2);
  V lf_fresh6 = mk_lzf(0u, 1, NULL, NULL, dom12, NULL, 0u);
  V set_lf_fresh6 = mk_set(&lf_fresh6, 1);
  assert_same_hash("L_CAP(L_CUP({ef}, Nat), {lf})", mk_lazy(L_CAP, (V[]){cup_ef_nat, set_lf_fresh6}, 2), set_ef);
  V lf_fresh7 = mk_lzf(0u, 1, NULL, NULL, dom12, NULL, 0u);
  V set_lf_fresh7 = mk_set(&lf_fresh7, 1);
  assert_same_hash("L_DIFF({lf}, L_CUP({ef}, Nat))", mk_lazy(L_DIFF, (V[]){set_lf_fresh7, cup_ef_nat}, 2), VEMPTY_SET);
  V lf_fresh8 = mk_lzf(0u, 1, NULL, NULL, dom12, NULL, 0u);
  assert_same_hash("L_PROD({f_nat}, L_DIFF({lf}, {ef}))", mk_lazy(L_PROD, (V[]){set_fnat, mk_lazy(L_DIFF, (V[]){mk_set(&lf_fresh8, 1), set_ef}, 2)}, 2), VEMPTY_SET);
  /* Self-comparisons on ANY-free fresh VLAZYF (critical under -DTLAC_ANY too!) */
  V lf_self1 = mk_lzf(0u, 1, NULL, NULL, dom12, NULL, 0u);
  V set_lf_self1 = mk_set(&lf_self1, 1);
  assert_same_hash("L_DIFF({lf}, {lf})", mk_lazy(L_DIFF, (V[]){set_lf_self1, set_lf_self1}, 2), VEMPTY_SET);
  V lf_self2 = mk_lzf(0u, 1, NULL, NULL, dom12, NULL, 0u);
  V set_lf_self2 = mk_set(&lf_self2, 1);
  assert_same_hash("L_CUP({lf}, {lf})", mk_lazy(L_CUP, (V[]){set_lf_self2, set_lf_self2}, 2), set_ef);
  V lf_self3 = mk_lzf(0u, 1, NULL, NULL, dom12, NULL, 0u);
  V set_lf_self3 = mk_set(&lf_self3, 1);
  assert_same_hash("L_CAP({lf}, {lf})", mk_lazy(L_CAP, (V[]){set_lf_self3, set_lf_self3}, 2), set_ef);
#ifdef TLAC_ANY
  /* Under TLAC_ANY: lf_any and <<lf_any, 1>> self-comparisons must match eager ef_any */
  V lf_any = mk_lzf(4u, 1, NULL, NULL, set1, NULL, 0u);
  V ef_any = lzf_any_force(lf_any);
  V set_lf_any = mk_set(&lf_any, 1), set_ef_any = mk_set(&ef_any, 1);
  assert_same_hash("TLAC_ANY L_DIFF({lf_any},{lf_any}) vs eager",
                   mk_lazy(L_DIFF, (V[]){set_lf_any, set_lf_any}, 2),
                   mk_lazy(L_DIFF, (V[]){set_ef_any, set_ef_any}, 2));
  V lf_any2 = mk_lzf(4u, 1, NULL, NULL, set1, NULL, 0u);
  V tup_lf_any = mk_seq((V[]){lf_any2, v1}, 2);
  V tup_ef_any = mk_seq((V[]){ef_any, v1}, 2);
  V set_tlf_any = mk_set(&tup_lf_any, 1), set_tef_any = mk_set(&tup_ef_any, 1);
  assert_same_hash("TLAC_ANY L_DIFF({<<lf_any,1>>},{<<lf_any,1>>}) vs eager",
                   mk_lazy(L_DIFF, (V[]){set_tlf_any, set_tlf_any}, 2),
                   mk_lazy(L_DIFF, (V[]){set_tef_any, set_tef_any}, 2));
#endif

  /* 6b. R4 Defect #1: L_CUP({<<1>>}, {lf_fd}) == L_CUP({<<1>>}, {ef_fd}) (both mixed RC_TUP vs RC_FD) */
  V tup1 = mk_seq(&v1, 1);
  V set_tup1 = mk_set(&tup1, 1);
  V dom2 = v_interval(2, 2);
  V lf_fd = mk_lzf(3u, 1, NULL, NULL, dom2, NULL, 0u);
  V ef_fd = lzf_fd_force(lf_fd);
  assert_same_hash("L_CUP({<<1>>}, {lf_fd}) vs L_CUP({<<1>>}, {ef_fd})",
                   mk_lazy(L_CUP, (V[]){set_tup1, mk_set(&lf_fd, 1)}, 2),
                   mk_lazy(L_CUP, (V[]){set_tup1, mk_set(&ef_fd, 1)}, 2));

  /* 6c. R4 Defect #2: dead/mixed-type f_nat & f_div0 MUST NOT be forced in vcmp_safe/set_mem_safe */
  V mv_u = v_mv(0, "u");
  V set_mvu = mk_set(&mv_u, 1);
  V diff_empty = mk_lazy(L_DIFF, (V[]){set_lf, set_ef}, 2);
  assert_same_hash("L_PROD(L_CAP({f_nat}, Nat), L_DIFF({lf}, {ef}))",
                   mk_lazy(L_PROD, (V[]){mk_lazy(L_CAP, (V[]){set_fnat, nat}, 2), diff_empty}, 2), VEMPTY_SET);
  assert_same_hash("L_PROD(L_CAP({f_div0}, {1}), L_DIFF({lf}, {ef}))",
                   mk_lazy(L_PROD, (V[]){mk_lazy(L_CAP, (V[]){set_fdiv0, set1}, 2), diff_empty}, 2), VEMPTY_SET);
  assert_same_hash("L_CAP({f_div0}, {mv_u})",
                   mk_lazy(L_CAP, (V[]){set_fdiv0, set_mvu}, 2), VEMPTY_SET);
  assert_same_hash("L_PROD(L_CAP({f_nat}, L_CUP({}, Nat)), L_DIFF({lf}, {ef}))",
                   mk_lazy(L_PROD, (V[]){mk_lazy(L_CAP, (V[]){set_fnat, mk_lazy(L_CUP, (V[]){VEMPTY_SET, nat}, 2)}, 2), diff_empty}, 2), VEMPTY_SET);
  V mixed_cases[] = {
    mk_lazy(L_CUP, (V[]){set_lf, set1}, 2),
    mk_lazy(L_CAP, (V[]){set_lf, set1}, 2),
    mk_lazy(L_DIFF, (V[]){set_lf, set1}, 2),
    mk_lazy(L_ENUM, (V[]){lf, VEMPTY_SET, set1}, 3),
  };
  for (size_t i = 0; i < sizeof mixed_cases / sizeof mixed_cases[0]; i++) {
    uint64_t h0 = 0, h1 = 0;
    tl_vhash128(mixed_cases[i], &h0, &h1);
    assert(h0 != 0 || h1 != 0);
  }
  /* 7. L_PROD(Nat, L_PROD({f_nat}, {})) == {} via set_force_raw / try_force_cap */
  V nested_empty = mk_lazy(L_PROD, (V[]){nat, mk_lazy(L_PROD, (V[]){set_fnat, VEMPTY_SET}, 2)}, 2);
  assert_same_hash("Nat \\X ({f_nat} \\X {})", nested_empty, VEMPTY_SET);
  printf("vhash_lazy_ok\n");
  return 0;
}
EOF
clang -O2 -std=gnu11 -Wall -Wextra -Werror -DTLAC_LAZY_FCN -DTLAC_ASSERT_LAZY \
  -fsanitize=address,undefined -fno-omit-frame-pointer -pthread \
  -I"$ROOT/rt" "$W/test_vhash_lazy.c" "$ROOT/rt/tlac.c" -o "$W/test_vhash_lazy"
if ASAN_OPTIONS="detect_leaks=1:halt_on_error=1" UBSAN_OPTIONS="print_stacktrace=1:halt_on_error=1" \
   "$W/test_vhash_lazy" | grep -q "vhash_lazy_ok"; then
  ok "w2_seam_vhash_lazy_raw_asan_ubsan"
else
  fail "w2_seam_vhash_lazy_raw_asan_ubsan" "failed"
fi
clang -O2 -std=gnu11 -Wall -Wextra -Werror -DTLAC_ANY -DTLAC_LAZY_FCN -DTLAC_ASSERT_LAZY \
  -fsanitize=address,undefined -fno-omit-frame-pointer -pthread \
  -I"$ROOT/rt" "$W/test_vhash_lazy.c" "$ROOT/rt/tlac.c" -o "$W/test_vhash_lazy_any"
if ASAN_OPTIONS="detect_leaks=1:halt_on_error=1" UBSAN_OPTIONS="print_stacktrace=1:halt_on_error=1" \
   "$W/test_vhash_lazy_any" | grep -q "vhash_lazy_ok"; then
  ok "w2_seam_vhash_lazy_any_raw_asan_ubsan"
else
  fail "w2_seam_vhash_lazy_any_raw_asan_ubsan" "failed"
fi

# 15b. End-to-end TLA+ spec: Nat \X ({Lf} \X {}) under set_force_raw + VIEW (crashed on 1a5b452!)
cat > "$W/specs/SeamViewLazySet.tla" << 'EOF'
---- MODULE SeamViewLazySet ----
EXTENDS Integers
VARIABLE t
Init == t = 0
Next == t = 0 /\ t' \in 1..9
D == (1..2) \X (1..(IF t >= 0 THEN 2 ELSE 100))
Lf == [p \in D |-> IF p[1] = 9 THEN 1 \div 0 ELSE p[1] + p[2]]
Ef == [p \in {<<1, 1>>, <<1, 2>>, <<2, 1>>, <<2, 2>>} |-> p[1] + p[2]]
Ef2 == [p \in {<<1, 1>>, <<1, 2>>, <<2, 1>>, <<2, 2>>} |-> p[1] + p[2] + 10]
FNat == [x \in Nat |-> x]
Inv ==
  /\ Lf[<<1, 1>>] = 2
  /\ FNat[1] = 1
  /\ Nat \X ({Lf} \X {}) = {}
  /\ Nat \X ([a : {Lf}, b : {}]) = {}
  /\ Nat \X ({FNat} \X {}) = {}
  /\ Nat \X (({Lf} \X {1}) \ ({Lf} \X {1})) = {}
  /\ Nat \X (({Lf} \X {1}) \ ({Ef} \X {1})) = {}
  /\ Nat \X (({Lf} \X {1}) \cap ({Ef2} \X {1})) = {}
  /\ [Nat -> (({Lf} \X {1}) \ ({Ef} \X {1}))] = {}
  /\ [a : Nat, b : ({Lf} \X {1}) \ ({Ef} \X {1})] = {}
  /\ Nat \X (Nat \X (({Lf} \X {1}) \ ({Ef} \X {1}))) = {}
  /\ [Nat -> (Nat \X (({Lf} \X {1}) \ ({Ef} \X {1})))] = {}
  /\ [a : Nat, b : Nat \X (({Lf} \X {1}) \ ({Ef} \X {1}))] = {}
  /\ (Nat \X Nat) \X (Nat \X (({Lf} \X {1}) \ ({Ef} \X {1}))) = {}
  /\ Nat \cap (Nat \X (({Lf} \X {1}) \ ({Ef} \X {1}))) = {}
  /\ Nat \X ((Nat \X (({Lf} \X {1}) \ ({Ef} \X {1}))) \ {1}) = {}
  /\ Nat \X ((Nat \X (({Lf} \X {1}) \ ({Ef} \X {1}))) \cup {}) = {}
  /\ [Nat -> ((Nat \X (({Lf} \X {1}) \ ({Ef} \X {1}))) \cup {})] = {}
V ==
  IF t = 0 THEN {}
  ELSE IF t = 1 THEN Nat \X ({Lf} \X {})
  ELSE IF t = 2 THEN Nat \X ([a : {Lf}, b : {}])
  ELSE IF t = 3 THEN Nat \X ({FNat} \X {})
  ELSE IF t = 4 THEN Nat \X (({Lf} \X {1}) \ ({Lf} \X {1}))
  ELSE IF t = 5 THEN Nat \X (({Lf} \X {1}) \ ({Ef} \X {1}))
  ELSE IF t = 6 THEN Nat \X (({Lf} \X {1}) \cap ({Ef2} \X {1}))
  ELSE IF t = 7 THEN [Nat -> (({Lf} \X {1}) \ ({Ef} \X {1}))]
  ELSE IF t = 8 THEN Nat \X (Nat \X (({Lf} \X {1}) \ ({Ef} \X {1})))
  ELSE [Nat -> (Nat \X (({Lf} \X {1}) \ ({Ef} \X {1})))]
====
EOF
cat > "$W/specs/SeamViewLazySet.cfg" << 'EOF'
INIT Init
NEXT Next
INVARIANT Inv
VIEW V
CHECK_DEADLOCK FALSE
EOF
run_tlac "$T" "$W/out/w2_seam_view_lazy" "$W/specs" SeamViewLazySet SeamViewLazySet TLAC_THREADS=4
check_eq "w2_seam_view_lazy_rc" "$LAST_RC" "0"
check_eq "w2_seam_view_lazy_distinct (1 distinct)" "$(extract_distinct "$LAST_OUT")" "1"
if grep -q 'TLAC_LAZY_FCN' "$(dirname "$LAST_MOD")/model.c" && grep -q 'mk_lzf(' "$(dirname "$LAST_MOD")/model.c"; then
  ok "w2_seam_view_lazy_is_lazy"
else
  fail "w2_seam_view_lazy_is_lazy" "model.c did not trigger TLAC_LAZY_FCN + mk_lzf"
fi
run_san "w2_seam_view_lazy" asan "$W/specs" SeamViewLazySet SeamViewLazySet 0 TLAC_THREADS=4

# 15c. Fuzz seed 640 regression: VIEW + TLAC_STATS + TLAC_OBS_VARS on 0-edge deadlocked spec must report 0 obs states
cat > "$W/specs/ViewObsZeroEdge.tla" << 'EOF'
---- MODULE ViewObsZeroEdge ----
EXTENDS Naturals
VARIABLES x, y
Init == x \in {0, 1} /\ y = 0
Next == FALSE /\ x' = x /\ y' = y
V == x
====
EOF
cat > "$W/specs/ViewObsZeroEdge.cfg" << 'EOF'
INIT Init
NEXT Next
VIEW V
CHECK_DEADLOCK FALSE
EOF
compare_with_base "fuzz640_view_obs_zero_edge" "$W/specs" ViewObsZeroEdge ViewObsZeroEdge 0 \
  TLAC_STATS=1 TLAC_OBS_VARS=x TLAC_THREADS=4
check_re "fuzz640_view_obs_0_states" "$(cat "$LAST_NEW_OUT")" "0 obs states"

echo ""
echo "unified_fp summary: $P passed, $F failed"
[ "$F" = 0 ]
