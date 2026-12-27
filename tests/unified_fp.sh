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
  grep -oE '[0-9,]+ distinct states found' "$1" | head -n1 | tr -d ',' | awk '{print $1}'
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

echo ""
echo "unified_fp summary: $P passed, $F failed"
[ "$F" = 0 ]
