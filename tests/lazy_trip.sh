#!/usr/bin/env bash
set -euo pipefail

D=$(cd "$(dirname "$0")" && pwd)
R=$(dirname "$D")
T=$R/tlac.sh
TLA2TOOLS=${TLA2TOOLS:-}
if [ -z "$TLA2TOOLS" ]; then
  for _j in "$R/tla2tools.jar" "$R/../tla2tools.jar"; do
    [ -f "$_j" ] && { TLA2TOOLS=$_j; break; }
  done
fi
[ -f "$TLA2TOOLS" ] || { echo "FAIL: no tla2tools.jar" >&2; exit 2; }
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

mkdir -p "$W/c" "$W/o" "$W/sp"
export TLAC_CACHE="$W/c"
export TLAC_CC_JOBS=${TLAC_CC_JOBS:-4}
export TLAC_THREADS=${TLAC_THREADS:-2}

BASE_CACHE=${XDG_CACHE_HOME:-$HOME/.cache}/tlac
if [ -d "$BASE_CACHE" ]; then
  for p in "$BASE_CACHE"/client-*; do
    [ -e "$p" ] && ln -s "$p" "$W/c/" 2>/dev/null || true
  done
fi

run_spec() {
  local name=$1 mod=$2 cfg=$3 expect_rc=$4 expect_pat=$5
  local out="" rc=0
  set +e
  out=$(TLA_OUT="$W/o/$name" TLAC_NO_SHARD=1 "$T" "$W/sp/$name" "$mod" "$cfg" 60 2>&1)
  rc=$?
  set -e
  if [ "$rc" -ne "$expect_rc" ]; then
    fail "$name: expected exit $expect_rc, got $rc (output: $out)"
  fi
  if ! printf '%s\n' "$out" | grep -qE "$expect_pat"; then
    fail "$name: output did not match /$expect_pat/: $out"
  fi
  LAST_OD=$(out_dir "$W/o/$name" "$cfg")
  LAST_MC="$LAST_OD/model.c"
  [ -f "$LAST_MC" ] || fail "$name: missing model.c in $LAST_OD"
}

assert_no_lazy() {
  local name=$1
  if grep -q 'TLAC_LAZY_FCN' "$LAST_MC"; then
    fail "$name: unexpected TLAC_LAZY_FCN macro in zero-mode $LAST_MC"
  fi
}

assert_has_lazy() {
  local name=$1
  if grep -q 'TLAC_LAZY_FCN' "$LAST_MC"; then
    fail "$name: unexpected TLAC_LAZY_FCN macro in zero-mode $LAST_MC"
  fi
  if ! grep -q 'mk_lzf(' "$LAST_MC"; then
    fail "$name: missing expected mk_lzf( in $LAST_MC"
  fi
}

# ============================================================================
# 1. GameOfLife (N=4, 65536 distinct states):
#    - No false TLAC_LAZY_FCN trip
#    - Linear RECURSIVE Sum(f, S) has NO tl_mc
#    - 2D Interval x Interval grid[<<x, y>>] has direct O(1) indexing (no tl_lpos in op_sc)
# ============================================================================
mkdir -p "$W/sp/gol"
cat > "$W/sp/gol/GameOfLife.tla" << 'EOF'
----------------------------- MODULE GameOfLife -----------------------------
EXTENDS Integers
CONSTANT N
VARIABLE grid
ASSUME N \in Nat
vars == grid
RECURSIVE Sum(_, _)
Sum(f, S) == IF S = {} THEN 0
                       ELSE LET x == CHOOSE x \in S : TRUE
                            IN  f[x] + Sum(f, S \ {x})
Pos == {<<x, y>> : x, y \in 1..N}
TypeOK == grid \in [Pos -> BOOLEAN]
sc[<<x, y>> \in (0 .. N + 1) \X (0 .. N + 1)] ==
    CASE \/ x = 0 \/ y = 0 \/ x > N \/ y > N \/ ~grid[<<x, y>>] -> 0
      [] OTHER -> 1
score(p) == LET nbrs == {x \in {-1, 0, 1} \X {-1, 0, 1} : x /= <<0, 0>>}
                points == {<<p[1] + x, p[2] + y>> : <<x, y>> \in nbrs}
            IN Sum(sc, points)
Init == grid \in [Pos -> BOOLEAN]
Next == grid' = [p \in Pos |-> IF \/ (grid[p] /\ score(p) \in {2, 3})
                                  \/ (~grid[p] /\ score(p) = 3)
                               THEN TRUE ELSE FALSE]
Spec == Init /\ [][Next]_vars
=============================================================================
EOF
cat > "$W/sp/gol/GameOfLife.cfg" << 'EOF'
CONSTANT N = 4
INVARIANT TypeOK
SPECIFICATION Spec
EOF
run_spec gol GameOfLife GameOfLife 0 "65536 distinct states found"
assert_no_lazy gol
if grep -q 'static __thread tl_mc _mc' "$LAST_MC"; then
  fail "gol: linear RECURSIVE Sum unexpectedly emitted tl_mc"
fi
if ! awk '/op_sc_/,/^}/' "$LAST_MC" | grep -q '\* 4ll + '; then
  fail "gol: op_sc missing direct Interval x Interval O(1) indexing"
fi
echo "ok   1_GameOfLife (65536 states, no TLAC_LAZY_FCN, no tl_mc on Sum, O(1) 2D indexing)"

# ============================================================================
# 2. Finite typed-domain f[b] + DOMAIN f guard in Next (no false TLAC_LAZY_FCN)
# ============================================================================
mkdir -p "$W/sp/typed_dom"
cat > "$W/sp/typed_dom/TypedDom.tla" << 'EOF'
---- MODULE TypedDom ----
EXTENDS Integers
Blocks == 1..4
VARIABLE f
TypeOK == f \in [Blocks -> 0..2]
Init == f = [b \in Blocks |-> 0]
Next ==
  LET g == [b \in Blocks |-> IF f[b] < 2 THEN f[b] + 1 ELSE 0]
      h == [k \in 0..5 |-> IF k \in DOMAIN f THEN f[k] ELSE 0]
  IN f' = [b \in Blocks |-> IF g[b] + h[b] + h[0] > 0 THEN 1 ELSE 0]
====
EOF
cat > "$W/sp/typed_dom/TypedDom.cfg" << 'EOF'
INIT Init
NEXT Next
INVARIANT TypeOK
EOF
run_spec typed_dom TypedDom TypedDom 0 "2 distinct states found"
assert_no_lazy typed_dom
echo "ok   2_typed_domain_guard (2 states, no TLAC_LAZY_FCN)"

# ============================================================================
# 3. OPCODE_nrfs constFcnOk (constant non-recursive function def with CHOOSE)
# ============================================================================
mkdir -p "$W/sp/nrfs_const"
cat > "$W/sp/nrfs_const/NrfsConst.tla" << 'EOF'
---- MODULE NrfsConst ----
EXTENDS Integers
VARIABLE x
tbl[i \in 1..4] == CHOOSE y \in 1..4 : y = i
TypeOK == x \in 1..4
Init == x = tbl[1]
Next == x' = IF x < 4 THEN tbl[x + 1] ELSE tbl[1]
====
EOF
cat > "$W/sp/nrfs_const/NrfsConst.cfg" << 'EOF'
INIT Init
NEXT Next
INVARIANT TypeOK
EOF
run_spec nrfs_const NrfsConst NrfsConst 0 "4 distinct states found"
assert_no_lazy nrfs_const
echo "ok   3_nrfs_constFcnOk (4 states, no TLAC_LAZY_FCN)"

# ============================================================================
# 4. lzf_a_* direct inline interval & 2D interval-product bounds check
# ============================================================================
mkdir -p "$W/sp/lzf_bounds"
cat > "$W/sp/lzf_bounds/LzfBounds.tla" << 'EOF'
---- MODULE LzfBounds ----
EXTENDS Integers
VARIABLE x
TypeOK == x \in 1..3
Init == x = 1
Next ==
  LET f1 == [i \in 1..5 |-> IF i <= 3 THEN i ELSE 1 \div 0]
      f2[<<a, b>> \in (0..3) \X (0..3)] == IF a >= 1 /\ b >= 1 THEN a ELSE 1 \div 0
  IN x' = IF f1[x] < 3 /\ f2[<<x, 1>>] = x THEN x + 1 ELSE 1
====
EOF
cat > "$W/sp/lzf_bounds/LzfBounds.cfg" << 'EOF'
INIT Init
NEXT Next
INVARIANT TypeOK
EOF
run_spec lzf_bounds LzfBounds LzfBounds 0 "3 distinct states found"
assert_has_lazy lzf_bounds
if ! grep -q 'VK(_arg) == K_INT' "$LAST_MC"; then
  fail "lzf_bounds: missing direct 1D interval check in lzf_a_*"
fi
if ! grep -q 'VK(_tk0) == K_INT && VK(_tk1) == K_INT' "$LAST_MC"; then
  fail "lzf_bounds: missing direct 2D interval-product check in lzf_a_*"
fi
# Also verify TLAC_ASSERT_LAZY=1 passes on the same spec
out_al=$(TLA_OUT="$W/o/lzf_bounds_al" TLAC_NO_SHARD=1 TLAC_ASSERT_LAZY=1 "$T" "$W/sp/lzf_bounds" LzfBounds LzfBounds 60 2>&1)
printf '%s\n' "$out_al" | grep -q "3 distinct states found" || fail "lzf_bounds ASSERT_LAZY failed: $out_al"
echo "ok   4_lzf_direct_bounds (3 states, 1D+2D inline interval checks in lzf_a_*, ASSERT_LAZY clean)"

# Out-of-bounds on direct interval-product lzf_a_* must still fail (exit 75)
mkdir -p "$W/sp/lzf_oob"
cat > "$W/sp/lzf_oob/LzfOob.tla" << 'EOF'
---- MODULE LzfOob ----
EXTENDS Integers
VARIABLE x
Init == x = 1
Next ==
  LET f2[<<a, b>> \in (0..3) \X (0..3)] == IF a >= 1 THEN a ELSE 1 \div 0
  IN x' = f2[<<4, 1>>]
====
EOF
cat > "$W/sp/lzf_oob/LzfOob.cfg" << 'EOF'
INIT Init
NEXT Next
EOF
run_spec lzf_oob LzfOob LzfOob 75 "Error:"
echo "ok   4b_lzf_direct_bounds_oob (out-of-bounds key fails exit 75)"

# ============================================================================
# 5. Direct O(1) Atom x Interval tuple indexing (non-literal tuple lookup grid[p])
# ============================================================================
mkdir -p "$W/sp/atom_int_2d"
cat > "$W/sp/atom_int_2d/AtomInt2D.tla" << 'EOF'
---- MODULE AtomInt2D ----
EXTENDS Integers
Peers == {"p1", "p2"}
Slots == 1..3
Dom == Peers \X Slots
VARIABLE tbl, cur
TypeOK == tbl \in [Dom -> 0..1] /\ cur \in Dom
Init == tbl = [p \in Dom |-> 0] /\ cur = <<"p1", 1>>
Next ==
  /\ tbl' = [tbl EXCEPT ![cur] = 1 - tbl[cur]]
  /\ cur' \in Dom
====
EOF
cat > "$W/sp/atom_int_2d/AtomInt2D.cfg" << 'EOF'
INIT Init
NEXT Next
INVARIANT TypeOK
EOF
run_spec atom_int_2d AtomInt2D AtomInt2D 0 "384 distinct states found"
assert_no_lazy atom_int_2d
if ! grep -q 'VSEQ(_tk' "$LAST_MC"; then
  fail "atom_int_2d: expected direct VSEQ tuple indexing in posCode"
fi
echo "ok   5_atom_x_interval_O1 (384 states, direct VSEQ O(1) indexing)"

# ============================================================================
# 6. ADVERSARIAL: 1 \div 0 on unused key of finite function
# ============================================================================
mkdir -p "$W/sp/adv_div0"
cat > "$W/sp/adv_div0/AdvDiv0.tla" << 'EOF'
---- MODULE AdvDiv0 ----
EXTENDS Integers
VARIABLE x
TypeOK == x \in 1..2
Init == x = 1
Next ==
  LET f == [k \in 1..3 |-> IF k = 1 THEN 2 ELSE 1 \div 0]
  IN x' = f[1]
====
EOF
cat > "$W/sp/adv_div0/AdvDiv0.cfg" << 'EOF'
INIT Init
NEXT Next
INVARIANT TypeOK
EOF
run_spec adv_div0 AdvDiv0 AdvDiv0 0 "2 distinct states found"
assert_has_lazy adv_div0
echo "ok   6_adv_div0_unused_key (2 states, lazy preserved, dead 1\\div 0 not evaluated)"

# ============================================================================
# 7A. ADVERSARIAL: OOT / untyped state var with TypeOK ABSENT
# ============================================================================
mkdir -p "$W/sp/adv_no_typeok"
cat > "$W/sp/adv_no_typeok/AdvNoTypeOK.tla" << 'EOF'
---- MODULE AdvNoTypeOK ----
EXTENDS Integers
VARIABLE f
Init == f = 42
Next ==
  LET g == [x \in 1..3 |-> IF x = 1 THEN 42 ELSE f[x]]
  IN f' = g[1]
====
EOF
cat > "$W/sp/adv_no_typeok/AdvNoTypeOK.cfg" << 'EOF'
INIT Init
NEXT Next
EOF
run_spec adv_no_typeok AdvNoTypeOK AdvNoTypeOK 0 "1 distinct states found"
assert_has_lazy adv_no_typeok
echo "ok   7a_adv_oot_no_typeok (1 state, lazy preserved when TypeOK absent)"

# ============================================================================
# 7B. ADVERSARIAL: OOT state var with Inv BEFORE TypeOK in .cfg
# ============================================================================
mkdir -p "$W/sp/adv_inv_before_typeok"
cat > "$W/sp/adv_inv_before_typeok/AdvInvBeforeTypeOK.tla" << 'EOF'
---- MODULE AdvInvBeforeTypeOK ----
EXTENDS Integers
VARIABLE f
TypeOK == f \in [1..3 -> 0..1]
BadInv == LET g == [x \in 1..3 |-> IF x = 1 THEN 0 ELSE f[x]] IN g[1] = 0
Init == f = [i \in 1..2 |-> 0]
Next == f' = f
====
EOF
cat > "$W/sp/adv_inv_before_typeok/AdvInvBeforeTypeOK.cfg" << 'EOF'
INIT Init
NEXT Next
INVARIANT BadInv
INVARIANT TypeOK
EOF
run_spec adv_inv_before_typeok AdvInvBeforeTypeOK AdvInvBeforeTypeOK 12 "Invariant TypeOK is violated"
assert_has_lazy adv_inv_before_typeok
echo "ok   7b_adv_inv_before_typeok (exit 12 blaming TypeOK, BadInv did not crash)"

# ============================================================================
# 7C. ADVERSARIAL: Shared operator called from BOTH Next AND Inv before TypeOK
# ============================================================================
mkdir -p "$W/sp/adv_shared_op"
cat > "$W/sp/adv_shared_op/AdvSharedOp.tla" << 'EOF'
---- MODULE AdvSharedOp ----
EXTENDS Integers
VARIABLE f
TypeOK == f \in [1..3 -> 0..1]
Shared(k) == LET g == [x \in 1..3 |-> IF x = 1 THEN 0 ELSE f[x]] IN g[k]
BadInv == Shared(1) = 0
Init == f = [i \in 1..2 |-> 0]
Next == f' = [x \in 1..3 |-> Shared(1)]
====
EOF
cat > "$W/sp/adv_shared_op/AdvSharedOp.cfg" << 'EOF'
INIT Init
NEXT Next
INVARIANT BadInv
INVARIANT TypeOK
EOF
run_spec adv_shared_op AdvSharedOp AdvSharedOp 12 "Invariant TypeOK is violated"
assert_has_lazy adv_shared_op
echo "ok   7c_adv_shared_op_next_and_inv (exit 12 blaming TypeOK, s0Safe tracked per-path)"

# ============================================================================
# 8. ADVERSARIAL: Init and TypeOK boundary cases
# ============================================================================
mkdir -p "$W/sp/adv_init_typeok"
cat > "$W/sp/adv_init_typeok/AdvInitTypeOK.tla" << 'EOF'
---- MODULE AdvInitTypeOK ----
EXTENDS Integers
VARIABLE f
TypeOK ==
  /\ (LET g == [x \in 1..3 |-> IF x = 1 THEN 0 ELSE f[x]] IN g[1] = 0)
  /\ f \in [1..3 -> 0..1]
Init ==
  /\ f = [i \in 1..2 |-> 0]
  /\ (LET h == [x \in 1..3 |-> IF x = 1 THEN 0 ELSE f[x]] IN h[1] = 0)
Next == f' = f
====
EOF
cat > "$W/sp/adv_init_typeok/AdvInitTypeOK.cfg" << 'EOF'
INIT Init
NEXT Next
INVARIANT TypeOK
EOF
run_spec adv_init_typeok AdvInitTypeOK AdvInitTypeOK 12 "Invariant TypeOK is violated"
assert_has_lazy adv_init_typeok
echo "ok   8_adv_init_and_typeok_boundary (exit 12 blaming TypeOK, not exit 75)"

# ============================================================================
# 9. ADVERSARIAL: Primed f'[k] inside Next before TypeOK holds on s1
# ============================================================================
mkdir -p "$W/sp/adv_primed"
cat > "$W/sp/adv_primed/AdvPrimed.tla" << 'EOF'
---- MODULE AdvPrimed ----
EXTENDS Integers
VARIABLE f
TypeOK == f \in [1..3 -> 0..1]
Init == f = [x \in 1..3 |-> 0]
Next ==
  /\ f' = [i \in 1..2 |-> 0]
  /\ LET g == [x \in 1..3 |-> IF x = 1 THEN 0 ELSE f'[x]] IN g[1] = 0
====
EOF
cat > "$W/sp/adv_primed/AdvPrimed.cfg" << 'EOF'
INIT Init
NEXT Next
INVARIANT TypeOK
EOF
run_spec adv_primed AdvPrimed AdvPrimed 12 "Invariant TypeOK is violated"
assert_has_lazy adv_primed
echo "ok   9_adv_primed_oot (exit 12 blaming TypeOK, primed f'[k] stayed lazy)"

# ============================================================================
# 10. ADVERSARIAL: INSTANCE WITH substitution replacing variable & constant
# ============================================================================
mkdir -p "$W/sp/adv_inst"
cat > "$W/sp/adv_inst/SubMod.tla" << 'EOF'
---- MODULE SubMod ----
EXTENDS Integers
CONSTANT K
VARIABLE f
Use == LET g == [x \in 1..3 |-> IF x = 1 THEN 0 ELSE f[x] + K] IN g[1] = 0
====
EOF
cat > "$W/sp/adv_inst/AdvInst.tla" << 'EOF'
---- MODULE AdvInst ----
EXTENDS Integers
VARIABLE f, bad
I1 == INSTANCE SubMod WITH f <- bad, K <- (1 \div 0)
TypeOK == f \in [1..3 -> 0..1] /\ bad \in {42}
Init == f = [x \in 1..3 |-> 0] /\ bad = 42
Next == I1!Use /\ f' = f /\ bad' = bad
====
EOF
cat > "$W/sp/adv_inst/AdvInst.cfg" << 'EOF'
INIT Init
NEXT Next
INVARIANT TypeOK
EOF
run_spec adv_inst AdvInst AdvInst 0 "1 distinct states found"
assert_has_lazy adv_inst
echo "ok   10_adv_instance_with_subst (1 state, INSTANCE WITH did not falsely prove safety)"

# ============================================================================
# 11. ADVERSARIAL: CHOOSE empty failure, overflow, bad equality, non-bool negation
# ============================================================================
mkdir -p "$W/sp/adv_misc"
cat > "$W/sp/adv_misc/AdvMisc.tla" << 'EOF'
---- MODULE AdvMisc ----
EXTENDS Integers
VARIABLE f, x
TypeOK == f \in [1..3 -> 0..1] /\ x \in 1..2
Init == f = [i \in 1..3 |-> 0] /\ x = 1
Next ==
  LET gChoose == [i \in 1..3 |-> IF i = 1 THEN 1 ELSE CHOOSE y \in {} : TRUE]
      gOvf    == [i \in 1..3 |-> IF i = 1 THEN 1 ELSE i + 2147483647]
      gEq     == [i \in 1..3 |-> IF i = 1 THEN TRUE ELSE i = "bad"]
      gNeg    == [i \in 1..3 |-> IF i = 1 THEN TRUE ELSE ~f[i]]
  IN /\ gChoose[1] = 1
     /\ gOvf[1] = 1
     /\ gEq[1]
     /\ gNeg[1]
     /\ f' = f /\ x' = 3 - x
====
EOF
cat > "$W/sp/adv_misc/AdvMisc.cfg" << 'EOF'
INIT Init
NEXT Next
INVARIANT TypeOK
EOF
run_spec adv_misc AdvMisc AdvMisc 0 "2 distinct states found"
assert_has_lazy adv_misc
echo "ok   11_adv_choose_overflow_eq_neg (2 states, all 4 dead failures stayed lazy)"

# ============================================================================
# 12. RECURSIVE Fib(24): branching recursion MUST KEEP tl_mc & finish fast
# ============================================================================
mkdir -p "$W/sp/rec_fib"
cat > "$W/sp/rec_fib/RecFib.tla" << 'EOF'
---- MODULE RecFib ----
EXTENDS Integers
RECURSIVE Fib(_)
Fib(n) == IF n <= 1 THEN n ELSE Fib(n - 1) + Fib(n - 2)
VARIABLE x
Init == x = Fib(24)
Next == x' = x
Inv == x = 46368
====
EOF
cat > "$W/sp/rec_fib/RecFib.cfg" << 'EOF'
INIT Init
NEXT Next
INVARIANT Inv
EOF
run_spec rec_fib RecFib RecFib 0 "1 distinct states found"
if ! grep -q 'static __thread tl_mc _mc' "$LAST_MC"; then
  fail "rec_fib: branching RECURSIVE Fib lost tl_mc memoization!"
fi
echo "ok   12_rec_fib24 (Fib(24)=46368 fast, tl_mc KEPT)"

# ============================================================================
# 13. Quantified linear-looking RECURSIVE: \E x \in S : Rec(S \ {x}) MUST KEEP tl_mc
# ============================================================================
mkdir -p "$W/sp/rec_quant"
cat > "$W/sp/rec_quant/RecQuant.tla" << 'EOF'
---- MODULE RecQuant ----
EXTENDS Integers
RECURSIVE CanEmpty(_)
CanEmpty(S) == IF S = {} THEN FALSE ELSE \E x \in S : CanEmpty(S \ {x})
VARIABLE b
Init == b = CanEmpty(1..11)
Next == b' = b
Inv == b = FALSE
====
EOF
cat > "$W/sp/rec_quant/RecQuant.cfg" << 'EOF'
INIT Init
NEXT Next
INVARIANT Inv
EOF
run_spec rec_quant RecQuant RecQuant 0 "1 distinct states found"
if ! grep -q 'static __thread tl_mc _mc' "$LAST_MC"; then
  fail "rec_quant: quantified RECURSIVE CanEmpty lost tl_mc memoization!"
fi
echo "ok   13_rec_quant_exists (CanEmpty(1..11)=FALSE fast, tl_mc KEPT)"

# ============================================================================
# 14. Mutually recursive branching cycle: A -> B -> A + A MUST KEEP tl_mc on BOTH
# ============================================================================
mkdir -p "$W/sp/rec_mut"
cat > "$W/sp/rec_mut/RecMut.tla" << 'EOF'
---- MODULE RecMut ----
EXTENDS Integers
RECURSIVE MA(_), MB(_)
MA(n) == IF n <= 1 THEN 1 ELSE MB(n - 1)
MB(n) == IF n <= 1 THEN 1 ELSE MA(n - 1) + MA(n - 2)
VARIABLE x
Init == x = MA(24)
Next == x' = x
Inv == x > 0
====
EOF
cat > "$W/sp/rec_mut/RecMut.cfg" << 'EOF'
INIT Init
NEXT Next
INVARIANT Inv
EOF
run_spec rec_mut RecMut RecMut 0 "1 distinct states found"
mc_cnt=$(grep -c 'static __thread tl_mc _mc' "$LAST_MC" || true)
if [ "$mc_cnt" -lt 2 ]; then
  fail "rec_mut: expected tl_mc on both MA and MB, got $mc_cnt"
fi
echo "ok   14_rec_mutual_branching (MA(24) fast, tl_mc KEPT on both MA and MB)"

# ============================================================================
# 15. ADVERSARIAL (R2): BugLetPrime — 0-arity LET referenced under prime
# ============================================================================
mkdir -p "$W/sp/r2_let_prime"
cat > "$W/sp/r2_let_prime/R2LetPrime.tla" << 'EOF'
---- MODULE R2LetPrime ----
EXTENDS Integers
VARIABLE f
TypeOK == f \in [1..3 -> 0..1]
Init == f = [x \in 1..3 |-> 0]
Next ==
  LET v == (LET h == [x \in 1..3 |-> IF x = 1 THEN 0 ELSE f[x]] IN h[1])
  IN f' = [i \in 1..2 |-> 0] /\ v' = 0
====
EOF
cat > "$W/sp/r2_let_prime/R2LetPrime.cfg" << 'EOF'
INIT Init
NEXT Next
INVARIANT TypeOK
EOF
run_spec r2_let_prime R2LetPrime R2LetPrime 12 "Invariant TypeOK is violated"
assert_has_lazy r2_let_prime
echo "ok   15_r2_let_prime (exit 12 blaming TypeOK, primed 0-arity LET stayed lazy)"

# ============================================================================
# 16. ADVERSARIAL (R2): BugFormalParam — unbound outer FormalParamNode
# ============================================================================
mkdir -p "$W/sp/r2_formal_param"
cat > "$W/sp/r2_formal_param/R2FormalParam.tla" << 'EOF'
---- MODULE R2FormalParam ----
EXTENDS Integers
VARIABLE x
Foo(p) == LET g == [i \in 1..2 |-> IF i = 1 THEN [j \in 1..2 |-> 0] ELSE p] IN (g[1])[1]
Init == x = 0
Next == x' = Foo([j \in 1..2 |-> 1 \div 0])
====
EOF
cat > "$W/sp/r2_formal_param/R2FormalParam.cfg" << 'EOF'
INIT Init
NEXT Next
EOF
run_spec r2_formal_param R2FormalParam R2FormalParam 0 "1 distinct states found"
assert_has_lazy r2_formal_param
lzf_cnt=$(grep -c '^static .* lzf_a_' "$LAST_MC" || true)
if [ "$lzf_cnt" -lt 2 ]; then
  fail "r2_formal_param: expected >= 2 lzf_a_ functions (both g and arg), got $lzf_cnt"
fi
echo "ok   16a_r2_formal_param_bare (1 state, bare outer formal param kept g lazy)"

mkdir -p "$W/sp/r2_formal_param_idx"
cat > "$W/sp/r2_formal_param_idx/R2FormalParamIdx.tla" << 'EOF'
---- MODULE R2FormalParamIdx ----
EXTENDS Integers
VARIABLE x
Foo(p) == LET g == [i \in 1..2 |-> IF i = 1 THEN 0 ELSE p[i]] IN g[1]
Init == x = 0
Next == x' = Foo([i \in 1..1 |-> 0])
====
EOF
cat > "$W/sp/r2_formal_param_idx/R2FormalParamIdx.cfg" << 'EOF'
INIT Init
NEXT Next
EOF
run_spec r2_formal_param_idx R2FormalParamIdx R2FormalParamIdx 0 "1 distinct states found"
assert_has_lazy r2_formal_param_idx
echo "ok   16b_r2_formal_param_idx (1 state, indexed outer formal param kept g lazy)"

# ============================================================================
# 17. ADVERSARIAL (R2): BugNonSet — SUBSET 42 on unused key
# ============================================================================
mkdir -p "$W/sp/r2_non_set"
cat > "$W/sp/r2_non_set/R2NonSet.tla" << 'EOF'
---- MODULE R2NonSet ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = [i \in 1..2 |-> IF i = 1 THEN 0 ELSE SUBSET 42][1]
====
EOF
cat > "$W/sp/r2_non_set/R2NonSet.cfg" << 'EOF'
INIT Init
NEXT Next
EOF
run_spec r2_non_set R2NonSet R2NonSet 0 "1 distinct states found"
assert_has_lazy r2_non_set
echo "ok   17_r2_non_set (1 state, SUBSET 42 dead branch stayed lazy)"

# ============================================================================
# 18. ADVERSARIAL (R2/R3): BugConstOverride — ConstantDeclKind .cfg overrides
# ============================================================================
mkdir -p "$W/sp/r2_const_override"
cat > "$W/sp/r2_const_override/R2ConstOverride.tla" << 'EOF'
---- MODULE R2ConstOverride ----
EXTENDS Integers
CONSTANT K
BadSet == {1, 2}
VARIABLE x
Init == x = 0
Next == x' = [i \in 1..2 |-> IF i = 1 THEN 0 ELSE K + 1][1]
====
EOF
cat > "$W/sp/r2_const_override/R2ConstOverride.cfg" << 'EOF'
CONSTANT K <- BadSet
INIT Init
NEXT Next
EOF
run_spec r2_const_override R2ConstOverride R2ConstOverride 0 "1 distinct states found"
assert_has_lazy r2_const_override
echo "ok   18a_r2_const_override (1 state, CONSTANT K <- BadSet stayed lazy)"

mkdir -p "$W/sp/r2_const_op_override"
cat > "$W/sp/r2_const_op_override/R2ConstOpOverride.tla" << 'EOF'
---- MODULE R2ConstOpOverride ----
EXTENDS Integers
CONSTANT K(_)
Bad(z) == 1 \div 0
VARIABLE x
Init == x = 0
Next == x' = [i \in 1..2 |-> IF i = 1 THEN 0 ELSE K(i)][1]
====
EOF
cat > "$W/sp/r2_const_op_override/R2ConstOpOverride.cfg" << 'EOF'
CONSTANT K <- Bad
INIT Init
NEXT Next
EOF
run_spec r2_const_op_override R2ConstOpOverride R2ConstOpOverride 0 "1 distinct states found"
assert_has_lazy r2_const_op_override
echo "ok   18b_r2_const_op_override (1 state, CONSTANT K(_) <- Bad stayed lazy)"

mkdir -p "$W/sp/r2_const_nonscalar"
cat > "$W/sp/r2_const_nonscalar/R2ConstNonScalar.tla" << 'EOF'
---- MODULE R2ConstNonScalar ----
EXTENDS Integers
CONSTANT K
VARIABLE x
Init == x = 0
Next == x' = [i \in 1..2 |-> IF i = 1 THEN 0 ELSE K + 1][1]
====
EOF
cat > "$W/sp/r2_const_nonscalar/R2ConstNonScalar.cfg" << 'EOF'
CONSTANT K = {1, 2}
INIT Init
NEXT Next
EOF
run_spec r2_const_nonscalar R2ConstNonScalar R2ConstNonScalar 0 "1 distinct states found"
assert_has_lazy r2_const_nonscalar
echo "ok   18c_r2_const_nonscalar (1 state, non-scalar CONSTANT K = {1,2} stayed lazy)"

# ============================================================================
# 19. ADVERSARIAL (R2): MarkVisitedCollision — Foo(a)[1] + DOMAIN Foo(b)
# ============================================================================
mkdir -p "$W/sp/r2_mark_visited"
cat > "$W/sp/r2_mark_visited/R2MarkVisited.tla" << 'EOF'
---- MODULE R2MarkVisited ----
EXTENDS Integers
VARIABLE x
Id(p) == p
Init == x = 0
Next ==
  LET a == [i \in 1..2 |-> i]
      b == [p \in (1..3) \X (1..3) |-> 1 \div 0]
  IN /\ Id(a)[1] = 1
     /\ <<1, 1>> \in DOMAIN Id(b)
     /\ x' = x
====
EOF
cat > "$W/sp/r2_mark_visited/R2MarkVisited.cfg" << 'EOF'
INIT Init
NEXT Next
EOF
run_spec r2_mark_visited R2MarkVisited R2MarkVisited 0 "1 distinct states found"
assert_has_lazy r2_mark_visited
echo "ok   19_r2_mark_visited_collision (1 state, DOMAIN Id(b) stayed lazy)"

# ============================================================================
# 20. R2: Pure 0-level linear RECURSIVE keeps tl_mc + deep op DAG compiles fast
# ============================================================================
mkdir -p "$W/sp/r2_pure_linear_rec"
cat > "$W/sp/r2_pure_linear_rec/R2PureLinearRec.tla" << 'EOF'
---- MODULE R2PureLinearRec ----
EXTENDS Integers
RECURSIVE SumRange(_)
SumRange(n) == IF n <= 0 THEN 0 ELSE (n + n - n) + (n - n) + SumRange(n - 1)
VARIABLE x
Init == x \in 1..5
Next == x' = IF SumRange(10) = 55 THEN x ELSE 1
====
EOF
cat > "$W/sp/r2_pure_linear_rec/R2PureLinearRec.cfg" << 'EOF'
INIT Init
NEXT Next
EOF
run_spec r2_pure_linear_rec R2PureLinearRec R2PureLinearRec 0 "5 distinct states found"
if ! grep -q 'static __thread tl_mc _mc' "$LAST_MC"; then
  fail "r2_pure_linear_rec: pure 0-level linear RECURSIVE SumRange lost tl_mc!"
fi
echo "ok   20a_r2_pure_linear_rec_memo (pure 0-level linear rec KEPT tl_mc)"

mkdir -p "$W/sp/r2_dag"
cat > "$W/sp/r2_dag/R2Dag.tla" << 'EOF'
---- MODULE R2Dag ----
EXTENDS Integers
VARIABLE x
D0 == 1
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
Init == x = 0
Next == x' = [i \in 1..2 |-> IF i = 1 THEN 0 ELSE D22][1]
====
EOF
cat > "$W/sp/r2_dag/R2Dag.cfg" << 'EOF'
INIT Init
NEXT Next
EOF
timeout 20 bash -c "
  TLA_OUT='$W/o/r2_dag' '$T' '$W/sp/r2_dag' R2Dag R2Dag > '$W/r2_dag.log' 2>&1
" || fail "r2_dag: timed out or failed! log: $(cat "$W/r2_dag.log")"
grep -q "1 distinct states found" "$W/r2_dag.log" || fail "r2_dag: unexpected output: $(cat "$W/r2_dag.log")"
echo "ok   20b_r2_dag_no_blowup (22-level op DAG compiled & ran cleanly in <20s)"

# ============================================================================
# 21. ADVERSARIAL (R3): symsUnsafe across FormalParamNode & higher-order LAMBDA
# ============================================================================
mkdir -p "$W/sp/r3_prime_it"
cat > "$W/sp/r3_prime_it/R3PrimeIt.tla" << 'EOF'
---- MODULE R3PrimeIt ----
EXTENDS Integers
VARIABLE f
TypeOK == f \in [1..3 -> 0..1]
PrimeIt(e) == e'
Init == f = [x \in 1..3 |-> 0]
Next ==
  /\ f' = [i \in 1..2 |-> 0]
  /\ PrimeIt(LET h == [x \in 1..3 |-> IF x = 1 THEN 0 ELSE f[x]] IN h[1]) = 0
====
EOF
cat > "$W/sp/r3_prime_it/R3PrimeIt.cfg" << 'EOF'
INIT Init
NEXT Next
INVARIANT TypeOK
EOF
run_spec r3_prime_it R3PrimeIt R3PrimeIt 12 "Invariant TypeOK is violated"
assert_has_lazy r3_prime_it
echo "ok   21a_r3_prime_it (exit 12 blaming TypeOK, PrimeIt(e) == e' kept h lazy)"

mkdir -p "$W/sp/r3_apply_prime"
cat > "$W/sp/r3_apply_prime/R3ApplyPrime.tla" << 'EOF'
---- MODULE R3ApplyPrime ----
EXTENDS Integers
VARIABLE f
TypeOK == f \in [1..3 -> 0..1]
ApplyPrime(Op(_)) == (Op(0))'
Init == f = [x \in 1..3 |-> 0]
Next ==
  /\ f' = [i \in 1..2 |-> 0]
  /\ ApplyPrime(LAMBDA z : LET h == [x \in 1..3 |-> IF x = 1 THEN z ELSE f[x]] IN h[1]) = 0
====
EOF
cat > "$W/sp/r3_apply_prime/R3ApplyPrime.cfg" << 'EOF'
INIT Init
NEXT Next
INVARIANT TypeOK
EOF
run_spec r3_apply_prime R3ApplyPrime R3ApplyPrime 12 "Invariant TypeOK is violated"
assert_has_lazy r3_apply_prime
echo "ok   21b_r3_apply_prime (exit 12 blaming TypeOK, ApplyPrime(LAMBDA) kept h lazy)"

mkdir -p "$W/sp/r3_apply_lam_prime"
cat > "$W/sp/r3_apply_lam_prime/R3ApplyLamPrime.tla" << 'EOF'
---- MODULE R3ApplyLamPrime ----
EXTENDS Integers
VARIABLE f
TypeOK == f \in [1..3 -> 0..1]
Apply(Op(_)) == Op(LET h == [x \in 1..3 |-> IF x = 1 THEN 0 ELSE f[x]] IN h[1])
Init == f = [x \in 1..3 |-> 0]
Next ==
  /\ f' = [i \in 1..2 |-> 0]
  /\ Apply(LAMBDA z : z') = 0
====
EOF
cat > "$W/sp/r3_apply_lam_prime/R3ApplyLamPrime.cfg" << 'EOF'
INIT Init
NEXT Next
INVARIANT TypeOK
EOF
run_spec r3_apply_lam_prime R3ApplyLamPrime R3ApplyLamPrime 12 "Invariant TypeOK is violated"
echo "ok   21c_r3_apply_lam_prime (exit 12 blaming TypeOK, Apply(LAMBDA z : z') safe)"

mkdir -p "$W/sp/r3_apply_cfg_prime"
cat > "$W/sp/r3_apply_cfg_prime/R3ApplyCfgPrime.tla" << 'EOF'
---- MODULE R3ApplyCfgPrime ----
EXTENDS Integers
CONSTANT P(_)
VARIABLE f
TypeOK == f \in [1..3 -> 0..1]
PrimeIt(z) == z'
Apply(Op(_)) == Op(LET h == [x \in 1..3 |-> IF x = 1 THEN 0 ELSE f[x]] IN h[1])
Init == f = [x \in 1..3 |-> 0]
Next ==
  /\ f' = [i \in 1..2 |-> 0]
  /\ Apply(P) = 0
====
EOF
cat > "$W/sp/r3_apply_cfg_prime/R3ApplyCfgPrime.cfg" << 'EOF'
CONSTANT P <- PrimeIt
INIT Init
NEXT Next
INVARIANT TypeOK
EOF
run_spec r3_apply_cfg_prime R3ApplyCfgPrime R3ApplyCfgPrime 12 "Invariant TypeOK is violated"
assert_has_lazy r3_apply_cfg_prime
echo "ok   21d_r3_apply_cfg_prime (exit 12 blaming TypeOK, Apply(P <- PrimeIt) kept h lazy)"

# ============================================================================
# 22. ADVERSARIAL (R3): constIntervalProd respects .cfg overrides on Dom
# ============================================================================
mkdir -p "$W/sp/r3_cfg_dom_lzf"
cat > "$W/sp/r3_cfg_dom_lzf/R3CfgDomLzf.tla" << 'EOF'
---- MODULE R3CfgDomLzf ----
EXTENDS Integers
VARIABLE x
Dom == (1..2) \X (1..2)
AltDom == {<<1, 3>>, <<2, 1>>}
Init == x = 0
Next ==
  LET g == [<<a, b>> \in Dom |-> IF a = 1 THEN b ELSE 1 \div 0]
  IN x' = g[<<1, 3>>]
====
EOF
cat > "$W/sp/r3_cfg_dom_lzf/R3CfgDomLzf.cfg" << 'EOF'
CONSTANT Dom <- AltDom
INIT Init
NEXT Next
EOF
run_spec r3_cfg_dom_lzf R3CfgDomLzf R3CfgDomLzf 0 "2 distinct states found"
assert_has_lazy r3_cfg_dom_lzf
echo "ok   22a_r3_cfg_dom_lzf (2 states, .cfg Dom <- {<<1,3>>} accepted by lzf_a_*)"

mkdir -p "$W/sp/r3_cfg_dom_str"
cat > "$W/sp/r3_cfg_dom_str/R3CfgDomStr.tla" << 'EOF'
---- MODULE R3CfgDomStr ----
EXTENDS Integers
VARIABLE x
Dom == (1..2) \X (1..2)
AltDom == {<<"a", "b">>}
Init == x = 0
Next ==
  LET g == [<<a, b>> \in Dom |-> IF a = "a" THEN 0 ELSE a + 1]
  IN x' = g[<<"a", "b">>]
====
EOF
cat > "$W/sp/r3_cfg_dom_str/R3CfgDomStr.cfg" << 'EOF'
CONSTANT Dom <- AltDom
INIT Init
NEXT Next
EOF
run_spec r3_cfg_dom_str R3CfgDomStr R3CfgDomStr 0 "1 distinct states found"
echo "ok   22b_r3_cfg_dom_str (1 state, .cfg Dom <- {<<\"a\",\"b\">>} did not mis-type tuple)"

# ============================================================================
# 23. ADVERSARIAL (R3): deepForceOk normalizes SetEnumValue ({<<1>>, <<"a">>})
# ============================================================================
mkdir -p "$W/sp/r3_unnorm_set"
cat > "$W/sp/r3_unnorm_set/R3UnnormSet.tla" << 'EOF'
---- MODULE R3UnnormSet ----
EXTENDS Integers
VARIABLE x
F[i \in 1..2] == IF i = 1 THEN 0 ELSE {<<1>>, <<"a">>}
Init == x = 0
Next ==
  LET g == [i \in 1..2 |-> IF i = 1 THEN 0 ELSE {<<1>>, <<"a">>}]
  IN x' = g[1] + F[1]
====
EOF
cat > "$W/sp/r3_unnorm_set/R3UnnormSet.cfg" << 'EOF'
INIT Init
NEXT Next
EOF
run_spec r3_unnorm_set R3UnnormSet R3UnnormSet 0 "1 distinct states found"
assert_has_lazy r3_unnorm_set
echo "ok   23_r3_unnorm_set_enum (1 state, {<<1>>, <<\"a\">>} dead branch stayed lazy in fc & nrfs)"

# ============================================================================
# 24. ADVERSARIAL (R4): True .cfg value overrides (CONSTANT Dom = {} & chained)
# ============================================================================
mkdir -p "$W/sp/r4_cfg_dom_empty"
cat > "$W/sp/r4_cfg_dom_empty/R4CfgDomEmpty.tla" << 'EOF'
---- MODULE R4CfgDomEmpty ----
EXTENDS Integers
VARIABLE x
Dom == (1..2) \X (1..2)
Init == x = 0
Next ==
  LET g == [<<a, b>> \in Dom |-> IF a = 1 THEN x ELSE 1 \div 0]
  IN x' = g[<<1, 1>>]
====
EOF
cat > "$W/sp/r4_cfg_dom_empty/R4CfgDomEmpty.cfg" << 'EOF'
CONSTANT Dom = {}
INIT Init
NEXT Next
EOF
run_spec r4_cfg_dom_empty R4CfgDomEmpty R4CfgDomEmpty 75 "failed|domain|exit 75"
assert_has_lazy r4_cfg_dom_empty
echo "ok   24a_r4_cfg_dom_empty (exit 75 domain error, CONSTANT Dom = {} stayed lazy & not bypassed)"

mkdir -p "$W/sp/r4_cfg_dom_chained"
cat > "$W/sp/r4_cfg_dom_chained/R4CfgDomChained.tla" << 'EOF'
---- MODULE R4CfgDomChained ----
EXTENDS Integers
VARIABLE x
Dom == (1..2) \X (1..2)
AltDom == (1..2) \X (1..2)
Init == x = 0
Next ==
  LET g == [<<a, b>> \in Dom |-> IF a = 1 THEN x ELSE 1 \div 0]
  IN x' = g[<<1, 1>>]
====
EOF
cat > "$W/sp/r4_cfg_dom_chained/R4CfgDomChained.cfg" << 'EOF'
CONSTANT Dom <- AltDom
CONSTANT AltDom = {}
INIT Init
NEXT Next
EOF
run_spec r4_cfg_dom_chained R4CfgDomChained R4CfgDomChained 75 "failed|domain|exit 75"
assert_has_lazy r4_cfg_dom_chained
echo "ok   24b_r4_cfg_dom_chained_empty (exit 75 domain error, chained Dom <- AltDom = {} stayed lazy & not bypassed)"

# ============================================================================
# 25. ADVERSARIAL (R4): OpArgNode CONSTANT override, P(e'), Pass(Q), CONSTANT A <- Apply
# ============================================================================
mkdir -p "$W/sp/r4_apply_prime_cfg_op"
cat > "$W/sp/r4_apply_prime_cfg_op/R4ApplyPrimeCfgOp.tla" << 'EOF'
---- MODULE R4ApplyPrimeCfgOp ----
EXTENDS Integers
CONSTANT P(_)
VARIABLE f
TypeOK == f \in [1..3 -> 0..1]
MyOp(z) == LET h == [x \in 1..3 |-> IF x = 1 THEN z ELSE f[x]] IN h[1]
ApplyPrime(Op(_)) == (Op(0))'
Init == f = [x \in 1..3 |-> 0]
Next ==
  /\ f' = [i \in 1..2 |-> 0]
  /\ ApplyPrime(P) = 0
====
EOF
cat > "$W/sp/r4_apply_prime_cfg_op/R4ApplyPrimeCfgOp.cfg" << 'EOF'
CONSTANT P <- MyOp
INIT Init
NEXT Next
INVARIANT TypeOK
EOF
run_spec r4_apply_prime_cfg_op R4ApplyPrimeCfgOp R4ApplyPrimeCfgOp 12 "Invariant TypeOK is violated"
assert_has_lazy r4_apply_prime_cfg_op
echo "ok   25a_r4_apply_prime_cfg_op (exit 12 blaming TypeOK, ApplyPrime(P <- MyOp) kept h lazy)"

mkdir -p "$W/sp/r4_const_prime_it"
cat > "$W/sp/r4_const_prime_it/R4ConstPrimeIt.tla" << 'EOF'
---- MODULE R4ConstPrimeIt ----
EXTENDS Integers
CONSTANT P(_)
VARIABLE f
TypeOK == f \in [1..3 -> 0..1]
PrimeIt(e) == e'
Init == f = [x \in 1..3 |-> 0]
Next ==
  /\ f' = [i \in 1..2 |-> 0]
  /\ P([x \in 1..3 |-> IF x = 1 THEN 0 ELSE f[x]][1]) = 0
====
EOF
cat > "$W/sp/r4_const_prime_it/R4ConstPrimeIt.cfg" << 'EOF'
CONSTANT P <- PrimeIt
INIT Init
NEXT Next
INVARIANT TypeOK
EOF
run_spec r4_const_prime_it R4ConstPrimeIt R4ConstPrimeIt 12 "Invariant TypeOK is violated"
assert_has_lazy r4_const_prime_it
echo "ok   25b_r4_const_prime_it (exit 12 blaming TypeOK, P <- PrimeIt kept fcn lazy)"

mkdir -p "$W/sp/r4_pass_apply_prime"
cat > "$W/sp/r4_pass_apply_prime/R4PassApplyPrime.tla" << 'EOF'
---- MODULE R4PassApplyPrime ----
EXTENDS Integers
VARIABLE f
TypeOK == f \in [1..3 -> 0..1]
ApplyPrime(Op(_)) == (Op(0))'
Pass(Q(_)) == ApplyPrime(Q)
Init == f = [x \in 1..3 |-> 0]
Next ==
  /\ f' = [i \in 1..2 |-> 0]
  /\ Pass(LAMBDA z : LET h == [x \in 1..3 |-> IF x = 1 THEN z ELSE f[x]] IN h[1]) = 0
====
EOF
cat > "$W/sp/r4_pass_apply_prime/R4PassApplyPrime.cfg" << 'EOF'
INIT Init
NEXT Next
INVARIANT TypeOK
EOF
run_spec r4_pass_apply_prime R4PassApplyPrime R4PassApplyPrime 12 "Invariant TypeOK is violated"
assert_has_lazy r4_pass_apply_prime
echo "ok   25c_r4_pass_apply_prime (exit 12 blaming TypeOK, Pass(LAMBDA) via ApplyPrime kept h lazy)"

mkdir -p "$W/sp/r4_const_ho_apply"
cat > "$W/sp/r4_const_ho_apply/R4ConstHoApply.tla" << 'EOF'
---- MODULE R4ConstHoApply ----
EXTENDS Integers
VARIABLE x
A(Op(_)) == 0
Apply(Op(_)) == Op(0)[1]
Init == x = 0
Next == x' = A(LAMBDA z : [i \in 1..2 |-> IF i = 1 THEN z ELSE 1 \div 0])
====
EOF
cat > "$W/sp/r4_const_ho_apply/R4ConstHoApply.cfg" << 'EOF'
CONSTANT A <- Apply
INIT Init
NEXT Next
EOF
run_spec r4_const_ho_apply R4ConstHoApply R4ConstHoApply 0 "1 distinct states found"
assert_has_lazy r4_const_ho_apply
echo "ok   25d_r4_const_ho_apply (1 state, A(Op(_)) <- Apply kept LAMBDA fcn lazy)"

# ============================================================================
# 26. ADVERSARIAL (R4): deepForceOk must not materialize {SUBSET(1..100), SUBSET(1..101)}
# ============================================================================
mkdir -p "$W/sp/r4_huge_subset_enum"
cat > "$W/sp/r4_huge_subset_enum/R4HugeSubsetEnum.tla" << 'EOF'
---- MODULE R4HugeSubsetEnum ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = [i \in 1..2 |-> IF i = 1 THEN 0 ELSE {SUBSET (1..100), SUBSET (1..101)}][1]
====
EOF
cat > "$W/sp/r4_huge_subset_enum/R4HugeSubsetEnum.cfg" << 'EOF'
INIT Init
NEXT Next
EOF
timeout 15 bash -c "
  TLA_OUT='$W/o/r4_huge_subset_enum' '$T' '$W/sp/r4_huge_subset_enum' R4HugeSubsetEnum R4HugeSubsetEnum > '$W/r4_huge_subset_enum.log' 2>&1
" || fail "r4_huge_subset_enum: timed out or failed! log: $(cat "$W/r4_huge_subset_enum.log")"
grep -q "1 distinct states found" "$W/r4_huge_subset_enum.log" || fail "r4_huge_subset_enum: unexpected output: $(cat "$W/r4_huge_subset_enum.log")"
LAST_MC="$(out_dir "$W/o/r4_huge_subset_enum" R4HugeSubsetEnum)/model.c"
assert_has_lazy r4_huge_subset_enum
echo "ok   26_r4_huge_subset_enum (1 state in <15s, no OOM/hang in deepForceOk)"

# ============================================================================
# 27. ADVERSARIAL (R5): deepForceOk must not materialize huge nested FcnLambdaValue
# ============================================================================
mkdir -p "$W/sp/r5_huge_nested_fcn"
cat > "$W/sp/r5_huge_nested_fcn/R5HugeNestedFcn.tla" << 'EOF'
---- MODULE R5HugeNestedFcn ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = [i \in 1..2 |-> IF i = 1 THEN 0 ELSE [j \in 1..100000000 |-> j]][1]
====
EOF
cat > "$W/sp/r5_huge_nested_fcn/R5HugeNestedFcn.cfg" << 'EOF'
INIT Init
NEXT Next
EOF
timeout 15 bash -c "
  TLA_OUT='$W/o/r5_huge_nested_fcn' '$T' '$W/sp/r5_huge_nested_fcn' R5HugeNestedFcn R5HugeNestedFcn > '$W/r5_huge_nested_fcn.log' 2>&1
" || fail "r5_huge_nested_fcn: timed out or failed! log: $(cat "$W/r5_huge_nested_fcn.log")"
grep -q "1 distinct states found" "$W/r5_huge_nested_fcn.log" || fail "r5_huge_nested_fcn: unexpected output: $(cat "$W/r5_huge_nested_fcn.log")"
LAST_MC="$(out_dir "$W/o/r5_huge_nested_fcn" R5HugeNestedFcn)/model.c"
assert_has_lazy r5_huge_nested_fcn
echo "ok   27_r5_huge_nested_fcn (1 state in <15s, no OOM/hang on nested 10^8 FcnLambdaValue)"

# ============================================================================
# 28. ADVERSARIAL (R6): PRINT_OPS def overridden by lazy fcn, huge const/SelectSeq,
#     and CONSTANT C <- AltDom + AltDom = {} where AltDom == {x}
# ============================================================================
mkdir -p "$W/sp/r6_print_override"
cat > "$W/sp/r6_print_override/R6PrintOverride.tla" << 'EOF'
---- MODULE R6PrintOverride ----
EXTENDS Integers, TLC
VARIABLE x
F == PrintT("dead_r6_print") /\ TRUE
G == [i \in 1..2 |-> IF i = 1 THEN 0 ELSE 1 \div 0]
Init == x = 0
Next == x' = F[1]
====
EOF
cat > "$W/sp/r6_print_override/R6PrintOverride.cfg" << 'EOF'
CONSTANT F <- G
INIT Init
NEXT Next
EOF
TLA_OUT="$W/o/r6_print_override" "$T" "$W/sp/r6_print_override" R6PrintOverride R6PrintOverride > "$W/r6_print_override.log" 2>&1 \
  || fail "r6_print_override failed: $(cat "$W/r6_print_override.log")"
grep -q "1 distinct states found" "$W/r6_print_override.log" || fail "r6_print_override: unexpected output: $(cat "$W/r6_print_override.log")"
if grep -q "dead_r6_print" "$W/r6_print_override.log"; then
  fail "r6_print_override: dead PrintT body was evaluated despite CONSTANT F <- G!"
fi
LAST_MC="$(out_dir "$W/o/r6_print_override" R6PrintOverride)/model.c"
assert_has_lazy r6_print_override
echo "ok   28a_r6_print_override (1 state, CONSTANT F <- G skipped PrintT and kept G lazy)"

mkdir -p "$W/sp/r6_huge_const_selectseq"
cat > "$W/sp/r6_huge_const_selectseq/R6HugeConstSelectSeq.tla" << 'EOF'
---- MODULE R6HugeConstSelectSeq ----
EXTENDS Integers, Sequences
CONSTANT Huge(_)
VARIABLE x
Impl(z) == {j \in 1..100000000 : j > z} = {}
Init == x = 0
Next ==
  LET g1 == [i \in 1..2 |-> IF i = 1 THEN 0 ELSE IF Huge(i) THEN 1 ELSE 2]
      g2 == [i \in 1..2 |-> IF i = 1 THEN 0 ELSE Len(SelectSeq(<<1>>, LAMBDA y : {j \in 1..100000000 : j > y} = {}))]
  IN x' = g1[1] + g2[1]
====
EOF
cat > "$W/sp/r6_huge_const_selectseq/R6HugeConstSelectSeq.cfg" << 'EOF'
CONSTANT Huge <- Impl
INIT Init
NEXT Next
EOF
timeout 15 bash -c "
  TLA_OUT='$W/o/r6_huge_const_selectseq' '$T' '$W/sp/r6_huge_const_selectseq' R6HugeConstSelectSeq R6HugeConstSelectSeq > '$W/r6_huge_const_selectseq.log' 2>&1
" || fail "r6_huge_const_selectseq: timed out or failed! log: $(cat "$W/r6_huge_const_selectseq.log")"
grep -q "1 distinct states found" "$W/r6_huge_const_selectseq.log" || fail "r6_huge_const_selectseq: unexpected output: $(cat "$W/r6_huge_const_selectseq.log")"
LAST_MC="$(out_dir "$W/o/r6_huge_const_selectseq" R6HugeConstSelectSeq)/model.c"
assert_has_lazy r6_huge_const_selectseq
echo "ok   28b_r6_huge_const_selectseq (1 state in <15s, Huge<-Impl & SelectSeq LAMBDA stayed lazy)"

mkdir -p "$W/sp/r6_const_chain_state"
cat > "$W/sp/r6_const_chain_state/R6ConstChainState.tla" << 'EOF'
---- MODULE R6ConstChainState ----
EXTENDS Integers
CONSTANT C
VARIABLE x
AltDom == {x}
Init == x = 0
Next == x' = IF C = {} THEN 0 ELSE 1
====
EOF
cat > "$W/sp/r6_const_chain_state/R6ConstChainState.cfg" << 'EOF'
CONSTANT C <- AltDom
CONSTANT AltDom = {}
INIT Init
NEXT Next
EOF
run_spec r6_const_chain_state R6ConstChainState R6ConstChainState 0 "1 distinct states found"
echo "ok   28c_r6_const_chain_state (1 state, CONSTANT C <- AltDom + AltDom = {} ignored AltDom == {x})"

# ============================================================================
# 29. ADVERSARIAL (R7/R8): dead-key constant bypasses must stay lazy (no hang)
# ============================================================================
mkdir -p "$W/sp/r7_const_bypasses"
cat > "$W/sp/r7_const_bypasses/R7ConstBypasses.tla" << 'EOF'
---- MODULE R7ConstBypasses ----
EXTENDS Integers, TLC
VARIABLE x
D(a) == <<a, a, a, a, a, a, a, a, a, a>>
Init == x = 0
Next ==
  LET g1 == [i \in 1..2 |-> IF i = 1 THEN 0 ELSE IF (1..100000000) = {1} THEN 1 ELSE 2]
      g2 == [i \in 1..2 |-> IF i = 1 THEN 0 ELSE IF \A a, b, c \in 1..4096 : a + b + c >= 0 THEN 1 ELSE 2]
      g3 == [i \in 1..2 |-> IF i = 1 THEN 0 ELSE IF Permutations(1..12) = {} THEN 1 ELSE 2]
      g4 == [i \in (1..1000000000) \ {5} |-> IF i = 1 THEN 0 ELSE 1 \div 0]
      g5 == [i \in 1..2 |-> IF i = 1 THEN 0 ELSE IF D(D(D(D(D(D(D(D(D(D(1)))))))))) = <<>> THEN 1 ELSE 2]
      g6 == [i \in 1..2 |-> IF i = 1 THEN 0 ELSE IF [[[[[[[[[[<<1>> EXCEPT ![1] = <<@, @, @, @>>] EXCEPT ![1] = <<@, @, @, @>>] EXCEPT ![1] = <<@, @, @, @>>] EXCEPT ![1] = <<@, @, @, @>>] EXCEPT ![1] = <<@, @, @, @>>] EXCEPT ![1] = <<@, @, @, @>>] EXCEPT ![1] = <<@, @, @, @>>] EXCEPT ![1] = <<@, @, @, @>>] EXCEPT ![1] = <<@, @, @, @>>] EXCEPT ![1] = <<@, @, @, @>>] = <<>> THEN 1 ELSE 2]
      g7 == [i \in (IF (\A a, b, c \in 1..4096 : a + b + c >= 0) THEN {1} ELSE {1, 2}) |-> IF i = 1 THEN 0 ELSE 1 \div 0]
  IN x' = g1[1] + g2[1] + g3[1] + (IF x = 1 THEN g4[1] ELSE 0) + g5[1] + g6[1] + (IF x = 1 THEN g7[1] ELSE 0)
====
EOF
cat > "$W/sp/r7_const_bypasses/R7ConstBypasses.cfg" << 'EOF'
INIT Init
NEXT Next
EOF
timeout 15 bash -c "
  TLA_OUT='$W/o/r7_const_bypasses' '$T' '$W/sp/r7_const_bypasses' R7ConstBypasses R7ConstBypasses > '$W/r7_const_bypasses.log' 2>&1
" || fail "r7_const_bypasses: timed out or failed! log: $(cat "$W/r7_const_bypasses.log")"
grep -q "1 distinct states found" "$W/r7_const_bypasses.log" || fail "r7_const_bypasses: unexpected output: $(cat "$W/r7_const_bypasses.log")"
LAST_MC="$(out_dir "$W/o/r7_const_bypasses" R7ConstBypasses)/model.c"
assert_has_lazy r7_const_bypasses
lzf_cnt=$(grep -c '^static .* lzf_a_' "$LAST_MC" || true)
if [ "$lzf_cnt" -lt 7 ]; then
  fail "r7_const_bypasses: expected all 7 huge/expensive fcns to stay lazy, got $lzf_cnt lzf_a_"
fi
echo "ok   29_r7_const_expr_cheap_bypasses (1 state in <15s, all 7 bypasses stayed lazy)"

# ============================================================================
# 30. ZERO-MODE: pure RECURSIVE level-0 constant table cached on demand (lzf_cc)
# ============================================================================
mkdir -p "$W/sp/zm_cd_rec"
cat > "$W/sp/zm_cd_rec/ZmCdRec.tla" << 'EOF'
---- MODULE ZmCdRec ----
EXTENDS Integers
RECURSIVE Fact(_)
Fact(n) == IF n <= 1 THEN 1 ELSE n * Fact(n - 1)
Tbl == [i \in 0..6 |-> Fact(i)]
VARIABLE x
Init == x = 0
Next == x' = IF x < 6 THEN x + 1 ELSE 0
Inv == Tbl[x] >= 1 /\ Tbl[6] = 720
====
EOF
cat > "$W/sp/zm_cd_rec/ZmCdRec.cfg" << 'EOF'
INIT Init
NEXT Next
INVARIANT Inv
EOF
run_spec zm_cd_rec ZmCdRec ZmCdRec 0 "7 distinct states found"
assert_no_lazy zm_cd_rec
grep -q 'cd_Tbl_' "$LAST_MC" || fail "zm_cd_rec: expected cd_Tbl_ for pure RECURSIVE constant Tbl"
echo "ok   30_zm_cd_recursive_ondemand (7 states, pure RECURSIVE constant table cached on demand)"

# ============================================================================
# 31. ZERO-MODE: tl_cd_init infinite/dead-err/nested/concurrent safety + live error
# ============================================================================
mkdir -p "$W/sp/zm_cd_edge"
cat > "$W/sp/zm_cd_edge/ZmCdEdge.tla" << 'EOF'
---- MODULE ZmCdEdge ----
EXTENDS Integers
InfF == [k \in Nat |-> k + 1]
PartF == [k \in 1..4 |-> IF k <= 2 THEN k * 10 ELSE 1 \div 0]
ErrC == 1 \div 0
NestPart == [k \in 1..3 |-> IF k = 1 THEN PartF[1] ELSE ErrC]
VARIABLE x
Init == x \in 1..2
Next == x' = 3 - x
Inv == InfF[x] = x + 1 /\ PartF[x] = x * 10 /\ NestPart[1] = 10
====
EOF
cat > "$W/sp/zm_cd_edge/ZmCdEdge.cfg" << 'EOF'
INIT Init
NEXT Next
INVARIANT Inv
EOF
TLAC_THREADS=4 run_spec zm_cd_edge ZmCdEdge ZmCdEdge 0 "2 distinct states found"
assert_has_lazy zm_cd_edge
out_zm31_al=$(TLA_OUT="$W/o/zm_cd_edge_al" TLAC_NO_SHARD=1 TLAC_ASSERT_LAZY=1 TLAC_THREADS=4 "$T" "$W/sp/zm_cd_edge" ZmCdEdge ZmCdEdge 60 2>&1)
printf '%s\n' "$out_zm31_al" | grep -q "2 distinct states found" || fail "zm_cd_edge ASSERT_LAZY failed: $out_zm31_al"
echo "ok   31a_zm_cd_init_edges (2 states, 4t, infinite/partial/nested-err constants + ASSERT_LAZY clean)"

mkdir -p "$W/sp/zm_cd_err"
cat > "$W/sp/zm_cd_err/ZmCdErr.tla" << 'EOF'
---- MODULE ZmCdErr ----
EXTENDS Integers
ErrB == 1 \div 0
ErrA == ErrB + 1
VARIABLE x
Init == x = 0
Next == x' = ErrA
====
EOF
cat > "$W/sp/zm_cd_err/ZmCdErr.cfg" << 'EOF'
INIT Init
NEXT Next
EOF
run_spec zm_cd_err ZmCdErr ZmCdErr 255 "Error:.*\\\\div is 0"
echo "ok   31b_zm_cd_init_nested_err (nested failing constant fails exit 255 cleanly)"

# ============================================================================
# 32. ZERO-MODE: L_PROD domain parity under repeated lzf_ac lookups
#     ("a" \in DOMAIN F is FALSE for L_PROD; 1 \in DOMAIN F throws exit 75)
# ============================================================================
mkdir -p "$W/sp/zm_prom_prod"
cat > "$W/sp/zm_prom_prod/ZmPromProd.tla" << 'EOF'
---- MODULE ZmPromProd ----
EXTENDS Integers
VARIABLE x
F == [p \in (1..2) \X (1..2) |-> p[1] + p[2] + x]
Init == x \in 0..2
Next ==
  /\ F[<<1, 1>>] + F[<<1, 2>>] + F[<<2, 1>>] + F[<<2, 2>>] +
     F[<<1, 1>>] + F[<<1, 2>>] + F[<<2, 1>>] + F[<<2, 2>>] >= 0
  /\ <<1, 1>> \in DOMAIN F
  /\ ~(<<1, 3>> \in DOMAIN F)
  /\ ~(<<0, "a">> \in DOMAIN F)
  /\ ~(<<1, 2, 3>> \in DOMAIN F)
  /\ DOMAIN F = (1..2) \X (1..2)
  /\ x' = (x + 1) % 3
====
EOF
cat > "$W/sp/zm_prom_prod/ZmPromProd.cfg" << 'EOF'
INIT Init
NEXT Next
EOF
run_spec zm_prom_prod ZmPromProd ZmPromProd 0 "3 distinct states found"
out_zm32_al=$(TLA_OUT="$W/o/zm_prom_prod_al" TLAC_NO_SHARD=1 TLAC_ASSERT_LAZY=1 "$T" "$W/sp/zm_prom_prod" ZmPromProd ZmPromProd 60 2>&1)
printf '%s\n' "$out_zm32_al" | grep -q "3 distinct states found" || fail "zm_prom_prod ASSERT_LAZY failed: $out_zm32_al"
echo "ok   32a_zm_lprod_domain_parity (3 states, L_PROD DOMAIN membership exact including \"a\" \\in DOMAIN F)"

mkdir -p "$W/sp/zm_prom_prod_err"
cat > "$W/sp/zm_prom_prod_err/ZmPromProdErr.tla" << 'EOF'
---- MODULE ZmPromProdErr ----
EXTENDS Integers
VARIABLE x
F == [p \in (1..2) \X (1..2) |-> p[1] + p[2] + x]
Init == x = 0
Next == ~(1 \in DOMAIN F) /\ x' = x
====
EOF
cat > "$W/sp/zm_prom_prod_err/ZmPromProdErr.cfg" << 'EOF'
INIT Init
NEXT Next
EOF
run_spec zm_prom_prod_err ZmPromProdErr ZmPromProdErr 75 "Error:"
echo "ok   32b_zm_lprod_domain_int_err (1 \\in DOMAIN F fails exit 75 matching TLC)"

# ============================================================================
# 33. ZERO-MODE: mayCarryFcnCtor + tl_force_kl fast path vs lazy preservation
# ============================================================================
mkdir -p "$W/sp/zm_maycarry"
cat > "$W/sp/zm_maycarry/ZmMayCarry.tla" << 'EOF'
---- MODULE ZmMayCarry ----
EXTENDS Integers, Sequences
VARIABLE s
Norm(seq) == IF Len(seq) > 0 THEN seq ELSE <<0>>
Get1(f) == f[1]
Init == s = <<1, 2>>
Next ==
  /\ Get1(Norm(s)) = s[1]
  /\ Get1([i \in 1..2 |-> IF i = 1 THEN 1 ELSE 1 \div 0]) = 1
  /\ s' = <<3 - s[1], s[2]>>
====
EOF
cat > "$W/sp/zm_maycarry/ZmMayCarry.cfg" << 'EOF'
INIT Init
NEXT Next
EOF
run_spec zm_maycarry ZmMayCarry ZmMayCarry 0 "2 distinct states found"
assert_has_lazy zm_maycarry
grep -q 'tl_force_kl(' "$LAST_MC" || fail "zm_maycarry: expected tl_force_kl on bare thunk lookup"
echo "ok   33_zm_maycarry_and_tl_force_kl (2 states, tl_force_kl emitted & lazy fcn preserved)"

# ============================================================================
# 34. ZERO-MODE: hasLetIn through CONSTANT override & LAMBDA in Next guard
# ============================================================================
mkdir -p "$W/sp/zm_haslet"
cat > "$W/sp/zm_haslet/ZmHasLet.tla" << 'EOF'
---- MODULE ZmHasLet ----
EXTENDS Integers
CONSTANT G(_)
VARIABLES x, y
LetGuard(z) == LET v == z IN v = 1
Apply(Op(_)) == Op(0)
Init == x = 0 /\ y = 0
Next ==
  \/ (x = 0 /\ x' = 1 /\ G(x') /\ Apply(LAMBDA z : LET w == x' IN w = 1 + z) /\ y' = 1)
  \/ (x = 1 /\ x' = 0 /\ y' = 0)
Inv == y = x
====
EOF
cat > "$W/sp/zm_haslet/ZmHasLet.cfg" << 'EOF'
CONSTANT G <- LetGuard
INIT Init
NEXT Next
INVARIANT Inv
EOF
run_spec zm_haslet ZmHasLet ZmHasLet 0 "2 distinct states found"
echo "ok   34_zm_hasletin_override_lambda (2 states, LET in CONSTANT override & LAMBDA guard safe)"

# ============================================================================
# 35. R1 CRITICAL (G1-1): tl_release_slow(0) must NOT clear tl_any_lazy while
#     tl_ep_pin_lz-pinned lazy values remain live in TA_PIN_BASE
# ============================================================================
mkdir -p "$W/sp/r1_ep_pin_lazy"
cat > "$W/sp/r1_ep_pin_lazy/EpPinAnyLazy.tla" << 'EOF'
---- MODULE EpPinAnyLazy ----
EXTENDS Integers
VARIABLES x, y
F == [i \in 1..2 |-> IF x + y = 0 /\ i = 1 THEN 1 ELSE 1 \div 0]
Init == x = 0 /\ y = 0
Next ==
  /\ (\E j \in 1..1 : F[j] = 1)
  /\ F[IF \E k \in 1..2 : {k, k + 1} = {1, 2} THEN 1 ELSE 2] = 1
  /\ x' = x /\ y' = y
====
EOF
cat > "$W/sp/r1_ep_pin_lazy/EpPinAnyLazy.cfg" << 'EOF'
INIT Init
NEXT Next
EOF
run_spec r1_ep_pin_lazy EpPinAnyLazy EpPinAnyLazy 0 "1 distinct states found"
out_r1_35=$(TLA_OUT="$W/o/r1_ep_pin_lazy_al" TLAC_NO_SHARD=1 TLAC_ASSERT_LAZY=1 "$T" "$W/sp/r1_ep_pin_lazy" EpPinAnyLazy EpPinAnyLazy 60 2>&1)
printf '%s\n' "$out_r1_35" | grep -q "1 distinct states found" || fail "r1_ep_pin_lazy ASSERT_LAZY failed: $out_r1_35"
echo "ok   35_r1_ep_pin_any_lazy (1 state, tl_pin_lazy survives TL_REL0(0) + ASSERT_LAZY clean)"

# ============================================================================
# 36. R1 HIGH (G1-2): constIntVal chained .cfg override N <- Foo + Foo = 2
# ============================================================================
mkdir -p "$W/sp/r1_cfg_chain_int"
cat > "$W/sp/r1_cfg_chain_int/CfgChainInt.tla" << 'EOF'
---- MODULE CfgChainInt ----
EXTENDS Integers
CONSTANT N
Foo == 1
VARIABLE x
Init == x = 1
Next ==
  LET f == [i \in 1..N |-> IF i <= 2 THEN i ELSE 1 \div 0]
  IN x' = f[2]
====
EOF
cat > "$W/sp/r1_cfg_chain_int/CfgChainInt.cfg" << 'EOF'
CONSTANT N <- Foo
CONSTANT Foo = 2
INIT Init
NEXT Next
EOF
run_spec r1_cfg_chain_int CfgChainInt CfgChainInt 0 "2 distinct states found"
echo "ok   36_r1_const_int_chained_cfg (2 states, CONSTANT N <- Foo + Foo = 2 respected)"

# ============================================================================
# 37. R1 HIGH (G1-3): non-LAMBDA OpArgNode + higher-order LAMBDA inside inlineCall
# ============================================================================
mkdir -p "$W/sp/r1_named_oparg"
cat > "$W/sp/r1_named_oparg/NamedLetCapForce.tla" << 'EOF'
---- MODULE NamedLetCapForce ----
EXTENDS Integers
VARIABLE x
Apply(Op(_)) == Op(1)
Wrap(f) ==
  LET G(j) == [k \in SUBSET {1} |-> IF j = 0 THEN f[1] ELSE 1]
  IN Apply(G) = [k \in SUBSET {1} |-> 1]
Init == x = 0
Next == Wrap(1 \div 0) /\ x' = x
====
EOF
cat > "$W/sp/r1_named_oparg/NamedLetCapForce.cfg" << 'EOF'
INIT Init
NEXT Next
EOF
run_spec r1_named_oparg NamedLetCapForce NamedLetCapForce 0 "1 distinct states found"
echo "ok   37a_r1_named_let_oparg_cap (1 state, non-LAMBDA OpArgNode kept Wrap(1\\div 0) lazy)"

mkdir -p "$W/sp/r1_ho_inline"
cat > "$W/sp/r1_ho_inline/HoInlineCapForce.tla" << 'EOF'
---- MODULE HoInlineCapForce ----
EXTENDS Integers
VARIABLE x
Apply(Op(_)) == Op(1)
Wrap(f, H(_)) ==
  H(Apply(LAMBDA j : [k \in SUBSET {1} |-> IF j = 0 THEN f[1] ELSE 1]))
Init == x = 0
Next ==
  /\ Wrap(1 \div 0, LAMBDA g : g = [k \in SUBSET {1} |-> 1])
  /\ x' = x
====
EOF
cat > "$W/sp/r1_ho_inline/HoInlineCapForce.cfg" << 'EOF'
INIT Init
NEXT Next
EOF
run_spec r1_ho_inline HoInlineCapForce HoInlineCapForce 0 "1 distinct states found"
echo "ok   37b_r1_ho_inline_oparg_cap (1 state, hasFcnCtor handles OpArgNode in inlineCall)"

# ============================================================================
# 38. R1 HIGH (G1-5): tvEq + set_mem_cup sequencing under -Werror=unsequenced
# ============================================================================
mkdir -p "$W/sp/r1_tveq_unseq"
cat > "$W/sp/r1_tveq_unseq/TvEqUnseq.tla" << 'EOF'
---- MODULE TvEqUnseq ----
EXTENDS Integers
VARIABLE x
F == [i \in 1..2 |-> IF i = 1 THEN x ELSE 1 \div 0]
G == [i \in 1..2 |-> IF i = 1 THEN x ELSE 1 \div 0]
S1 == [i \in 1..2 |-> IF i = 1 THEN {x} ELSE 1 \div 0]
S2 == [i \in 1..2 |-> IF i = 1 THEN {1 - x} ELSE 1 \div 0]
TypeOK == x \in 0..1
Init == x = 0
Next ==
  /\ F[1] = G[1]
  /\ x \in (S1[1] \cup S2[1])
  /\ x' = 1 - x
====
EOF
cat > "$W/sp/r1_tveq_unseq/TvEqUnseq.cfg" << 'EOF'
INIT Init
NEXT Next
INVARIANT TypeOK
EOF
run_spec r1_tveq_unseq TvEqUnseq TvEqUnseq 0 "2 distinct states found"
clang -O1 -std=gnu11 -Wall -Wextra -Werror=unsequenced -Wno-unused-parameter -Wno-unused-variable -I "$R/rt" -c "$LAST_MC" -o "$W/r1_tveq.o" \
  || fail "r1_tveq_unseq: clang -Werror=unsequenced failed!"
gcc -O1 -std=gnu11 -Wall -Wextra -Werror=sequence-point -Wno-unused-parameter -Wno-unused-variable -I "$R/rt" -c "$LAST_MC" -o "$W/r1_tveq_g.o" \
  || fail "r1_tveq_unseq: gcc -Werror=sequence-point failed!"
echo "ok   38_r1_tveq_set_mem_cup_unseq (2 states, 0 clang -Werror=unsequenced / gcc -Werror=sequence-point)"

# ============================================================================
# 39. R2 CRITICAL (#1): symInFcnCtor through LET-bound alias & nested LET-fn
# ============================================================================
mkdir -p "$W/sp/r2_let_alias"
cat > "$W/sp/r2_let_alias/LetAliasParam.tla" << 'EOF'
---- MODULE LetAliasParam ----
EXTENDS Integers
VARIABLE x
Op(a) ==
  LET b == a
      c == b
  IN [k \in 1..2 |-> IF k = 1 THEN 1 ELSE c]
OpFn(a) ==
  LET b == a
      F(w) == b + w
  IN [k \in 1..2 |-> IF k = 1 THEN 1 ELSE F(k)]
Init == x = 0
Next ==
  /\ Op(1 \div 0)[1] = 1
  /\ OpFn(1 \div 0)[1] = 1
  /\ x' = x
====
EOF
cat > "$W/sp/r2_let_alias/LetAliasParam.cfg" << 'EOF'
INIT Init
NEXT Next
EOF
run_spec r2_let_alias LetAliasParam LetAliasParam 0 "1 distinct states found"
echo "ok   39_r2_let_alias_param (1 state, LET alias + LET-fn kept Op(1\\div 0) lazy)"

# ============================================================================
# 40. R2 CRITICAL (#2): hasFcnCtor on FormalParamNode HO call & INSTANCE WITH
# ============================================================================
mkdir -p "$W/sp/r2_ho_oparg"
cat > "$W/sp/r2_ho_oparg/HoOpArg.tla" << 'EOF'
---- MODULE HoOpArg ----
EXTENDS Integers
VARIABLE x
Apply(Op(_), v) == Op(v)
Wrap(Op(_), v) ==
  LET Inner(w) == Op(w)
  IN Apply(Inner, v)
Mk(v) == [k \in 1..2 |-> IF k = 1 THEN 1 ELSE v]
Init == x = 0
Next == Wrap(Mk, 1 \div 0)[1] = 1 /\ x' = x
====
EOF
cat > "$W/sp/r2_ho_oparg/HoOpArg.cfg" << 'EOF'
INIT Init
NEXT Next
EOF
run_spec r2_ho_oparg HoOpArg HoOpArg 0 "1 distinct states found"
echo "ok   40_r2_ho_formal_param_oparg (1 state, FormalParamNode HO call kept 1\\div 0 lazy)"

# ============================================================================
# 41. TLC-exact DOMAIN/rec_get semantics: DOMAIN before f[1] fails, after f[1] passes
# ============================================================================
mkdir -p "$W/sp/r2_dom_rs_lazy"
cat > "$W/sp/r2_dom_rs_lazy/DomRsLazy.tla" << 'EOF'
---- MODULE DomRsLazy ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next ==
  /\ x' = x
  /\ LET f == [k \in 1..2 |-> IF k = 1 THEN 1 ELSE 1 \div 0]
     IN f[1] = 1 /\ 1 \in DOMAIN f /\ (\E k \in DOMAIN f : k = 1)
====
EOF
cat > "$W/sp/r2_dom_rs_lazy/DomRsLazy.cfg" << 'EOF'
INIT Init
NEXT Next
EOF
run_spec r2_dom_rs_lazy DomRsLazy DomRsLazy 0 "1 distinct states found"
echo "ok   41_r2_domain_after_fa (1 state, f[1] caches lazy fcn so subsequent DOMAIN f succeeds)"

# ============================================================================
# 42. R2 HIGH (#4): symUnderFa through Head/Tail/SubSeq/Append/.a & chained LET
# ============================================================================
mkdir -p "$W/sp/r2_ufa_std"
cat > "$W/sp/r2_ufa_std/UfaStd.tla" << 'EOF'
---- MODULE UfaStd ----
EXTENDS Integers, Sequences
VARIABLE x
OpHead(f) == Head(<<f>>)[1]
OpTail(f) == Tail(<<0, f>>)[1][1]
OpSub(f) == SubSeq(<<f, 0>>, 1, 1)[1][1]
OpApp(f) == Append(<<>>, f)[1][1]
OpRs(r) == r.a[1]
Init == x = 0
Next ==
  /\ OpHead([k \in 1..2 |-> IF k = 1 THEN 1 ELSE 1 \div 0]) = 1
  /\ OpTail([k \in 1..2 |-> IF k = 1 THEN 1 ELSE 1 \div 0]) = 1
  /\ OpSub([k \in 1..2 |-> IF k = 1 THEN 1 ELSE 1 \div 0]) = 1
  /\ OpApp([k \in 1..2 |-> IF k = 1 THEN 1 ELSE 1 \div 0]) = 1
  /\ OpRs([a |-> [k \in 1..2 |-> IF k = 1 THEN 1 ELSE 1 \div 0]]) = 1
  /\ LET f == [k \in 1..2 |-> IF k = 1 THEN 1 ELSE 1 \div 0]
         v == f[1]
     IN v = 1
  /\ x' = x
====
EOF
cat > "$W/sp/r2_ufa_std/UfaStd.cfg" << 'EOF'
INIT Init
NEXT Next
EOF
run_spec r2_ufa_std UfaStd UfaStd 0 "1 distinct states found"
echo "ok   42_r2_symunderfa_std_and_let (1 state, Head/Tail/SubSeq/Append/.a[1] + chained LET lazy)"

# ============================================================================
# 43. R2 HIGH (#5): C11 sequencing in closed-INSTANCE evApplDef, fcn_apply2, constDef
# ============================================================================
mkdir -p "$W/sp/r2_unseq2"
cat > "$W/sp/r2_unseq2/R2Sub.tla" << 'EOF'
---- MODULE R2Sub ----
EXTENDS Integers
CONSTANT K
Add2(a, b) == a + b + K
====
EOF
cat > "$W/sp/r2_unseq2/R2Unseq2.tla" << 'EOF'
---- MODULE R2Unseq2 ----
EXTENDS Integers
VARIABLE x
S == INSTANCE R2Sub WITH K <- 1
CF == [i \in 1..2 |-> i]
CG == [i \in 1..2 |-> i]
Init == x = 0
Next ==
  /\ S!Add2([i \in 1..2 |-> IF i = 1 THEN x ELSE 1 \div 0][1],
            [j \in 1..2 |-> IF j = 1 THEN x ELSE 1 \div 0][1]) >= 1
  /\ LET tbl == [p \in (1..2) \X (1..2) |-> p[1] + p[2]]
     IN tbl[<<[i \in 1..2 |-> IF i = 1 THEN 1 ELSE 1 \div 0][1],
              [j \in 1..2 |-> IF j = 1 THEN 2 ELSE 1 \div 0][1]>>] = 3
  /\ [k \in 1..2 |-> CF = CG][1]
  /\ x' = x
====
EOF
cat > "$W/sp/r2_unseq2/R2Unseq2.cfg" << 'EOF'
INIT Init
NEXT Next
EOF
run_spec r2_unseq2 R2Unseq2 R2Unseq2 0 "1 distinct states found"
clang -O1 -std=gnu11 -Wall -Wextra -Werror=unsequenced -Wno-unused-parameter -Wno-unused-variable -I "$R/rt" -c "$LAST_MC" -o "$W/r2_unseq2.o" \
  || fail "r2_unseq2: clang -Werror=unsequenced failed!"
gcc -O1 -std=gnu11 -Wall -Wextra -Werror=sequence-point -Wno-unused-parameter -Wno-unused-variable -I "$R/rt" -c "$LAST_MC" -o "$W/r2_unseq2_g.o" \
  || fail "r2_unseq2: gcc -Werror=sequence-point failed!"
echo "ok   43_r2_unseq_closed_inst_apply2_const (1 state, 0 clang -Werror=unsequenced / gcc -Werror=sequence-point)"

# ============================================================================
# 44. R2 HIGH (#6): deep CONSTANT/op override chain must not bake stale bounds
# ============================================================================
mkdir -p "$W/sp/r2_9hop_cfg"
cat > "$W/sp/r2_9hop_cfg/NineHop.tla" << 'EOF'
---- MODULE NineHop ----
EXTENDS Integers
CONSTANT C0
RealDom == 1..2
C8 == 1..10
C7 == C8
C6 == C7
C5 == C6
C4 == C5
C3 == C4
C2 == C3
C1 == C2
VARIABLE x
Init == x = 0
Next ==
  LET f == [i \in C0 |-> i]
  IN x' = f[5]
====
EOF
cat > "$W/sp/r2_9hop_cfg/NineHop.cfg" << 'EOF'
CONSTANT C0 <- C1
CONSTANT C8 <- RealDom
INIT Init
NEXT Next
EOF
run_spec r2_9hop_cfg NineHop NineHop 75 "Error:"
echo "ok   44_r2_9hop_cfg_override (exit 75 domain error, deep override chain did not bake stale C8=1..10)"

# ============================================================================
# 45. R3 HIGH (#1): C11 sequencing in typed set/bool/arith/in emitters (TlacTypes)
# ============================================================================
mkdir -p "$W/sp/r3_tv_unseq"
cat > "$W/sp/r3_tv_unseq/ReproTvUnseq.tla" << 'EOF'
---- MODULE ReproTvUnseq ----
EXTENDS Integers
VARIABLE s
C(v) == CHOOSE y \in {1, 2} : [k \in 1..2 |-> IF k = 1 THEN y = v ELSE 1 \div 0][1]
Init == s \in SUBSET {1, 2}
Next ==
  /\ ({C(1), C(2)} = s \/ TRUE)
  /\ (((s \cup {C(1)}) \cap (s \cup {C(2)})) = s \/ TRUE)
  /\ (((s \cup {C(1)}) \cup {C(2)}) = s \/ TRUE)
  /\ (({C(1)} \subseteq {C(2)}) = TRUE \/ TRUE)
  /\ (((C(1) = 1) <=> (C(2) = 1)) = TRUE \/ TRUE)
  /\ (C(1) + C(2) = 3)
  /\ (C(1) < C(2))
  /\ s' = s
====
EOF
cat > "$W/sp/r3_tv_unseq/ReproTvUnseq.cfg" << 'EOF'
INIT Init
NEXT Next
EOF
run_spec r3_tv_unseq ReproTvUnseq ReproTvUnseq 0 "4 distinct states found"
clang -O1 -std=gnu11 -Wall -Wextra -Werror=unsequenced -Wno-unused-parameter -Wno-unused-variable -I "$R/rt" -c "$LAST_MC" -o "$W/r3_tv.o" \
  || fail "r3_tv_unseq: clang -Werror=unsequenced failed!"
gcc -O1 -std=gnu11 -Wall -Wextra -Werror=sequence-point -Wno-unused-parameter -Wno-unused-variable -I "$R/rt" -c "$LAST_MC" -o "$W/r3_tv_g.o" \
  || fail "r3_tv_unseq: gcc -Werror=sequence-point failed!"
echo "ok   45_r3_tv_unseq (4 states, 0 clang -Werror=unsequenced / gcc -Werror=sequence-point)"

# ============================================================================
# 46. R3/R4 MEDIUM: impure 0-arity constDef once-evaluation (non-lazy even when
#     first accessed under tl_keep_lazy, and lazy once forced)
# ============================================================================
mkdir -p "$W/sp/r3_cdef_once"
cat > "$W/sp/r3_cdef_once/CdefOnce.tla" << 'EOF'
---- MODULE CdefOnce ----
EXTENDS Integers, TLC
CS == Print("ONCE_SEQ", <<1, 2>>)
CF == Print("ONCE_FCN", [k \in 1..2 |-> k])
VARIABLE x
Init == x = 0
Next ==
  /\ (CS[1] = 1) /\ (CS[2] = 2) /\ (CS = <<1, 2>>)
  /\ (CF = [k \in 1..2 |-> k]) /\ (CF[1] = 1) /\ (CF[2] = 2)
  /\ x' = 1
====
EOF
cat > "$W/sp/r3_cdef_once/CdefOnce.cfg" << 'EOF'
INIT Init
NEXT Next
EOF
out_r3_once=$(TLA_OUT="$W/o/r3_cdef_once" TLAC_NO_SHARD=1 "$T" "$W/sp/r3_cdef_once" CdefOnce CdefOnce 60 2>&1)
printf '%s\n' "$out_r3_once" | grep -q "2 distinct states found" || fail "r3_cdef_once failed: $out_r3_once"
once_seq=$(grep -c "ONCE_SEQ" "$W/o/r3_cdef_once/tlac/r3_cdef_once/CdefOnce/CdefOnce.out" || true)
once_fcn=$(grep -c "ONCE_FCN" "$W/o/r3_cdef_once/tlac/r3_cdef_once/CdefOnce/CdefOnce.out" || true)
[ "$once_seq" -eq 1 ] || fail "r3_cdef_once: expected ONCE_SEQ printed once, got $once_seq"
[ "$once_fcn" -eq 1 ] || fail "r3_cdef_once: expected ONCE_FCN printed once, got $once_fcn"
echo "ok   46_r3_cdef_impure_once (2 states, Print in CS[1]-first & forced-first CF each executed once)"

# ============================================================================
# 47. R4 HIGH (#1): UNCHANGED fallback sequencing under -Werror=unsequenced
# ============================================================================
mkdir -p "$W/sp/r4_unch_unseq"
cat > "$W/sp/r4_unch_unseq/ReproUnchUnseq.tla" << 'EOF'
---- MODULE ReproUnchUnseq ----
EXTENDS Integers
VARIABLE x
Init == x = 1
Next ==
  /\ x' = 1
  /\ UNCHANGED [k \in 1..2 |-> IF k = 1 THEN x ELSE 1 \div 0][1]
  /\ (UNCHANGED [k \in 1..2 |-> IF k = 1 THEN x ELSE 1 \div 0][1] \/ TRUE)
====
EOF
cat > "$W/sp/r4_unch_unseq/ReproUnchUnseq.cfg" << 'EOF'
INIT Init
NEXT Next
EOF
run_spec r4_unch_unseq ReproUnchUnseq ReproUnchUnseq 0 "1 distinct states found"
clang -O1 -std=gnu11 -Wall -Wextra -Werror=unsequenced -Wno-unused-parameter -Wno-unused-variable -I "$R/rt" -c "$LAST_MC" -o "$W/r4_unch.o" \
  || fail "r4_unch_unseq: clang -Werror=unsequenced failed!"
gcc -O1 -std=gnu11 -Wall -Wextra -Werror=sequence-point -Wno-unused-parameter -Wno-unused-variable -I "$R/rt" -c "$LAST_MC" -o "$W/r4_unch_g.o" \
  || fail "r4_unch_unseq: gcc -Werror=sequence-point failed!"
echo "ok   47_r4_unch_unseq (1 state, 0 clang -Werror=unsequenced / gcc -Werror=sequence-point)"

# ============================================================================
# 48. R4 HIGH (#2): letRec must not capture/force unrelated sibling ->memo thunks
# ============================================================================
mkdir -p "$W/sp/r4_letrec_dead_th"
cat > "$W/sp/r4_letrec_dead_th/ReproLiveCapDeadThunk.tla" << 'EOF'
---- MODULE ReproLiveCapDeadThunk ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next ==
  x' = 1 /\
  LET f == [j \in 1..(1 \div 0) |-> j]
      RECURSIVE R(_)
      R(n) == IF n = 0 THEN 1 ELSE R(n - 1)
  IN (IF x = 99 THEN f[1] ELSE 1) = 1
     /\ [k \in 1..2 |-> IF k = 1 THEN 42 ELSE R(0)][1] = 42
====
EOF
cat > "$W/sp/r4_letrec_dead_th/ReproLiveCapDeadThunk.cfg" << 'EOF'
INIT Init
NEXT Next
EOF
run_spec r4_letrec_dead_th ReproLiveCapDeadThunk ReproLiveCapDeadThunk 0 "2 distinct states found"
echo "ok   48_r4_letrec_dead_thunk (2 states, unreferenced sibling ->memo thunk not forced by letRec)"

# ============================================================================
# 50. R5 HIGH (#1): collectUsedThunks/collectLzCaps/collectMemoCaps through
#     module-level OpDefNode under INSTANCE WITH substitution
# ============================================================================
mkdir -p "$W/sp/r5_inst_thunk"
cat > "$W/sp/r5_inst_thunk/InstThunkSub.tla" << 'EOF'
---- MODULE InstThunkSub ----
EXTENDS Integers
CONSTANT K
Helper == K + 1
====
EOF
cat > "$W/sp/r5_inst_thunk/InstThunkMain.tla" << 'EOF'
---- MODULE InstThunkMain ----
EXTENDS Integers
VARIABLE x
I(v) == INSTANCE InstThunkSub WITH K <- v
Init == x = 0
Next ==
  x' = 1 /\
  LET f == (x + 1) + (x + 2) + (x + 3) + (x + 4) + (x + 5) + (x + 6) + (x + 7) + (x + 8) + (x + 9) + (x + 10) + (x + 11) + (x + 12) + (x + 13) + (x + 14) + (x + 15) + (x + 16)
      RECURSIVE R(_)
      R(n) == IF n = 0 THEN (IF x = 0 THEN I(f)!Helper ELSE 1) ELSE R(n - 1)
  IN R(0) > 0 /\ [k \in 1..2 |-> IF k = 1 THEN I(f)!Helper ELSE 0][1] > 0
====
EOF
cat > "$W/sp/r5_inst_thunk/InstThunkMain.cfg" << 'EOF'
INIT Init
NEXT Next
EOF
run_spec r5_inst_thunk InstThunkMain InstThunkMain 0 "2 distinct states found"
echo "ok   50_r5_inst_thunk_helper (2 states, collectUsedThunks/collectLzCaps trace INSTANCE Helper)"

# ============================================================================
# 51. R5 HIGH (#2): symUnderFa least-fixed-point cycle check on recursive Swap(a, b)
# ============================================================================
mkdir -p "$W/sp/r5_let_setops"
cat > "$W/sp/r5_let_setops/ReproLetSetOpsLazy.tla" << 'EOF'
---- MODULE ReproLetSetOpsLazy ----
EXTENDS Integers
VARIABLE x
RECURSIVE Swap(_, _, _)
Swap(n, a, b) == IF n = 0 THEN a[1] ELSE Swap(n - 1, b, a)
Init == x = 0
Next ==
  /\ Swap(1, [k \in 1..2 |-> 0], [k \in 1..2 |-> IF k = 1 THEN 42 ELSE 1 \div 0]) = 42
  /\ x' = 1
====
EOF
cat > "$W/sp/r5_let_setops/ReproLetSetOpsLazy.cfg" << 'EOF'
INIT Init
NEXT Next
EOF
run_spec r5_let_setops ReproLetSetOpsLazy ReproLetSetOpsLazy 0 "2 distinct states found"
echo "ok   51_r5_rec_swap_ufa (2 states, Swap least-fixed-point symUnderFa kept lazy fcn lazy)"

# ============================================================================
# 52. R6 HIGH (#1): nested same-module INSTANCE I(I(f)!Helper)!Helper
# ============================================================================
mkdir -p "$W/sp/r6_nested_inst"
cat > "$W/sp/r6_nested_inst/Sub.tla" << 'EOF'
---- MODULE Sub ----
EXTENDS Integers
CONSTANT K
Helper == K + 1
====
EOF
cat > "$W/sp/r6_nested_inst/Main.tla" << 'EOF'
---- MODULE Main ----
EXTENDS Integers
VARIABLE x
I(v) == INSTANCE Sub WITH K <- v
Init == x = 0
Next ==
  x' = 1 /\
  LET f == (x+1)+(x+2)+(x+3)+(x+4)+(x+5)+(x+6)+(x+7)+(x+8)+(x+9)+(x+10)+(x+11)+(x+12)+(x+13)+(x+14)+(x+15)+(x+16)
      RECURSIVE R(_)
      R(n) == IF n = 0 THEN (IF x = 0 THEN I(I(f)!Helper)!Helper ELSE 1) ELSE R(n - 1)
  IN R(0) > 0 /\ [k \in 1..2 |-> IF k = 1 THEN I(I(f)!Helper)!Helper ELSE 0][1] > 0
====
EOF
cat > "$W/sp/r6_nested_inst/Main.cfg" << 'EOF'
INIT Init
NEXT Next
EOF
run_spec r6_nested_inst Main Main 0 "2 distinct states found"
echo "ok   52_r6_nested_same_module_inst (2 states, I(I(f)!Helper)!Helper captured cleanly)"

# ============================================================================
# 53. R6 HIGH (#2): opFnSubst closed-INSTANCE lazy fcn arg when thunk() is null
# ============================================================================
mkdir -p "$W/sp/r6_closed_inst_lazy"
cat > "$W/sp/r6_closed_inst_lazy/Sub.tla" << 'EOF'
---- MODULE Sub ----
EXTENDS Integers
CONSTANT K
Get(p) == p[1]
Test == Get([k \in 1..2 |-> IF k = 1 THEN K ELSE 1 \div 0])
====
EOF
cat > "$W/sp/r6_closed_inst_lazy/Main.tla" << 'EOF'
---- MODULE Main ----
EXTENDS Integers
VARIABLE x
I == INSTANCE Sub WITH K <- 42
Init == x = 0
Next == I!Test = 42 /\ x' = 1
====
EOF
cat > "$W/sp/r6_closed_inst_lazy/Main.cfg" << 'EOF'
INIT Init
NEXT Next
EOF
run_spec r6_closed_inst_lazy Main Main 0 "2 distinct states found"
echo "ok   53_r6_closed_inst_lazy_arg (2 states, opFnSubst fallback used tl_lzt_th instead of eager ev)"

# ============================================================================
# 55. R6 MEDIUM (#4): nested EXCEPT LET capturing outer @ inside lazy fcn
# ============================================================================
mkdir -p "$W/sp/r6_nested_except_at"
cat > "$W/sp/r6_nested_except_at/NestedExceptAt.tla" << 'EOF'
---- MODULE NestedExceptAt ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next ==
  LET a == <<10, 20>>
      b == <<100, 200>>
      res == [a EXCEPT ![1] =
                LET g == @ + 1
                IN [b EXCEPT ![2] = [k \in 1..2 |-> IF k = 1 THEN g ELSE @]][2][1]]
  IN res[1] = 11 /\ x' = 1
====
EOF
cat > "$W/sp/r6_nested_except_at/NestedExceptAt.cfg" << 'EOF'
INIT Init
NEXT Next
EOF
run_spec r6_nested_except_at NestedExceptAt NestedExceptAt 0 "2 distinct states found"
echo "ok   55_r6_nested_except_let_at (2 states, BLet.at() preserved outer @ in collectLzCaps/remapLzEnv)"

# ============================================================================
# 57. R7 MEDIUM (#2): nested EXCEPT LET-fn and infinite-fcn LET capturing outer @
# ============================================================================
mkdir -p "$W/sp/r7_nested_except_letfn"
cat > "$W/sp/r7_nested_except_letfn/NestedExceptLetFnAt.tla" << 'EOF'
---- MODULE NestedExceptLetFnAt ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next ==
  LET a == <<10, 20>>
      b == <<100, 200>>
      r1 == [a EXCEPT ![1] =
               LET G(y) == @ + y
               IN [b EXCEPT ![2] = [k \in 1..2 |-> IF k = 1 THEN G(1) ELSE @]][2][1]]
      r2 == [a EXCEPT ![1] =
               LET h == [n \in Nat |-> @ + n]
               IN [b EXCEPT ![2] = [k \in 1..2 |-> IF k = 1 THEN h[1] ELSE @]][2][1]]
  IN r1[1] = 11 /\ r2[1] = 11 /\ x' = 1
====
EOF
cat > "$W/sp/r7_nested_except_letfn/NestedExceptLetFnAt.cfg" << 'EOF'
INIT Init
NEXT Next
EOF
run_spec r7_nested_except_letfn NestedExceptLetFnAt NestedExceptLetFnAt 0 "2 distinct states found"
echo "ok   57_r7_nested_except_letfn_at (2 states, BLetFn.at & inf-fcn BLet.at preserved outer @)"

# ============================================================================
# 59. R8 HIGH (#2): nested EXCEPT outer @ via BExpr, BOpArg (LAMBDA), BSubst
# ============================================================================
mkdir -p "$W/sp/r8_nested_except_at_all"
cat > "$W/sp/r8_nested_except_at_all/R8Sub.tla" << 'EOF'
---- MODULE R8Sub ----
EXTENDS Integers
CONSTANT K
Val == K + 4
====
EOF
cat > "$W/sp/r8_nested_except_at_all/NestedExceptAll.tla" << 'EOF'
---- MODULE NestedExceptAll ----
EXTENDS Integers
VARIABLE x
ApplyInf(b, h) == [b EXCEPT ![2] = h[1]][2]
UseLazy(b, flag, v) == [b EXCEPT ![2] = IF flag THEN v ELSE @][2]
ApplyHO(b, Op(_)) == [b EXCEPT ![2] = Op(3)][2]
Init == x = 0
Next ==
  /\ x' = 1
  /\ LET a == <<10, 20>>
         b == <<100, 200>>
         r1 == [a EXCEPT ![1] = ApplyInf(b, [n \in Nat |-> @ + n])]
         r2 == [a EXCEPT ![1] = UseLazy(b, TRUE, @ + 2)]
         r3 == [a EXCEPT ![1] = ApplyHO(b, LAMBDA y : @ + y)]
         r4 == [a EXCEPT ![1] =
                  LET S == INSTANCE R8Sub WITH K <- @
                  IN [b EXCEPT ![2] = [k \in 1..2 |-> IF k = 1 THEN S!Val ELSE @]][2][1]]
         r5 == [a EXCEPT ![1] =
                  LET lp == IF x' = 1 THEN @ + 5 ELSE 0
                  IN [b EXCEPT ![2] = lp][2]]
     IN r1[1] = 11 /\ r2[1] = 12 /\ r3[1] = 13 /\ r4[1] = 14 /\ r5[1] = 15
====
EOF
cat > "$W/sp/r8_nested_except_at_all/NestedExceptAll.cfg" << 'EOF'
INIT Init
NEXT Next
EOF
run_spec r8_nested_except_at_all NestedExceptAll NestedExceptAll 0 "2 distinct states found"
echo "ok   59_r8_nested_except_at_all (2 states, BExpr/BOpArg/BSubst/letPrimed preserved outer @)"

# ============================================================================
# 60. Regression: 2-hop INSTANCE SubstInNode resolution + BLzt.actLv (TLCSailfish1)
# ============================================================================
mkdir -p "$W/sp/reg_2hop_inst"
cat > "$W/sp/reg_2hop_inst/Base2Hop.tla" << 'EOF'
---- MODULE Base2Hop ----
EXTENDS Integers
CONSTANT Op(_)
Once(n) == LET v == Op(n) IN v + v
RECURSIVE Lin(_, _)
Lin(acc, n) ==
  IF n = 0 THEN acc
  ELSE LET v == Op(n)
           sub == Lin(acc + v, n - 1)
       IN (sub + sub + sub) \div 3
====
EOF
cat > "$W/sp/reg_2hop_inst/Mid2Hop.tla" << 'EOF'
---- MODULE Mid2Hop ----
EXTENDS Integers
CONSTANT Op(_)
B == INSTANCE Base2Hop WITH Op <- Op
RunOnce(n) == B!Once(n)
Run(n) == B!Lin(0, n)
====
EOF
cat > "$W/sp/reg_2hop_inst/Main2Hop.tla" << 'EOF'
---- MODULE Main2Hop ----
EXTENDS Integers
VARIABLE x
MyOp(z) == z + 1
M == INSTANCE Mid2Hop WITH Op <- MyOp
Init == x = 0
Next == x' = 1 - x /\ M!RunOnce(5) = 12 /\ M!Run(14) = 119
====
EOF
cat > "$W/sp/reg_2hop_inst/Main2Hop.cfg" << 'EOF'
INIT Init
NEXT Next
EOF
timeout 20 env TLA_OUT="$W/o/reg_2hop_inst" "$T" "$W/sp/reg_2hop_inst" Main2Hop Main2Hop 20 > "$W/reg_2hop_inst.sum" 2>&1 || { cat "$W/reg_2hop_inst.sum"; fail "60_reg_2hop_inst timed out or failed"; }
grep -q "2 distinct states found" "$W/reg_2hop_inst.sum" || { cat "$W/reg_2hop_inst.sum"; fail "60_reg_2hop_inst wrong states"; }
echo "ok   60_reg_2hop_inst_blzt_actlv (2 states in <20s, 3-way recursive LET cached via BLzt.actLv across 2-hop INSTANCE)"

# ============================================================================
# 61. Regression: 2-bit L_THUNK flags (cache concrete !VHASLAZY in unassigned
#     Next, never cache VHASLAZY in unassigned Next -> exact TLC parity)
# ============================================================================
mkdir -p "$W/sp/reg_lzt_2bit"
cat > "$W/sp/reg_lzt_2bit/Lzt2BitConc.tla" << 'EOF'
---- MODULE Lzt2BitConc ----
EXTENDS Integers, TLC
VARIABLE x
MakeF(v) == [k \in 1..2 |-> v + k]
Init == x = 0
Next ==
  LET conc == Print("CONC_ONCE", x + 1)
      f == MakeF(conc)
  IN (conc + f[1] + conc = 3 * (x + 1) + 1) /\ x' = 1 - x
====
EOF
cat > "$W/sp/reg_lzt_2bit/Lzt2BitConc.cfg" << 'EOF'
INIT Init
NEXT Next
EOF
TLA_OUT="$W/o/reg_lzt_2bit_c" TLAC_THREADS=1 "$T" "$W/sp/reg_lzt_2bit" Lzt2BitConc Lzt2BitConc 30 > "$W/reg_lzt_2bit_c.sum" 2>&1 || { cat "$W/reg_lzt_2bit_c.sum"; fail "61a_reg_lzt_2bit_conc failed"; }
grep -q "2 distinct states found" "$W/reg_lzt_2bit_c.sum" || { cat "$W/reg_lzt_2bit_c.sum"; fail "61a_reg_lzt_2bit_conc wrong states"; }
cnt61=$(grep -c '"CONC_ONCE"' "$W/o/reg_lzt_2bit_c"/tlac/*/Lzt2BitConc/Lzt2BitConc.out || true)
[ "$cnt61" = "2" ] || fail "61a_reg_lzt_2bit_conc expected 2 prints (1 per state), got $cnt61"

cat > "$W/sp/reg_lzt_2bit/Lzt2BitLazy.tla" << 'EOF'
---- MODULE Lzt2BitLazy ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next ==
  LET lz == [k \in 1..2 |-> IF k = 1 THEN 1 ELSE 1 \div 0]
  IN (lz[1] = 1 /\ DOMAIN lz = 1..2) /\ x' = 1 - x
====
EOF
cat > "$W/sp/reg_lzt_2bit/Lzt2BitLazy.cfg" << 'EOF'
INIT Init
NEXT Next
EOF
run_spec reg_lzt_2bit Lzt2BitLazy Lzt2BitLazy 75 ""
echo "ok   61_reg_lzt_2bit_concrete_cache (concrete cached: 2 prints/2 states; VHASLAZY uncached in unassigned Next: exit 75)"

# ============================================================================
# 62. Regression: TLAC_NOFAST=1 fresh=0 action branch goto-label collision (seed 6068)
# ============================================================================
mkdir -p "$W/sp/reg_nofast_goto"
cat > "$W/sp/reg_nofast_goto/NofastGoto.tla" << 'EOF'
---- MODULE NofastGoto ----
EXTENDS Integers
VARIABLE x
A1 == (CHOOSE b \in BOOLEAN : b) /\ x' = 1
A2 == (CHOOSE b \in BOOLEAN : b) /\ x' = 0
Init == x = 0
Next == A1 \/ A2
====
EOF
cat > "$W/sp/reg_nofast_goto/NofastGoto.cfg" << 'EOF'
INIT Init
NEXT Next
EOF
TLA_OUT="$W/o/reg_nofast_goto" TLAC_NOFAST=1 "$T" "$W/sp/reg_nofast_goto" NofastGoto NofastGoto 30 > "$W/reg_nofast_goto.sum" 2>&1 || { cat "$W/reg_nofast_goto.sum"; fail "62_reg_nofast_goto failed under TLAC_NOFAST=1"; }
grep -q "2 distinct states found" "$W/reg_nofast_goto.sum" || { cat "$W/reg_nofast_goto.sum"; fail "62_reg_nofast_goto wrong states"; }
echo "ok   62_reg_nofast_spliced_goto_label (2 states under TLAC_NOFAST=1, 0 duplicate C labels)"

# ============================================================================
# 63. Regression: 10-param RECURSIVE + nested LET + LET DAG + nested calls
#     in symUnderFa / symInFcnCtor (clusterlinearize CmpLoop)
# ============================================================================
mkdir -p "$W/sp/reg_rec10_dag"
cat > "$W/sp/reg_rec10_dag/Rec10LetDag.tla" << 'EOF'
---- MODULE Rec10LetDag ----
EXTENDS Integers, Sequences
VARIABLE x
Wrap(z) == z + 1
RECURSIVE Loop10(_, _, _, _, _, _, _, _, _, _)
Loop10(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9) ==
  LET d0 == a0 = 0
  IN IF d0 THEN a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9
     ELSE LET mix == a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9
              flag == mix > 0
              n1 == IF flag THEN a1 ELSE a1 + 1
              n2 == IF flag THEN a2 ELSE a2 + 1
              n3 == IF flag THEN a3 ELSE a3 + 1
              n4 == IF flag THEN a4 ELSE a4 + 1
              n5 == IF flag THEN a5 ELSE a5 + 1
              n6 == IF flag THEN a6 ELSE a6 + 1
              n7 == IF flag THEN a7 ELSE a7 + 1
              n8 == IF flag THEN a8 ELSE a8 + 1
              n9 == IF flag THEN a9 + 1 ELSE a9
          IN Loop10(a0 - 1, n1, n2, n3, n4, n5, n6, n7, n8, n9)
LetDag(v) ==
  LET l0 == v + 1
      l1 == l0 + l0
      l2 == l1 + l1
      l3 == l2 + l2
      l4 == l3 + l3
      l5 == l4 + l4
      l6 == l5 + l5
      l7 == l6 + l6
      l8 == l7 + l7
      l9 == l8 + l8
      l10 == l9 + l9
  IN l10 > 0
DeepWrap(v) ==
  Wrap(Wrap(Wrap(Wrap(Wrap(Wrap(Wrap(Wrap(Wrap(Wrap(Wrap(Wrap(Wrap(Wrap(Wrap(Wrap(v))))))))))))))))
Init == x = 0
Next ==
  /\ x' = 1 - x
  /\ Loop10(3, 1, 1, 0, 0, 0, 0, 0, 0, 0) = 5
  /\ LetDag(x)
  /\ DeepWrap(x) = x + 16
====
EOF
cat > "$W/sp/reg_rec10_dag/Rec10LetDag.cfg" << 'EOF'
INIT Init
NEXT Next
EOF
timeout 30 env TLA_OUT="$W/o/reg_rec10_dag" "$T" "$W/sp/reg_rec10_dag" Rec10LetDag Rec10LetDag 30 > "$W/reg_rec10_dag.sum" 2>&1 || { cat "$W/reg_rec10_dag.sum"; fail "63_reg_rec10_dag timed out or failed"; }
grep -q "2 distinct states found" "$W/reg_rec10_dag.sum" || { cat "$W/reg_rec10_dag.sum"; fail "63_reg_rec10_dag wrong states"; }
echo "ok   63_reg_10param_rec_let_dag (2 states in <30s, O(N) symUnderFa/symInFcnCtor on 10-param REC + 20-deep LET DAG + 16-deep Wrap)"

# ============================================================================
# 64. Regression: M_two_inbound zero-mode perf fixes — strict non-fc args to
#     lztParam ops stay concrete, tl_lzt_th preserves concrete memo keys,
#     BThunk.actLv avoids 3x re-eval in state-level ops, and trivially-total
#     small-domain fcs stay eager while failing/huge-domain fcs stay lazy
# ============================================================================
mkdir -p "$W/sp/reg_m2i_memo"
cat > "$W/sp/reg_m2i_memo/M2iMemo.tla" << 'EOF'
---- MODULE M2iMemo ----
EXTENDS Integers, Sequences, TLC
CONSTANT Small
VARIABLE x, y

\* Always-eager small constant-domain fc with trivially total body
ResetF == [q \in Small |-> "none"]

\* Non-trivial fc that references its param p (makes p a lztParam of CheckSeq)
MapSeq(s) == [i \in DOMAIN s |-> s[i] + 1]
HeavyHelper(s) == Len(s) + s[1] + s[2] + s[3] + (s[1] * s[2]) + (s[2] * s[3]) + (s[1] * s[3])
CheckSeq(s) == MapSeq(s) /= <<2, 3, 4>> \/ HeavyHelper(s) = 0

\* State-level op with non-strict param (BThunk) whose LET uses a dynamic small-domain
\* trivially-total fc under KeepLazy and is read 3 times
ScanLike(m, opt) ==
  IF m = 0 THEN [a |-> 0, b |-> 0, c |-> 0]
  ELSE LET base == [p \in 1..m |-> "none"]
           s2 == IF opt = <<>> THEN [tag |-> Print("SCAN_ONCE", m), f |-> base]
                 ELSE [tag |-> Print("SCAN_ONCE", m), f |-> [base EXCEPT ![1] = "hit"]]
       IN [a |-> s2.f[1], b |-> s2.tag, c |-> s2.tag + 1]

\* Huge-domain and failing-body fcs MUST still stay lazy!
HugeLazy == [i \in 1..1000000 |-> "none"]
FailLazy == [q \in Small |-> IF q = 1 THEN "ok" ELSE 1 \div 0]

Init == x = 1 /\ y = <<1, 2, 3>>
Next ==
  LET b == y
      r == ScanLike(x, <<>>)
  IN /\ ~CheckSeq(b)
     /\ ResetF[1] = "none"
     /\ HugeLazy[1] = "none"
     /\ FailLazy[1] = "ok"
     /\ r.a = "none" /\ r.b = x /\ r.c = x + 1
     /\ x' = IF x = 1 THEN 2 ELSE 1
     /\ y' = y
====
EOF
cat > "$W/sp/reg_m2i_memo/M2iMemo.cfg" << 'EOF'
CONSTANT Small = {1, 2}
INIT Init
NEXT Next
EOF
TLA_OUT="$W/o/reg_m2i_memo" TLAC_THREADS=1 "$T" "$W/sp/reg_m2i_memo" M2iMemo M2iMemo 30 > "$W/reg_m2i_memo.sum" 2>&1 || { cat "$W/reg_m2i_memo.sum"; fail "64_reg_m2i_memo failed"; }
grep -q "2 distinct states found" "$W/reg_m2i_memo.sum" || { cat "$W/reg_m2i_memo.sum"; fail "64_reg_m2i_memo wrong states"; }
cnt64=$(grep -c '"SCAN_ONCE"' "$W/o/reg_m2i_memo"/tlac/*/M2iMemo/M2iMemo.out || true)
[ "$cnt64" = "2" ] || fail "64_reg_m2i_memo expected 2 SCAN_ONCE prints (1 per state, cached across 3 uses), got $cnt64"
# Verify ResetF did NOT generate a lazy mk_lzf (always eager on small constant Small)
m2i_c=$(find "$W/o/reg_m2i_memo" -name 'model.c' -o -name 's_*.c')
if grep -q 'op_ResetF_.*mk_lzf(' $m2i_c; then
  fail "64_reg_m2i_memo: ResetF unexpectedly emitted mk_lzf for small constant domain!"
fi
echo "ok   64_reg_m2i_memo_and_eager_small_fc (2 states, 2 prints/2 states, small-const fc eager, huge & failing fcs lazy)"

echo "ALL LAZY_TRIP TESTS PASSED!"
