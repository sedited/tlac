#!/usr/bin/env bash
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd)
R=$(dirname "$D")
T=$R/tlac.sh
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
out_dir() { find "$1/tlac" -type d -name "$2" | head -1; }

mkdir -p "$W/c" "$W/o" "$W/sp/invb" "$W/sp/univ" "$W/sp/memo" "$W/sp/prescan"

# 1. BugInvbEmptySeq (CRITICAL: canTruncateInvb must NOT skip Safety when tl_pack fails while TypeOK holds)
cat > "$W/sp/invb/BugInvbEmptySeq.tla" <<'EOF'
---- MODULE BugInvbEmptySeq ----
VARIABLES x, y
TypeOK == x \in SUBSET {"", "a"} /\ y \in {0, 1}
Safety == y = 1
Init == x = {<<>>} /\ y = 0
Next == x' = x /\ y' = y
====
EOF
cat > "$W/sp/invb/BugInvbEmptySeq.cfg" <<'EOF'
INIT Init
NEXT Next
INVARIANTS TypeOK Safety
CHECK_DEADLOCK FALSE
EOF
cat > "$W/sp/invb/BugInvbAggSeq.tla" <<'EOF'
---- MODULE BugInvbAggSeq ----
VARIABLES x, y
TypeOK == x \in [{1} -> {"", "a"}] /\ y \in {0, 1}
Safety == y = 1
Init == x = << <<>> >> /\ y = 0
Next == x' = x /\ y' = y
====
EOF
cat > "$W/sp/invb/BugInvbAggSeq.cfg" <<'EOF'
INIT Init
NEXT Next
INVARIANTS TypeOK Safety
CHECK_DEADLOCK FALSE
EOF

for m in BugInvbEmptySeq BugInvbAggSeq; do
  rc_f=0; rc_n=0
  out_f=$(TLA_OUT="$W/o/${m}_f" TLAC_CACHE="$W/c" TLAC_NO_DAEMON=1 TLAC_THREADS=1 "$T" "$W/sp/invb" "$m" "$m" 30 2>&1) || rc_f=$?
  out_n=$(TLA_OUT="$W/o/${m}_n" TLAC_CACHE="$W/c" TLAC_NO_DAEMON=1 TLAC_NOFAST=1 TLAC_THREADS=1 "$T" "$W/sp/invb" "$m" "$m" 30 2>&1) || rc_n=$?
  [ "$rc_f" = 12 ] || fail "$m fast expected rc=12, got $rc_f ($out_f)"
  [ "$rc_n" = 12 ] || fail "$m nofast expected rc=12, got $rc_n ($out_n)"
  echo "$out_f" | grep -q "Invariant Safety is violated" || fail "$m fast did not blame Safety: $out_f"
  echo "$out_n" | grep -q "Invariant Safety is violated" || fail "$m nofast did not blame Safety: $out_n"
done
echo "ok   bug_invb_empty_seq (SUBSET {\"\",\"a\"}={<<>>} and [{1}->{\"\",\"a\"}]=<< <<>> >> exit 12 blaming Safety, not exit 75)"

# 2. scanUsedUnivs integer overflow / OOM on huge U<digits>v in string literals
cat > "$W/sp/univ/BugUnivScan.tla" <<'EOF'
---- MODULE BugUnivScan ----
EXTENDS TLC
ASSUME PrintT("U2147483648v") /\ PrintT("U2147483647v") /\ PrintT("U99999999999999999999s")
VARIABLE x
TypeOK == x \in {"a", "b"}
Init == x = "a"
Next == x' = "b"
====
EOF
cat > "$W/sp/univ/BugUnivScan.cfg" <<'EOF'
INIT Init
NEXT Next
INVARIANT TypeOK
CHECK_DEADLOCK FALSE
EOF

rc_u=0
out_u=$(TLA_OUT="$W/o/univ" TLAC_CACHE="$W/c" TLAC_NO_DAEMON=1 TLAC_THREADS=1 "$T" "$W/sp/univ" BugUnivScan BugUnivScan 30 2>&1) || rc_u=$?
[ "$rc_u" = 0 ] || fail "BugUnivScan expected rc=0, got $rc_u ($out_u)"
echo "$out_u" | grep -q "Model checking completed" || fail "BugUnivScan failed: $out_u"
echo "ok   bug_univ_scan_overflow (PrintT(\"U2147483648v\") & PrintT(\"U2147483647v\") compile & run cleanly)"

# 3. canSplitTop must NOT pass mutable non-strict LET/arg memo variables by value across split disjuncts
cat > "$W/sp/memo/BugSplitMemo.tla" <<'EOF'
---- MODULE BugSplitMemo ----
EXTENDS Naturals, TLC
VARIABLE x
Big(v) ==
  /\ (v + 1 > 0) /\ (v + 2 > 0) /\ (v + 3 > 0) /\ (v + 4 > 0) /\ (v + 5 > 0)
  /\ (v + 6 > 0) /\ (v + 7 > 0) /\ (v + 8 > 0) /\ (v + 9 > 0) /\ (v + 10 > 0)
  /\ (v + 11 > 0) /\ (v + 12 > 0) /\ (v + 13 > 0) /\ (v + 14 > 0) /\ (v + 15 > 0)
  /\ (v + 16 > 0) /\ (v + 17 > 0) /\ (v + 18 > 0) /\ (v + 19 > 0) /\ (v + 20 > 0)
Init == x = 0
Next ==
  LET a == Print("once", 1) IN
  \/ (x = 0 /\ Big(a) /\ x' = 1)
  \/ (x = 0 /\ Big(a) /\ x' = 2)
  \/ (x = 1 /\ Big(a) /\ x' = 1)
  \/ (x = 2 /\ Big(a) /\ x' = 2)
====
EOF
cat > "$W/sp/memo/BugSplitMemo.cfg" <<'EOF'
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
EOF

rc_mf=0
TLA_OUT="$W/o/memo_f" TLAC_CACHE="$W/c" TLAC_NO_DAEMON=1 TLAC_THREADS=1 "$T" "$W/sp/memo" BugSplitMemo BugSplitMemo 30 >/dev/null 2>&1 || rc_mf=$?
[ "$rc_mf" = 0 ] || fail "BugSplitMemo failed: rc=$rc_mf"
cnt_f=$(grep -c '"once"' "$(out_dir "$W/o/memo_f" BugSplitMemo)/BugSplitMemo.out" || true)
[ "$cnt_f" = 3 ] || fail "BugSplitMemo expected 3 prints (once per distinct state; buggy split printed 4), got $cnt_f"
echo "ok   bug_split_memo (non-strict LET memo evaluated once per state across >=60-node disjuncts: $cnt_f prints)"

# 4. prescanDemote psAct must handle OPCODE_sa ([Step]_f), OPCODE_nop, OPCODE_implies, etc.
cat > "$W/sp/prescan/BugPrescanDemote.tla" <<'EOF'
---- MODULE BugPrescanDemote ----
EXTENDS Naturals
VARIABLE f
TypeOK == f \in [ {1, 2} -> [a: 0..2, b: {0, 1}] ]
Init == f = [k \in {1, 2} |-> [a |-> 0, b |-> 0]]
Step == f' = [f EXCEPT ![1].a = (@ + 1) % 3]
Next == (TRUE => [Step]_f)
====
EOF
cat > "$W/sp/prescan/BugPrescanDemote.cfg" <<'EOF'
INIT Init
NEXT Next
INVARIANT TypeOK
CHECK_DEADLOCK FALSE
EOF

rc_pf=0; rc_pn=0
out_pf=$(TLA_OUT="$W/o/ps_f" TLAC_CACHE="$W/c" TLAC_NO_DAEMON=1 TLAC_THREADS=1 "$T" "$W/sp/prescan" BugPrescanDemote BugPrescanDemote 30 2>&1) || rc_pf=$?
out_pn=$(TLA_OUT="$W/o/ps_n" TLAC_CACHE="$W/c" TLAC_NO_DAEMON=1 TLAC_NOFAST=1 TLAC_THREADS=1 "$T" "$W/sp/prescan" BugPrescanDemote BugPrescanDemote 30 2>&1) || rc_pn=$?
[ "$rc_pf" = 0 ] && [ "$rc_pn" = 0 ] || fail "BugPrescanDemote failed: fast=$rc_pf nofast=$rc_pn"
mc_pf="$(out_dir "$W/o/ps_f" BugPrescanDemote)/model.c"
# Aggregate f has 4 scalar leaf slots (NS = 4); if falsely demoted NS would be 1
grep -q '^#define NS 4$' "$mc_pf" || fail "BugPrescanDemote falsely demoted aggregate f (expected #define NS 4)"
echo "ok   bug_prescan_demote (aggregate written under P => [Step]_f stays unpacked: NS=4)"

# 5. canSplitTop must transitively inspect x.subst and embedded closure envs (BOpArg / BExpr / etc.)
mkdir -p "$W/sp/homemo" "$W/sp/hobloc"
cat > "$W/sp/homemo/BugHoSplitMemo.tla" <<'EOF'
---- MODULE BugHoSplitMemo ----
EXTENDS Naturals, TLC
VARIABLE x
Big(v) ==
  /\ (v + 1 > 0) /\ (v + 2 > 0) /\ (v + 3 > 0) /\ (v + 4 > 0) /\ (v + 5 > 0)
  /\ (v + 6 > 0) /\ (v + 7 > 0) /\ (v + 8 > 0) /\ (v + 9 > 0) /\ (v + 10 > 0)
  /\ (v + 11 > 0) /\ (v + 12 > 0) /\ (v + 13 > 0) /\ (v + 14 > 0) /\ (v + 15 > 0)
  /\ (v + 16 > 0) /\ (v + 17 > 0) /\ (v + 18 > 0) /\ (v + 19 > 0) /\ (v + 20 > 0)
Op(v) ==
  \/ (x = 0 /\ Big(0) /\ v + 1 > 0 /\ x' = 1)
  \/ (x = 0 /\ Big(0) /\ v + 2 > 0 /\ x' = 2)
Init == x = 0
Next ==
  LET a == Print("once", x + 1) IN
  (x = 99 /\ x' = 99) \/ Op(a)
====
EOF
cat > "$W/sp/homemo/BugHoSplitMemo.cfg" <<'EOF'
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
EOF

rc_hm=0
TLA_OUT="$W/o/homemo" TLAC_CACHE="$W/c" TLAC_NO_DAEMON=1 TLAC_THREADS=1 "$T" "$W/sp/homemo" BugHoSplitMemo BugHoSplitMemo 30 >/dev/null 2>&1 || rc_hm=$?
[ "$rc_hm" = 0 ] || fail "BugHoSplitMemo failed: rc=$rc_hm"
cnt_hm=$(grep -c '"once"' "$(out_dir "$W/o/homemo" BugHoSplitMemo)/BugHoSplitMemo.out" || true)
[ "$cnt_hm" = 1 ] || fail "BugHoSplitMemo expected 1 print (buggy closure split printed 2), got $cnt_hm"
if grep -q 'tl_next_act_' "$(out_dir "$W/o/homemo" BugHoSplitMemo)/model.c"; then
  fail "BugHoSplitMemo erroneously split tl_next_act across closure-captured LET memo"
fi

# Also test BLoc captured via BOpArg across split disjuncts (previously caused undeclared _Lg* compile error)
cat > "$W/sp/hobloc/BugHoSplitBLoc.tla" <<'EOF'
---- MODULE BugHoSplitBLoc ----
EXTENDS Naturals
VARIABLES f, x
TypeOK == f \in [{1, 2} -> [a: 0..2, b: 0..2]] /\ x \in 0..2
Big(v) ==
  /\ (v + 1 > 0) /\ (v + 2 > 0) /\ (v + 3 > 0) /\ (v + 4 > 0) /\ (v + 5 > 0)
  /\ (v + 6 > 0) /\ (v + 7 > 0) /\ (v + 8 > 0) /\ (v + 9 > 0) /\ (v + 10 > 0)
  /\ (v + 11 > 0) /\ (v + 12 > 0) /\ (v + 13 > 0) /\ (v + 14 > 0) /\ (v + 15 > 0)
  /\ (v + 16 > 0) /\ (v + 17 > 0) /\ (v + 18 > 0) /\ (v + 19 > 0) /\ (v + 20 > 0)
Op(P(_)) ==
  \/ (x = 0 /\ Big(0) /\ P(1) /\ x' = 1 /\ f' = f)
  \/ (x = 0 /\ Big(0) /\ P(2) /\ x' = 2 /\ f' = f)
Init == f = [k \in {1, 2} |-> [a |-> 0, b |-> 0]] /\ x = 0
Next ==
  LET g == [f EXCEPT ![1].a = 1]
      F(k) == (g[k].a + g[k].b >= 0)
  IN (x = 99 /\ x' = 99 /\ f' = f) \/ Op(F)
====
EOF
cat > "$W/sp/hobloc/BugHoSplitBLoc.cfg" <<'EOF'
INIT Init
NEXT Next
INVARIANT TypeOK
CHECK_DEADLOCK FALSE
EOF

rc_hb=0
out_hb=$(TLA_OUT="$W/o/hobloc" TLAC_CACHE="$W/c" TLAC_NO_DAEMON=1 TLAC_THREADS=1 "$T" "$W/sp/hobloc" BugHoSplitBLoc BugHoSplitBLoc 30 2>&1) || rc_hb=$?
[ "$rc_hb" = 0 ] || fail "BugHoSplitBLoc failed: rc=$rc_hb ($out_hb)"
echo "$out_hb" | grep -q "3 distinct states found" || fail "BugHoSplitBLoc unexpected output: $out_hb"
echo "ok   bug_ho_split_closure (BOpArg capturing LET memo prints $cnt_hm time; BOpArg capturing BLoc compiles & passes)"

echo "ALL W1 CODEGEN REGRESSION TESTS PASSED"
