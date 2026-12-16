#!/usr/bin/env bash
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd)
T=$D/../tlac.sh
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT

mkdir -p "$W/specs"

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
  else fail "$name" "pattern [$pat] not found in [$text]"
  fi
}

cat > "$W/specs/WorkZeroCyc.tla" << 'EOF'
---- MODULE WorkZeroCyc ----
EXTENDS Naturals
VARIABLES s, w, c
vars == <<s, w, c>>
Init == s = 0 /\ w = 0 /\ c = 0
Enter == s = 0 /\ s' = 1 /\ w' = 1 /\ c' = 1
StepA == s = 1 /\ s' = 2 /\ w' = 3 /\ c' = 0
StepB == s = 2 /\ s' = 1 /\ w' = 2 /\ c' = 0
Paid  == s = 1 /\ s' = 0 /\ w' = 4 /\ c' = 1
Next == Enter \/ StepA \/ StepB \/ Paid
Spec == Init /\ [][Next]_vars
TypeOK == s \in 0..2 /\ w \in 0..4 /\ c \in 0..1
WorkOp == w
CostOp == c
====
EOF
cat > "$W/specs/WorkZeroCyc.cfg" << 'EOF'
SPECIFICATION Spec
INVARIANT TypeOK
CHECK_DEADLOCK FALSE
EOF

cat > "$W/specs/WorkSelfLoop.tla" << 'EOF'
---- MODULE WorkSelfLoop ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Spin == x = 1 /\ x' = 1
Go   == x = 0 /\ x' = 1
Next == Go \/ Spin
Spec == Init /\ [][Next]_x
WorkOp == IF x = 1 /\ x' = 1 THEN 7 ELSE 0
CostOp == IF x = 0 /\ x' = 1 THEN 1 ELSE 0
====
EOF
cat > "$W/specs/WorkSelfLoop.cfg" << 'EOF'
SPECIFICATION Spec
CHECK_DEADLOCK FALSE
EOF

cat > "$W/specs/WorkRatio.tla" << 'EOF'
---- MODULE WorkRatio ----
EXTENDS Naturals
VARIABLES s, w, c
vars == <<s, w, c>>
Init == s = 0 /\ w = 0 /\ c = 0
To1   == s = 0 /\ s' = 1 /\ w' = 0 /\ c' = 1
Z0    == s = 1 /\ s' = 4 /\ w' = 0 /\ c' = 0
Z1    == s = 4 /\ s' = 1 /\ w' = 0 /\ c' = 0
CycA1 == s = 1 /\ s' = 2 /\ w' = 3 /\ c' = 1
CycA2 == s = 2 /\ s' = 1 /\ w' = 2 /\ c' = 1
CycB1 == s = 1 /\ s' = 3 /\ w' = 6 /\ c' = 1
CycB2 == s = 3 /\ s' = 1 /\ w' = 5 /\ c' = 3
Next == To1 \/ Z0 \/ Z1 \/ CycA1 \/ CycA2 \/ CycB1 \/ CycB2
Spec == Init /\ [][Next]_vars
TypeOK == s \in 0..4 /\ w \in 0..6 /\ c \in 0..3
WorkOp == w
CostOp == c
====
EOF
cat > "$W/specs/WorkRatio.cfg" << 'EOF'
SPECIFICATION Spec
INVARIANT TypeOK
CHECK_DEADLOCK FALSE
EOF

cat > "$W/specs/WorkDag.tla" << 'EOF'
---- MODULE WorkDag ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Inc == x < 3 /\ x' = x + 1
Next == Inc
Spec == Init /\ [][Next]_x
WorkOp == x' - x
CostOp == 1
====
EOF
cat > "$W/specs/WorkDag.cfg" << 'EOF'
SPECIFICATION Spec
CHECK_DEADLOCK FALSE
EOF

cat > "$W/specs/WorkPrime.tla" << 'EOF'
---- MODULE WorkPrime ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Up1  == x = 0 /\ x' = 2
Up2  == x = 2 /\ x' = 4
Back == x = 4 /\ x' = 0
Alt  == x = 2 /\ x' = 0
Next == Up1 \/ Up2 \/ Back \/ Alt
Spec == Init /\ [][Next]_x
TypeOK == x \in {0, 2, 4}
DeltaWork == IF x' > x THEN (x' - x) * 3 ELSE 0
ResetCost == IF x' = 0 THEN 2 ELSE 0
====
EOF
cat > "$W/specs/WorkPrime.cfg" << 'EOF'
SPECIFICATION Spec
INVARIANT TypeOK
CHECK_DEADLOCK FALSE
EOF

cat > "$W/specs/WorkMacro.tla" << 'EOF'
---- MODULE WorkMacro ----
EXTENDS Naturals
VARIABLES phase, step, w
vars == <<phase, step, w>>
Init == phase = "idle" /\ step = 0 /\ w = 0
Direct == phase = "idle" /\ phase' = "idle" /\ step' = 0 /\ w' = 4
Start  == phase = "idle" /\ phase' = "busy" /\ step' = 1 /\ w' = 2
Mid    == phase = "busy" /\ step = 1 /\ phase' = "busy" /\ step' = 2 /\ w' = 5
EndLong  == phase = "busy" /\ step = 2 /\ phase' = "idle" /\ step' = 0 /\ w' = 3
EndShort == phase = "busy" /\ step = 1 /\ phase' = "idle" /\ step' = 0 /\ w' = 1
Next == Direct \/ Start \/ Mid \/ EndLong \/ EndShort
Spec == Init /\ [][Next]_vars
TypeOK == phase \in {"idle", "busy"} /\ step \in 0..2 /\ w \in 0..5
Idle == phase = "idle"
WorkOp == w
====
EOF
cat > "$W/specs/WorkMacro.cfg" << 'EOF'
SPECIFICATION Spec
INVARIANT TypeOK
CHECK_DEADLOCK FALSE
EOF

cat > "$W/specs/WorkMacroLoop.tla" << 'EOF'
---- MODULE WorkMacroLoop ----
EXTENDS Naturals
VARIABLES phase, s
vars == <<phase, s>>
Init == phase = "idle" /\ s = 0
Enter == phase = "idle" /\ phase' = "busy" /\ s' = 1
Loop1 == phase = "busy" /\ s = 1 /\ phase' = "busy" /\ s' = 2
Loop2 == phase = "busy" /\ s = 2 /\ phase' = "busy" /\ s' = 1
Exit  == phase = "busy" /\ s = 2 /\ phase' = "idle" /\ s' = 0
Next == Enter \/ Loop1 \/ Loop2 \/ Exit
Spec == Init /\ [][Next]_vars
TypeOK == phase \in {"idle", "busy"} /\ s \in 0..2
Idle == phase = "idle"
WorkOp == IF phase' = "busy" THEN 3 ELSE 0
====
EOF
cat > "$W/specs/WorkMacroLoop.cfg" << 'EOF'
SPECIFICATION Spec
INVARIANT TypeOK
CHECK_DEADLOCK FALSE
EOF

cat > "$W/specs/WorkAct.tla" << 'EOF'
---- MODULE WorkAct ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Light == x = 0 /\ x' = 1
Heavy == x = 1 /\ x' = 2
Reset == x = 2 /\ x' = 0
Next == Light \/ Heavy \/ Reset
Spec == Init /\ [][Next]_x
TypeOK == x \in 0..2
WorkOp == CASE x = 0 /\ x' = 1 -> 2 [] x = 1 /\ x' = 2 -> 10 [] OTHER -> 0
WorkOp2 == CASE x = 0 /\ x' = 1 -> 1 [] x = 1 /\ x' = 2 -> 3 [] OTHER -> 0
====
EOF
cat > "$W/specs/WorkAct.cfg" << 'EOF'
SPECIFICATION Spec
INVARIANT TypeOK
CHECK_DEADLOCK FALSE
EOF

run_work() {
  local tag=$1 mod=$2 cfg=$3
  shift 3
  local od="$W/out_$tag"
  env TLA_OUT="$od" TLAC_THREADS="${TLAC_THREADS:-1}" TLAC_CC_JOBS="${TLAC_CC_JOBS:-1}" "$@" "$T" "$W/specs" "$mod" "$cfg" 60 > /dev/null
  cat "$od"/tlac/*/"$cfg/$cfg.out"
}

OUT=$(run_work zcyc WorkZeroCyc WorkZeroCyc TLAC_WORK_CYCLE="WorkOp/CostOp")
check_eq "cycle zero-cost header" "$(grep '^TLAC_WORK_CYCLE:' <<< "$OUT")" "TLAC_WORK_CYCLE: UNBOUNDED (zero-cost positive cycle, w=5, c=0, len=2)"
check_re "cycle zero-cost trace" "$OUT" "^Back to state 3$"
check_eq "cycle zero-cost states" "$(grep -c '^State [0-9]\+:' <<< "$OUT")" "4"

OUT=$(run_work self WorkSelfLoop WorkSelfLoop TLAC_WORK_CYCLE="WorkOp/CostOp")
check_eq "cycle self-loop zero-cost" "$(grep '^TLAC_WORK_CYCLE:' <<< "$OUT")" "TLAC_WORK_CYCLE: UNBOUNDED (zero-cost positive cycle, w=7, c=0, len=1)"
check_re "cycle self-loop trace" "$OUT" "^Back to state 2$"

OUT=$(run_work ratio WorkRatio WorkRatio TLAC_WORK_CYCLE="WorkOp/CostOp")
check_eq "cycle bounded exact ratio" "$(grep '^TLAC_WORK_CYCLE:' <<< "$OUT")" "TLAC_WORK_CYCLE: 2.750000 (w=11, c=4, len=2)"
check_re "cycle bounded trace" "$OUT" "^Back to state 3$"

OUT=$(run_work dag WorkDag WorkDag TLAC_WORK_CYCLE="WorkOp/CostOp")
check_eq "cycle acyclic dag" "$(grep '^TLAC_WORK_CYCLE:' <<< "$OUT")" "TLAC_WORK_CYCLE: ACYCLIC"

OUT=$(run_work prime WorkPrime WorkPrime TLAC_WORK_CYCLE="DeltaWork/ResetCost")
check_eq "cycle primed action expr" "$(grep '^TLAC_WORK_CYCLE:' <<< "$OUT")" "TLAC_WORK_CYCLE: 6.000000 (w=12, c=2, len=3)"
check_re "cycle primed lasso" "$OUT" "^Back to state 1$"

OUT=$(run_work primelit WorkPrime WorkPrime TLAC_WORK_CYCLE="DeltaWork/1")
check_eq "cycle literal cost 1" "$(grep '^TLAC_WORK_CYCLE:' <<< "$OUT")" "TLAC_WORK_CYCLE: 4.000000 (w=12, c=3, len=3)"

OUT=$(run_work macro WorkMacro WorkMacro TLAC_WORK_MACRO="WorkOp:Idle")
check_eq "macro finite sum" "$(grep '^TLAC_WORK_MACRO:' <<< "$OUT")" "TLAC_WORK_MACRO: 10 (steps=3)"
check_eq "macro trace len" "$(grep -c '^State [0-9]\+:' <<< "$OUT")" "4"

OUT=$(run_work mloop WorkMacroLoop WorkMacroLoop TLAC_WORK_MACRO="WorkOp:Idle")
check_eq "macro non-idle cycle" "$(grep '^TLAC_WORK_MACRO:' <<< "$OUT")" "TLAC_WORK_MACRO: UNBOUNDED (non-idle positive cycle, w=6, len=2)"
check_re "macro non-idle lasso" "$OUT" "^Back to state 2$"

OUT=$(run_work act6 WorkAct WorkAct TLAC_WORK_ACTION="WorkOp")
check_eq "action summary k=6" "$(grep '^TLAC_WORK_SUMMARY:' <<< "$OUT")" "TLAC_WORK_SUMMARY: max=10 mean=4.000000 burst(6)=24 states=3 edges=3"
check_eq "action Light" "$(grep '^TLAC_WORK_ACTION Light:' <<< "$OUT")" "TLAC_WORK_ACTION Light: max=2 mean=2.000000 count=1"
check_eq "action Heavy" "$(grep '^TLAC_WORK_ACTION Heavy:' <<< "$OUT")" "TLAC_WORK_ACTION Heavy: max=10 mean=10.000000 count=1"
check_eq "action Reset" "$(grep '^TLAC_WORK_ACTION Reset:' <<< "$OUT")" "TLAC_WORK_ACTION Reset: max=0 mean=0.000000 count=1"
check_eq "action worst trace len" "$(grep -c '^State [0-9]\+:' <<< "$OUT")" "3"

OUT=$(run_work act3 WorkAct WorkAct TLAC_WORK_ACTION="WorkOp:3")
check_eq "action summary k=3" "$(grep '^TLAC_WORK_SUMMARY:' <<< "$OUT")" "TLAC_WORK_SUMMARY: max=10 mean=4.000000 burst(3)=12 states=3 edges=3"

OUT1=$(TLAC_THREADS=1 run_work combo1 WorkMacro WorkMacro TLAC_WORK_CYCLE="WorkOp/1" TLAC_WORK_MACRO="WorkOp:Idle" TLAC_WORK_ACTION="WorkOp:4")
OUT4=$(TLAC_THREADS=4 run_work combo4 WorkMacro WorkMacro TLAC_WORK_CYCLE="WorkOp/1" TLAC_WORK_MACRO="WorkOp:Idle" TLAC_WORK_ACTION="WorkOp:4")
check_eq "combined mt deterministic" "$(grep '^TLAC_WORK_' <<< "$OUT1")" "$(grep '^TLAC_WORK_' <<< "$OUT4")"
check_eq "combined cycle" "$(grep '^TLAC_WORK_CYCLE:' <<< "$OUT1")" "TLAC_WORK_CYCLE: 4.000000 (w=4, c=1, len=1)"
check_eq "combined macro" "$(grep '^TLAC_WORK_MACRO:' <<< "$OUT1")" "TLAC_WORK_MACRO: 10 (steps=3)"
check_eq "combined action" "$(grep '^TLAC_WORK_SUMMARY:' <<< "$OUT1")" "TLAC_WORK_SUMMARY: max=5 mean=3.000000 burst(4)=16 states=6 edges=11"

# DAG shorter than BurstK
OUT=$(run_work dagact WorkDag WorkDag TLAC_WORK_ACTION="WorkOp:6")
check_eq "action dag burst(6)" "$(grep '^TLAC_WORK_SUMMARY:' <<< "$OUT")" "TLAC_WORK_SUMMARY: max=1 mean=1.000000 burst(6)=3 states=4 edges=3"

# Multi-SCC graph where SCC2 beats SCC1
cat > "$W/specs/WorkMultiScc.tla" << 'EOF'
---- MODULE WorkMultiScc ----
EXTENDS Naturals
VARIABLE s
Init == s = 0
A == s = 0 /\ s' = 1
B == s = 1 /\ s' = 0
Go == s = 1 /\ s' = 2
C == s = 2 /\ s' = 3
D == s = 3 /\ s' = 2
Next == A \/ B \/ Go \/ C \/ D
Spec == Init /\ [][Next]_s
TypeOK == s \in 0..3
WorkOp == CASE s = 0 /\ s' = 1 -> 2 [] s = 1 /\ s' = 0 -> 2 [] s = 2 /\ s' = 3 -> 5 [] s = 3 /\ s' = 2 -> 2 [] OTHER -> 0
CostOp == CASE s = 0 /\ s' = 1 -> 1 [] s = 1 /\ s' = 0 -> 1 [] s = 2 /\ s' = 3 -> 1 [] s = 3 /\ s' = 2 -> 1 [] OTHER -> 1
====
EOF
cat > "$W/specs/WorkMultiScc.cfg" << 'EOF'
SPECIFICATION Spec
INVARIANT TypeOK
CHECK_DEADLOCK FALSE
EOF
OUT=$(run_work mscc WorkMultiScc WorkMultiScc TLAC_WORK_CYCLE="WorkOp/CostOp")
check_eq "multi-scc max ratio" "$(grep '^TLAC_WORK_CYCLE:' <<< "$OUT")" "TLAC_WORK_CYCLE: 3.500000 (w=7, c=2, len=2)"
check_re "multi-scc lasso" "$OUT" "^Back to state 3$"

# Mixed positive/negative zero-cost cycle
cat > "$W/specs/WorkMixZero.tla" << 'EOF'
---- MODULE WorkMixZero ----
EXTENDS Integers
VARIABLE s
Init == s = 0
Up == s = 0 /\ s' = 1
Dn == s = 1 /\ s' = 0
Next == Up \/ Dn
Spec == Init /\ [][Next]_s
TypeOK == s \in 0..1
WorkOp == IF s = 0 /\ s' = 1 THEN 5 ELSE -2
CostOp == 0
====
EOF
cat > "$W/specs/WorkMixZero.cfg" << 'EOF'
SPECIFICATION Spec
INVARIANT TypeOK
CHECK_DEADLOCK FALSE
EOF
OUT=$(run_work mixz WorkMixZero WorkMixZero TLAC_WORK_CYCLE="WorkOp/CostOp")
check_eq "mixed pos/neg zero-cost cycle" "$(grep '^TLAC_WORK_CYCLE:' <<< "$OUT")" "TLAC_WORK_CYCLE: UNBOUNDED (zero-cost positive cycle, w=3, c=0, len=2)"

# Cache key invalidation test in shared TLA_OUT
TLA_OUT="$W/out_ck" TLAC_THREADS=1 TLAC_CC_JOBS=1 TLAC_WORK_ACTION="WorkOp" "$T" "$W/specs" WorkAct WorkAct 60 > /dev/null
S1=$(grep '^TLAC_WORK_SUMMARY:' "$W/out_ck"/tlac/*/WorkAct/WorkAct.out)
TLA_OUT="$W/out_ck" TLAC_THREADS=1 TLAC_CC_JOBS=1 TLAC_WORK_ACTION="WorkOp2" "$T" "$W/specs" WorkAct WorkAct 60 > /dev/null
S2=$(grep '^TLAC_WORK_SUMMARY:' "$W/out_ck"/tlac/*/WorkAct/WorkAct.out)
check_eq "cache key invalidation 1" "$S1" "TLAC_WORK_SUMMARY: max=10 mean=4.000000 burst(6)=24 states=3 edges=3"
check_eq "cache key invalidation 2" "$S2" "TLAC_WORK_SUMMARY: max=3 mean=1.333333 burst(6)=8 states=3 edges=3"

# Invalid env refused cleanly (exit 4)
RC=0
TLA_OUT="$W/out_bad1" TLAC_CC_JOBS=1 TLAC_WORK_CYCLE="NoSlash" "$T" "$W/specs" WorkAct WorkAct 60 > /dev/null || RC=$?
check_eq "bad cycle spec exit 4" "$RC" "4"

RC=0
TLA_OUT="$W/out_bad2" TLAC_CC_JOBS=1 TLAC_WORK_MACRO="WorkOp:NoSuchOp" "$T" "$W/specs" WorkAct WorkAct 60 > /dev/null || RC=$?
check_eq "bad macro spec exit 4" "$RC" "4"

RC=0
TLA_OUT="$W/out_disk" TLAC_CC_JOBS=1 TLAC_DISK="$W/dsk" TLAC_WORK_ACTION="WorkOp" "$T" "$W/specs" WorkAct WorkAct 60 > /dev/null || RC=$?
check_eq "disk + work refused exit 4" "$RC" "4"

# Normal build emits ZERO work code in model.c
TLA_OUT="$W/out_norm" TLAC_CC_JOBS=1 TLAC_BUILD_ONLY=1 "$T" "$W/specs" WorkAct WorkAct 60 > /dev/null
if grep -q 'tl_work' "$W/out_norm"/tlac/*/WorkAct/model.c; then
  fail "normal build zero work code" "found tl_work in normal model.c"
else
  ok "normal build zero work code"
fi

cat > "$W/specs/WorkNegCost.tla" << 'EOF'
---- MODULE WorkNegCost ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Step == x' = 1 - x
Next == Step
Spec == Init /\ [][Next]_x
WorkOp == 1
CostOp == IF x = 0 THEN -1 ELSE 1
====
EOF
cat > "$W/specs/WorkNegCost.cfg" << 'EOF'
SPECIFICATION Spec
CHECK_DEADLOCK FALSE
EOF
RC=0
TLA_OUT="$W/out_negc" TLAC_THREADS=1 TLAC_CC_JOBS=1 TLAC_WORK_CYCLE="WorkOp/CostOp" "$T" "$W/specs" WorkNegCost WorkNegCost 60 > /dev/null 2>&1 || RC=$?
if [ "$RC" -ne 0 ]; then ok "negative cycle cost fails closed (rc=$RC)"
else fail "negative cycle cost fails closed" "expected non-zero rc, got 0"
fi

cat > "$W/specs/WorkSym.tla" << 'EOF'
---- MODULE WorkSym ----
EXTENDS Naturals
CONSTANT P
VARIABLE x
Sym == Permutations(P)
Init == x \in P
Next == x' \in P
Spec == Init /\ [][Next]_x
WorkOp == 1
====
EOF
cat > "$W/specs/WorkSym.cfg" << 'EOF'
SPECIFICATION Spec
CONSTANT P = {p1, p2}
SYMMETRY Sym
CHECK_DEADLOCK FALSE
EOF
RC=0
TLA_OUT="$W/out_sym" TLAC_CC_JOBS=1 TLAC_WORK_ACTION="WorkOp" "$T" "$W/specs" WorkSym WorkSym 60 > /dev/null 2>&1 || RC=$?
check_eq "symmetry + work refused exit 4" "$RC" "4"

cat > "$W/specs/WorkTwoZeroScc.tla" << 'EOF'
---- MODULE WorkTwoZeroScc ----
EXTENDS Naturals
VARIABLE s
Init == s = 0
ToA == s = 0 /\ s' = 1
LoopA == s = 1 /\ s' = 1
ToB == s = 0 /\ s' = 2
LoopB == s = 2 /\ s' = 2
Next == ToA \/ LoopA \/ ToB \/ LoopB
Spec == Init /\ [][Next]_s
TypeOK == s \in 0..2
WorkOp == CASE s = 1 /\ s' = 1 -> 1 [] s = 2 /\ s' = 2 -> 10 [] OTHER -> 0
CostOp == 0
====
EOF
cat > "$W/specs/WorkTwoZeroScc.cfg" << 'EOF'
SPECIFICATION Spec
INVARIANT TypeOK
CHECK_DEADLOCK FALSE
EOF
OUT=$(run_work twoz WorkTwoZeroScc WorkTwoZeroScc TLAC_WORK_CYCLE="WorkOp/CostOp")
check_eq "multi-scc max-mean zero-cost cycle" "$(grep '^TLAC_WORK_CYCLE:' <<< "$OUT")" "TLAC_WORK_CYCLE: UNBOUNDED (zero-cost positive cycle, w=10, c=0, len=1)"

JLINES=$(grep '^TLAC_WORK_JSON:' <<< "$OUT1" | sed 's/^TLAC_WORK_JSON: //')
if python3 -c 'import json, sys; by = {o["kind"]: o for o in (json.loads(l) for l in sys.argv[1].splitlines() if l.strip())}; assert by["cycle"]["verdict"] == "BOUNDED" and by["cycle"]["work"] == 4 and by["macro"]["work"] == 10 and by["action"]["max"] == 5 and by["action"]["burst"] == 16' "$JLINES"; then
  ok "TLAC_WORK_JSON valid schema"
else
  fail "TLAC_WORK_JSON valid schema" "got [$JLINES]"
fi

echo "$P passed, $F failed"
[ "$F" = 0 ]
