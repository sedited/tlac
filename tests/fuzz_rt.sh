#!/usr/bin/env bash
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd)
T=$D/../tlac.sh
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
CC=${CC:-clang}
SAN="-fsanitize=address,undefined -fno-sanitize-recover=all -g -O1"

mkdir -p "$W/specs"

cat > "$W/specs/FuzzRich.tla" << 'EOF'
---- MODULE FuzzRich ----
EXTENDS Naturals, Sequences, FiniteSets
VARIABLES cnt, items, log, rec, fn
vars == <<cnt, items, log, rec, fn>>
Init ==
  /\ cnt \in {0, 1}
  /\ items = {}
  /\ log = <<>>
  /\ rec = [tag |-> "a", val |-> cnt]
  /\ fn = [i \in 1..3 |-> 0]
Push ==
  /\ cnt < 6
  /\ cnt' = cnt + 1
  /\ items' = items \cup {cnt + 1}
  /\ log' = IF Len(log) < 5 THEN Append(log, cnt + 1) ELSE Tail(log)
  /\ rec' = [rec EXCEPT !.val = cnt + 1]
  /\ fn' = [fn EXCEPT ![1 + (cnt % 3)] = cnt + 1]
Pop ==
  /\ cnt > 0
  /\ cnt' = cnt - 1
  /\ items' = items \ {cnt}
  /\ log' = IF Len(log) > 0 THEN Tail(log) ELSE log
  /\ rec' = [rec EXCEPT !.val = cnt - 1]
  /\ fn' = [fn EXCEPT ![1 + (cnt % 3)] = 0]
Flip ==
  /\ rec' = [rec EXCEPT !.tag = IF rec.tag = "a" THEN "b" ELSE "a"]
  /\ UNCHANGED <<cnt, items, log, fn>>
Next == Push \/ Pop \/ Flip
Spec == Init /\ [][Next]_vars
Inv ==
  /\ cnt \in 0..6
  /\ items \subseteq 1..6
  /\ Len(log) <= 5
====
EOF
cat > "$W/specs/FuzzRich.cfg" << 'EOF'
SPECIFICATION Spec
INVARIANT Inv
CHECK_DEADLOCK FALSE
EOF

cat > "$W/specs/FuzzInv.tla" << 'EOF'
---- MODULE FuzzInv ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Inc == x < 10 /\ x' = x + 1
Next == Inc
Spec == Init /\ [][Next]_x
Small == x < 3
====
EOF
cat > "$W/specs/FuzzInv.cfg" << 'EOF'
SPECIFICATION Spec
INVARIANT Small
CHECK_DEADLOCK FALSE
EOF

cat > "$W/specs/FuzzAct.tla" << 'EOF'
---- MODULE FuzzAct ----
EXTENDS Naturals
VARIABLE x
Init == x = 5
Dec == x > 0 /\ x' = x - 1
Next == Dec
Spec == Init /\ [][Next]_x
Monotone == [][x' >= x]_x
====
EOF
cat > "$W/specs/FuzzAct.cfg" << 'EOF'
SPECIFICATION Spec
PROPERTY Monotone
CHECK_DEADLOCK FALSE
EOF

cat > "$W/specs/FuzzDead.tla" << 'EOF'
---- MODULE FuzzDead ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
One == x = 0 /\ x' = 1
Next == One
Spec == Init /\ [][Next]_x
====
EOF
cat > "$W/specs/FuzzDead.cfg" << 'EOF'
SPECIFICATION Spec
CHECK_DEADLOCK TRUE
EOF

run_case() {
  local mode=$1 sp=$2 mod=$3 cfg=$4
  TLA_OUT=$W/out TLAC_FUZZ_LIB=1 TLAC_FUZZ_CFLAGS="$SAN" CC="$CC" "$T" "$sp" "$mod" "$cfg"
  local od
  od=$(find "$W/out/tlac" -type d -name "$cfg" | head -1)
  "$CC" $SAN -I"$od" "$D/fuzz_rt_test.c" "$od/libtlac_model.a" -pthread -o "$W/test_$mode"
  ASAN_OPTIONS=detect_leaks=1 UBSAN_OPTIONS=print_stacktrace=1:halt_on_error=1 "$W/test_$mode" "$mode"
}

run_case rich "$W/specs" FuzzRich FuzzRich
ASAN_OPTIONS=detect_leaks=1 UBSAN_OPTIONS=print_stacktrace=1:halt_on_error=1 "$W/test_rich" rich_mt
ASAN_OPTIONS=detect_leaks=1 UBSAN_OPTIONS=print_stacktrace=1:halt_on_error=1 "$W/test_rich" pdeathsig
run_case inv "$W/specs" FuzzInv FuzzInv
run_case act "$W/specs" FuzzAct FuzzAct
run_case deadlock "$W/specs" FuzzDead FuzzDead
if [ -f "$D/../../../models/addrman/cfgs.py" ]; then
  python3 "$D/../../../models/addrman/cfgs.py" K_both > /dev/null
  run_case addrman addrman MC_K_both K_both
fi
echo "ALL FUZZ_RT TESTS PASSED"
