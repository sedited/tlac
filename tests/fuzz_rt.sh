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

cat > "$W/specs/FuzzPack.tla" << 'EOF'
---- MODULE FuzzPack ----
EXTENDS Naturals
CONSTANT m1
VARIABLES p, x, y
vars == <<p, x, y>>
TypeOK == p \in 0..4 /\ x \in {0, 7, m1} /\ y \in {0, 2147483647}
Init == p = 0 /\ x \in {0, m1} /\ y = 0
Step == p < 4 /\ p' = p + 1 /\ x' = (CASE p = 0 -> m1 [] p = 1 -> 7 [] OTHER -> x) /\ y' = IF x = m1 THEN 2147483647 ELSE y
Jump == p < 4 /\ p' = p + 1 /\ x' \in {0, 7, m1} /\ UNCHANGED y
Next == Step \/ Jump
Spec == Init /\ [][Next]_vars
====
EOF
cat > "$W/specs/FuzzPack.cfg" << 'EOF'
CONSTANT m1 = m1
SPECIFICATION Spec
INVARIANT TypeOK
CHECK_DEADLOCK FALSE
EOF

cat > "$W/specs/FuzzLazy.tla" << 'EOF'
---- MODULE FuzzLazy ----
EXTENDS Naturals
VARIABLES cnt, f, r
vars == <<cnt, f, r>>
Mk(n) == [k \in SUBSET (1..(n + 1)) |-> IF k = {} THEN n ELSE n + 1]
Init ==
  /\ cnt = 0
  /\ f = [k \in SUBSET {1} |-> 0]
  /\ r = [a |-> [k \in SUBSET {1} |-> 0], b |-> 0]
Step ==
  /\ cnt < 4
  /\ LET g == Mk(cnt + 1)
     IN /\ g[{}] > 0
        /\ cnt' = cnt + 1
        /\ f' = g
        /\ r' = [a |-> g, b |-> g[{1}]]
Next == Step
Spec == Init /\ [][Next]_vars
Inv == cnt \in 0..4 /\ f[{}] = cnt /\ r.a[{}] = cnt
====
EOF
cat > "$W/specs/FuzzLazy.cfg" << 'EOF'
SPECIFICATION Spec
INVARIANT Inv
CHECK_DEADLOCK FALSE
EOF

cat > "$W/specs/FuzzTyped.tla" << 'EOF'
---- MODULE FuzzTyped ----
EXTENDS Naturals
CONSTANT m1
VARIABLES cnt, flag, mode, bits, pk, big, f, r
vars == <<cnt, flag, mode, bits, pk, big, f, r>>
Mk(n) == [k \in SUBSET (1..(n + 1)) |-> IF k = {} THEN n ELSE n + 1]
TypeOK ==
  /\ cnt \in 0..4
  /\ flag \in BOOLEAN
  /\ mode \in {"a", "b"}
  /\ bits \in SUBSET (1..4)
  /\ pk \in {0, 7, m1}
  /\ big \in {0, 2147483647}
Init ==
  /\ cnt = 0
  /\ flag = FALSE
  /\ mode = "a"
  /\ bits = {}
  /\ pk = 0
  /\ big = 0
  /\ f = [k \in SUBSET {1} |-> 0]
  /\ r = [a |-> [k \in SUBSET {1} |-> 0], b |-> 0]
Step ==
  /\ cnt < 4
  /\ LET g == Mk(cnt + 1)
     IN /\ g[{}] > 0
        /\ cnt' = cnt + 1
        /\ flag' = ~flag
        /\ mode' = IF mode = "a" THEN "b" ELSE "a"
        /\ bits' = bits \cup {cnt + 1}
        /\ pk' = CASE cnt = 0 -> m1 [] cnt = 1 -> 7 [] OTHER -> 0
        /\ big' = IF flag THEN 0 ELSE 2147483647
        /\ f' = g
        /\ r' = [a |-> g, b |-> g[{1}]]
Flip ==
  /\ cnt > 0
  /\ flag' = ~flag
  /\ mode' = IF mode = "a" THEN "b" ELSE "a"
  /\ UNCHANGED <<cnt, bits, pk, big, f, r>>
Next == Step \/ Flip
Spec == Init /\ [][Next]_vars
Inv == TypeOK /\ f[{}] = cnt /\ r.a[{}] = cnt
====
EOF
cat > "$W/specs/FuzzTyped.cfg" << 'EOF'
CONSTANT m1 = m1
SPECIFICATION Spec
INVARIANT Inv
CHECK_DEADLOCK FALSE
EOF

ta() { sed -n "s/^#define $2 \(.*\)$/\1/p" "$D/../rt/$1"; }
[ "$(ta fuzz_rt.c FUZZ_TA_LIMIT)" = "($(ta tlac.c TA_WORDS) - $(ta tlac.c TA_PIN_WORDS))" ] || { echo "FAIL FUZZ_TA_LIMIT differs from TA_PIN_BASE in rt/tlac.c"; exit 1; }

run_case() {
  local mode=$1 sp=$2 mod=$3 cfg=$4
  local outd="$W/out_$mode"
  TLA_OUT="$outd" TLAC_CC_JOBS=${TLAC_CC_JOBS:-1} TLAC_FUZZ_LIB=1 TLAC_FUZZ_CFLAGS="$SAN" CC="$CC" "$T" "$sp" "$mod" "$cfg"
  local od
  od=$(find "$outd/tlac" -type d -name "$cfg" | head -1)
  if [ "$mode" = lazy ] || [ "$mode" = typed ]; then
    head -4 "$od/model.c" | grep -q '^#define TLAC_LAZY_FCN' || { echo "FAIL $mod did not enable TLAC_LAZY_FCN"; exit 1; }
  fi
  if [ "$mode" = typed ]; then
    grep -q '^static const unsigned char tl_typed\[\] = {.*1,.*0,' "$od/model.c" || { echo "FAIL FuzzTyped did not emit mixed typed+boxed tl_typed[]"; exit 1; }
  fi
  "$CC" $SAN -I"$od" "$D/fuzz_rt_test.c" "$od/libtlac_model.a" -pthread -o "$W/test_$mode"
  ASAN_OPTIONS=detect_leaks=1 UBSAN_OPTIONS=print_stacktrace=1:halt_on_error=1 "$W/test_$mode" "$mode"
}

FM=${FM:-$D/../../..}
RUN_ADDRMAN=0
ADDRMAN_DIR=
if [ "$FM" = none ]; then echo "skip addrman (FM=none)"
elif [ -f "$FM/components/addrman/cfgs.py" ]; then ADDRMAN_DIR="$FM/components/addrman"
elif [ -f "$FM/models/addrman/cfgs.py" ]; then ADDRMAN_DIR="$FM/models/addrman"
else echo "FAIL no formal-methods checkout at $FM: set FM=<path> or FM=none"; exit 1
fi
if [ -n "$ADDRMAN_DIR" ]; then
  python3 "$ADDRMAN_DIR/cfgs.py" shared_buckets_core > /dev/null
  RUN_ADDRMAN=1
fi

PIDS=()
LOGS=()

(
  run_case rich "$W/specs" FuzzRich FuzzRich
  ASAN_OPTIONS=detect_leaks=1 UBSAN_OPTIONS=print_stacktrace=1:halt_on_error=1 "$W/test_rich" rich_mt > "$W/mt.out"
  cat "$W/mt.out"
  [ "$(grep -c '^rich mt marker$' "$W/mt.out")" = 1 ] || { echo "FAIL re-executed worker output reached the parent"; exit 1; }
  ASAN_OPTIONS=detect_leaks=1 UBSAN_OPTIONS=print_stacktrace=1:halt_on_error=1 "$W/test_rich" pdeathsig
) > "$W/log_rich" 2>&1 &
PIDS+=($!); LOGS+=("$W/log_rich")

(
  run_case inv "$W/specs" FuzzInv FuzzInv
  ASAN_OPTIONS=detect_leaks=1 UBSAN_OPTIONS=print_stacktrace=1:halt_on_error=1 "$W/test_inv" inv_par
) > "$W/log_inv" 2>&1 &
PIDS+=($!); LOGS+=("$W/log_inv")

( run_case act "$W/specs" FuzzAct FuzzAct ) > "$W/log_act" 2>&1 &
PIDS+=($!); LOGS+=("$W/log_act")

( run_case deadlock "$W/specs" FuzzDead FuzzDead ) > "$W/log_deadlock" 2>&1 &
PIDS+=($!); LOGS+=("$W/log_deadlock")

( run_case pack "$W/specs" FuzzPack FuzzPack ) > "$W/log_pack" 2>&1 &
PIDS+=($!); LOGS+=("$W/log_pack")

( TLAC_ASSERT_LAZY=1 run_case lazy "$W/specs" FuzzLazy FuzzLazy ) > "$W/log_lazy" 2>&1 &
PIDS+=($!); LOGS+=("$W/log_lazy")

( TLAC_ASSERT_LAZY=1 run_case typed "$W/specs" FuzzTyped FuzzTyped ) > "$W/log_typed" 2>&1 &
PIDS+=($!); LOGS+=("$W/log_typed")

if [ "$RUN_ADDRMAN" = 1 ]; then
  ( run_case addrman "$ADDRMAN_DIR/specs" MC_shared_buckets_core shared_buckets_core ) > "$W/log_addrman" 2>&1 &
  PIDS+=($!); LOGS+=("$W/log_addrman")
fi

BAD=0
for idx in "${!PIDS[@]}"; do
  rc=0
  wait "${PIDS[$idx]}" || rc=$?
  cat "${LOGS[$idx]}"
  [ "$rc" = 0 ] || BAD=1
done
[ "$BAD" = 0 ] || exit 1
echo "ALL FUZZ_RT TESTS PASSED"
