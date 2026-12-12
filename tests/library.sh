#!/usr/bin/env bash
set -e
D=$(cd "$(dirname "$0")" && pwd)
T=$D/../tlac.sh
JAR=$TLA2TOOLS
[ -n "$JAR" ] || for J in "$D/../tla2tools.jar" "$D/../../tla2tools.jar"; do [ -f "$J" ] && { JAR=$J; break; }; done
[ -f "$JAR" ] || { echo "no tla2tools.jar"; exit 2; }
W=$(mktemp -d "${TMPDIR:-$PWD}/tlac-lib-test.XXXXXX")
trap 'rm -rf "$W"' EXIT
mkdir -p "$W/spec" "$W/lib1" "$W/lib2" "$W/out"
cat > "$W/lib1/LibA.tla" <<'EOF'
---- MODULE LibA ----
EXTENDS Naturals
LibVal == 4
====
EOF
cat > "$W/lib2/LibA.tla" <<'EOF'
---- MODULE LibA ----
EXTENDS Naturals
LibVal == 7
====
EOF
cat > "$W/lib2/LibB.tla" <<'EOF'
---- MODULE LibB ----
EXTENDS Naturals
LibBVal == 2
====
EOF
cat > "$W/spec/LibMain.tla" <<'EOF'
---- MODULE LibMain ----
EXTENDS Naturals, LibA, LibB
VARIABLE x
Init == x = 0
Next == x < LibVal + LibBVal /\ x' = x + 1
Inv == x <= 6
====
EOF
cat > "$W/spec/LibMain.cfg" <<'EOF'
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
EOF

check_case() {
  local label=$1 lib=$2 exp_rc=$3 exp_states=$4
  local out rc tlc_out tlc_states
  set +e
  out=$(TLA_LIBRARY="$lib" TLA_OUT="$W/out" TLAC_THREADS=1 "$T" "$W/spec" LibMain LibMain 30)
  rc=$?
  set -e
  if [ "$rc" != "$exp_rc" ]; then
    echo "FAIL $label: tlac rc=$rc expected $exp_rc ($out)"
    exit 1
  fi
  if [ "$exp_rc" = 0 ]; then
    echo "$out" | grep -q "${exp_states} distinct states found" || { echo "FAIL $label: states mismatch ($out)"; exit 1; }
    tlc_out=$(java -DTLA-Library="$lib" -cp "$JAR" tlc2.TLC -nowarning -metadir "$W/meta-$label" -deadlock -config "$W/spec/LibMain.cfg" "$W/spec/LibMain.tla" 2>&1)
    echo "$tlc_out" | grep -q "${exp_states} distinct states found" || { echo "FAIL $label: TLC mismatch"; exit 1; }
  else
    echo "$out" | grep -q "Invariant Inv is violated" || { echo "FAIL $label: verdict mismatch ($out)"; exit 1; }
    set +e
    tlc_out=$(java -DTLA-Library="$lib" -cp "$JAR" tlc2.TLC -nowarning -metadir "$W/meta-$label" -deadlock -config "$W/spec/LibMain.cfg" "$W/spec/LibMain.tla" 2>&1)
    set -e
    echo "$tlc_out" | grep -q "Invariant Inv is violated" || { echo "FAIL $label: TLC verdict mismatch"; exit 1; }
  fi
  echo "ok   $label"
}

check_case "lib1_before_lib2" "$W/lib1:$W/lib2" 0 7
check_case "lib2_before_lib1" "$W/lib2:$W/lib1" 12 0
set +e
orc=$(TLA_LIBRARY="$W/lib1:$W/lib2" TLA_OUT="$W/out" TLAC_THREADS=1 TLAC_ORACLE=1 "$T" "$W/spec" LibMain LibMain 30)
rc=$?
set -e
[ "$rc" = 0 ] && echo "$orc" | grep -q "7 distinct states found" || { echo "FAIL oracle_with_lib ($orc)"; exit 1; }
echo "ok   oracle_with_lib"
sed -i 's/LibVal == 4/LibVal == 8/' "$W/lib1/LibA.tla"
check_case "cache_invalidation" "$W/lib1:$W/lib2" 12 0
cat > "$W/spec/LibA.tla" <<'EOF'
---- MODULE LibA ----
EXTENDS Naturals
LibVal == 3
====
EOF
check_case "spec_dir_precedence" "$W/lib1:$W/lib2" 0 6
echo "ALL PASSED"
