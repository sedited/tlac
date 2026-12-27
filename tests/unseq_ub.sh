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
export TLAC_CC_JOBS=8

BASE_CACHE=${XDG_CACHE_HOME:-$HOME/.cache}/tlac
if [ -d "$BASE_CACHE" ]; then
  for p in "$BASE_CACHE"/client-*; do
    [ -e "$p" ] && ln -s "$p" "$W/c/" 2>/dev/null || true
  done
fi

# Verify a generated model (sharded or monolithic) compiles cleanly with:
#   1. Clang -Wall -Wextra -Werror=unsequenced
#   2. GCC   -Wall -Wextra -Werror=sequence-point
#   3. Clang -Werror=unsequenced -fsanitize=undefined -fno-sanitize-recover=undefined
# Optional: run the UBSan binary and assert expected grep pattern.
# Usage: verify_unseq <odir> <label> [extra_cflags] [run_mode: none|run|fuzz] [expect_regex]
verify_unseq() {
  local od=$1 label=$2 xflags=${3:-} rmode=${4:-none} expect=${5:-}
  local tag odir
  tag=$(echo "$od|$label|$xflags|$rmode" | sha256sum | cut -c1-12)
  odir="$W/obj_$tag"
  mkdir -p "$odir/cl" "$odir/gc" "$odir/ub"

  local cw="-Wall -Wextra -Werror=unsequenced -Wno-unused-parameter -Wno-unused-variable"
  local gw="-Wall -Wextra -Werror=sequence-point -Wno-unused-parameter -Wno-unused-variable"
  local ub="-Werror=unsequenced -fsanitize=undefined -fno-sanitize-recover=undefined -Wno-unused-parameter -Wno-unused-variable"

  if [ -f "$od/shards/manifest.txt" ]; then
    local sdir="$od/shards" flags hdr sh
    flags=$(awk -F= '/^FLAGS=/{print $2}' "$sdir/manifest.txt")
    hdr=$(awk -F= '/^HEADER=/{print $2}' "$sdir/manifest.txt")
    # shellcheck disable=SC2086
    clang -O1 -std=gnu11 $flags $xflags $cw -I "$RT" -x c-header "$sdir/$hdr" -o "$odir/cl/$hdr.pch" \
      || fail "clang PCH (-Werror=unsequenced) failed: $label"
    # shellcheck disable=SC2086
    clang -O1 -std=gnu11 $flags $xflags $ub -I "$RT" -x c-header "$sdir/$hdr" -o "$odir/ub/$hdr.pch" \
      || fail "clang UBSan PCH failed: $label"
    local -a ub_objs=()
    while IFS= read -r sh; do
      [ -n "$sh" ] || continue
      # shellcheck disable=SC2086
      clang -O1 -std=gnu11 $flags $xflags $cw -I "$RT" -include-pch "$odir/cl/$hdr.pch" \
        -c "$sdir/$sh" -o "$odir/cl/${sh%.c}.o" \
        || fail "clang -Werror=unsequenced failed: $label/$sh ($xflags)"
      if command -v gcc >/dev/null 2>&1; then
        # shellcheck disable=SC2086
        gcc -O1 -std=gnu11 $flags $xflags $gw -I "$RT" -include "$sdir/$hdr" \
          -c "$sdir/$sh" -o "$odir/gc/${sh%.c}.o" \
          || fail "gcc -Werror=sequence-point failed: $label/$sh ($xflags)"
      fi
      # shellcheck disable=SC2086
      clang -O1 -std=gnu11 $flags $xflags $ub -I "$RT" -include-pch "$odir/ub/$hdr.pch" \
        -c "$sdir/$sh" -o "$odir/ub/${sh%.c}.o" \
        || fail "clang UBSan compile failed: $label/$sh ($xflags)"
      ub_objs+=("$odir/ub/${sh%.c}.o")
    done < <(awk -F= '/^SHARD=/{print $2}' "$sdir/manifest.txt")

    if [ "$rmode" = "run" ]; then
      # shellcheck disable=SC2086
      clang -O1 -std=gnu11 $flags $xflags $ub -I "$RT" -c "$RT/tlac.c" -o "$odir/ub/tlac.o"
      # shellcheck disable=SC2086
      clang -O1 -std=gnu11 $flags $xflags $ub -I "$RT" -c "$RT/bfs.c" -o "$odir/ub/bfs.o"
      clang -fsanitize=undefined -fno-sanitize-recover=undefined -pthread \
        "${ub_objs[@]}" "$odir/ub/tlac.o" "$odir/ub/bfs.o" -o "$odir/ub/model" \
        || fail "clang UBSan link failed: $label"
      local out
      out=$(UBSAN_OPTIONS="halt_on_error=1:print_stacktrace=1" TLAC_THREADS=2 "$odir/ub/model" 2>&1) \
        || fail "UBSan run failed: $label: $out"
      if [ -n "$expect" ]; then
        echo "$out" | grep -qE "$expect" || fail "UBSan output mismatch for $label (want /$expect/): $out"
      fi
    elif [ "$rmode" = "fuzz" ]; then
      # shellcheck disable=SC2086
      clang -O1 -std=gnu11 $flags $xflags $ub -I "$RT" -c "$RT/tlac.c" -o "$odir/ub/tlac.o"
      # shellcheck disable=SC2086
      clang -O1 -std=gnu11 $flags $xflags $ub -I "$RT" -c "$RT/fuzz_rt.c" -o "$odir/ub/fuzz_rt.o"
      ar rcs "$odir/ub/libfuzz.a" "${ub_objs[@]}" "$odir/ub/tlac.o" "$odir/ub/fuzz_rt.o"
    fi
  else
    local mc="$od/model.c"
    [ -f "$mc" ] || fail "missing model.c in $od ($label)"
    # shellcheck disable=SC2086
    clang -O1 -std=gnu11 $xflags $cw -I "$RT" -c "$mc" -o "$odir/cl/model.o" \
      || fail "clang -Werror=unsequenced failed: $label ($xflags)"
    if command -v gcc >/dev/null 2>&1; then
      # shellcheck disable=SC2086
      gcc -O1 -std=gnu11 $xflags $gw -I "$RT" -c "$mc" -o "$odir/gc/model.o" \
        || fail "gcc -Werror=sequence-point failed: $label ($xflags)"
    fi
    # shellcheck disable=SC2086
    clang -O1 -std=gnu11 $xflags $ub -I "$RT" -c "$mc" -o "$odir/ub/model.o" \
      || fail "clang UBSan compile failed: $label ($xflags)"

    if [ "$rmode" = "run" ]; then
      local mflags=""
      grep -q '^#define TLAC_LAZY_FCN 1$' "$mc" && mflags="$mflags -DTLAC_LAZY_FCN=1"
      grep -q '^#define TLAC_ANY 1$' "$mc" && mflags="$mflags -DTLAC_ANY=1"
      # shellcheck disable=SC2086
      clang -O1 -std=gnu11 $mflags $xflags $ub -I "$RT" -c "$RT/tlac.c" -o "$odir/ub/tlac.o"
      # shellcheck disable=SC2086
      clang -O1 -std=gnu11 $mflags $xflags $ub -I "$RT" -c "$RT/bfs.c" -o "$odir/ub/bfs.o"
      clang -fsanitize=undefined -fno-sanitize-recover=undefined -pthread \
        "$odir/ub/model.o" "$odir/ub/tlac.o" "$odir/ub/bfs.o" -o "$odir/ub/model" \
        || fail "clang UBSan link failed: $label"
      local out
      out=$(UBSAN_OPTIONS="halt_on_error=1:print_stacktrace=1" TLAC_THREADS=1 "$odir/ub/model" 2>&1) \
        || fail "UBSan run failed: $label: $out"
      if [ -n "$expect" ]; then
        echo "$out" | grep -qE "$expect" || fail "UBSan output mismatch for $label (want /$expect/): $out"
      fi
    elif [ "$rmode" = "fuzz" ]; then
      local mflags=""
      grep -q '^#define TLAC_LAZY_FCN 1$' "$mc" && mflags="$mflags -DTLAC_LAZY_FCN=1"
      grep -q '^#define TLAC_ANY 1$' "$mc" && mflags="$mflags -DTLAC_ANY=1"
      # shellcheck disable=SC2086
      clang -O1 -std=gnu11 $mflags $xflags $ub -I "$RT" -c "$RT/tlac.c" -o "$odir/ub/tlac.o"
      # shellcheck disable=SC2086
      clang -O1 -std=gnu11 $mflags $xflags $ub -I "$RT" -c "$RT/fuzz_rt.c" -o "$odir/ub/fuzz_rt.o"
      ar rcs "$odir/ub/libfuzz.a" "$odir/ub/model.o" "$odir/ub/tlac.o" "$odir/ub/fuzz_rt.o"
    fi
  fi
}

# ============================================================================
# 1. Real bitcoin-core-formal-methods models:
#    Serve/all_messages_full, Serve/limited_serving, ConnectPipe/basic_f2c0, chain/live
# ============================================================================
CP_LIB="$FM/lib:$FM/components/coinscache/specs:$FM/components/blockcheck/specs:$FM/components/msgflow/specs"
if [ -d "$FM/models/serve/specs" ]; then
  for pair in "MC_all_messages_full all_messages_full" "MC_limited_serving limited_serving"; do
    set -- $pair
    TLA_LIBRARY="$CP_LIB" TLA_OUT="$W/o/sv_$2" TLAC_BUILD_ONLY=1 "$T" "$FM/models/serve/specs" "$1" "$2" 60 >/dev/null
    sod=$(out_dir "$W/o/sv_$2" "$2")
    verify_unseq "$sod" "Serve/$2" "" none
    echo "ok   Serve/$2 (0 -Wunsequenced clang, 0 -Wsequence-point gcc, UBSan clean compile)"
  done
fi

if [ -d "$FM/models/connectpipe/specs" ]; then
  TLA_LIBRARY="$CP_LIB" TLA_OUT="$W/o/cp_basic" TLAC_BUILD_ONLY=1 "$T" "$FM/models/connectpipe/specs" ConnectPipe basic_f2c0 60 >/dev/null
  cpod=$(out_dir "$W/o/cp_basic" basic_f2c0)
  verify_unseq "$cpod" "ConnectPipe/basic_f2c0" "" run "1219 distinct states found"
  echo "ok   ConnectPipe/basic_f2c0 (0 -Wunsequenced clang, 0 -Wsequence-point gcc, UBSan run: 1219 states)"
fi

if [ -d "$FM/components/chain/specs" ]; then
  CHAIN_LIB="$FM/lib:$FM/components/versionbits/specs:$FM/components/blockcheck/specs"
  TLA_LIBRARY="$CHAIN_LIB" TLA_OUT="$W/o/chain_live" TLAC_BUILD_ONLY=1 "$T" "$FM/components/chain/specs" MCChainSelect live 60 >/dev/null
  chod=$(out_dir "$W/o/chain_live" live)
  verify_unseq "$chod" "chain/live" "" none
  echo "ok   chain/live (0 -Wunsequenced clang, 0 -Wsequence-point gcc, UBSan clean compile)"
fi

# ============================================================================
# 2. Stress Spec (a): 5-deep diamond LET chain
#    - strict diamond (eager init)
#    - lazy branching diamond (tl_th / tl_force)
#    - lazy diamond under INSTANCE (x.subst != null -> tl_mset fallback)
#    - BLetFn duplicating single-ref lazy LET
# ============================================================================
mkdir -p "$W/sp/diamond"
cat > "$W/sp/diamond/DiamondSub.tla" <<'EOF'
---- MODULE DiamondSub ----
EXTENDS Integers
CONSTANT K
Comb(a, b) == a + b
SubLazy(y) ==
  LET L1 == K \div y
      L2 == L1 + L1
      L3 == L2 + L2
      L4 == L3 + L3
      L5 == L4 + L4
  IN y /= 0 /\ (Comb(L5, L5) = 32 * (K \div y)) /\ (L5 + L5 = 32 * (K \div y))
====
EOF
cat > "$W/sp/diamond/Diamond5.tla" <<'EOF'
---- MODULE Diamond5 ----
EXTENDS Integers
VARIABLES x, y
I == INSTANCE DiamondSub WITH K <- 12
PairSum(a, b) == a + b

StrictDiamond(v) ==
  LET L1 == v + 1
      L2 == L1 + 1
      L3 == L2 + 1
      L4 == L3 + 1
      L5 == L4 + 1
  IN PairSum(L5, L5) + (L5 + L5)

LazyDiamond(v) ==
  LET L1 == 12 \div v
      L2 == L1 + L1
      L3 == L2 + L2
      L4 == L3 + L3
      L5 == L4 + L4
  IN v /= 0 /\ (PairSum(L5, L5) = 32 * (12 \div v)) /\ (L5 + L5 = 32 * (12 \div v))

LetFnDup(v) ==
  LET a == 12 \div v
      g(k) == a + k
  IN v /= 0 /\ (PairSum(g(1), g(2)) = 2 * (12 \div v) + 3)

Init == x = 0 /\ y = 0
Next ==
  \/ (y < 4 /\ y' = y + 1 /\ x' = StrictDiamond(y))
  \/ (y > 0 /\ LazyDiamond(y) /\ I!SubLazy(y) /\ LetFnDup(y) /\ y' = y /\ x' = StrictDiamond(y))
Inv == x >= 0 /\ (y = 0 \/ (LazyDiamond(y) /\ I!SubLazy(y) /\ LetFnDup(y)))
====
EOF
cat > "$W/sp/diamond/Diamond5.cfg" <<'EOF'
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
EOF

TLA_OUT="$W/o/diamond" TLAC_BUILD_ONLY=1 "$T" "$W/sp/diamond" Diamond5 Diamond5 30 >/dev/null
dod=$(out_dir "$W/o/diamond" Diamond5)
grep -q 'tl_force(' "$dod/model.c" || fail "Diamond5 did not exercise tl_force thunk path"
grep -q 'tl_mset(' "$dod/model.c" || fail "Diamond5 did not exercise tl_mset INSTANCE fallback path"
verify_unseq "$dod" "Diamond5/default" "" run "9 distinct states found"
verify_unseq "$dod" "Diamond5/TLAC_COUNT" "-DTLAC_COUNT" run "9 distinct states found"
verify_unseq "$dod" "Diamond5/TLAC_FUZZ" "-DTLAC_FUZZ" fuzz
TLA_OUT="$W/o/diamond_nf" TLAC_NOFAST=1 TLAC_BUILD_ONLY=1 "$T" "$W/sp/diamond" Diamond5 Diamond5 30 >/dev/null
verify_unseq "$(out_dir "$W/o/diamond_nf" Diamond5)" "Diamond5/TLAC_NOFAST" "" run "9 distinct states found"
echo "ok   stress_a_diamond5 (strict + lazy + INSTANCE + BLetFn + COUNT + FUZZ + NOFAST: 9 states)"

# ============================================================================
# 3. Stress Spec (b): Short-circuit error suppression
#    - LET x == 1 \div 0 IN FALSE /\ (x = x)
#    - LET x == 1 \div y IN y /= 0 /\ (x + x = 2)
#    - TRUE \/ (x = x), FALSE => (x + x = 0), IF y = 0 THEN 0 ELSE x + x
#    - [f EXCEPT ![99] = x + x] with x == 1 \div 0 (out-of-domain EXCEPT)
#    - Chained lazy LET + INSTANCE lazy LET
# ============================================================================
mkdir -p "$W/sp/short"
cat > "$W/sp/short/ShortSub.tla" <<'EOF'
---- MODULE ShortSub ----
EXTENDS Integers
CONSTANT C
SubGuard(y) ==
  LET x == C \div y
  IN y /= 0 /\ (x + x = 2 * (C \div y))
====
EOF
cat > "$W/sp/short/ShortCircuitErr.tla" <<'EOF'
---- MODULE ShortCircuitErr ----
EXTENDS Integers
VARIABLES y, f
I == INSTANCE ShortSub WITH C <- 1

BadAnd == LET x == 1 \div 0 IN FALSE /\ (x = x)
BadOr  == LET x == 1 \div 0 IN TRUE \/ (x = x)
BadImp == LET x == 1 \div 0 IN FALSE => (x + x = 0)
GuardDiv(v) == LET x == 1 \div v IN v /= 0 /\ (x + x = 2)
GuardChain(v) ==
  LET x == 1 \div v
      z == x + 1
  IN v /= 0 /\ (z + z = 4)
GuardIte(v) == LET x == 1 \div v IN IF v = 0 THEN 0 ELSE x + x
ExcOod == LET x == 1 \div 0 IN [f EXCEPT ![99] = x + x]

Init == y = 0 /\ f = [k \in {1, 2} |-> k]
Next ==
  /\ ~BadAnd /\ BadOr /\ BadImp
  /\ (y = 0 => (GuardIte(y) = 0 /\ ~GuardDiv(y) /\ ~GuardChain(y) /\ ~I!SubGuard(y)))
  /\ (y = 1 => (GuardIte(y) = 2 /\ GuardDiv(y) /\ GuardChain(y) /\ I!SubGuard(y)))
  /\ f' = ExcOod
  /\ y' = IF y = 0 THEN 1 ELSE 0
Inv == ~BadAnd /\ BadOr /\ BadImp /\ (y = 0 \/ (GuardDiv(y) /\ GuardChain(y) /\ I!SubGuard(y)))
====
EOF
cat > "$W/sp/short/ShortCircuitErr.cfg" <<'EOF'
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
EOF

TLA_OUT="$W/o/short" TLAC_BUILD_ONLY=1 "$T" "$W/sp/short" ShortCircuitErr ShortCircuitErr 30 >/dev/null
shod=$(out_dir "$W/o/short" ShortCircuitErr)
verify_unseq "$shod" "ShortCircuitErr/default" "" run "2 distinct states found"
TLA_OUT="$W/o/short_nf" TLAC_NOFAST=1 TLAC_BUILD_ONLY=1 "$T" "$W/sp/short" ShortCircuitErr ShortCircuitErr 30 >/dev/null
verify_unseq "$(out_dir "$W/o/short_nf" ShortCircuitErr)" "ShortCircuitErr/TLAC_NOFAST" "" run "2 distinct states found"
echo "ok   stress_b_short_circuit (div-by-0 suppressed across /\\, \\/, =>, IF, EXCEPT, chain, INSTANCE: 2 states)"

# ============================================================================
# 4. Stress Spec (c): BExpr multi-use memo (non-strict parameter passed twice
#    to inlined action operator, plus nested BExpr + INSTANCE)
# ============================================================================
mkdir -p "$W/sp/bexpr"
cat > "$W/sp/bexpr/BExprMemo.tla" <<'EOF'
---- MODULE BExprMemo ----
EXTENDS Integers, Sequences
VARIABLES x, y
Comb(a, b) == Head(a) + Head(b)
ActInlined(p) ==
  \/ (y = 0 /\ x' = 0 /\ y' = 1)
  \/ (y /= 0 /\ (p = p) /\ (Comb(p, p) = 2) /\ x' = Head(p) + Head(p) /\ y' = 0)
ActNested(p, q) ==
  \/ (y = 0 /\ x' = 0 /\ y' = 1)
  \/ (y /= 0 /\ (Comb(p, q) + Comb(q, p) = 4) /\ x' = Head(p) + Head(q) /\ y' = 0)

Init == x = 0 /\ y = 0
Next ==
  \/ ActInlined(<<1 \div y, 2 \div y>>)
  \/ ActNested(<<1 \div y>>, <<1 \div y>>)
Inv == x \in {0, 2} /\ y \in {0, 1}
====
EOF
cat > "$W/sp/bexpr/BExprMemo.cfg" <<'EOF'
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
EOF

TLA_OUT="$W/o/bexpr" TLAC_BUILD_ONLY=1 "$T" "$W/sp/bexpr" BExprMemo BExprMemo 30 >/dev/null
beod=$(out_dir "$W/o/bexpr" BExprMemo)
grep -q 'tl_mset(&' "$beod/model.c" || fail "BExprMemo did not exercise BExpr tl_mset path"
verify_unseq "$beod" "BExprMemo/default" "" run "3 distinct states found"
verify_unseq "$beod" "BExprMemo/TLAC_COUNT" "-DTLAC_COUNT" run "3 distinct states found"
verify_unseq "$beod" "BExprMemo/TLAC_FUZZ" "-DTLAC_FUZZ" fuzz
TLA_OUT="$W/o/bexpr_nf" TLAC_NOFAST=1 TLAC_BUILD_ONLY=1 "$T" "$W/sp/bexpr" BExprMemo BExprMemo 30 >/dev/null
verify_unseq "$(out_dir "$W/o/bexpr_nf" BExprMemo)" "BExprMemo/TLAC_NOFAST" "" run "3 distinct states found"
echo "ok   stress_c_bexpr_memo (inlined BExpr multi-use + COUNT + FUZZ + NOFAST: 3 states)"

# ============================================================================
# 5. Stress Spec (d): BLet inside TLAC_LAZY_FCN / lztArg + useBind in same call
#    + remapLzEnv (_lm0) multi-use inside lazy function body
# ============================================================================
mkdir -p "$W/sp/lzf"
cat > "$W/sp/lzf/LazyFcnMemo.tla" <<'EOF'
---- MODULE LazyFcnMemo ----
EXTENDS Integers
VARIABLES x, y

\* Param a is strict (evaluated via useBind), param b is lazy (only DOMAIN used -> lztArg)
MixUse(a, b) == (IF a[1] > 0 THEN 1 \in DOMAIN b ELSE FALSE)

Init == x = 0 /\ y = 1
Next ==
  LET base == 10 \div y
      f == [k \in 1..64 |-> IF k = 64 THEN 1 \div y ELSE k + base + base]
  IN /\ y /= 0
     /\ MixUse(f, f)
     /\ x' = f[1] + f[2]
     /\ y' = IF y = 1 THEN 2 ELSE 1
Inv ==
  LET base == 10 \div y
      f == [k \in 1..64 |-> IF k = 64 THEN 1 \div y ELSE k + base + base]
  IN y /= 0 /\ MixUse(f, f) /\ (f[1] + f[1] = 2 * (1 + 2 * (10 \div y)))
====
EOF
cat > "$W/sp/lzf/LazyFcnMemo.cfg" <<'EOF'
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
EOF

TLA_OUT="$W/o/lzf" TLAC_BUILD_ONLY=1 "$T" "$W/sp/lzf" LazyFcnMemo LazyFcnMemo 30 >/dev/null
lzod=$(out_dir "$W/o/lzf" LazyFcnMemo)
grep -q 'TLAC_LAZY_FCN' "$lzod/model.c" || fail "LazyFcnMemo did not emit TLAC_LAZY_FCN"
verify_unseq "$lzod" "LazyFcnMemo/default" "" run "3 distinct states found"
verify_unseq "$lzod" "LazyFcnMemo/TLAC_ASSERT_LAZY" "-DTLAC_ASSERT_LAZY" run "3 distinct states found"
verify_unseq "$lzod" "LazyFcnMemo/TLAC_COUNT" "-DTLAC_COUNT" run "3 distinct states found"
verify_unseq "$lzod" "LazyFcnMemo/TLAC_FUZZ" "-DTLAC_FUZZ" fuzz
TLA_OUT="$W/o/lzf_nf" TLAC_NOFAST=1 TLAC_BUILD_ONLY=1 "$T" "$W/sp/lzf" LazyFcnMemo LazyFcnMemo 30 >/dev/null
verify_unseq "$(out_dir "$W/o/lzf_nf" LazyFcnMemo)" "LazyFcnMemo/TLAC_NOFAST" "" run "3 distinct states found"
echo "ok   stress_d_lazy_fcn (TLAC_LAZY_FCN lztArg+useBind + remapLzEnv + ASSERT_LAZY + COUNT + FUZZ + NOFAST: 3 states)"

echo "ALL UNSEQ UB TESTS PASSED (0 -Wunsequenced, 0 -Wsequence-point, 0 UBSan errors)"
