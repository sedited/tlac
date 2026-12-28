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

command -v clang >/dev/null 2>&1 || { echo "FAIL: clang not found" >&2; exit 2; }
command -v gcc >/dev/null 2>&1 || { echo "FAIL: gcc not found" >&2; exit 2; }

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
#   1. Clang -Wall -Wextra -Werror=unsequenced -Werror=missing-prototypes
#   2. GCC   -Wall -Wextra -Werror=sequence-point -Werror=missing-prototypes
#   3. Clang -Werror=unsequenced -fsanitize=undefined -fno-sanitize-recover=undefined
# Optional: run the UBSan binary and assert expected grep pattern (and optional exit code).
# Usage: verify_unseq <odir> <label> [extra_cflags] [run_mode: none|run|fuzz] [expect_regex] [expect_rc]
verify_unseq() {
  local od=$1 label=$2 xflags=${3:-} rmode=${4:-none} expect=${5:-} expect_rc=${6:-0}
  local tag odir
  tag=$(echo "$od|$label|$xflags|$rmode|$expect_rc" | sha256sum | cut -c1-12)
  odir="$W/obj_$tag"
  mkdir -p "$odir/cl" "$odir/gc" "$odir/ub"

  local cw="-Wall -Wextra -Werror=unsequenced -Werror=missing-prototypes -Wno-unused-parameter -Wno-unused-variable"
  local gw="-Wall -Wextra -Werror=sequence-point -Werror=missing-prototypes -Wno-unused-parameter -Wno-unused-variable"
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
      local mp=""
      case "$sh" in s_ops_*.c|s_act_*.c|live*.c) mp="-Werror=missing-prototypes" ;; esac
      # shellcheck disable=SC2086
      clang -O1 -std=gnu11 $flags $xflags -Wall -Wextra -Werror=unsequenced $mp -Wno-unused-parameter -Wno-unused-variable -I "$RT" -include-pch "$odir/cl/$hdr.pch" \
        -c "$sdir/$sh" -o "$odir/cl/${sh%.c}.o" \
        || fail "clang -Werror=unsequenced/-Werror=missing-prototypes failed: $label/$sh ($xflags)"
      # shellcheck disable=SC2086
      gcc -O1 -std=gnu11 $flags $xflags -Wall -Wextra -Werror=sequence-point $mp -Wno-unused-parameter -Wno-unused-variable -I "$RT" -include "$sdir/$hdr" \
        -c "$sdir/$sh" -o "$odir/gc/${sh%.c}.o" \
        || fail "gcc -Werror=sequence-point/-Werror=missing-prototypes failed: $label/$sh ($xflags)"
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
      local out rc=0
      out=$(UBSAN_OPTIONS="halt_on_error=1:print_stacktrace=1" TLAC_THREADS=2 "$odir/ub/model" 2>&1) || rc=$?
      [ "$rc" = "$expect_rc" ] || fail "UBSan run rc=$rc (want $expect_rc) for $label: $out"
      if [ -n "$expect" ]; then
        echo "$out" | grep -qE "$expect" || fail "UBSan output mismatch for $label (want /$expect/): $out"
      fi
      LAST_UB_OUT=$out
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
      || fail "clang -Werror=unsequenced/-Werror=missing-prototypes failed: $label ($xflags)"
    # shellcheck disable=SC2086
    gcc -O1 -std=gnu11 $xflags $gw -I "$RT" -c "$mc" -o "$odir/gc/model.o" \
      || fail "gcc -Werror=sequence-point/-Werror=missing-prototypes failed: $label ($xflags)"
    # shellcheck disable=SC2086
    clang -O1 -std=gnu11 $xflags $ub -I "$RT" -c "$mc" -o "$odir/ub/model.o" \
      || fail "clang UBSan compile failed: $label ($xflags)"

    if [ "$rmode" = "run" ]; then
      local mflags=""
      grep -q '^#define TLAC_ANY 1$' "$mc" && mflags="$mflags -DTLAC_ANY=1"
      # shellcheck disable=SC2086
      clang -O1 -std=gnu11 $mflags $xflags $ub -I "$RT" -c "$RT/tlac.c" -o "$odir/ub/tlac.o"
      # shellcheck disable=SC2086
      clang -O1 -std=gnu11 $mflags $xflags $ub -I "$RT" -c "$RT/bfs.c" -o "$odir/ub/bfs.o"
      clang -fsanitize=undefined -fno-sanitize-recover=undefined -pthread \
        "$odir/ub/model.o" "$odir/ub/tlac.o" "$odir/ub/bfs.o" -o "$odir/ub/model" \
        || fail "clang UBSan link failed: $label"
      local out rc=0
      out=$(UBSAN_OPTIONS="halt_on_error=1:print_stacktrace=1" TLAC_THREADS=1 "$odir/ub/model" 2>&1) || rc=$?
      [ "$rc" = "$expect_rc" ] || fail "UBSan run rc=$rc (want $expect_rc) for $label: $out"
      if [ -n "$expect" ]; then
        echo "$out" | grep -qE "$expect" || fail "UBSan output mismatch for $label (want /$expect/): $out"
      fi
      LAST_UB_OUT=$out
    elif [ "$rmode" = "fuzz" ]; then
      local mflags=""
      grep -q '^#define TLAC_ANY 1$' "$mc" && mflags="$mflags -DTLAC_ANY=1"
      # shellcheck disable=SC2086
      clang -O1 -std=gnu11 $mflags $xflags $ub -I "$RT" -c "$RT/tlac.c" -o "$odir/ub/tlac.o"
      # shellcheck disable=SC2086
      clang -O1 -std=gnu11 $mflags $xflags $ub -I "$RT" -c "$RT/fuzz_rt.c" -o "$odir/ub/fuzz_rt.o"
      ar rcs "$odir/ub/libfuzz.a" "$odir/ub/model.o" "$odir/ub/tlac.o" "$odir/ub/fuzz_rt.o"
    fi
  fi
}

LAST_UB_OUT=""

# ============================================================================
# 1. Real bitcoin-core-formal-methods models (sharded):
#    Serve/all_messages_full, Serve/limited_serving, ConnectPipe/basic_f2c0, chain/live
# ============================================================================
CP_LIB="$FM/lib:$FM/components/coinscache/specs:$FM/components/blockcheck/specs:$FM/components/msgflow/specs"
if [ -d "$FM/models/serve/specs" ]; then
  for pair in "MC_all_messages_full all_messages_full" "MC_limited_serving limited_serving"; do
    set -- $pair
    TLA_LIBRARY="$CP_LIB" TLA_OUT="$W/o/sv_$2" TLAC_BUILD_ONLY=1 "$T" "$FM/models/serve/specs" "$1" "$2" 60 >/dev/null
    sod=$(out_dir "$W/o/sv_$2" "$2")
    verify_unseq "$sod" "Serve/$2" "" none
    echo "ok   Serve/$2 (sharded: 0 clang/gcc seq/proto warnings, UBSan clean compile)"
  done
fi

if [ -d "$FM/models/connectpipe/specs" ]; then
  TLA_LIBRARY="$CP_LIB" TLA_OUT="$W/o/cp_basic" TLAC_BUILD_ONLY=1 "$T" "$FM/models/connectpipe/specs" ConnectPipe basic_f2c0 60 >/dev/null
  cpod=$(out_dir "$W/o/cp_basic" basic_f2c0)
  verify_unseq "$cpod" "ConnectPipe/basic_f2c0" "" run "1219 distinct states found"
  echo "ok   ConnectPipe/basic_f2c0 (sharded: 0 clang/gcc seq/proto warnings, UBSan run: 1219 states)"
fi

if [ -d "$FM/components/chain/specs" ]; then
  CHAIN_LIB="$FM/lib:$FM/components/versionbits/specs:$FM/components/blockcheck/specs"
  TLA_LIBRARY="$CHAIN_LIB" TLA_OUT="$W/o/chain_live" TLAC_BUILD_ONLY=1 "$T" "$FM/components/chain/specs" MCChainSelect live 60 >/dev/null
  chod=$(out_dir "$W/o/chain_live" live)
  verify_unseq "$chod" "chain/live" "" none
  echo "ok   chain/live (sharded: 0 clang/gcc seq/proto warnings, UBSan clean compile)"
fi

# ============================================================================
# 2. Stress Spec (a): 5-deep diamond LET chain
#    - strict diamond (eager init)
#    - lazy branching diamond (tl_th / tl_force)
#    - lazy diamond under INSTANCE (x.subst != null -> mf_* memoFn)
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
grep -q 'mf_' "$dod/model.c" || fail "Diamond5 did not exercise mf_* memoFn path"
verify_unseq "$dod" "Diamond5/default" "" run "9 distinct states found"
verify_unseq "$dod" "Diamond5/TLAC_COUNT" "-DTLAC_COUNT" run "9 distinct states found"
verify_unseq "$dod" "Diamond5/TLAC_FUZZ" "-DTLAC_FUZZ" fuzz
TLA_OUT="$W/o/diamond_nf" TLAC_NOFAST=1 TLAC_BUILD_ONLY=1 "$T" "$W/sp/diamond" Diamond5 Diamond5 30 >/dev/null
verify_unseq "$(out_dir "$W/o/diamond_nf" Diamond5)" "Diamond5/TLAC_NOFAST" "" run "9 distinct states found"
echo "ok   stress_a_diamond5 (strict + lazy + INSTANCE mf_* + BLetFn + COUNT + FUZZ + NOFAST: 9 states)"

# ============================================================================
# 3. Stress Spec (b): Short-circuit error suppression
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
# 4. Stress Spec (c): BExpr multi-use memo + single-evaluation across sibling args
# ============================================================================
mkdir -p "$W/sp/bexpr"
cat > "$W/sp/bexpr/BExprMemo.tla" <<'EOF'
---- MODULE BExprMemo ----
EXTENDS Integers, Sequences, TLC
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
  \/ ActInlined(Print("BEXPR_ONCE", <<1 \div y, 2 \div y>>))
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
grep -q 'mf_' "$beod/model.c" || fail "BExprMemo did not exercise BExpr mf_* path"
verify_unseq "$beod" "BExprMemo/default" "" run "3 distinct states found"
cnt_be=$(echo "$LAST_UB_OUT" | grep -c '"BEXPR_ONCE"' || true)
[ "$cnt_be" = "1" ] || fail "BExprMemo evaluated Print(\"BEXPR_ONCE\", ...) $cnt_be times across sibling args (expected 1)"
verify_unseq "$beod" "BExprMemo/TLAC_COUNT" "-DTLAC_COUNT" run "3 distinct states found"
verify_unseq "$beod" "BExprMemo/TLAC_FUZZ" "-DTLAC_FUZZ" fuzz
TLA_OUT="$W/o/bexpr_nf" TLAC_NOFAST=1 TLAC_BUILD_ONLY=1 "$T" "$W/sp/bexpr" BExprMemo BExprMemo 30 >/dev/null
verify_unseq "$(out_dir "$W/o/bexpr_nf" BExprMemo)" "BExprMemo/TLAC_NOFAST" "" run "3 distinct states found"
echo "ok   stress_c_bexpr_memo (BExpr mf_* single-eval prints=1 + COUNT + FUZZ + NOFAST: 3 states)"

# ============================================================================
# 5. Stress Spec (d): BLet inside lazy fcn / lztArg + useBind + _lm0 +
#    RedTeam Critical #2 (LazyThunkDeadBranch & LazyThunkGuarded with y=0!)
# ============================================================================
mkdir -p "$W/sp/lzf"
cat > "$W/sp/lzf/LazyFcnMemo.tla" <<'EOF'
---- MODULE LazyFcnMemo ----
EXTENDS Integers
VARIABLES x, y

MixUse(a, b) == (IF a[1] > 0 THEN 1 \in DOMAIN b ELSE FALSE)

DeadBranchOk ==
  LET base == 1 \div 0
      f == [k \in 1..64 |-> IF k = 1 THEN 42 ELSE base + base]
  IN f[1] = 42

MkGuarded(b) == [k \in 1..64 |-> IF y = 0 THEN 0 ELSE k + b + b]

RECURSIVE RecPick(_, _)
RecPick(f, n) == IF n = 0 THEN f[1] ELSE RecPick(f, n - 1)

GuardedOk ==
  LET base == 10 \div y
      f == MkGuarded(base)
      r == LET b2 == 10 \div y
           IN RecPick(IF y = 0 THEN [k \in 1..2 |-> 0] ELSE IF b2 + b2 > 0 THEN [k \in 1..2 |-> 1] ELSE [k \in 1..2 |-> 2], 0)
  IN (IF y = 0 THEN TRUE ELSE base >= 0) /\ f[1] = (IF y = 0 THEN 0 ELSE 1 + 2 * (10 \div y)) /\ r = (IF y = 0 THEN 0 ELSE 1)

Init == x = 0 /\ y = 0
Next ==
  \/ (y = 0 /\ DeadBranchOk /\ GuardedOk /\ x' = 1 /\ y' = 1)
  \/ (y /= 0 /\ DeadBranchOk /\ GuardedOk /\
      (LET base == 10 \div y
           f == [k \in 1..64 |-> IF k = 64 THEN 1 \div y ELSE k + base + base]
       IN MixUse(f, f) /\ x' = f[1] + f[2] /\ y' = IF y = 1 THEN 2 ELSE 0))
Inv ==
  /\ DeadBranchOk
  /\ GuardedOk
  /\ (y = 0 \/ (LET base == 10 \div y
                    f == [k \in 1..64 |-> IF k = 64 THEN 1 \div y ELSE k + base + base]
                IN MixUse(f, f) /\ (f[1] + f[1] = 2 * (1 + 2 * (10 \div y)))))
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
grep -q 'mk_lzf(' "$lzod/model.c" || fail "LazyFcnMemo did not emit mk_lzf"
grep -q 'mk_lzt(' "$lzod/model.c" || fail "LazyFcnMemo did not emit mk_lzt for lazy LET/param"
verify_unseq "$lzod" "LazyFcnMemo/default" "" run "4 distinct states found"
verify_unseq "$lzod" "LazyFcnMemo/TLAC_ASSERT_LAZY" "-DTLAC_ASSERT_LAZY" run "4 distinct states found"
verify_unseq "$lzod" "LazyFcnMemo/TLAC_COUNT" "-DTLAC_COUNT" run "4 distinct states found"
verify_unseq "$lzod" "LazyFcnMemo/TLAC_FUZZ" "-DTLAC_FUZZ" fuzz
TLA_OUT="$W/o/lzf_nf" TLAC_NOFAST=1 TLAC_BUILD_ONLY=1 "$T" "$W/sp/lzf" LazyFcnMemo LazyFcnMemo 30 >/dev/null
verify_unseq "$(out_dir "$W/o/lzf_nf" LazyFcnMemo)" "LazyFcnMemo/TLAC_NOFAST" "" run "4 distinct states found"
echo "ok   stress_d_lazy_fcn (zero-mode lazy + _lm0 + DeadBranch + Guarded(y=0) + ASSERT_LAZY + COUNT + FUZZ + NOFAST: 4 states)"

# ============================================================================
# 6. RedTeam Critical #1: trivialSafe must NOT eager-eval failing constDef,
#    primed unassigned variable, or .cfg-overridden CONSTANT
# ============================================================================
mkdir -p "$W/sp/tsafe"
cat > "$W/sp/tsafe/TrivialSafeReg.tla" <<'EOF'
---- MODULE TrivialSafeReg ----
EXTENDS Integers
VARIABLES x, y

Boom == 1 \div 0
BadOp == 0
StateBoom == 1 \div x

Init == x = 0 /\ y = 0
Next ==
  /\ x' = 1 - x
  /\ (LET v == y IN TRUE \/ (v = 1))'
  /\ y' = 1 - y
Inv ==
  /\ (LET b == Boom IN FALSE /\ (b = b)) = FALSE
  /\ (LET c == BadOp IN FALSE /\ (c = c)) = FALSE
====
EOF
cat > "$W/sp/tsafe/TrivialSafeReg.cfg" <<'EOF'
INIT Init
NEXT Next
INVARIANT Inv
CONSTANT BadOp <- StateBoom
CHECK_DEADLOCK FALSE
EOF

TLA_OUT="$W/o/tsafe" TLAC_BUILD_ONLY=1 "$T" "$W/sp/tsafe" TrivialSafeReg TrivialSafeReg 30 >/dev/null
verify_unseq "$(out_dir "$W/o/tsafe" TrivialSafeReg)" "TrivialSafeReg" "" run "2 distinct states found"
echo "ok   reg_crit1_trivialSafe (failing constDef, primed unassigned var, cfg-overridden op all suppressed: 2 states)"

# ============================================================================
# 7. RedTeam Critical #3: assignInto() must handle letPrimed & rfsBody
# ============================================================================
mkdir -p "$W/sp/assignp"
cat > "$W/sp/assignp/AssignIntoLetPrimed.tla" <<'EOF'
---- MODULE AssignIntoLetPrimed ----
EXTENDS Integers
VARIABLES x, r

TypeOK == x \in 0..2 /\ r \in [a: 1..4, b: 1..4]
Init == x = 0 /\ r = [a |-> 1, b |-> 2]
Next ==
  /\ x' = (x + 1) % 3
  /\ r' = (LET v == x + 1
               rf[n \in 0..2] == IF n = 0 THEN 0 ELSE rf[n - 1] + 1
           IN [a |-> v + rf[0], b |-> v'])
Inv == r.b = ((r.a - 1 + 1) % 3) + 1
====
EOF
cat > "$W/sp/assignp/AssignIntoLetPrimed.cfg" <<'EOF'
INIT Init
NEXT Next
INVARIANTS TypeOK Inv
CHECK_DEADLOCK FALSE
EOF

TLA_OUT="$W/o/assignp" TLAC_BUILD_ONLY=1 "$T" "$W/sp/assignp" AssignIntoLetPrimed AssignIntoLetPrimed 30 >/dev/null
verify_unseq "$(out_dir "$W/o/assignp" AssignIntoLetPrimed)" "AssignIntoLetPrimed" "" run "4 distinct states found"
echo "ok   reg_crit3_assignInto_letPrimed (r' = LET v == x+1 IN [a |-> v, b |-> v'] preserves Inv: 4 states)"

# ============================================================================
# 8. RedTeam High #4 & #5: strict() .cfg override (F <- LazyF) &
#    exprHasLazyFcnW OpArgNode (SelectSeq LAMBDA)
# ============================================================================
mkdir -p "$W/sp/high45"
cat > "$W/sp/high45/High45Reg.tla" <<'EOF'
---- MODULE High45Reg ----
EXTENDS Integers, Sequences
VARIABLE x

F(a) == a + 1
LazyF(a) == FALSE /\ (a = 1)

Init == x = 0
Next == x' = 1 - x
Inv ==
  /\ (LET bad == 1 \div 0 IN ~F(bad))
  /\ (LET f == [i \in 1..64 |-> IF i = 1 THEN 1 ELSE 1 \div 0]
          h == SelectSeq(<<1, 2>>, LAMBDA k : k \in DOMAIN f)
      IN f[1] + Len(h) = 3)
====
EOF
cat > "$W/sp/high45/High45Reg.cfg" <<'EOF'
INIT Init
NEXT Next
INVARIANT Inv
CONSTANT F <- LazyF
CHECK_DEADLOCK FALSE
EOF

TLA_OUT="$W/o/high45" TLAC_BUILD_ONLY=1 "$T" "$W/sp/high45" High45Reg High45Reg 30 >/dev/null
h45od=$(out_dir "$W/o/high45" High45Reg)
verify_unseq "$h45od" "High45Reg/default" "" run "2 distinct states found"
verify_unseq "$h45od" "High45Reg/TLAC_ASSERT_LAZY" "-DTLAC_ASSERT_LAZY" run "2 distinct states found"
echo "ok   reg_high45_cfg_override_and_lambda_lazy (F <- LazyF + SelectSeq LAMBDA lazy domain: 2 states)"

# ============================================================================
# 9. RedTeam Medium #6: Print / Assert / error precedence must NOT be reordered
# ============================================================================
mkdir -p "$W/sp/ord"
cat > "$W/sp/ord/OrderPrint.tla" <<'EOF'
---- MODULE OrderPrint ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x' = x
Inv == LET a == Print("PRINT_A", 1) IN Print("PRINT_B", 2) + a = 3
====
EOF
cat > "$W/sp/ord/OrderPrint.cfg" <<'EOF'
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
EOF
TLA_OUT="$W/o/ord_p" TLAC_BUILD_ONLY=1 "$T" "$W/sp/ord" OrderPrint OrderPrint 30 >/dev/null
verify_unseq "$(out_dir "$W/o/ord_p" OrderPrint)" "OrderPrint" "" run "1 distinct states found"
pseq=$(echo "$LAST_UB_OUT" | grep -oE 'PRINT_[AB]' | tr '\n' ',')
[ "$pseq" = "PRINT_B,PRINT_A," ] || fail "OrderPrint reordered prints: got '$pseq' (want 'PRINT_B,PRINT_A,')"

cat > "$W/sp/ord/OrderAssert.tla" <<'EOF'
---- MODULE OrderAssert ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x' = x
Inv2 == LET a == Print("EVAL_A", Assert(FALSE, "ASSERT_A")) IN Assert(FALSE, "ASSERT_B") \/ (a = 1)
Inv3 == LET a == 1 \div 0 IN <<Assert(FALSE, "ASSERT_EXPECTED"), a>> = <<1, 2>>
====
EOF
cat > "$W/sp/ord/OrderAssert2.cfg" <<'EOF'
INIT Init
NEXT Next
INVARIANT Inv2
CHECK_DEADLOCK FALSE
EOF
cat > "$W/sp/ord/OrderAssert3.cfg" <<'EOF'
INIT Init
NEXT Next
INVARIANT Inv3
CHECK_DEADLOCK FALSE
EOF
rc_a2=0
TLA_OUT="$W/o/ord_a2" "$T" "$W/sp/ord" OrderAssert OrderAssert2 30 >/dev/null 2>&1 || rc_a2=$?
[ "$rc_a2" = 75 ] || fail "OrderAssert2 expected rc=75, got $rc_a2"
oa2_od=$(out_dir "$W/o/ord_a2" OrderAssert2)
grep -q '"ASSERT_B"' "$oa2_od/OrderAssert2.out" || fail "OrderAssert2 did not report ASSERT_B: $(cat "$oa2_od/OrderAssert2.out")"
! grep -q 'EVAL_A' "$oa2_od/OrderAssert2.out" || fail "OrderAssert2 eagerly evaluated a before Assert B"
verify_unseq "$oa2_od" "OrderAssert2" "" run "Error:" 75
! echo "$LAST_UB_OUT" | grep -q 'EVAL_A' || fail "OrderAssert2 UBSan eagerly printed EVAL_A"

rc_a3=0
TLA_OUT="$W/o/ord_a3" "$T" "$W/sp/ord" OrderAssert OrderAssert3 30 >/dev/null 2>&1 || rc_a3=$?
[ "$rc_a3" = 75 ] || fail "OrderAssert3 expected rc=75, got $rc_a3"
oa3_od=$(out_dir "$W/o/ord_a3" OrderAssert3)
grep -q '"ASSERT_EXPECTED"' "$oa3_od/OrderAssert3.out" || fail "OrderAssert3 did not report ASSERT_EXPECTED: $(cat "$oa3_od/OrderAssert3.out")"
verify_unseq "$oa3_od" "OrderAssert3" "" run "Error:" 75
echo "ok   reg_med6_print_assert_order (PRINT_B before PRINT_A, ASSERT_B before ASSERT_A, ASSERT_EXPECTED before div0)"

# ============================================================================
# 10. RedTeam R2 Crit #1: Parameterized INSTANCE Helper referencing subst var
#     inside memoFn (indirect via module-level OpDefNode)
# ============================================================================
mkdir -p "$W/sp/insth"
cat > "$W/sp/insth/InstHelperSub.tla" <<'EOF'
---- MODULE InstHelperSub ----
EXTENDS Integers
CONSTANT K
Helper == K + 1
Op == LET a == Helper IN a + a
====
EOF
cat > "$W/sp/insth/InstHelperMain.tla" <<'EOF'
---- MODULE InstHelperMain ----
EXTENDS Integers
VARIABLE x
I(v) == INSTANCE InstHelperSub WITH K <- v
Init == x = 0
Next == x' = IF x < 3 THEN x + 1 ELSE 0
Inv == x \in 0..3 /\ I(x)!Op = 2 * (x + 1)
====
EOF
cat > "$W/sp/insth/InstHelperMain.cfg" <<'EOF'
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
EOF
TLA_OUT="$W/o/insth" TLAC_BUILD_ONLY=1 "$T" "$W/sp/insth" InstHelperMain InstHelperMain 30 >/dev/null
ihod=$(out_dir "$W/o/insth" InstHelperMain)
grep -q 'mf_' "$ihod/model.c" || fail "InstHelperMain did not emit mf_*"
verify_unseq "$ihod" "InstHelperMain" "" run "4 distinct states found"
echo "ok   reg_r2_crit1_inst_helper_subst (INSTANCE WITH K <- v via Helper inside mf_*: 4 states)"

# ============================================================================
# 11. RedTeam R2 Crit #3: BypassLetRefdInLazy (module-level MakeF + local BLetFn
#     wrapping lazy function with fallible outer LET at y=0)
# ============================================================================
mkdir -p "$W/sp/bylz"
cat > "$W/sp/bylz/BypassLetRefdInLazy.tla" <<'EOF'
---- MODULE BypassLetRefdInLazy ----
EXTENDS Integers
VARIABLE y
MakeF(G(_)) == [k \in 1..64 |-> IF k = 1 THEN 42 ELSE G(k)]
Init == y = 0
Next == y' = 1 - y
Inv ==
  /\ (LET base == 1 \div y
          LocalG(k) == base + base + k
          f == MakeF(LocalG)
      IN f[1] = 42 /\ f[1] = 42)
  /\ (LET base == 1 \div y
          LocalF(k) == IF k = 1 THEN 42 ELSE base + base
          f == [k \in 1..64 |-> LocalF(k)]
      IN f[1] = 42 /\ f[1] = 42)
  /\ (LET base == 1 \div y
          g == base + base
          f == [k \in 1..64 |-> IF k = 1 THEN 42 ELSE g]
      IN f[1] = 42 /\ f[1] = 42)
====
EOF
cat > "$W/sp/bylz/BypassLetRefdInLazy.cfg" <<'EOF'
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
EOF
TLA_OUT="$W/o/bylz" TLAC_BUILD_ONLY=1 "$T" "$W/sp/bylz" BypassLetRefdInLazy BypassLetRefdInLazy 30 >/dev/null
blod=$(out_dir "$W/o/bylz" BypassLetRefdInLazy)
verify_unseq "$blod" "BypassLetRefdInLazy/default" "" run "2 distinct states found"
verify_unseq "$blod" "BypassLetRefdInLazy/TLAC_ASSERT_LAZY" "-DTLAC_ASSERT_LAZY" run "2 distinct states found"
echo "ok   reg_r2_crit3_bypass_lazy_ref (MakeF + LocalF with 1 \\div y at y=0: 2 states)"

# ============================================================================
# 12. RedTeam R2 Crit #2 & #4: Thunked (>=LETMIN) BLet captured inside memoFn
#     with lazy function (Crit #2) + BLetRec/BRecFn inside lzf + memoFn
#     rewriting ->memo to tl_val(_c0) (Crit #4)
# ============================================================================
mkdir -p "$W/sp/thlzm"
cat > "$W/sp/thlzm/ThunkLazyMemo.tla" <<'EOF'
---- MODULE ThunkLazyMemo ----
EXTENDS Integers
VARIABLE y
Init == y = 0
Next ==
  /\ y' = 1 - y
  /\ (LET outer == y + 1
          inner == outer + outer'
      IN inner + inner = 6)
Inv ==
  /\ (LET big ==
            (1 \div y) + (1 \div y) + (1 \div y) + (1 \div y) + (1 \div y)
            + (1 \div y) + (1 \div y) + (1 \div y) + (1 \div y) + (1 \div y)
            + (1 \div y) + (1 \div y) + (1 \div y) + (1 \div y) + (1 \div y)
            + (1 \div y) + (1 \div y) + (1 \div y) + (1 \div y) + (1 \div y)
          wrap == [k \in 1..64 |-> IF k = 1 THEN 42 ELSE big + 1]
          res == wrap[1]
      IN wrap[1] = 42 /\ res + res = 84)
  /\ (LET safeBig ==
            (y + 1) + (y + 2) + (y + 3) + (y + 4) + (y + 5)
            + (y + 6) + (y + 7) + (y + 8) + (y + 9) + (y + 10)
            + (y + 11) + (y + 12) + (y + 13) + (y + 14) + (y + 15)
            + (y + 16) + (y + 17) + (y + 18) + (y + 19) + (y + 20)
          RECURSIVE Lr(_)
          Lr(n) == IF n = 0 THEN safeBig ELSE Lr(n - 1) + 1
          Rf[n \in 0..2] == IF n = 0 THEN safeBig ELSE Rf[n - 1] + 1
          lzRec == [k \in 1..64 |->
                      LET r == Lr(1) + Rf[1]
                      IN IF k = 1 THEN r + r ELSE 1 \div 0]
      IN lzRec[1] = 4 * (safeBig + 1))
====
EOF
cat > "$W/sp/thlzm/ThunkLazyMemo.cfg" <<'EOF'
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
EOF
TLA_OUT="$W/o/thlzm" TLAC_BUILD_ONLY=1 "$T" "$W/sp/thlzm" ThunkLazyMemo ThunkLazyMemo 30 >/dev/null
tlod=$(out_dir "$W/o/thlzm" ThunkLazyMemo)
grep -q 'mk_lzt(' "$tlod/model.c" || fail "ThunkLazyMemo did not exercise mk_lzt (>=LETMIN lazy thunk)"
grep -q 'tl_lzt_force(' "$tlod/model.c" || fail "ThunkLazyMemo did not exercise tl_lzt_force in lzf+rec"
grep -q 'mf_' "$tlod/model.c" || fail "ThunkLazyMemo did not exercise mf_*"
verify_unseq "$tlod" "ThunkLazyMemo/default" "" run "2 distinct states found"
verify_unseq "$tlod" "ThunkLazyMemo/TLAC_ASSERT_LAZY" "-DTLAC_ASSERT_LAZY" run "2 distinct states found"
echo "ok   reg_r2_crit2_crit4_thunk_lazy_rec_memo (thunked BLet + lazy fcn + BLetRec/BRecFn tl_val inside mf_*: 2 states)"

# ============================================================================
# 13. RedTeam R2 High #5: BRecAct inside ENABLED + memoFn
# ============================================================================
mkdir -p "$W/sp/raen"
cat > "$W/sp/raen/RecActEnabledMemo.tla" <<'EOF'
---- MODULE RecActEnabledMemo ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next ==
  \E k \in {1, 2} :
    LET RECURSIVE Ra(_)
        Ra(n) ==
          IF n = 0 THEN x' = (x + k) % 2
          ELSE ((LET en == ENABLED(Ra(0)) IN (en = en) /\ en) = TRUE) /\ Ra(n - 1)
    IN Ra(2)
Inv == x \in {0, 1}
====
EOF
cat > "$W/sp/raen/RecActEnabledMemo.cfg" <<'EOF'
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
EOF
TLA_OUT="$W/o/raen" TLAC_BUILD_ONLY=1 "$T" "$W/sp/raen" RecActEnabledMemo RecActEnabledMemo 30 >/dev/null
reod=$(out_dir "$W/o/raen" RecActEnabledMemo)
grep -q 'ra_' "$reod/model.c" || fail "RecActEnabledMemo did not emit ra_*"
grep -q 'mf_' "$reod/model.c" || fail "RecActEnabledMemo did not emit mf_*"
verify_unseq "$reod" "RecActEnabledMemo" "" run "2 distinct states found"
echo "ok   reg_r2_high5_recact_enabled_memo (BRecAct inside ENABLED + mf_*: 2 states)"

# ============================================================================
# 14. RedTeam R2 High #6: ThunkDoublePrint (Act(Print("ONCE_R3", 1)) with LET b == p + 1)
# ============================================================================
mkdir -p "$W/sp/dblpr"
cat > "$W/sp/dblpr/ThunkDoublePrint.tla" <<'EOF'
---- MODULE ThunkDoublePrint ----
EXTENDS Integers, TLC
VARIABLES x, y
Act(p) ==
  \/ (y = 0 /\ x' = 0 /\ y' = 1)
  \/ (y = 1 /\ (LET b == p + 1 IN b + b = 4) /\ p = 1 /\ x' = 1 /\ y' = 0)
Init == x = 0 /\ y = 0
Next == Act(Print("ONCE_R3", y))
Inv == x \in {0, 1} /\ y \in {0, 1}
====
EOF
cat > "$W/sp/dblpr/ThunkDoublePrint.cfg" <<'EOF'
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
EOF
TLA_OUT="$W/o/dblpr" TLAC_BUILD_ONLY=1 "$T" "$W/sp/dblpr" ThunkDoublePrint ThunkDoublePrint 30 >/dev/null
dpod=$(out_dir "$W/o/dblpr" ThunkDoublePrint)
grep -q 'mf_' "$dpod/model.c" || fail "ThunkDoublePrint did not emit mf_*"
verify_unseq "$dpod" "ThunkDoublePrint" "" run "3 distinct states found"
cnt_dp=$(echo "$LAST_UB_OUT" | grep -c '"ONCE_R3"' || true)
[ "$cnt_dp" = "1" ] || fail "ThunkDoublePrint printed ONCE_R3 $cnt_dp times (expected 1)"
echo "ok   reg_r2_high6_thunk_double_print (Act(Print(\"ONCE_R3\", y)) with LET b == p + 1 printed 1x: 3 states)"

# ============================================================================
# 15. RedTeam R3 Crit-1a: Dynamic/fallible BLoc offset in inlineCall
#     Op(arr[idx]) with dead branch (flag=TRUE, idx=0) + Print idx single-eval
# ============================================================================
mkdir -p "$W/sp/dynbloc"
cat > "$W/sp/dynbloc/DynBLocInlineCall.tla" <<'EOF'
---- MODULE DynBLocInlineCall ----
EXTENDS Integers, TLC
VARIABLES flag, idx, arr
Op(p) == IF flag THEN 0 ELSE (LET r == p.a + p.b IN r + r)
OpStrict(p) == LET r == p.a + p.b IN r + r
TypeOK == flag \in BOOLEAN /\ idx \in 0..2 /\ arr \in [1..2 -> [a: 1..2, b: 2..3]]
Init == flag = TRUE /\ idx = 0 /\ arr = [i \in 1..2 |-> [a |-> i, b |-> i + 1]]
Next ==
  \/ (flag = TRUE /\ flag' = FALSE /\ idx' = 1 /\ arr' = [arr EXCEPT ![1].a = 1])
  \/ (flag = FALSE /\ flag' = TRUE /\ idx' = 0 /\ arr' = [arr EXCEPT ![2].b = 3])
Inv ==
  /\ Op(arr[idx]) = (IF flag THEN 0 ELSE 6)
  /\ (LET li == idx
          LocalOp(p) == IF flag THEN 0 ELSE (LET r == p.a + p.b IN r + r)
      IN LocalOp(arr[li]) = (IF flag THEN 0 ELSE 6))
  /\ (flag \/ OpStrict(arr[Print("IDX_ONCE", idx)]) = 6)
====
EOF
cat > "$W/sp/dynbloc/DynBLocInlineCall.cfg" <<'EOF'
INIT Init
NEXT Next
INVARIANTS TypeOK Inv
CHECK_DEADLOCK FALSE
EOF
TLA_OUT="$W/o/dynbloc" TLAC_BUILD_ONLY=1 "$T" "$W/sp/dynbloc" DynBLocInlineCall DynBLocInlineCall 30 >/dev/null
dbod=$(out_dir "$W/o/dynbloc" DynBLocInlineCall)
verify_unseq "$dbod" "DynBLocInlineCall" "" run "2 distinct states found"
cnt_idx=$(echo "$LAST_UB_OUT" | grep -c '"IDX_ONCE"' || true)
[ "$cnt_idx" = "1" ] || fail "DynBLocInlineCall printed IDX_ONCE $cnt_idx times (expected 1)"
echo "ok   reg_r3_crit1a_dyn_bloc_inlineCall (Op(arr[idx]) dead-branch safe + IDX_ONCE printed 1x: 2 states)"

# ============================================================================
# 16. RedTeam R3 Crit-1b: emitAggTmp BLoc inside memoFn with LET RECURSIVE
#     and ENABLED (boxed V _Lc capture — valid in lr_*, en_*, TL_REL, lzf)
# ============================================================================
mkdir -p "$W/sp/aggm"
cat > "$W/sp/aggm/AggBLocMemoRec.tla" <<'EOF'
---- MODULE AggBLocMemoRec ----
EXTENDS Integers
VARIABLE y
Init == y = 0
Next == y' = 1 - y
Inv ==
  /\ (LET agg == [x |-> y, z |-> 1]
          res == (LET RECURSIVE Lr(_)
                      Lr(n) == IF n = 0 THEN agg.x ELSE Lr(n - 1) + 1
                  IN Lr(1))
          en == ENABLED(y' = agg.x + agg.z)
      IN agg.z + res + res = 3 + 2 * y /\ (en = en) /\ en)
====
EOF
cat > "$W/sp/aggm/AggBLocMemoRec.cfg" <<'EOF'
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
EOF
TLA_OUT="$W/o/aggm" TLAC_BUILD_ONLY=1 "$T" "$W/sp/aggm" AggBLocMemoRec AggBLocMemoRec 30 >/dev/null
amod=$(out_dir "$W/o/aggm" AggBLocMemoRec)
grep -q 'mf_' "$amod/model.c" || fail "AggBLocMemoRec did not emit mf_*"
grep -q 'lr_' "$amod/model.c" || fail "AggBLocMemoRec did not emit lr_*"
verify_unseq "$amod" "AggBLocMemoRec" "" run "2 distinct states found"
echo "ok   reg_r3_crit1b_agg_bloc_memo_rec (emitAggTmp BLoc inside mf_* + lr_* + ENABLED: 2 states)"

# ============================================================================
# 17. RedTeam R3 Crit-2 & Med-4: Level-0 >=LETMIN thunked BLet used ONLY
#     under OPCODE_prime inside memoFn + INSTANCE Helper == K' + 1 with big
# ============================================================================
mkdir -p "$W/sp/thpr"
cat > "$W/sp/thpr/InstPrimeSub.tla" <<'EOF'
---- MODULE InstPrimeSub ----
EXTENDS Integers
VARIABLE K
Helper == K' + 1
Op == LET a == Helper IN a + a
====
EOF
cat > "$W/sp/thpr/ThunkPrimedMain.tla" <<'EOF'
---- MODULE ThunkPrimedMain ----
EXTENDS Integers
VARIABLE y
S(v) == INSTANCE InstPrimeSub WITH K <- v
MakeF(G(_)) == [k \in 1..64 |-> IF k = 1 THEN 42 ELSE G(k)]
Init == y = 0
Next ==
  /\ y' = 1 - y
  /\ (LET big ==
            (y + 1) + (y + 2) + (y + 3) + (y + 4) + (y + 5)
            + (y + 6) + (y + 7) + (y + 8) + (y + 9) + (y + 10)
            + (y + 11) + (y + 12) + (y + 13) + (y + 14) + (y + 15)
            + (y + 16) + (y + 17) + (y + 18) + (y + 19) + (y + 20)
          onlyPrimed == big' + 1
      IN (onlyPrimed + onlyPrimed = 2 * (210 + 20 * (1 - y) + 1))
         /\ S(big)!Op = 2 * (210 + 20 * (1 - y) + 1))
Inv ==
  LET big ==
        (1 \div y) + (1 \div y) + (1 \div y) + (1 \div y) + (1 \div y)
        + (1 \div y) + (1 \div y) + (1 \div y) + (1 \div y) + (1 \div y)
        + (1 \div y) + (1 \div y) + (1 \div y) + (1 \div y) + (1 \div y)
        + (1 \div y) + (1 \div y) + (1 \div y) + (1 \div y) + (1 \div y)
      LocalG(k) == big + k
      f == MakeF(LocalG)
  IN y \in {0, 1} /\ f[1] = 42 /\ f[1] = 42
====
EOF
cat > "$W/sp/thpr/ThunkPrimedMain.cfg" <<'EOF'
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
EOF
TLA_OUT="$W/o/thpr" TLAC_BUILD_ONLY=1 "$T" "$W/sp/thpr" ThunkPrimedMain ThunkPrimedMain 30 >/dev/null
tpod=$(out_dir "$W/o/thpr" ThunkPrimedMain)
grep -q 'mf_' "$tpod/model.c" || fail "ThunkPrimedMain did not emit mf_*"
verify_unseq "$tpod" "ThunkPrimedMain/default" "" run "2 distinct states found"
verify_unseq "$tpod" "ThunkPrimedMain/TLAC_ASSERT_LAZY" "-DTLAC_ASSERT_LAZY" run "2 distinct states found"
echo "ok   reg_r3_crit2_med4_thunk_primed_inst (level-0 >=LETMIN big' + INSTANCE Helper == K'+1 + lazy fcn: 2 states)"

# ============================================================================
# 18. RedTeam R3 High-3: pureInCtx prevents eager-init Print reordering
#     through FormalParamNode (Act(Print A, Print B)) and INSTANCE subst
# ============================================================================
mkdir -p "$W/sp/pctx"
cat > "$W/sp/pctx/PureCtxSub.tla" <<'EOF'
---- MODULE PureCtxSub ----
EXTENDS Integers
VARIABLES A, B, y
Step == LET a == A IN <<B, a>> = <<0, 0>> /\ y' = 1 - y
====
EOF
cat > "$W/sp/pctx/PureInCtxOrder.tla" <<'EOF'
---- MODULE PureInCtxOrder ----
EXTENDS Integers, TLC
VARIABLE y
Act(p, q) ==
  \/ (y = 1 /\ y' = 0)
  \/ (y = 0 /\ (LET a == p IN <<q, a>> = <<0, 0>> /\ y' = 1))
I == INSTANCE PureCtxSub WITH A <- Print("INST_A", y), B <- Print("INST_B", y)
Init == y = 0
Next ==
  \/ Act(Print("ORD_A", y), Print("ORD_B", y))
  \/ (y = 0 /\ I!Step)
Inv == y \in {0, 1}
====
EOF
cat > "$W/sp/pctx/PureInCtxOrder.cfg" <<'EOF'
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
EOF
TLA_OUT="$W/o/pctx" TLAC_BUILD_ONLY=1 "$T" "$W/sp/pctx" PureInCtxOrder PureInCtxOrder 30 >/dev/null
pcod=$(out_dir "$W/o/pctx" PureInCtxOrder)
verify_unseq "$pcod" "PureInCtxOrder" "" run "2 distinct states found"
oseq=$(echo "$LAST_UB_OUT" | grep -oE '(ORD|INST)_[AB]' | tr '\n' ',')
[ "$oseq" = "ORD_B,ORD_A,INST_B,INST_A," ] || fail "PureInCtxOrder reordered prints: got '$oseq' (want 'ORD_B,ORD_A,INST_B,INST_A,')"
echo "ok   reg_r3_high3_pureInCtx_order (Act(Print A, Print B) + INSTANCE WITH A/B Print: ORD_B,ORD_A,INST_B,INST_A)"

# ============================================================================
# 19. RedTeam R4/R5 Fix #1/#2: BExpr with non-null memo must NOT be unwrapped
#     by loc(), tvBind(), assignInto() (top-level op), or act() (P /\ P);
#     tvAppl() must reject dynamic/impure BLoc args
# ============================================================================
mkdir -p "$W/sp/benobyp"
cat > "$W/sp/benobyp/BExprMemoNoBypass.tla" <<'EOF'
---- MODULE BExprMemoNoBypass ----
EXTENDS Integers, TLC
VARIABLES flag, idx, arr, r
GlobalAgg(p) == IF flag THEN [x |-> [a |-> 1, b |-> 2], y |-> [a |-> 1, b |-> 2]]
                ELSE [x |-> p, y |-> p]
TvF(p) == p.a + p.b
TvG(p) == p.a + p.a
TvH(p) == p + p
ActP(P) ==
  \/ (flag = TRUE /\ flag' = FALSE /\ idx' = 1 /\ arr' = [arr EXCEPT ![1].a = 1] /\ r' = r)
  \/ (flag = FALSE /\ P /\ P /\ flag' = TRUE /\ idx' = 0 /\ arr' = [arr EXCEPT ![2].b = 3]
      /\ (LET li == idx IN r' = GlobalAgg(arr[Print("AGG_ONCE", li)])))
TypeOK ==
  /\ flag \in BOOLEAN
  /\ idx \in 0..2
  /\ arr \in [1..2 -> [a: 1..2, b: 2..3]]
  /\ r \in [x: [a: 1..2, b: 2..3], y: [a: 1..2, b: 2..3]]
Init ==
  /\ flag = TRUE
  /\ idx = 0
  /\ arr = [i \in 1..2 |-> [a |-> i, b |-> i + 1]]
  /\ r = [x |-> [a |-> 1, b |-> 2], y |-> [a |-> 1, b |-> 2]]
Next == ActP(Print("ACT_ONCE", idx) = 1)
Inv ==
  /\ (LET li == idx
          LocalLoc(p) == IF flag THEN 0 ELSE p.a + p.b
          LocalTv(p) == IF flag THEN 0 ELSE p + p
      IN /\ LocalLoc(arr[Print("LOC_ONCE", li)]) = (IF flag THEN 0 ELSE 3)
         /\ LocalTv(arr[Print("TV_ONCE", li)].a) = (IF flag THEN 0 ELSE 2))
  /\ (flag \/ TvF(arr[Print("TVA_ONCE", idx)]) = 3)
  /\ (flag \/ TvG(arr[Print("TVA2_ONCE", idx)]) = 2)
  /\ (flag \/ TvH(arr[Print("TVH_ONCE", idx)].a) = 2)
  /\ r.x.a = 1 /\ r.y.b = 2
====
EOF
cat > "$W/sp/benobyp/BExprMemoNoBypass.cfg" <<'EOF'
INIT Init
NEXT Next
INVARIANTS TypeOK Inv
CHECK_DEADLOCK FALSE
EOF
TLA_OUT="$W/o/benobyp" TLAC_BUILD_ONLY=1 "$T" "$W/sp/benobyp" BExprMemoNoBypass BExprMemoNoBypass 30 >/dev/null
bnod=$(out_dir "$W/o/benobyp" BExprMemoNoBypass)
verify_unseq "$bnod" "BExprMemoNoBypass" "" run "2 distinct states found"
for tag in LOC_ONCE TV_ONCE AGG_ONCE TVA_ONCE TVA2_ONCE TVH_ONCE ACT_ONCE; do
  cnt_t=$(echo "$LAST_UB_OUT" | grep -c "\"$tag\"" || true)
  [ "$cnt_t" = "1" ] || fail "BExprMemoNoBypass printed $tag $cnt_t times (expected 1)"
done
echo "ok   reg_r4_r5_bexpr_and_tvappl (loc + tvBind + assignInto + act + tvAppl BLoc+TX preserve single-eval: 7 tags printed 1x each: 2 states)"

# ============================================================================
# 20. RedTeam R4/R5 Fix #2: unwrapFilter guards BLoc with !l.chk && const off
#     (dead-branch + live Print single-eval + inner LET r == IF ... IN r + r)
# ============================================================================
mkdir -p "$W/sp/ufbloc"
cat > "$W/sp/ufbloc/UnwrapFilterDynBLoc.tla" <<'EOF'
---- MODULE UnwrapFilterDynBLoc ----
EXTENDS Integers, TLC
VARIABLES flag, idx, arr
F(p) == {k \in {1, 2} : IF flag THEN FALSE ELSE p.a = k}
F2(p) == {k \in {1, 2} : LET r == IF flag THEN 0 ELSE p.a IN r + r = 0}
TypeOK == flag \in BOOLEAN /\ idx \in 0..2 /\ arr \in [1..2 -> [a: 1..2, b: 2..3]]
Init == flag = TRUE /\ idx = 0 /\ arr = [i \in 1..2 |-> [a |-> i, b |-> i + 1]]
Next ==
  \/ (flag = TRUE /\ flag' = FALSE /\ idx' = 1 /\ arr' = [arr EXCEPT ![1].a = 1])
  \/ (flag = FALSE /\ flag' = TRUE /\ idx' = 0 /\ arr' = [arr EXCEPT ![2].b = 3])
Inv ==
  /\ (F(arr[idx]) /= {}) = (~flag)
  /\ (flag \/ F(arr[Print("UF_ONCE", idx)]) /= {})
  /\ (F2(arr[idx]) /= {}) = flag
====
EOF
cat > "$W/sp/ufbloc/UnwrapFilterDynBLoc.cfg" <<'EOF'
INIT Init
NEXT Next
INVARIANTS TypeOK Inv
CHECK_DEADLOCK FALSE
EOF
TLA_OUT="$W/o/ufbloc" TLAC_BUILD_ONLY=1 "$T" "$W/sp/ufbloc" UnwrapFilterDynBLoc UnwrapFilterDynBLoc 30 >/dev/null
ufod=$(out_dir "$W/o/ufbloc" UnwrapFilterDynBLoc)
verify_unseq "$ufod" "UnwrapFilterDynBLoc" "" run "2 distinct states found"
cnt_uf=$(echo "$LAST_UB_OUT" | grep -c '"UF_ONCE"' || true)
[ "$cnt_uf" = "1" ] || fail "UnwrapFilterDynBLoc printed UF_ONCE $cnt_uf times (expected 1)"
echo "ok   reg_r4_r5_unwrapFilter_dyn_bloc (dead-branch F/F2 + live UF_ONCE printed 1x: 2 states)"

# ============================================================================
# 21. RedTeam R4/R5/R6 Fix #3: Non-lazy spec with local formal param u in
#     >=LETMIN big (emits TL_TH thunk in OuterS + BExpr in Outer):
#     CONSTANT K, BSubstOp F <- Inc, BOpArg Apply, LET q == K IN q'+1,
#     LET L(p) == p'+1 IN L(K), UNCHANGED (K + y)
# ============================================================================
mkdir -p "$W/sp/prsub"
cat > "$W/sp/prsub/PrimedSubstSub.tla" <<'EOF'
---- MODULE PrimedSubstSub ----
EXTENDS Integers
CONSTANTS K, F(_)
VARIABLE y
HelperK == (K + y)' + 1
HelperF == (F(K + y))' + 1
HelperA1 == LET q == K IN q' + 1
HelperA2 == LET L(p) == p' + 1 IN L(K)
HelperUC == UNCHANGED (K + y)
ApplySub(G(_), v) == LET b == (G(v + y))' + 1 IN b + b
HelperApp == ApplySub(F, K)
Op ==
  LET a == HelperK
      b == HelperF
      a1 == HelperA1
      a2 == HelperA2
      uc == HelperUC
      ap == HelperApp
  IN (a + a) + (b + b) + (a1 + a1) + (a2 + a2) + (ap + ap) + (IF (uc = uc) /\ ~uc THEN 0 ELSE 99999)
====
EOF
cat > "$W/sp/prsub/PrimedSubstMain.tla" <<'EOF'
---- MODULE PrimedSubstMain ----
EXTENDS Integers
VARIABLE y
HelperP(p) == p' + 1
Inc(z) == z + 1
Apply(G(_), v) == LET b == G(v) IN b + b
S(v, G(_)) == INSTANCE PrimedSubstSub WITH K <- v, F <- G
OuterS(u) ==
  LET big ==
        (u + 1) + (u + 2) + (u + 3) + (u + 4) + (u + 5)
        + (u + 6) + (u + 7) + (u + 8) + (u + 9) + (u + 10)
        + (u + 11) + (u + 12) + (u + 13) + (u + 14) + (u + 15)
        + (u + 16) + (u + 17) + (u + 18) + (u + 19) + (u + 20)
      wantBig == 210 + 20 * u
  IN S(big, Inc)!Op =
       2 * (wantBig + (1 - y) + 1) + 6 * (wantBig + (1 - y) + 2) + 4 * (wantBig + 1)
Outer(u) ==
  LET big ==
        (u + 1) + (u + 2) + (u + 3) + (u + 4) + (u + 5)
        + (u + 6) + (u + 7) + (u + 8) + (u + 9) + (u + 10)
        + (u + 11) + (u + 12) + (u + 13) + (u + 14) + (u + 15)
        + (u + 16) + (u + 17) + (u + 18) + (u + 19) + (u + 20)
      a == HelperP(big)
      a1 == (LET q == big IN q' + 1)
      a2 == (LET F(p) == p' + 1 IN F(big))
      uc == UNCHANGED (big + y)
      wantBig == 210 + 20 * u
  IN /\ a + a = 2 * (wantBig + 1)
     /\ a1 + a1 = 2 * (wantBig + 1)
     /\ a2 + a2 = 2 * (wantBig + 1)
     /\ Apply(HelperP, big) = 2 * (wantBig + 1)
     /\ (uc = uc) /\ ~uc
Init == y = 0
Next == y' = 1 - y /\ (\E u \in {1} : OuterS(u) /\ Outer(u))
Inv == y \in {0, 1}
====
EOF
cat > "$W/sp/prsub/PrimedSubstMain.cfg" <<'EOF'
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
EOF
TLA_OUT="$W/o/prsub" TLAC_BUILD_ONLY=1 "$T" "$W/sp/prsub" PrimedSubstMain PrimedSubstMain 30 >/dev/null
psod=$(out_dir "$W/o/prsub" PrimedSubstMain)
! grep -q 'mk_lzf(' "$psod/model.c" || fail "PrimedSubstMain should not emit mk_lzf"
grep -q 'TL_TH' "$psod/model.c" || fail "PrimedSubstMain did not emit TL_TH thunk for >=LETMIN big"
grep -q 'mf_' "$psod/model.c" || fail "PrimedSubstMain did not emit mf_*"
verify_unseq "$psod" "PrimedSubstMain" "" run "2 distinct states found"
echo "ok   reg_r4_r5_r6_primed_subst_and_param (non-lazy TL_TH big(u) via CONSTANT K, BSubstOp, BOpArg, LET q/L(p) prime, UNCHANGED: 2 states)"

# ============================================================================
# 22. RedTeam R4/R5 Fix #1/#4: pureInCtx PureKey(d, env, subst) —
#     (a) pure I1!Helper before impure I2/I3!Helper in SAME pureInCtx call
#     (b) pure depth-22 DAG (2^22 paths) compiles in <15s (zero O(2^N) blowup)
# ============================================================================
mkdir -p "$W/sp/pstack"
cat > "$W/sp/pstack/PureStackSub.tla" <<'EOF'
---- MODULE PureStackSub ----
EXTENDS Integers
VARIABLE A
Helper == A
====
EOF
cat > "$W/sp/pstack/PureStackMain.tla" <<'EOF'
---- MODULE PureStackMain ----
EXTENDS Integers, TLC
VARIABLES y, r
I1 == INSTANCE PureStackSub WITH A <- y
I2 == INSTANCE PureStackSub WITH A <- Print("I2_A", y)
I3 == INSTANCE PureStackSub WITH A <- Print("I3_B", y)
L0 == y
L1 == L0 + L0
L2 == L1 + L1
L3 == L2 + L2
L4 == L3 + L3
L5 == L4 + L4
L6 == L5 + L5
L7 == L6 + L6
L8 == L7 + L7
L9 == L8 + L8
L10 == L9 + L9
L11 == L10 + L10
L12 == L11 + L11
L13 == L12 + L12
L14 == L13 + L13
L15 == L14 + L14
L16 == L15 + L15
L17 == L16 + L16
L18 == L17 + L17
L19 == L18 + L18
L20 == L19 + L19
L21 == L20 + L20
L22 == L21 + L21
TypeOK == y \in {0, 1} /\ r \in [x: {0, 1}, z: {0, 1}]
Init == y = 0 /\ r = [x |-> 0, z |-> 0]
Next ==
  \/ (y = 0
      /\ (LET p2 == I1!Helper + I2!Helper
          IN <<I1!Helper + I3!Helper, p2>> = <<0, 0>>)
      /\ y' = 1
      /\ r' = (LET p3 == I1!Helper + I2!Helper
               IN [x |-> I1!Helper + I3!Helper, z |-> p3]))
  \/ (y = 1 /\ y' = 0 /\ r' = r)
Inv == y \in {0, 1} /\ r.x = 0 /\ r.z = 0 /\ (LET d == L22 IN d >= 0)
====
EOF
cat > "$W/sp/pstack/PureStackMain.cfg" <<'EOF'
INIT Init
NEXT Next
INVARIANTS TypeOK Inv
CHECK_DEADLOCK FALSE
EOF
timeout 15 env TLA_OUT="$W/o/pstack" TLAC_BUILD_ONLY=1 "$T" "$W/sp/pstack" PureStackMain PureStackMain 30 >/dev/null
pkod=$(out_dir "$W/o/pstack" PureStackMain)
verify_unseq "$pkod" "PureStackMain" "" run "2 distinct states found"
pseq2=$(echo "$LAST_UB_OUT" | grep -oE 'I[23]_[AB]' | tr '\n' ',')
[ "$pseq2" = "I3_B,I2_A,I3_B,I2_A," ] || fail "PureStackMain reordered prints: got '$pseq2' (want 'I3_B,I2_A,I3_B,I2_A,')"
echo "ok   reg_r4_r5_pureInCtx_key_and_dag22 (I1!Helper before I2/I3!Helper in same call + depth-22 DAG <15s: I3_B,I2_A,I3_B,I2_A: 2 states)"

# ============================================================================
# 23. Wave 2 Seam Crit #1: [0]-derived live capture inside lzf_f_*/lzf_a_*
#     must use _lmc* prefix so rel() preserves it across transient-arena TL_REL
# ============================================================================
mkdir -p "$W/sp/seamlz"
cat > "$W/sp/seamlz/SeamLzCapMutMemo.tla" <<'EOF'
---- MODULE SeamLzCapMutMemo ----
EXTENDS Integers, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Inv ==
  LET L == {1 \div (x + 1), x + 1, x + 2}
      Outer ==
        LET RECURSIVE F(_)
            F(n) == IF n = 0 THEN Cardinality(L) + Cardinality(L) ELSE F(n - 1) + 1
            M == [i \in 1..64 |->
                    LET s == {k \in 1..8 : k <= F(1) + (i % 2)}
                        churn == {k \in 1..32 : k <= i + x}
                    IN Cardinality(s) + F(1) + (Cardinality(churn) - Cardinality(churn))]
        IN M[1] + Cardinality({M})
  IN Outer + Outer = (IF x = 0 THEN 24 ELSE 32)
====
EOF
cat > "$W/sp/seamlz/SeamLzCapMutMemo.cfg" <<'EOF'
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
EOF
TLA_OUT="$W/o/seamlz" TLAC_BUILD_ONLY=1 "$T" "$W/sp/seamlz" SeamLzCapMutMemo SeamLzCapMutMemo 30 >/dev/null
slod=$(out_dir "$W/o/seamlz" SeamLzCapMutMemo)
grep -q 'mk_lzf(' "$slod/model.c" || fail "SeamLzCapMutMemo did not emit mk_lzf"
grep -q '_lmc' "$slod/model.c" || fail "SeamLzCapMutMemo did not emit _lmc* capture for [0]-derived memo slot"
verify_unseq "$slod" "SeamLzCapMutMemo/default" "" run "3 distinct states found"
verify_unseq "$slod" "SeamLzCapMutMemo/TLAC_ASSERT_LAZY" "-DTLAC_ASSERT_LAZY" run "3 distinct states found"
echo "ok   reg_w2_seam1_lz_cap_mut_memo (_lmc* capture preserved across TL_REL in lzf_a_*/lzf_f_*: 3 states)"

echo "ALL UNSEQ UB TESTS PASSED (0 -Wunsequenced, 0 -Wsequence-point, 0 -Wmissing-prototypes, 0 UBSan errors)"
