#!/usr/bin/env bash
set -euo pipefail

D=$(cd "$(dirname "$0")" && pwd)
R=$(dirname "$D")
T=$R/tlac.sh
export TLAC_CC_JOBS=${TLAC_CC_JOBS:-1}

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
daemon_pid() { ps -eo pid=,comm=,args= | awk -v s="$1" '$2 == "java" && index($0, "TlacDaemon " s) {print $1; exit}'; }
out_dir() { find "$1/tlac" -mindepth 2 -maxdepth 2 -type d -name "$2" | head -1; }
norm_out() { grep -v '^Finished in ' "$1"; }

mkdir -p "$W/c" "$W/o" "$W/sp/syn" "$W/sp/badcfg" "$W/sp/tmv" "$W/sp/tlcreg" "$W/sp/inst" "$W/sp/sany"

BASE_CACHE=${TLAC_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/tlac}
if [ -d "$BASE_CACHE" ]; then
  for p in "$BASE_CACHE"/classes-* "$BASE_CACHE"/client-*; do
    [ -e "$p" ] && ln -s "$p" "$W/c/" 2>/dev/null || true
  done
  for d in "$BASE_CACHE"/rt-*; do
    [ -f "$d/tlac.o" ] && { [ -f "$d/bfs.o" ] || [ -f "$d/fuzz_rt.o" ]; } || continue
    b=$(basename "$d")
    mkdir -p "$W/c/$b"
    for f in "$d"/*.o; do
      [ -f "$f" ] && ln -s "$f" "$W/c/$b/" 2>/dev/null || true
    done
  done
fi

# 1. Syntax error spec
cat > "$W/sp/syn/SynErr.tla" <<'EOF'
---- MODULE SynErr ----
VARIABLE x
Init == x =
Next == x' = x
====
EOF
cat > "$W/sp/syn/SynErr.cfg" <<'EOF'
INIT Init
NEXT Next
EOF

# 2. Bad config spec
cat > "$W/sp/badcfg/BadCfg.tla" <<'EOF'
---- MODULE BadCfg ----
VARIABLE x
Init == x = 0
Next == x' = x
====
EOF
cat > "$W/sp/badcfg/BadCfg.cfg" <<'EOF'
NOT_A_VALID_KEYWORD ???
EOF

# 3. Typed ModelValue + SYMMETRY spec
cat > "$W/sp/tmv/TypedMv.tla" <<'EOF'
---- MODULE TypedMv ----
EXTENDS Naturals, TLC
CONSTANTS As, Bs
VARIABLES a, b, m
Sym == Permutations(As) \cup Permutations(Bs)
Init == a \in As /\ b \in Bs /\ m = [x \in As |-> b]
Next == \E x \in As, y \in Bs : a' = x /\ b' = y /\ m' = [m EXCEPT ![x] = y]
Inv == a \in As /\ b \in Bs /\ m[a] \in Bs
====
EOF
cat > "$W/sp/tmv/TypedMv.cfg" <<'EOF'
CONSTANTS
  As = {a_1, a_2}
  Bs = {b_1, b_2}
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
EOF
cat > "$W/sp/tmv/TypedMvSym.cfg" <<'EOF'
CONSTANTS
  As = {a_1, a_2}
  Bs = {b_1, b_2}
SYMMETRY Sym
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
EOF

# 4. TLCSet / TLCGet spec
cat > "$W/sp/tlcreg/TlcReg.tla" <<'EOF'
---- MODULE TlcReg ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0 /\ TLCSet(1, 7)
Next == x < 3 /\ x' = x + 1 /\ TLCSet(1, TLCGet(1) + 1)
Inv == x <= 3 /\ TLCGet(1) >= 0
====
EOF
cat > "$W/sp/tlcreg/TlcReg.cfg" <<'EOF'
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
EOF

# 5. INSTANCE substitution spec (exercises analyzeInstances + restore)
cat > "$W/sp/inst/InstSub.tla" <<'EOF'
---- MODULE InstSub ----
EXTENDS Naturals
CONSTANT Lim
VARIABLE v
SubInit == v = 0
SubNext == v < Lim /\ v' = v + 1
SubInv == v <= Lim
====
EOF
cat > "$W/sp/inst/InstMain.tla" <<'EOF'
---- MODULE InstMain ----
EXTENDS Naturals
CONSTANT N
VARIABLE x
I == INSTANCE InstSub WITH Lim <- N, v <- x
Init == I!SubInit
Next == I!SubNext
Inv == I!SubInv
====
EOF
cat > "$W/sp/inst/InstMain.cfg" <<'EOF'
CONSTANT N = 4
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
EOF

# 6. SANY built-in token string spec
cat > "$W/sp/sany/SanyStr.tla" <<'EOF'
---- MODULE SanyStr ----
EXTENDS Naturals, Sequences
CONSTANT C
VARIABLE x
Init == x = "<<"
Next == (x = "<<" /\ x' = "\\E") \/ (x = "\\E" /\ x' = C) \/ (x = C /\ x' = "<<")
Inv == x \in {"<<", "\\E", C}
====
EOF
cat > "$W/sp/sany/SanyStr.cfg" <<'EOF'
CONSTANT C = "<<"
INIT Init
NEXT Next
INVARIANT Inv
EOF

# Warm classes/client/rt via cold build first so daemon startup is clean
TLA_OUT="$W/o/boot" TLAC_CACHE="$W/c" TLAC_NO_DAEMON=1 TLAC_BUILD_ONLY=1 "$T" "$R/tests/specs/examples/transaction_commit" TwoPhase TwoPhase >/dev/null

# Build corpus table: id  specdir  mod  cfg  nofast
cat > "$W/cases.tsv" <<EOF
twophase_fast	$R/tests/specs/examples/transaction_commit	TwoPhase	TwoPhase	-
twophase_nofast	$R/tests/specs/examples/transaction_commit	TwoPhase	TwoPhase	1
diehard_fast	$R/tests/specs/examples/DieHard	DieHard	DieHard	-
diehard_nofast	$R/tests/specs/examples/DieHard	DieHard	DieHard	1
allocator	$R/tests/specs/examples/allocator	AllocatorImplementation	AllocatorImplementation	-
synerr	$W/sp/syn	SynErr	SynErr	-
badcfg	$W/sp/badcfg	BadCfg	BadCfg	-
refused	$R/tests/specs/tlcsuite	DieHardAlias	DieHardAliasSub	-
tmv_fast	$W/sp/tmv	TypedMv	TypedMv	-
tmv_nofast	$W/sp/tmv	TypedMv	TypedMv	1
tmvsym_fast	$W/sp/tmv	TypedMv	TypedMvSym	-
tmvsym_nofast	$W/sp/tmv	TypedMv	TypedMvSym	1
tlcreg	$W/sp/tlcreg	TlcReg	TlcReg	-
inst	$W/sp/inst	InstMain	InstMain	-
sany_str	$W/sp/sany	SanyStr	SanyStr	-
cfgrank_ok	$R/tests/specs/sharp	SCfgRank	cfgrank_ok	-
cfgrank_builtin	$R/tests/specs/sharp	SCfgRank	cfgrank_builtin	-
live1	$R/tests/specs	j_live	j_live	-
live2	$R/tests/specs	j_live	j_live2	-
sym_fast	$R/tests/specs	SymT	SymT	-
sym_nofast	$R/tests/specs	SymT	SymT	1
asym	$R/tests/specs	a_sym	a_sym	-
replay_div0	$R/tests/specs/sharp	SArith	ar_div0	-
replay_inv	$R/tests/specs/rp	RP	rp_inve_w1	-
EOF

run_build() {
  local mode=$1 outid=$2 sp=$3 mod=$4 cfg=$5 nf=$6
  local od=$W/o/$mode/$outid
  mkdir -p "$od"
  local -a ev=(TLA_OUT="$od" TLAC_CACHE="$W/c" TLAC_BUILD_ONLY=1)
  if [ "$mode" = cold ]; then ev+=(TLAC_NO_DAEMON=1); else ev+=(TLAC_DAEMON_IDLE=60); fi
  [ "$nf" != - ] && ev+=(TLAC_NOFAST=1)
  local rc=0
  env "${ev[@]}" "$T" "$sp" "$mod" "$cfg" >"$od/tlac.out" 2>&1 || rc=$?
  echo "$rc" > "$od/rc"
}
export -f run_build
export W T

compare_build() {
  local label=$1 cold_id=$2 warm_mode=$3 warm_id=$4 cfg=$5
  local o1=$W/o/cold/$cold_id o2=$W/o/$warm_mode/$warm_id
  local r1 r2 d1 d2
  r1=$(cat "$o1/rc")
  r2=$(cat "$o2/rc")
  [ "$r1" = "$r2" ] || fail "$label $warm_id rc mismatch: cold=$r1 $warm_mode=$r2"
  d1=$(out_dir "$o1" "$cfg")
  d2=$(out_dir "$o2" "$cfg")
  [ -n "$d1" ] && [ -n "$d2" ] || fail "$label $warm_id missing output dir"
  diff -u <(grep -v '^Picked up JAVA_TOOL_OPTIONS:' "$d1/front.log" || true) \
          <(grep -v '^Picked up JAVA_TOOL_OPTIONS:' "$d2/front.log" || true) > "$W/flog.diff" || {
    head -30 "$W/flog.diff" >&2
    fail "$label $warm_id front.log differs"
  }
  if [ -f "$d1/model.c" ] || [ -f "$d2/model.c" ]; then
    cmp -s "$d1/model.c" "$d2/model.c" || {
      diff -u "$d1/model.c" "$d2/model.c" | head -30 >&2
      fail "$label $warm_id model.c differs"
    }
  fi
}

# Step 1: Generate cold ground truth for all cases in parallel
xargs -P 24 -L 1 bash -c 'run_build cold "$1" "$2" "$3" "$4" "$5"' _ < "$W/cases.tsv"
echo "ok   cold_oracle ($(wc -l < "$W/cases.tsv") configs built with TLAC_NO_DAEMON=1)"

# Step 2: Start single TlacDaemon via one warm build and capture PID
run_build warm_init twophase_fast "$R/tests/specs/examples/transaction_commit" TwoPhase TwoPhase -
SOCK=$(ls "$W"/c/d-*/s 2>/dev/null | head -1 || true)
[ -n "$SOCK" ] && [ -S "$SOCK" ] || fail "daemon socket not created"
DPID=$(daemon_pid "$SOCK")
[ -n "$DPID" ] && kill -0 "$DPID" 2>/dev/null || fail "TlacDaemon not live"
compare_build "warm-init" twophase_fast warm_init twophase_fast TwoPhase

# Step 3: Hammer the SINGLE daemon with 32 concurrent workers across 12 interleaved rounds (288 builds)
#         PLUS a concurrent mid-request cancellation storm!
: > "$W/stress.tsv"
for r in $(seq 1 12); do
  while IFS=$'\t' read -r id sp mod cfg nf; do
    printf '%s\t%s\t%s\t%s\t%s\t%s\n' "${id}_r${r}" "$id" "$sp" "$mod" "$cfg" "$nf" >> "$W/stress.tsv"
  done < "$W/cases.tsv"
done
# Shuffle stress list deterministically so NOFAST=1/0, errors, refused, typed-MV, liveness, symmetry interleave heavily
awk 'BEGIN{srand(42)} {print rand() "\t" $0}' "$W/stress.tsv" | sort -k1,1n | cut -f2- > "$W/stress_shuf.tsv"

# Launch cancellation storm in background while 32 workers hammer the daemon
cancel_storm() {
  for i in $(seq 1 16); do
    local co="$W/o/cancel_$i"
    mkdir -p "$co"
    TLA_OUT="$co" TLAC_CACHE="$W/c" TLAC_DAEMON_IDLE=60 TLAC_BUILD_ONLY=1 \
      "$T" "$R/tests/specs/examples/allocator" AllocatorImplementation AllocatorImplementation >/dev/null 2>&1 &
    local cp=$!
    sleep 0.0$(( (i % 8) + 1 ))
    kill -9 "$cp" 2>/dev/null || true
    wait "$cp" 2>/dev/null || true
  done
}
cancel_storm &
P_CANCEL=$!

xargs -P 32 -L 1 bash -c 'run_build stress "$1" "$3" "$4" "$5" "$6"' _ < "$W/stress_shuf.tsv"
wait "$P_CANCEL"

[ "$(daemon_pid "$SOCK")" = "$DPID" ] && kill -0 "$DPID" 2>/dev/null || fail "daemon died or respawned during 32-worker stress + cancel storm"

NSTRESS=0
while IFS=$'\t' read -r outid id sp mod cfg nf; do
  compare_build "stress-32" "$id" stress "$outid" "$cfg"
  NSTRESS=$((NSTRESS + 1))
done < "$W/stress_shuf.tsv"
echo "ok   stress_32_workers ($NSTRESS mixed builds + 16 mid-flight cancellations, 100% byte-identical, pid=$DPID)"

# Step 4: Test TlacReplay through the pooled daemon vs TLAC_NO_DAEMON=1
run_replay_cmp() {
  local id=$1 sp=$2 mod=$3 cfg=$4
  local oc="$W/o/rep_cold/$id" ow="$W/o/rep_warm/$id"
  mkdir -p "$oc" "$ow"
  local rc_c=0 rc_w=0
  TLA_OUT="$oc" TLAC_CACHE="$W/c" TLAC_NO_DAEMON=1 TLAC_THREADS=1 "$T" "$sp" "$mod" "$cfg" 30 >"$oc/sum" 2>&1 || rc_c=$?
  TLA_OUT="$ow" TLAC_CACHE="$W/c" TLAC_DAEMON_IDLE=60 TLAC_THREADS=1 "$T" "$sp" "$mod" "$cfg" 30 >"$ow/sum" 2>&1 || rc_w=$?
  [ "$rc_c" = "$rc_w" ] || fail "replay $id rc mismatch: cold=$rc_c warm=$rc_w"
  local dc dw
  dc=$(out_dir "$oc" "$cfg")
  dw=$(out_dir "$ow" "$cfg")
  [ -f "$dc/$cfg.out" ] || fail "replay $id missing cold $cfg.out (rc=$rc_c)"
  [ -f "$dw/$cfg.out" ] || fail "replay $id missing warm $cfg.out (rc=$rc_w)"
  diff -u <(norm_out "$dc/$cfg.out") <(norm_out "$dw/$cfg.out") > "$W/rep.diff" || {
    head -30 "$W/rep.diff" >&2
    fail "replay $id .out differs"
  }
}

run_replay_cmp ar_div0 "$R/tests/specs/sharp" SArith ar_div0
run_replay_cmp rp_inve_w1 "$R/tests/specs/rp" RP rp_inve_w1
run_replay_cmp cx_inv_div_w1 "$R/tests/specs/sharp" SCtx cx_inv_div_w1
[ "$(daemon_pid "$SOCK")" = "$DPID" ] && kill -0 "$DPID" 2>/dev/null || fail "daemon died during TlacReplay"
echo "ok   replay_pooled (ar_div0, rp_inve_w1, cx_inv_div_w1 exact match vs TLAC_NO_DAEMON=1, pid=$DPID)"

# Step 5: Verify slot recycling across >256 sequential uses on the hottest LIFO slot
#         Directly hit the daemon via tlac_client (skips C compilation) for fast 264-request recycle check
REPLAY_META="$(out_dir "$W/o/warm_init/twophase_fast" TwoPhase)/model.replay"
[ -f "$REPLAY_META" ] || fail "model.replay metadata not found at $REPLAY_META"
{ read -r CLIENT; read -r R_SOCK; read -r R_LOCK; read -r R_STD; read -r R_IDLE; read -r R_CP; } < "$REPLAY_META"
[ -x "$CLIENT" ] || fail "tlac_client binary not executable: $CLIENT"
SEQ_SPECS=(
  "cfgrank_ok|$R/tests/specs/sharp|SCfgRank|cfgrank_ok|-"
  "cfgrank_builtin|$R/tests/specs/sharp|SCfgRank|cfgrank_builtin|-"
  "tmv_fast|$W/sp/tmv|TypedMv|TypedMv|-"
  "tmv_nofast|$W/sp/tmv|TypedMv|TypedMv|1"
  "twophase_fast|$R/tests/specs/examples/transaction_commit|TwoPhase|TwoPhase|-"
  "twophase_nofast|$R/tests/specs/examples/transaction_commit|TwoPhase|TwoPhase|1"
  "synerr|$W/sp/syn|SynErr|SynErr|-"
  "inst|$W/sp/inst|InstMain|InstMain|-"
)
mkdir -p "$W/o/recycle"
for i in $(seq 1 264); do
  spec="${SEQ_SPECS[$(( (i - 1) % ${#SEQ_SPECS[@]} ))]}"
  IFS='|' read -r id sp mod cfg nf <<< "$spec"
  nf_arg=""
  [ "$nf" != - ] && nf_arg="1"
  outc="$W/o/recycle/seq_${i}.c"
  errf="$W/o/recycle/seq_${i}.err"
  rc_w=0
  "$CLIENT" "$R_SOCK" "$R_LOCK" "$R_STD" "$R_IDLE" "$R_CP" "$sp" "$mod" "$cfg" "$outc" "" "" "$nf_arg" > /dev/null 2>"$errf" || rc_w=$?
  dc=$(out_dir "$W/o/cold/$id" "$cfg")
  if [ -f "$dc/model.c" ]; then
    [ "$rc_w" = 0 ] || fail "recycle-$i $id unexpected rc=$rc_w ($(cat "$errf"))"
    cmp -s "$dc/model.c" "$outc" || { diff -u "$dc/model.c" "$outc" | head -20 >&2; fail "recycle-$i $id model.c differs"; }
  else
    [ "$rc_w" != 0 ] || fail "recycle-$i $id unexpectedly succeeded"
  fi
  rm -f "$outc" "$errf"
done
[ "$(daemon_pid "$SOCK")" = "$DPID" ] && kill -0 "$DPID" 2>/dev/null || fail "daemon died across 264-use slot recycle boundary"
echo "ok   slot_recycle_264 (264 sequential mixed builds across MAX_SLOT_USES=256 boundary, 100% byte-identical, pid=$DPID)"

# Step 6: Regression checks for C1 (TLC.EXIT/DURATION UniqueString == identity across pooled requests),
#         H2 (UnnamedAction/--unknown-- UniqueString token ordering vs cold),
#         and M5 (TLAC_NOFAST does not leak into spawned daemon).
mkdir -p "$W/sp/c1_a" "$W/sp/c1_b" "$W/sp/h2" "$W/sp/c1_rep"
cat > "$W/sp/c1_a/TlcWarm.tla" <<'EOF'
---- MODULE TlcWarm ----
EXTENDS TLC
ASSUME Assert(TRUE, "warm")
VARIABLE x
Init == x = 0
Next == x' = x
====
EOF
cat > "$W/sp/c1_a/TlcWarm.cfg" <<'EOF'
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
EOF
cat > "$W/sp/c1_b/TlcExit.tla" <<'EOF'
---- MODULE TlcExit ----
EXTENDS Naturals, TLC
CONSTANT C
InitC == IF TLCSet("exit", FALSE) /\ TLCGet("duration") >= 0 THEN 42 ELSE 0
VARIABLE x
Init == x = 0
Next == x' = x
====
EOF
cat > "$W/sp/c1_b/TlcExit.cfg" <<'EOF'
CONSTANT C <- InitC
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
EOF
cat > "$W/sp/c1_rep/TlcExitRep.tla" <<'EOF'
---- MODULE TlcExitRep ----
EXTENDS Naturals, TLC
CONSTANT C
InitC == IF TLCSet("exit", FALSE) /\ TLCGet("duration") >= 0 THEN 42 ELSE 0
VARIABLE x
Init == x = 0
Next == x' = 1
Inv == IF x = 1 THEN (1 \div 0 = 0) ELSE TRUE
====
EOF
cat > "$W/sp/c1_rep/TlcExitRep.cfg" <<'EOF'
CONSTANT C <- InitC
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
EOF
cat > "$W/sp/h2/H2Order.tla" <<'EOF'
---- MODULE H2Order ----
VARIABLE x
Init == x \in {"aaa", "UnnamedAction", "--unknown--"}
Next == x' = x
====
EOF
cat > "$W/sp/h2/H2Order.cfg" <<'EOF'
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
EOF
cat > "$W/sp/h2/H2OrderTlc.tla" <<'EOF'
---- MODULE H2OrderTlc ----
VARIABLE v
Init == v \in {"aaa", "UnnamedAction", "--unknown--", "exit", "duration"}
Next == v' = v
====
EOF
cat > "$W/sp/h2/H2OrderTlc.cfg" <<'EOF'
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
EOF

# Cold baselines for C1 & H2
run_build cold c1_b "$W/sp/c1_b" TlcExit TlcExit -
run_build cold h2 "$W/sp/h2" H2Order H2Order -
run_build cold h2_tlc "$W/sp/h2" H2OrderTlc H2OrderTlc -

# Run C1 request 1 (loads tlc2.module.TLC) then request 2 (uses TLCSet("exit", FALSE) & TLCGet("duration")) on SAME daemon/slot
run_build c1_1 c1_a "$W/sp/c1_a" TlcWarm TlcWarm -
run_build c1_2 c1_b "$W/sp/c1_b" TlcExit TlcExit -
[ "$(cat "$W/o/c1_2/c1_b/rc")" = 0 ] || fail "c1_2 TlcExit failed (expected rc=0, got $(cat "$W/o/c1_2/c1_b/rc"))"
compare_build "c1-pooled" c1_b c1_2 c1_b TlcExit

# Run C1 replay (ASSUME TLCSet("exit", FALSE) + Inv div0 replay through pooled daemon)
run_replay_cmp c1_rep "$W/sp/c1_rep" TlcExitRep TlcExitRep

# Run H2 twice sequentially on pooled daemon and compare both against cold
run_build h2_1 h2 "$W/sp/h2" H2Order H2Order -
run_build h2_2 h2 "$W/sp/h2" H2Order H2Order -
compare_build "h2-req1" h2 h2_1 h2 H2Order
compare_build "h2-req2" h2 h2_2 h2 H2Order
run_build h2t_1 h2_tlc "$W/sp/h2" H2OrderTlc H2OrderTlc -
run_build h2t_2 h2_tlc "$W/sp/h2" H2OrderTlc H2OrderTlc -
compare_build "h2tlc-req1" h2_tlc h2t_1 h2_tlc H2OrderTlc
compare_build "h2tlc-req2" h2_tlc h2t_2 h2_tlc H2OrderTlc
[ "$(daemon_pid "$SOCK")" = "$DPID" ] && kill -0 "$DPID" 2>/dev/null || fail "daemon died during C1/H2 regression checks"
echo "ok   c1_h2_regressions (TLCSet(\"exit\", FALSE) + TLCGet(\"duration\") pooled/replay + UnnamedAction/exit tok order byte-identical)"

# Step 7: Verify env isolation (TLAC_NOFAST=1 does not leak into a newly spawned TlacDaemon)
mkdir -p "$W/c_m5" "$W/o/m5_1" "$W/o/m5_2"
for p in "$W"/c/classes-* "$W"/c/client-*; do
  [ -e "$p" ] && ln -s "$p" "$W/c_m5/" 2>/dev/null || true
done
for d in "$W"/c/rt-*; do
  [ -d "$d" ] || continue
  b=$(basename "$d")
  mkdir -p "$W/c_m5/$b"
  for f in "$d"/*.o; do [ -f "$f" ] && ln -s "$f" "$W/c_m5/$b/" 2>/dev/null || true; done
done
# Trigger daemon spawn via build while TLAC_NOFAST=1 is set in caller env
TLA_OUT="$W/o/m5_1" TLAC_CACHE="$W/c_m5" TLAC_DAEMON_IDLE=20 TLAC_NOFAST=1 TLAC_BUILD_ONLY=1 "$T" "$R/tests/specs/examples/transaction_commit" TwoPhase TwoPhase >/dev/null 2>&1 || true
M5_SOCK=$(ls "$W"/c_m5/d-*/s 2>/dev/null | head -1 || true)
[ -n "$M5_SOCK" ] && [ -S "$M5_SOCK" ] || fail "M5 daemon socket not created"
M5_PID=$(daemon_pid "$M5_SOCK")
[ -n "$M5_PID" ] || fail "M5 daemon pid not found"
if tr '\0' '\n' < "/proc/$M5_PID/environ" 2>/dev/null | grep -q '^TLAC_NOFAST='; then
  fail "M5: TLAC_NOFAST leaked into TlacDaemon environment"
fi
tr '\0' '\n' < "/proc/$M5_PID/cmdline" 2>/dev/null | grep -qE '^-Xmx[0-9]+m$' || fail "default daemon missing auto-sized -Xmx<N>m flag"
kill -9 "$M5_PID" 2>/dev/null || true
echo "ok   m5_env_isolation_and_auto_xmx (TLAC_NOFAST unset in spawned TlacDaemon + auto -Xmx<N>m)"

# Step 8: Verify TLAC_DAEMON_XMX override (incl. leading zeros), env isolation, and invalid value rejection
mkdir -p "$W/c_xmx" "$W/o/xmx_1" "$W/c_xmx_lz" "$W/o/xmx_lz" "$W/c_xmx_bad" "$W/o/xmx_bad"
for dst in "$W/c_xmx" "$W/c_xmx_lz" "$W/c_xmx_bad"; do
  for p in "$W"/c/classes-* "$W"/c/client-*; do
    [ -e "$p" ] && ln -s "$p" "$dst/" 2>/dev/null || true
  done
  for d in "$W"/c/rt-*; do
    [ -d "$d" ] || continue
    b=$(basename "$d")
    mkdir -p "$dst/$b"
    for f in "$d"/*.o; do [ -f "$f" ] && ln -s "$f" "$dst/$b/" 2>/dev/null || true; done
  done
done
TLA_OUT="$W/o/xmx_1" TLAC_CACHE="$W/c_xmx" TLAC_DAEMON_IDLE=20 TLAC_DAEMON_XMX=3g TLAC_BUILD_ONLY=1 "$T" "$R/tests/specs/examples/transaction_commit" TwoPhase TwoPhase >/dev/null
XMX_SOCK=$(ls "$W"/c_xmx/d-*/s 2>/dev/null | head -1 || true)
[ -n "$XMX_SOCK" ] && [ -S "$XMX_SOCK" ] || fail "XMX daemon socket not created"
XMX_PID=$(daemon_pid "$XMX_SOCK")
[ -n "$XMX_PID" ] || fail "XMX daemon pid not found"
tr '\0' '\n' < "/proc/$XMX_PID/cmdline" 2>/dev/null | grep -qx -- '-Xmx3072m' || fail "TLAC_DAEMON_XMX=3g did not pass -Xmx3072m to TlacDaemon"
if tr '\0' '\n' < "/proc/$XMX_PID/environ" 2>/dev/null | grep -q '^TLAC_DAEMON_XMX='; then
  fail "TLAC_DAEMON_XMX leaked into TlacDaemon environment"
fi
kill -9 "$XMX_PID" 2>/dev/null || true
# Leading-zero TLAC_DAEMON_XMX must format from parsed numeric value without buffer truncation
TLA_OUT="$W/o/xmx_lz" TLAC_CACHE="$W/c_xmx_lz" TLAC_DAEMON_IDLE=20 TLAC_DAEMON_XMX=00000000000000000000000000000512m TLAC_BUILD_ONLY=1 "$T" "$R/tests/specs/examples/transaction_commit" TwoPhase TwoPhase >/dev/null
LZ_SOCK=$(ls "$W"/c_xmx_lz/d-*/s 2>/dev/null | head -1 || true)
[ -n "$LZ_SOCK" ] && [ -S "$LZ_SOCK" ] || fail "leading-zero XMX daemon socket not created"
LZ_PID=$(daemon_pid "$LZ_SOCK")
[ -n "$LZ_PID" ] || fail "leading-zero XMX daemon pid not found"
tr '\0' '\n' < "/proc/$LZ_PID/cmdline" 2>/dev/null | grep -qx -- '-Xmx512m' || fail "leading-zero TLAC_DAEMON_XMX did not normalize to -Xmx512m"
kill -9 "$LZ_PID" 2>/dev/null || true
# Invalid TLAC_DAEMON_XMX=0m must be rejected cleanly and fall back to auto-sized -Xmx
TLA_OUT="$W/o/xmx_bad" TLAC_CACHE="$W/c_xmx_bad" TLAC_DAEMON_IDLE=20 TLAC_DAEMON_XMX=0m TLAC_BUILD_ONLY=1 "$T" "$R/tests/specs/examples/transaction_commit" TwoPhase TwoPhase >/dev/null
BAD_SOCK=$(ls "$W"/c_xmx_bad/d-*/s 2>/dev/null | head -1 || true)
[ -n "$BAD_SOCK" ] && [ -S "$BAD_SOCK" ] || fail "bad-XMX fallback daemon socket not created"
BAD_PID=$(daemon_pid "$BAD_SOCK")
[ -n "$BAD_PID" ] || fail "bad-XMX fallback daemon pid not found"
tr '\0' '\n' < "/proc/$BAD_PID/cmdline" 2>/dev/null | grep -qE '^-Xmx[0-9]+m$' || fail "invalid TLAC_DAEMON_XMX=0m did not fall back to auto -Xmx"
kill -9 "$BAD_PID" 2>/dev/null || true
echo "ok   daemon_xmx_sizing (TLAC_DAEMON_XMX=3g->3072m, leading-zero->512m, invalid 0m safely rejected)"

echo "ALL DAEMON POOL TESTS PASSED"
