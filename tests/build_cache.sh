#!/usr/bin/env bash
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd)
R=$(dirname "$D")
T=$R/tlac.sh
CC=${CC:-cc}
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
out_dir() { find "$1/tlac" -type d -name "$2" | head -1; }
norm_out() { grep -v '^Finished in ' "$1"; }

mkdir -p "$W/c" "$W/c_modes" "$W/c_mut" "$W/o" "$W/lib1" "$W/lib2" "$W/libspec" "$W/syn" "$W/mut" "$W/tp"

BASE_CACHE=${TLAC_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/tlac}
if [ -d "$BASE_CACHE" ]; then
  for p in "$BASE_CACHE"/classes-* "$BASE_CACHE"/client-* "$BASE_CACHE"/cc-*; do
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
cat > "$W/libspec/LibM.tla" <<'EOF'
---- MODULE LibM ----
EXTENDS Naturals, LibA, LibB
VARIABLE x
Init == x = 0
Next == x < LibVal + LibBVal /\ x' = x + 1
Inv == x <= 6
====
EOF
cat > "$W/libspec/LibM.cfg" <<'EOF'
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
EOF

cat > "$W/syn/SynErr.tla" <<'EOF'
---- MODULE SynErr ----
VARIABLE x
Init == x =
Next == x' = x
====
EOF
cat > "$W/syn/SynErr.cfg" <<'EOF'
INIT Init
NEXT Next
EOF

write_mut1() {
cat > "$W/mut/MutSpec.tla" <<'EOF'
---- MODULE MutSpec ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == x <= 3
====
EOF
cat > "$W/mut/MutSpec.cfg" <<'EOF'
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
EOF
}

write_mut2() {
cat > "$W/mut/MutSpec.tla" <<'EOF'
---- MODULE MutSpec ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 1
Next == x < 5 /\ x' = x + 1 /\ y' = y + 2
Inv == x <= 4 /\ y <= 10
====
EOF
}

write_mut1
TLA_OUT="$W/o/boot" TLAC_CACHE="$W/c" TLAC_NO_DAEMON=1 TLAC_BUILD_ONLY=1 "$T" "$R/tests/specs/examples/transaction_commit" TwoPhase TwoPhase >/dev/null

for p in "$W"/c/classes-* "$W"/c/cc-*; do
  [ -e "$p" ] && ln -s "$p" "$W/c_modes/" 2>/dev/null || true
  [ -e "$p" ] && ln -s "$p" "$W/c_mut/" 2>/dev/null || true
done
for d in "$W"/c/rt-*; do
  [ -d "$d" ] || continue
  b=$(basename "$d")
  mkdir -p "$W/c_modes/$b" "$W/c_mut/$b"
  for f in "$d"/*.o; do
    [ -f "$f" ] && ln -s "$f" "$W/c_modes/$b/" 2>/dev/null || true
    [ -f "$f" ] && ln -s "$f" "$W/c_mut/$b/" 2>/dev/null || true
  done
done

SP_TP=$R/tests/specs/examples/transaction_commit

run_mode_cmp() {
  local name=$1 extra_env=$2 check_dot=${3:-}
  local oc=$W/o/mode_${name}_chunk os=$W/o/mode_${name}_single
  mkdir -p "$oc" "$os"
  local rc_c=0 rc_s=0
  local dot_c="" dot_s=""
  if [ -n "$check_dot" ]; then
    dot_c="$W/dot_${name}_chunk.dot"
    dot_s="$W/dot_${name}_single.dot"
    env TLA_OUT="$oc" TLAC_CACHE="$W/c_modes" TLAC_NO_DAEMON=1 TLAC_FNCACHE=1 TLAC_THREADS=1 TLAC_DUMP_DOT="$dot_c" "$T" "$SP_TP" TwoPhase TwoPhase 30 >"$oc/sum" 2>&1 || rc_c=$?
    env TLA_OUT="$os" TLAC_CACHE="$W/c_modes" TLAC_NO_DAEMON=1 TLAC_NO_FNCACHE=1 TLAC_THREADS=1 TLAC_DUMP_DOT="$dot_s" "$T" "$SP_TP" TwoPhase TwoPhase 30 >"$os/sum" 2>&1 || rc_s=$?
  else
    env TLA_OUT="$oc" TLAC_CACHE="$W/c_modes" TLAC_NO_DAEMON=1 TLAC_FNCACHE=1 TLAC_THREADS=1 $extra_env "$T" "$SP_TP" TwoPhase TwoPhase 30 >"$oc/sum" 2>&1 || rc_c=$?
    env TLA_OUT="$os" TLAC_CACHE="$W/c_modes" TLAC_NO_DAEMON=1 TLAC_NO_FNCACHE=1 TLAC_THREADS=1 $extra_env "$T" "$SP_TP" TwoPhase TwoPhase 30 >"$os/sum" 2>&1 || rc_s=$?
  fi
  [ "$rc_c" = 0 ] && [ "$rc_s" = 0 ] || fail "mode $name rc mismatch: chunk=$rc_c single=$rc_s"
  local fc fs
  fc=$(out_dir "$oc" TwoPhase)/TwoPhase.out
  fs=$(out_dir "$os" TwoPhase)/TwoPhase.out
  diff -u <(norm_out "$fs") <(norm_out "$fc") >/dev/null || { diff -u <(norm_out "$fs") <(norm_out "$fc") | head -30 >&2; fail "mode $name output differs"; }
  if [ "$name" = count ]; then grep -q "Work counters" "$fc" || fail "TLAC_COUNT output missing counters"; fi
  if [ "$name" = stats ]; then grep -q "Action coverage" "$fc" || fail "TLAC_STATS output missing stats"; fi
  if [ -n "$check_dot" ]; then
    [ -s "$dot_c" ] || fail "TLAC_DUMP_DOT produced empty dot file"
    cmp -s "$dot_s" "$dot_c" || fail "TLAC_DUMP_DOT chunk vs single dot file differs"
  fi
}

run_fuzz_lib_cmp() {
  local oc=$W/o/mode_fuzz_chunk os=$W/o/mode_fuzz_single
  mkdir -p "$oc" "$os"
  TLA_OUT="$oc" TLAC_CACHE="$W/c_modes" TLAC_NO_DAEMON=1 TLAC_FNCACHE=1 TLAC_FUZZ_LIB=1 "$T" "$SP_TP" TwoPhase TwoPhase 30 >"$oc/sum" 2>&1
  TLA_OUT="$os" TLAC_CACHE="$W/c_modes" TLAC_NO_DAEMON=1 TLAC_NO_FNCACHE=1 TLAC_FUZZ_LIB=1 "$T" "$SP_TP" TwoPhase TwoPhase 30 >"$os/sum" 2>&1
  local dc ds
  dc=$(out_dir "$oc" TwoPhase)
  ds=$(out_dir "$os" TwoPhase)
  [ -s "$dc/libtlac_model.a" ] && [ -s "$ds/libtlac_model.a" ] || fail "TLAC_FUZZ_LIB missing archive"
  [ "$(ar t "$dc/libtlac_model.a" | wc -l)" -ge 4 ] || fail "chunked fuzz archive has too few members"
  nm -g "$dc/libtlac_model.a" | grep -E ' [DRB] tl_spec$' >/dev/null || fail "chunked fuzz archive missing tl_spec"
  cat > "$W/fuzz_drv.c" <<'EOF'
#include "fuzz_rt.h"
#include <stdio.h>
int main(void) {
  if (tlac_fuzz_init_model() != TLAC_OK) return 1;
  if (tlac_fuzz_reset(0) != TLAC_OK) return 2;
  if (tlac_fuzz_enumerate_next() != TLAC_OK) return 3;
  printf("nvars=%d inits=%zu nexts=%zu\n", tlac_fuzz_nvars(), tlac_fuzz_init_count(), tlac_fuzz_next_count());
  return 0;
}
EOF
  "$CC" -O1 -std=gnu11 -I"$dc" "$W/fuzz_drv.c" "$dc/libtlac_model.a" -pthread -o "$W/drv_c"
  "$CC" -O1 -std=gnu11 -I"$ds" "$W/fuzz_drv.c" "$ds/libtlac_model.a" -pthread -o "$W/drv_s"
  local out_c out_s
  out_c=$("$W/drv_c")
  out_s=$("$W/drv_s")
  [ "$out_c" = "$out_s" ] && echo "$out_c" | grep -q '^nvars=4 inits=1 nexts=' || fail "fuzz-lib driver mismatch: chunk='$out_c' single='$out_s'"
}

run_mode_cmp nofast "TLAC_NOFAST=1" &
P_NF=$!
run_mode_cmp count "TLAC_COUNT=1" &
P_CT=$!
run_mode_cmp stats "TLAC_STATS=1" &
P_ST=$!
run_mode_cmp dump_dot "" dot &
P_DT=$!
run_fuzz_lib_cmp &
P_FZ=$!

cat > "$W/cases.tsv" <<EOF
normal	$R/tests/specs/examples/transaction_commit	TwoPhase	TwoPhase	-	-	-
lib12	$W/libspec	LibM	LibM	-	$W/lib1:$W/lib2	-
lib21	$W/libspec	LibM	LibM	-	$W/lib2:$W/lib1	-
max_ok	$R/tests/specs	m_max	m_max	-	-	Load,Neg
max_ref	$R/tests/specs	m_max	m_max	-	-	Arg
as_ok	$R/tests/specs/sharp	SAssumeOk	ce_as_ok	-	-	-
as_false	$R/tests/specs/sharp	SAssumeFalse	ce_as_false	-	-	-
as_err	$R/tests/specs/sharp	SAssumeErr	ce_as_err	-	-	-
sym_mv	$R/tests/specs	SymT	SymT	-	-	-
narrow	$R/tests/specs/sharp	SConstEval	ce_narrow_ok	-	-	-
refused	$R/tests/specs/tlcsuite	DieHardAlias	DieHardAliasSub	-	-	-
synerr	$W/syn	SynErr	SynErr	-	-	-
live	$R/tests/specs	j_live	j_live	-	-	-
any_ok	$R/tests/specs/sharp	SAny	any_ok	-	-	-
anyc_ok	$R/tests/specs/sharp	SAnyCmp	anyc_ok	-	-	-
cfgrank_ok	$R/tests/specs/sharp	SCfgRank	cfgrank_ok	-	-	-
cfgrank_builtin	$R/tests/specs/sharp	SCfgRank	cfgrank_builtin	-	-	-
nofast	$R/tests/specs/examples/transaction_commit	TwoPhase	TwoPhase	1	-	-
EOF

run_one() {
  local mode=$1 id=$2 sp=$3 mod=$4 cfg=$5 nf=$6 lib=$7 mx=$8
  local od=$W/o/$mode/$id
  mkdir -p "$od"
  local -a ev=(TLA_OUT="$od" TLAC_CACHE="$W/c" TLAC_BUILD_ONLY=1)
  if [ "$mode" = cold ]; then ev+=(TLAC_NO_DAEMON=1); else ev+=(TLAC_DAEMON_IDLE=10); fi
  [ "$nf" != - ] && ev+=(TLAC_NOFAST=1)
  [ "$lib" != - ] && ev+=(TLA_LIBRARY="$lib")
  [ "$mx" != - ] && ev+=(TLAC_MAX="$mx")
  local rc=0
  env "${ev[@]}" "$T" "$sp" "$mod" "$cfg" >"$od/tlac.out" 2>&1 || rc=$?
  echo "$rc" > "$od/rc"
}
export -f run_one
export W T

compare_pair() {
  local label=$1 m1=$2 m2=$3 id=$4 cfg=$5
  local o1=$W/o/$m1/$id o2=$W/o/$m2/$id
  local r1 r2 d1 d2
  r1=$(cat "$o1/rc")
  r2=$(cat "$o2/rc")
  [ "$r1" = "$r2" ] || fail "$label $id rc mismatch: $m1=$r1 $m2=$r2"
  d1=$(out_dir "$o1" "$cfg")
  d2=$(out_dir "$o2" "$cfg")
  [ -n "$d1" ] && [ -n "$d2" ] || fail "$label $id missing output dir"
  diff -u <(grep -v '^Picked up JAVA_TOOL_OPTIONS:' "$d1/front.log" || true) <(grep -v '^Picked up JAVA_TOOL_OPTIONS:' "$d2/front.log" || true) > "$W/flog.diff" || { head -30 "$W/flog.diff" >&2; fail "$label $id front.log differs"; }
  if [ -f "$d1/model.c" ] || [ -f "$d2/model.c" ]; then
    cmp -s "$d1/model.c" "$d2/model.c" || { diff -u "$d1/model.c" "$d2/model.c" | head -30 >&2; fail "$label $id model.c differs"; }
  fi
}

xargs -P 16 -L 1 bash -c 'run_one cold "$@"' _ < "$W/cases.tsv" &
P_COLD=$!

DPID=""
SOCK=""
COLD_WAITED=0
while IFS=$'\t' read -r id sp mod cfg nf lib mx; do
  if [ "$COLD_WAITED" = 0 ] && [ "$id" = any_ok ]; then
    wait "$P_COLD"
    COLD_WAITED=1
  fi
  run_one wseq "$id" "$sp" "$mod" "$cfg" "$nf" "$lib" "$mx"
  if [ -z "$DPID" ]; then
    SOCK=$(ls "$W"/c/d-*.sock 2>/dev/null | head -1 || true)
    [ -n "$SOCK" ] && [ -S "$SOCK" ] || fail "daemon socket not created in $W/c"
    DPID=$(daemon_pid "$SOCK")
    [ -n "$DPID" ] && kill -0 "$DPID" 2>/dev/null || fail "TlacDaemon not live for $SOCK"
  fi
done < "$W/cases.tsv"

write_mut1
run_one cold mut1 "$W/mut" MutSpec MutSpec - - -
run_one wseq mut1 "$W/mut" MutSpec MutSpec - - -
write_mut2
run_one cold mut2 "$W/mut" MutSpec MutSpec - - -
run_one wseq mut2 "$W/mut" MutSpec MutSpec - - -
[ "$COLD_WAITED" = 1 ] || wait "$P_COLD"

[ "$(daemon_pid "$SOCK")" = "$DPID" ] && kill -0 "$DPID" 2>/dev/null || fail "daemon died or respawned during sequential pass"

NSEQ=0
while IFS=$'\t' read -r id sp mod cfg nf lib mx; do
  compare_pair "warm-seq" cold wseq "$id" "$cfg"
  NSEQ=$((NSEQ + 1))
done < "$W/cases.tsv"
compare_pair "warm-seq" cold wseq mut1 MutSpec
compare_pair "warm-seq" cold wseq mut2 MutSpec
NSEQ=$((NSEQ + 2))
! cmp -s "$(out_dir "$W/o/wseq/mut1" MutSpec)/model.c" "$(out_dir "$W/o/wseq/mut2" MutSpec)/model.c" || fail "mut1 and mut2 generated identical model.c"
for cr in cfgrank_ok cfgrank_builtin; do
  mkdir -p "$W/o/cr_run/$cr"
  TLA_OUT="$W/o/cr_run/$cr" TLAC_CACHE="$W/c" TLAC_DAEMON_IDLE=10 "$T" "$R/tests/specs/sharp" SCfgRank "$cr" 30 >"$W/o/cr_run/$cr/sum" 2>&1 || fail "$cr warm run failed"
  grep -q "Model checking completed. No error has been found." "$(out_dir "$W/o/cr_run/$cr" "$cr")/$cr.out" || fail "$cr warm verdict wrong"
done
FM_DIR=${FM:-}
[ -n "$FM_DIR" ] || [ ! -d "$R/../bitcoin-core-formal-methods/models" ] || FM_DIR="$R/../bitcoin-core-formal-methods/models"
if [ -n "$FM_DIR" ] && [ "$FM_DIR" != none ] && [ -f "$FM_DIR/connectpipe/specs/CP_basic_f2c0.cfg" ] && [ -f "$FM_DIR/txdownload/specs/TxDownloadLink_cpfp_WParentIn.cfg" ]; then
  run_one cold fm_cp "$FM_DIR/connectpipe/specs" ConnectPipe CP_basic_f2c0 - - -
  run_one wseq fm_cp "$FM_DIR/connectpipe/specs" ConnectPipe CP_basic_f2c0 - - -
  compare_pair "fm-warm" cold wseq fm_cp CP_basic_f2c0
  run_one cold fm_tx "$FM_DIR/txdownload/specs" TxDownloadLink TxDownloadLink_cpfp_WParentIn - - -
  run_one wseq fm_tx "$FM_DIR/txdownload/specs" TxDownloadLink TxDownloadLink_cpfp_WParentIn - - -
  compare_pair "fm-warm" cold wseq fm_tx TxDownloadLink_cpfp_WParentIn
fi
echo "ok   daemon_seq ($NSEQ configs byte-identical, pid=$DPID)"

xargs -P 16 -L 1 bash -c 'run_one wpar "$@"' _ < "$W/cases.tsv"
[ "$(daemon_pid "$SOCK")" = "$DPID" ] && kill -0 "$DPID" 2>/dev/null || fail "daemon died or respawned during concurrent -P 16 pass"

NPAR=0
while IFS=$'\t' read -r id sp mod cfg nf lib mx; do
  compare_pair "warm-par" cold wpar "$id" "$cfg"
  NPAR=$((NPAR + 1))
done < "$W/cases.tsv"
echo "ok   daemon_par16 ($NPAR configs byte-identical, same pid=$DPID)"

kill -9 "$DPID" 2>/dev/null || true
for _ in $(seq 1 40); do
  kill -0 "$DPID" 2>/dev/null || break
  sleep 0.05
done
! kill -0 "$DPID" 2>/dev/null || fail "failed to SIGKILL daemon $DPID"
[ -e "$SOCK" ] || fail "stale socket unexpectedly missing after SIGKILL"

mkdir -p "$W/o/respawn/narrow"
rc=0
TLA_OUT="$W/o/respawn/narrow" TLAC_CACHE="$W/c" TLAC_DAEMON_IDLE=2 TLAC_BUILD_ONLY=1 "$T" "$R/tests/specs/sharp" SConstEval ce_narrow_ok >"$W/o/respawn/narrow/tlac.out" 2>&1 || rc=$?
echo "$rc" > "$W/o/respawn/narrow/rc"
DPID2=$(daemon_pid "$SOCK")
[ -n "$DPID2" ] && [ "$DPID2" != "$DPID" ] && kill -0 "$DPID2" 2>/dev/null || fail "daemon did not respawn cleanly after SIGKILL"
compare_pair "sigkill-respawn" cold respawn narrow ce_narrow_ok
echo "ok   daemon_sigkill_recovery (old=$DPID new=$DPID2)"

mkdir -p "$W/deep" "$W/c_deep"
for p in "$W"/c/classes-* "$W"/c/client-* "$W"/c/cc-*; do
  [ -e "$p" ] && ln -s "$p" "$W/c_deep/" 2>/dev/null || true
done
for d in "$W"/c/rt-*; do
  [ -d "$d" ] || continue
  b=$(basename "$d")
  mkdir -p "$W/c_deep/$b"
  for f in "$d"/*.o; do
    [ -f "$f" ] && ln -s "$f" "$W/c_deep/$b/" 2>/dev/null || true
  done
done
python3 - "$W/deep" <<'PY'
import sys, os
d = sys.argv[1]
e = "x"
for _ in range(600):
    e = f"(1 + {e})"
with open(os.path.join(d, "DeepAdd.tla"), "w") as f:
    f.write(f"---- MODULE DeepAdd ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x < 1 /\\ x' = {e}\n====\n")
with open(os.path.join(d, "DeepAdd.cfg"), "w") as f:
    f.write("INIT Init\nNEXT Next\n")
e = "x"
for i in range(1200):
    e = f"IF x = {i} THEN {i} ELSE {e}"
with open(os.path.join(d, "DeepIf.tla"), "w") as f:
    f.write(f"---- MODULE DeepIf ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x < 1 /\\ x' = {e}\n====\n")
with open(os.path.join(d, "DeepIf.cfg"), "w") as f:
    f.write("INIT Init\nNEXT Next\n")
PY
mkdir -p "$W/o/deep_cold_add" "$W/o/deep_cold_if" "$W/o/deep_r1" "$W/o/deep_r2" "$W/o/deep_r3" "$W/o/deep_late_add" "$W/o/deep_late_if"
TLA_OUT="$W/o/deep_cold_add" TLAC_CACHE="$W/c_deep" TLAC_NO_DAEMON=1 TLAC_BUILD_ONLY=1 "$T" "$W/deep" DeepAdd DeepAdd >"$W/o/deep_cold_add/sum" 2>&1 || fail "cold DeepAdd failed"
TLA_OUT="$W/o/deep_cold_if" TLAC_CACHE="$W/c_deep" TLAC_NO_DAEMON=1 TLAC_BUILD_ONLY=1 "$T" "$W/deep" DeepIf DeepIf >"$W/o/deep_cold_if/sum" 2>&1 || fail "cold DeepIf failed"
TLA_OUT="$W/o/deep_r1" TLAC_CACHE="$W/c_deep" TLAC_DAEMON_IDLE=5 TLAC_BUILD_ONLY=1 "$T" "$W/deep" DeepAdd DeepAdd >"$W/o/deep_r1/sum" 2>&1 || fail "warm req1 DeepAdd failed"
TLA_OUT="$W/o/deep_r2" TLAC_CACHE="$W/c_deep" TLAC_DAEMON_IDLE=5 TLAC_BUILD_ONLY=1 "$T" "$W/deep" DeepAdd DeepAdd >"$W/o/deep_r2/sum" 2>&1 || fail "warm req2 DeepAdd failed"
TLA_OUT="$W/o/deep_r3" TLAC_CACHE="$W/c_deep" TLAC_DAEMON_IDLE=5 TLAC_BUILD_ONLY=1 "$T" "$W/deep" DeepIf DeepIf >"$W/o/deep_r3/sum" 2>&1 || fail "warm req3 DeepIf failed"
for i in $(seq 1 20); do
  mkdir -p "$W/o/deep_w$i"
  TLA_OUT="$W/o/deep_w$i" TLAC_CACHE="$W/c_deep" TLAC_DAEMON_IDLE=5 TLAC_BUILD_ONLY=1 "$T" "$R/tests/specs/examples/transaction_commit" TwoPhase TwoPhase >/dev/null 2>&1
done
TLA_OUT="$W/o/deep_late_add" TLAC_CACHE="$W/c_deep" TLAC_DAEMON_IDLE=5 TLAC_BUILD_ONLY=1 "$T" "$W/deep" DeepAdd DeepAdd >"$W/o/deep_late_add/sum" 2>&1 || fail "warm late DeepAdd failed"
TLA_OUT="$W/o/deep_late_if" TLAC_CACHE="$W/c_deep" TLAC_DAEMON_IDLE=5 TLAC_BUILD_ONLY=1 "$T" "$W/deep" DeepIf DeepIf >"$W/o/deep_late_if/sum" 2>&1 || fail "warm late DeepIf failed"
cmp -s "$(out_dir "$W/o/deep_cold_add" DeepAdd)/model.c" "$(out_dir "$W/o/deep_r1" DeepAdd)/model.c" || fail "DeepAdd req1 model.c differs"
cmp -s "$(out_dir "$W/o/deep_cold_add" DeepAdd)/model.c" "$(out_dir "$W/o/deep_r2" DeepAdd)/model.c" || fail "DeepAdd req2 model.c differs"
cmp -s "$(out_dir "$W/o/deep_cold_add" DeepAdd)/model.c" "$(out_dir "$W/o/deep_late_add" DeepAdd)/model.c" || fail "DeepAdd late model.c differs"
cmp -s "$(out_dir "$W/o/deep_cold_if" DeepIf)/model.c" "$(out_dir "$W/o/deep_r3" DeepIf)/model.c" || fail "DeepIf early model.c differs"
cmp -s "$(out_dir "$W/o/deep_cold_if" DeepIf)/model.c" "$(out_dir "$W/o/deep_late_if" DeepIf)/model.c" || fail "DeepIf late model.c differs"
echo "ok   daemon_deep_expr (DeepAdd 600, DeepIf 1200 identical across cold/req1/req2/req25)"

cp "$R/bench/twophase/TwoPhase.tla" "$R/bench/twophase/TCommit.tla" "$R/bench/twophase/TwoPhase8.cfg" "$W/tp/"

snap_fn() {
  find "$W/c_mut/fn" -name '*.o' -print0 | xargs -0 stat -c '%i %y %n' | sort -k4 > "$1"
}

check_reuse() {
  local prev=$1 cur=$2 total_chunks=$3 label=$4
  local nprev ncur reused added
  nprev=$(wc -l < "$prev")
  ncur=$(wc -l < "$cur")
  reused=$(comm -12 <(sort "$prev") <(sort "$cur") | wc -l)
  added=$((ncur - nprev))
  [ "$reused" -eq "$nprev" ] || fail "$label modified existing cached .o files (reused=$reused of $nprev)"
  [ "$added" -gt 0 ] || fail "$label produced 0 new .o chunks"
  [ "$added" -lt "$total_chunks" ] || fail "$label recompiled all chunks (added=$added total=$total_chunks)"
  echo "ok   fncache_$label (reused=$((total_chunks - added))/$total_chunks, new=$added)"
}

mkdir -p "$W/o/tp0_c" "$W/o/tp0_s"
TLA_OUT="$W/o/tp0_c" TLAC_CACHE="$W/c_mut" TLAC_NO_DAEMON=1 "$T" "$W/tp" TwoPhase TwoPhase8 30 >"$W/o/tp0_c/sum" 2>&1 &
PT1=$!
TLA_OUT="$W/o/tp0_s" TLAC_CACHE="$W/c_mut" TLAC_NO_DAEMON=1 TLAC_NO_FNCACHE=1 "$T" "$W/tp" TwoPhase TwoPhase8 30 >"$W/o/tp0_s/sum" 2>&1 &
PT2=$!
wait "$PT1" "$PT2"
[ ! -d "$W/c_mut/fn" ] || fail "fresh new config unexpectedly populated chunk cache instead of falling back to single LTO"
diff -u <(norm_out "$(out_dir "$W/o/tp0_s" TwoPhase8)/TwoPhase8.out") <(norm_out "$(out_dir "$W/o/tp0_c" TwoPhase8)/TwoPhase8.out") >/dev/null || fail "TwoPhase8 fresh fallback vs single output differs"
grep -q "1745408 distinct states found" "$(out_dir "$W/o/tp0_c" TwoPhase8)/TwoPhase8.out" || fail "TwoPhase8 unexpected distinct state count"
echo "ok   fncache_new_config_fallback (single LTO used, no fn/ created, 1745408 states)"

cp "$W/tp/TwoPhase.tla" "$W/tp/TwoPhase.orig"
sed -i 's|  /\\ msgs \\subseteq Message|  /\\ msgs \\subseteq Message\n  /\\ tmState # "committed"|' "$W/tp/TwoPhase.tla"
mkdir -p "$W/o/tp1_s"
rc1c=0; rc1s=0
TLA_OUT="$W/o/tp0_c" TLAC_CACHE="$W/c_mut" TLAC_NO_DAEMON=1 TLAC_THREADS=1 "$T" "$W/tp" TwoPhase TwoPhase8 30 >"$W/o/tp0_c/sum1" 2>&1 &
PT1=$!
TLA_OUT="$W/o/tp1_s" TLAC_CACHE="$W/c_mut" TLAC_NO_DAEMON=1 TLAC_NO_FNCACHE=1 TLAC_THREADS=1 "$T" "$W/tp" TwoPhase TwoPhase8 30 >"$W/o/tp1_s/sum" 2>&1 &
PT2=$!
wait "$PT1" || rc1c=$?
wait "$PT2" || rc1s=$?
[ "$rc1c" = 12 ] && [ "$rc1s" = 12 ] || fail "TwoPhase8 inv-edit rc mismatch: chunk=$rc1c single=$rc1s"
TP1_BIN=$(out_dir "$W/o/tp0_c" TwoPhase8)/model
nm "$TP1_BIN" | grep -E ' T tl_nb_' >/dev/null || fail "TwoPhase8 repeat-build binary missing outlined tl_nb_* symbol"
diff -u <(norm_out "$(out_dir "$W/o/tp1_s" TwoPhase8)/TwoPhase8.out") <(norm_out "$(out_dir "$W/o/tp0_c" TwoPhase8)/TwoPhase8.out") >/dev/null || fail "TwoPhase8 inv-edit chunk vs single differs"
grep -q "Invariant TPTypeOK is violated" "$(out_dir "$W/o/tp0_c" TwoPhase8)/TwoPhase8.out" || fail "TwoPhase8 inv-edit missing violation"
snap_fn "$W/snap0"
N0=$(wc -l < "$W/snap0")
[ "$N0" -ge 8 ] || fail "TwoPhase8 repeat-build produced too few chunks ($N0)"
echo "ok   fncache_repeat_populate ($N0 chunks, tl_nb_* outlined)"

O_CORR1=$(awk 'NR==1 {print $NF}' "$W/snap0")
O_CORR2=$(awk 'NR==2 {print $NF}' "$W/snap0")
O_CORR3=$(awk 'NR==3 {print $NF}' "$W/snap0")
truncate -s 100 "$O_CORR1"
truncate -s 0 "$O_CORR2"
dd if=/dev/zero of="$O_CORR3" bs=256 count=1 2>/dev/null
mkdir -p "$W/o/tp_evict"
rc_ev=0
TLA_OUT="$W/o/tp_evict" TLAC_CACHE="$W/c_mut" TLAC_NO_DAEMON=1 TLAC_FNCACHE=1 "$T" "$W/tp" TwoPhase TwoPhase8 30 >"$W/o/tp_evict/sum" 2>&1 || rc_ev=$?
[ "$rc_ev" = 12 ] || fail "rebuild after corrupting cached .o files gave unexpected rc=$rc_ev"
for oc in "$O_CORR1" "$O_CORR2" "$O_CORR3"; do
  [ -f "$oc" ] && [ "$(stat -c '%s' "$oc")" -gt 256 ] || fail "corrupt .o was not replaced with valid object: $oc"
  head -c 4 "$oc" | grep -q $'\x7fELF' || fail "rebuilt .o does not start with ELF magic: $oc"
done
echo "ok   fncache_corrupt_eviction (0B, 100B, zeroed .o evicted and rebuilt cleanly)"
snap_fn "$W/snap0"

cp "$W/tp/TwoPhase.orig" "$W/tp/TwoPhase.tla"
sed -i '/^TMAbort ==/,/^RMPrepare/ s|  /\\ tmState = "init"|  /\\ tmState = "init" /\\ tmPrepared # RM|' "$W/tp/TwoPhase.tla"
mkdir -p "$W/o/tp2_c" "$W/o/tp2_s"
TLA_OUT="$W/o/tp2_c" TLAC_CACHE="$W/c_mut" TLAC_NO_DAEMON=1 "$T" "$W/tp" TwoPhase TwoPhase8 30 >"$W/o/tp2_c/sum" 2>&1 &
PT1=$!
TLA_OUT="$W/o/tp2_s" TLAC_CACHE="$W/c_mut" TLAC_NO_DAEMON=1 TLAC_NO_FNCACHE=1 "$T" "$W/tp" TwoPhase TwoPhase8 30 >"$W/o/tp2_s/sum" 2>&1 &
PT2=$!
wait "$PT1" "$PT2"
diff -u <(norm_out "$(out_dir "$W/o/tp2_s" TwoPhase8)/TwoPhase8.out") <(norm_out "$(out_dir "$W/o/tp2_c" TwoPhase8)/TwoPhase8.out") >/dev/null || fail "TwoPhase8 act-edit chunk vs single differs"
! grep -q "1745408 distinct states found" "$(out_dir "$W/o/tp2_c" TwoPhase8)/TwoPhase8.out" || fail "TwoPhase8 act-edit did not change state count"
snap_fn "$W/snap1"
check_reuse "$W/snap0" "$W/snap1" "$N0" "act_edit"

REAL_CC=$(command -v "$CC")
REAL_JAVA=$(command -v java)
mkdir -p "$W/vcc" "$W/vjv" "$W/c_ver" "$W/o/v1" "$W/o/v2" "$W/o/vj1" "$W/o/vj2"
cat > "$W/vcc/fakecc" <<EOF
#!/usr/bin/env bash
if [ "\$1" = "--version" ]; then echo "fakecc (Test) \${FAKE_CCV}"; exit 0; fi
exec "$REAL_CC" "\$@"
EOF
cat > "$W/vjv/java" <<EOF
#!/usr/bin/env bash
if [ "\$1" = "-version" ]; then echo "openjdk version \\"\${FAKE_JV}\\"" >&2; exit 0; fi
exec "$REAL_JAVA" "\$@"
EOF
chmod +x "$W/vcc/fakecc" "$W/vjv/java"
FAKE_CCV=1.0.0 CC="$W/vcc/fakecc" TLA_OUT="$W/o/v1" TLAC_CACHE="$W/c_ver" TLAC_NO_DAEMON=1 TLAC_FNCACHE=1 TLAC_BUILD_ONLY=1 "$T" "$SP_TP" TwoPhase TwoPhase >/dev/null 2>&1
N_FN1=$(find "$W/c_ver/fn" -name '*.o' | wc -l)
FAKE_CCV=2.0.0 CC="$W/vcc/fakecc" TLA_OUT="$W/o/v2" TLAC_CACHE="$W/c_ver" TLAC_NO_DAEMON=1 TLAC_FNCACHE=1 TLAC_BUILD_ONLY=1 "$T" "$SP_TP" TwoPhase TwoPhase >/dev/null 2>&1
N_FN2=$(find "$W/c_ver/fn" -name '*.o' | wc -l)
K_CC1=$(cut -d' ' -f1 "$(out_dir "$W/o/v1" TwoPhase)/model.key")
K_CC2=$(cut -d' ' -f1 "$(out_dir "$W/o/v2" TwoPhase)/model.key")
[ "$K_CC1" != "$K_CC2" ] || fail "model.key did not change when CC --version changed"
[ "$(ls -d "$W/c_ver"/rt-* | wc -l)" -eq 2 ] || fail "rt-* cache dir not keyed by CC --version"
[ "$(ls "$W/c_ver"/cc-* | wc -l)" -eq 2 ] || fail "cc-* helper not keyed by CC --version"
[ "$N_FN2" -eq $((N_FN1 * 2)) ] || fail "fn/*.o chunk cache not keyed by CC --version ($N_FN1 -> $N_FN2)"
FAKE_JV=21.0.1-test1 PATH="$W/vjv:$PATH" TLA_OUT="$W/o/vj1" TLAC_CACHE="$W/c_ver" TLAC_DAEMON_IDLE=15 TLAC_BUILD_ONLY=1 "$T" "$SP_TP" TwoPhase TwoPhase >/dev/null 2>&1
FAKE_JV=21.0.2-test2 PATH="$W/vjv:$PATH" TLA_OUT="$W/o/vj2" TLAC_CACHE="$W/c_ver" TLAC_DAEMON_IDLE=15 TLAC_BUILD_ONLY=1 "$T" "$SP_TP" TwoPhase TwoPhase >/dev/null 2>&1
K_JV1=$(cut -d' ' -f1 "$(out_dir "$W/o/vj1" TwoPhase)/model.key")
K_JV2=$(cut -d' ' -f1 "$(out_dir "$W/o/vj2" TwoPhase)/model.key")
[ "$K_JV1" != "$K_JV2" ] || fail "model.key did not change when java -version changed"
[ "$(ls -d "$W/c_ver"/classes-* | wc -l)" -ge 3 ] || fail "classes-* cache dir not keyed by java -version"
[ "$(ls "$W/c_ver"/d-*.sock | wc -l)" -eq 2 ] || fail "daemon socket not keyed by java -version"
echo "ok   cache_version_keys (CC --version and java -version isolated across rt/cc/fn/classes/daemon/model.key)"

wait "$P_NF" "$P_CT" "$P_ST" "$P_DT" "$P_FZ"
echo "ok   fncache_modes (nofast, count, stats, dump_dot, fuzz_lib)"

EXITED=0
for _ in $(seq 1 60); do
  if ! kill -0 "$DPID2" 2>/dev/null && [ ! -e "$SOCK" ]; then
    EXITED=1
    break
  fi
  sleep 0.1
done
[ "$EXITED" = 1 ] || fail "daemon $DPID2 did not auto-exit or unlink $SOCK after idle timeout"
echo "ok   daemon_idle_exit (pid=$DPID2 exited, socket unlinked)"
echo "ALL BUILD CACHE TESTS PASSED"
