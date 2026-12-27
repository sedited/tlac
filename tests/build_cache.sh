#!/usr/bin/env bash
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd)
R=$(dirname "$D")
T=$R/tlac.sh
CC=${CC:-cc}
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
out_dir() { find "$1/tlac" -type d -name "$2" | head -1; }
norm_out() { grep -v '^Finished in ' "$1"; }

mkdir -p "$W/c" "$W/c_modes" "$W/o" "$W/lib1" "$W/lib2" "$W/libspec" "$W/syn" "$W/mut" "$W/sany" "$W/miss" "$W/badcfg"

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

cat > "$W/sany/SanyStr.tla" <<'EOF'
---- MODULE SanyStr ----
EXTENDS Naturals, Sequences
CONSTANT C
VARIABLE x
Init == x = "<<"
Next == (x = "<<" /\ x' = "\\E") \/ (x = "\\E" /\ x' = C) \/ (x = C /\ x' = "<<")
Inv == x \in {"<<", "\\E", C}
====
EOF
cat > "$W/sany/SanyStr.cfg" <<'EOF'
CONSTANT C = "<<"
INIT Init
NEXT Next
INVARIANT Inv
EOF

cat > "$W/miss/Other.tla" <<'EOF'
---- MODULE Other ----
====
EOF
cat > "$W/miss/NoSuchMod.cfg" <<'EOF'
INIT Init
NEXT Next
EOF

cat > "$W/badcfg/BadCfg.tla" <<'EOF'
---- MODULE BadCfg ----
VARIABLE x
Init == x = 0
Next == x' = x
====
EOF
cat > "$W/badcfg/BadCfg.cfg" <<'EOF'
NOT_A_VALID_KEYWORD ???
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

for p in "$W"/c/classes-*; do
  [ -e "$p" ] && ln -s "$p" "$W/c_modes/" 2>/dev/null || true
done
for d in "$W"/c/rt-*; do
  [ -d "$d" ] || continue
  b=$(basename "$d")
  mkdir -p "$W/c_modes/$b"
  for f in "$d"/*.o; do
    [ -f "$f" ] && ln -s "$f" "$W/c_modes/$b/" 2>/dev/null || true
  done
done

SP_TP=$R/tests/specs/examples/transaction_commit

run_fuzz_lib() {
  local os=$W/o/mode_fuzz_single
  mkdir -p "$os"
  TLA_OUT="$os" TLAC_CACHE="$W/c_modes" TLAC_NO_DAEMON=1 TLAC_FUZZ_LIB=1 "$T" "$SP_TP" TwoPhase TwoPhase 30 >"$os/sum" 2>&1
  local ds
  ds=$(out_dir "$os" TwoPhase)
  [ -s "$ds/libtlac_model.a" ] || fail "TLAC_FUZZ_LIB missing archive"
  nm -g "$ds/libtlac_model.a" | grep -E ' [DRB] tl_spec$' >/dev/null || fail "fuzz archive missing tl_spec"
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
  "$CC" -O1 -std=gnu11 -I"$ds" "$W/fuzz_drv.c" "$ds/libtlac_model.a" -pthread -o "$W/drv_s"
  local out_s
  out_s=$("$W/drv_s")
  echo "$out_s" | grep -q '^nvars=4 inits=1 nexts=' || fail "fuzz-lib driver mismatch: '$out_s'"
}

run_fuzz_lib &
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
sany_str	$W/sany	SanyStr	SanyStr	-	-	-
bad_cfg	$W/badcfg	BadCfg	BadCfg	-	-	-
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
    SOCK=$(ls "$W"/c/d-*/s 2>/dev/null | head -1 || true)
    [ -n "$SOCK" ] && [ -S "$SOCK" ] || fail "daemon socket not created in $W/c"
    [ "$(stat -c '%a' "$(dirname "$SOCK")")" = 700 ] || fail "daemon socket dir not 0700"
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
run_one cold missing_tla "$W/miss" NoSuchMod NoSuchMod - - -
run_one wseq missing_tla "$W/miss" NoSuchMod NoSuchMod - - -
[ "$(cat "$W/o/cold/missing_tla/rc")" = 4 ] && [ "$(cat "$W/o/wseq/missing_tla/rc")" = 4 ] || fail "missing_tla unexpected rc"
grep -q "Parsing or semantic analysis failed" "$(out_dir "$W/o/wseq/missing_tla" NoSuchMod)/front.log" || fail "missing_tla missing parse error"
[ "$(daemon_pid "$SOCK")" = "$DPID" ] && kill -0 "$DPID" 2>/dev/null || fail "daemon died after missing_tla"
! cmp -s "$(out_dir "$W/o/wseq/mut1" MutSpec)/model.c" "$(out_dir "$W/o/wseq/mut2" MutSpec)/model.c" || fail "mut1 and mut2 generated identical model.c"
for cr in cfgrank_ok cfgrank_builtin; do
  mkdir -p "$W/o/cr_run/$cr"
  TLA_OUT="$W/o/cr_run/$cr" TLAC_CACHE="$W/c" TLAC_DAEMON_IDLE=10 "$T" "$R/tests/specs/sharp" SCfgRank "$cr" 30 >"$W/o/cr_run/$cr/sum" 2>&1 || fail "$cr warm run failed"
  grep -q "Model checking completed. No error has been found." "$(out_dir "$W/o/cr_run/$cr" "$cr")/$cr.out" || fail "$cr warm verdict wrong"
done
FM_DIR=${FM:-}
[ -n "$FM_DIR" ] || [ ! -d "$R/../bitcoin-core-formal-methods/models" ] || FM_DIR="$R/../bitcoin-core-formal-methods/models"
if [ -n "$FM_DIR" ] && [ "$FM_DIR" != none ] && [ -f "$FM_DIR/connectpipe/specs/basic_f2c0.cfg" ] && [ -f "$FM_DIR/txdownload/specs/cpfp_parent_core.cfg" ]; then
  run_one cold fm_cp "$FM_DIR/connectpipe/specs" ConnectPipe basic_f2c0 - - -
  run_one wseq fm_cp "$FM_DIR/connectpipe/specs" ConnectPipe basic_f2c0 - - -
  compare_pair "fm-warm" cold wseq fm_cp basic_f2c0
  run_one cold fm_tx "$FM_DIR/txdownload/specs" TxDownloadLink cpfp_parent_core - - -
  run_one wseq fm_tx "$FM_DIR/txdownload/specs" TxDownloadLink cpfp_parent_core - - -
  compare_pair "fm-warm" cold wseq fm_tx cpfp_parent_core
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

mkdir -p "$W/plib_spec"
cat > "$W/plib_spec/PLib.tla" <<'EOF'
---- MODULE PLib ----
EXTENDS Naturals, PLibMod
VARIABLE x
Init == x = 0
Next == x < PVal /\ x' = x + 1
====
EOF
cat > "$W/plib_spec/PLib.cfg" <<'EOF'
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
EOF
PIDS_PL=()
for k in $(seq 1 8); do
  mkdir -p "$W/plib_$k" "$W/o/plib_c_$k" "$W/o/plib_w_$k"
  printf '%s\n' "---- MODULE PLibMod ----" "EXTENDS Naturals" "PVal == $k" "====" > "$W/plib_$k/PLibMod.tla"
  (TLA_OUT="$W/o/plib_w_$k" TLAC_CACHE="$W/c" TLAC_DAEMON_IDLE=10 TLAC_BUILD_ONLY=1 TLA_LIBRARY="$W/plib_$k" "$T" "$W/plib_spec" PLib PLib >/dev/null 2>&1) &
  PIDS_PL+=($!)
done
for pid in "${PIDS_PL[@]}"; do wait "$pid" || fail "parallel TLA_LIBRARY build failed"; done
for k in $(seq 1 8); do
  TLA_OUT="$W/o/plib_c_$k" TLAC_CACHE="$W/c" TLAC_NO_DAEMON=1 TLAC_BUILD_ONLY=1 TLA_LIBRARY="$W/plib_$k" "$T" "$W/plib_spec" PLib PLib >/dev/null 2>&1 || fail "cold PLib $k failed"
  cmp -s "$(out_dir "$W/o/plib_c_$k" PLib)/model.c" "$(out_dir "$W/o/plib_w_$k" PLib)/model.c" || fail "parallel TLA_LIBRARY $k model.c differs"
done
[ "$(daemon_pid "$SOCK")" = "$DPID" ] && kill -0 "$DPID" 2>/dev/null || fail "daemon died during 8-way TLA_LIBRARY pass"
echo "ok   daemon_par8_tla_lib (8 concurrent distinct TLA_LIBRARY builds byte-identical, same pid=$DPID)"

mkdir -p "$W/slow" "$W/o/cancel"
python3 - "$W/slow" <<'PY'
import sys, os
d = sys.argv[1]
ops = []
calls = []
for k in range(30):
    e = "x"
    for i in range(400):
        e = f"IF x = {i} THEN {(i + k) % 7} ELSE {e}"
    ops.append(f"Op{k} == {e}")
    calls.append(f"x' = Op{k}")
with open(os.path.join(d, "SlowCancel.tla"), "w") as f:
    f.write("---- MODULE SlowCancel ----\nEXTENDS Integers\nVARIABLE x\n" + "\n".join(ops) + "\nInit == x = 0\nNext == " + " \\/ ".join(calls) + "\n====\n")
with open(os.path.join(d, "SlowCancel.cfg"), "w") as f:
    f.write("INIT Init\nNEXT Next\n")
PY
TLA_OUT="$W/o/cancel" TLAC_CACHE="$W/c" TLAC_DAEMON_IDLE=10 TLAC_BUILD_ONLY=1 "$T" "$W/slow" SlowCancel SlowCancel >"$W/o/cancel/sum" 2>&1 &
CPID=$!
sleep 0.25
kill -TERM "$CPID" 2>/dev/null || true
crc=0
wait "$CPID" || crc=$?
[ "$crc" = 143 ] || fail "SIGTERM cancel returned unexpected rc=$crc"
sleep 1.5
[ ! -f "$(out_dir "$W/o/cancel" SlowCancel)/model.c" ] || fail "cancelled daemon request still wrote model.c"
[ "$(daemon_pid "$SOCK")" = "$DPID" ] && kill -0 "$DPID" 2>/dev/null || fail "daemon died after client SIGTERM cancellation"
mkdir -p "$W/o/after_cancel"
TLA_OUT="$W/o/after_cancel" TLAC_CACHE="$W/c" TLAC_DAEMON_IDLE=10 TLAC_BUILD_ONLY=1 "$T" "$SP_TP" TwoPhase TwoPhase >/dev/null 2>&1 || fail "daemon failed on request after cancellation"
echo "ok   daemon_sigterm_cancel (abandoned build dropped, model.c not written, daemon pid=$DPID alive)"

mkdir -p "$W/c_umask" "$W/o/umask_t"
for p in "$W"/c/classes-* "$W"/c/client-*; do
  [ -e "$p" ] && ln -s "$p" "$W/c_umask/" 2>/dev/null || true
done
for d in "$W"/c/rt-*; do
  [ -d "$d" ] || continue
  b=$(basename "$d")
  mkdir -p "$W/c_umask/$b"
  for f in "$d"/*.o; do
    [ -f "$f" ] && ln -s "$f" "$W/c_umask/$b/" 2>/dev/null || true
  done
done
(umask 0022; TLA_OUT="$W/o/umask_t" TLAC_CACHE="$W/c_umask" TLAC_DAEMON_IDLE=2 TLAC_BUILD_ONLY=1 "$T" "$SP_TP" TwoPhase TwoPhase >/dev/null 2>&1)
USOCK=$(ls "$W/c_umask"/d-*/s 2>/dev/null | head -1 || true)
[ -n "$USOCK" ] && [ "$(stat -c '%a' "$(dirname "$USOCK")")" = 700 ] || fail "socket dir not 0700 under umask 0022"
echo "ok   daemon_socket_0700 (dir mode 700 under umask 0022)"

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
for p in "$W"/c/classes-* "$W"/c/client-*; do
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
for n in [600, 12000, 13000]:
    e = "x"
    for _ in range(n):
        e = f"(1 + {e})"
    nm = "DeepAdd" if n == 600 else f"DeepAdd{n}"
    with open(os.path.join(d, f"{nm}.tla"), "w") as f:
        f.write(f"---- MODULE {nm} ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x < 1 /\\ x' = {e}\n====\n")
    with open(os.path.join(d, f"{nm}.cfg"), "w") as f:
        f.write("INIT Init\nNEXT Next\n")
for n in [1200, 4000, 12000, 13000]:
    e = "x"
    for i in range(n):
        e = f"IF x = {i} THEN {i} ELSE {e}"
    nm = "DeepIf" if n == 1200 else f"DeepIf{n}"
    with open(os.path.join(d, f"{nm}.tla"), "w") as f:
        f.write(f"---- MODULE {nm} ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x < 1 /\\ x' = {e}\n====\n")
    with open(os.path.join(d, f"{nm}.cfg"), "w") as f:
        f.write("INIT Init\nNEXT Next\n")
PY
deep_run() {
  local tag=$1 mode=$2 mod=$3 exp=$4
  local od="$W/o/deep_${tag}_${mod}"
  mkdir -p "$od"
  local rc=0
  if [ "$mode" = cold ]; then
    TLA_OUT="$od" TLAC_CACHE="$W/c_deep" TLAC_NO_DAEMON=1 TLAC_BUILD_ONLY=1 "$T" "$W/deep" "$mod" "$mod" >"$od/sum" 2>&1 || rc=$?
  else
    TLA_OUT="$od" TLAC_CACHE="$W/c_deep" TLAC_DAEMON_IDLE=10 TLAC_BUILD_ONLY=1 "$T" "$W/deep" "$mod" "$mod" >"$od/sum" 2>&1 || rc=$?
  fi
  [ "$rc" = "$exp" ] || fail "deep $tag $mod rc=$rc expected $exp ($(cat "$od/sum"))"
}
deep_run cold cold DeepAdd 0
deep_run cold cold DeepIf 0
deep_run cold cold DeepIf4000 0
deep_run cold cold DeepIf12000 4
deep_run cold cold DeepIf13000 4
deep_run cold cold DeepAdd12000 4
deep_run cold cold DeepAdd13000 4
deep_run r1 warm DeepAdd 0
deep_run r2 warm DeepAdd 0
deep_run r3 warm DeepIf 0
deep_run r4 warm DeepIf4000 0
deep_run r5 warm DeepIf12000 4
deep_run r6 warm DeepIf13000 4
deep_run r7 warm DeepAdd12000 4
deep_run r8 warm DeepAdd13000 4
for i in $(seq 1 17); do
  mkdir -p "$W/o/deep_w$i"
  TLA_OUT="$W/o/deep_w$i" TLAC_CACHE="$W/c_deep" TLAC_DAEMON_IDLE=10 TLAC_BUILD_ONLY=1 "$T" "$R/tests/specs/examples/transaction_commit" TwoPhase TwoPhase >/dev/null 2>&1
done
deep_run late warm DeepAdd 0
deep_run late warm DeepIf 0
deep_run late warm DeepIf4000 0
deep_run late warm DeepIf12000 4
deep_run late warm DeepIf13000 4
deep_run late warm DeepAdd12000 4
deep_run late warm DeepAdd13000 4
for pair in "DeepAdd:r1" "DeepAdd:r2" "DeepAdd:late" "DeepIf:r3" "DeepIf:late" "DeepIf4000:r4" "DeepIf4000:late"; do
  m=${pair%%:*}; tg=${pair##*:}
  cmp -s "$(out_dir "$W/o/deep_cold_$m" "$m")/model.c" "$(out_dir "$W/o/deep_${tg}_$m" "$m")/model.c" || fail "$m $tg model.c differs"
done
for m in DeepIf12000 DeepIf13000; do
  grep -q "expression nesting too deep" "$W/o/deep_cold_$m/sum" || fail "cold $m missing nesting refusal"
  grep -q "expression nesting too deep" "$W/o/deep_late_$m/sum" || fail "warm $m missing nesting refusal"
done
echo "ok   daemon_deep_expr (600, 1200, 4000, 12000, 13000 deterministic across cold/early/req25)"

mkdir -p "$W/c_gc" "$W/o/gc1"
for p in "$W"/c/classes-*; do
  [ -e "$p" ] && ln -s "$p" "$W/c_gc/" 2>/dev/null || true
done
for d in "$W"/c/rt-*; do
  [ -d "$d" ] || continue
  b=$(basename "$d")
  mkdir -p "$W/c_gc/$b"
  for f in "$d"/*.o; do
    [ -f "$f" ] && ln -s "$f" "$W/c_gc/$b/" 2>/dev/null || true
  done
done
for k in 1 2 3 4 5 6 7 8; do
  touch "$W/c_gc/client-000000000000000$k"
  touch -d "$((10 + k)) minutes ago" "$W/c_gc/client-000000000000000$k"
done
touch "$W/c_gc/client-0000000000000009"
TLA_OUT="$W/o/gc1" TLAC_CACHE="$W/c_gc" TLAC_DAEMON_IDLE=2 TLAC_CACHE_GRACE_SEC=300 TLAC_BUILD_ONLY=1 "$T" "$SP_TP" TwoPhase TwoPhase >/dev/null 2>&1 || fail "gc_cache build failed"
[ -e "$W/c_gc/client-0000000000000009" ] || fail "fresh client-* entry within grace window was deleted"
[ "$(ls "$W/c_gc"/client-* | wc -l)" -le 6 ] || fail "old client-* entries were not pruned (count=$(ls "$W/c_gc"/client-* | wc -l))"
echo "ok   cache_eviction (old client-* pruned to $(ls "$W/c_gc"/client-* | wc -l))"

REAL_CC=$(command -v "$CC")
REAL_JAVA=$(command -v java)
mkdir -p "$W/vcc" "$W/vjv" "$W/c_ver" "$W/o/v1" "$W/o/v2" "$W/o/vj1" "$W/o/vj2" "$W/o/vj1_jto" "$W/o/vj2_jto"
cat > "$W/vcc/fakecc" <<EOF
#!/usr/bin/env bash
if [ "\$1" = "--version" ]; then echo "fakecc (Test) \${FAKE_CCV}"; exit 0; fi
exec "$REAL_CC" "\$@"
EOF
cat > "$W/vjv/java" <<EOF
#!/usr/bin/env bash
if [ "\$1" = "-version" ]; then
  [ -n "\${JAVA_TOOL_OPTIONS:-}" ] && echo "Picked up JAVA_TOOL_OPTIONS: \${JAVA_TOOL_OPTIONS}" >&2
  echo "openjdk version \\"\${FAKE_JV}\\"" >&2
  exit 0
fi
exec "$REAL_JAVA" "\$@"
EOF
chmod +x "$W/vcc/fakecc" "$W/vjv/java"
FAKE_CCV=1.0.0 CC="$W/vcc/fakecc" TLA_OUT="$W/o/v1" TLAC_CACHE="$W/c_ver" TLAC_NO_DAEMON=1 TLAC_BUILD_ONLY=1 "$T" "$SP_TP" TwoPhase TwoPhase >/dev/null 2>&1
FAKE_CCV=2.0.0 CC="$W/vcc/fakecc" TLA_OUT="$W/o/v2" TLAC_CACHE="$W/c_ver" TLAC_NO_DAEMON=1 TLAC_BUILD_ONLY=1 "$T" "$SP_TP" TwoPhase TwoPhase >/dev/null 2>&1
K_CC1=$(cut -d' ' -f1 "$(out_dir "$W/o/v1" TwoPhase)/model.key")
K_CC2=$(cut -d' ' -f1 "$(out_dir "$W/o/v2" TwoPhase)/model.key")
[ "$K_CC1" != "$K_CC2" ] || fail "model.key did not change when CC --version changed"
[ "$(ls -d "$W/c_ver"/rt-* | wc -l)" -eq 2 ] || fail "rt-* cache dir not keyed by CC --version"
FAKE_JV=21.0.1-test1 PATH="$W/vjv:$PATH" TLA_OUT="$W/o/vj1" TLAC_CACHE="$W/c_ver" TLAC_DAEMON_IDLE=15 TLAC_BUILD_ONLY=1 "$T" "$SP_TP" TwoPhase TwoPhase >/dev/null 2>&1
FAKE_JV=21.0.1-test1 JAVA_TOOL_OPTIONS="-Dtlac.test.opt=1" PATH="$W/vjv:$PATH" TLA_OUT="$W/o/vj1_jto" TLAC_CACHE="$W/c_ver" TLAC_DAEMON_IDLE=15 TLAC_BUILD_ONLY=1 "$T" "$SP_TP" TwoPhase TwoPhase >/dev/null 2>&1
FAKE_JV=21.0.2-test2 JAVA_TOOL_OPTIONS="-Dtlac.test.opt=1" PATH="$W/vjv:$PATH" TLA_OUT="$W/o/vj2" TLAC_CACHE="$W/c_ver" TLAC_DAEMON_IDLE=15 TLAC_BUILD_ONLY=1 "$T" "$SP_TP" TwoPhase TwoPhase >/dev/null 2>&1
K_JV1=$(cut -d' ' -f1 "$(out_dir "$W/o/vj1" TwoPhase)/model.key")
K_JV1_JTO=$(cut -d' ' -f1 "$(out_dir "$W/o/vj1_jto" TwoPhase)/model.key")
K_JV2=$(cut -d' ' -f1 "$(out_dir "$W/o/vj2" TwoPhase)/model.key")
[ "$K_JV1" = "$K_JV1_JTO" ] || fail "JAVA_TOOL_OPTIONS polluted JV cache key ($K_JV1 vs $K_JV1_JTO)"
[ "$K_JV1" != "$K_JV2" ] || fail "model.key did not change when java -version changed under JAVA_TOOL_OPTIONS"
[ "$(ls -d "$W/c_ver"/classes-* | wc -l)" -ge 3 ] || fail "classes-* cache dir not keyed by java -version"
[ "$(ls "$W/c_ver"/d-*/s | wc -l)" -eq 2 ] || fail "daemon socket not keyed by java -version"
echo "ok   cache_version_keys (CC --version, java -version, and JAVA_TOOL_OPTIONS immunity verified)"

seed_cache() {
  local dst=$1 p d b f
  mkdir -p "$dst"
  for p in "$W"/c/classes-* "$W"/c/client-*; do
    [ -e "$p" ] && ln -s "$p" "$dst/" 2>/dev/null || true
  done
  for d in "$W"/c/rt-*; do
    [ -d "$d" ] || continue
    b=$(basename "$d")
    mkdir -p "$dst/$b"
    for f in "$d"/*.o; do
      [ -f "$f" ] && ln -s "$f" "$dst/$b/" 2>/dev/null || true
    done
  done
}

cat > "$W/vcc/countcc" <<EOF
#!/usr/bin/env bash
if [ "\$1" = "--version" ] || [ "\$*" = "-march=x86-64-v4 -x c - -c -o /dev/null" ] || [ "\$*" = "-march=x86-64-v3 -x c - -c -o /dev/null" ]; then exec "$REAL_CC" "\$@"; fi
if [ -n "\${COUNTCC_FAIL:-}" ]; then echo "unexpected CC call: \$*" >&2; exit 99; fi
[ -n "\${COUNTCC_LOG:-}" ] && echo "\$*" >> "\$COUNTCC_LOG"
exec "$REAL_CC" "\$@"
EOF
chmod +x "$W/vcc/countcc"

mkdir -p "$W/bin_mut" "$W/bin_mut_copy" "$W/o/bin_var" "$W/o/bin_var_copy" "$W/o/bin_nocache"
seed_cache "$W/c_bin"
seed_cache "$W/c_nocache"
write_bin_a() {
cat > "$1/BinMut.tla" <<'EOF'
---- MODULE BinMut ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == x <= 3
====
EOF
cat > "$1/BinMut.cfg" <<'EOF'
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
EOF
}
write_bin_b() {
cat > "$1/BinMut.tla" <<'EOF'
---- MODULE BinMut ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 5 /\ x' = x + 1
Inv == x <= 5
====
EOF
}

write_bin_a "$W/bin_mut"
: > "$W/bin_cc.log"
CC="$W/vcc/countcc" COUNTCC_LOG="$W/bin_cc.log" TLA_OUT="$W/o/bin_var" TLAC_CACHE="$W/c_bin" TLAC_DAEMON_IDLE=10 "$T" "$W/bin_mut" BinMut BinMut 30 >"$W/o/bin_var/sum_a1" 2>&1 || fail "bin variant A initial run failed"
BIN_DS=$(out_dir "$W/o/bin_var" BinMut)
grep -q "Model checking completed. No error has been found." "$BIN_DS/BinMut.out" || fail "bin variant A verdict wrong"
grep -q "4 distinct states found" "$BIN_DS/BinMut.out" || fail "bin variant A state count wrong"
norm_out "$BIN_DS/BinMut.out" > "$W/o/bin_var/a1.norm"
[ "$(ls "$W/c_bin"/bin-* 2>/dev/null | wc -l)" -eq 1 ] || fail "expected 1 bin-* entry after variant A"
[ -s "$W/bin_cc.log" ] || fail "expected CC to run on variant A miss"

write_bin_b "$W/bin_mut"
CC="$W/vcc/countcc" COUNTCC_LOG="$W/bin_cc.log" TLA_OUT="$W/o/bin_var" TLAC_CACHE="$W/c_bin" TLAC_DAEMON_IDLE=10 "$T" "$W/bin_mut" BinMut BinMut 30 >"$W/o/bin_var/sum_b" 2>&1 || fail "bin variant B run failed"
grep -q "6 distinct states found" "$BIN_DS/BinMut.out" || fail "bin variant B state count wrong"
[ "$(ls "$W/c_bin"/bin-* 2>/dev/null | wc -l)" -eq 2 ] || fail "expected 2 bin-* entries after variant B"

write_bin_a "$W/bin_mut"
CC="$W/vcc/countcc" COUNTCC_FAIL=1 TLA_OUT="$W/o/bin_var" TLAC_CACHE="$W/c_bin" TLAC_DAEMON_IDLE=10 "$T" "$W/bin_mut" BinMut BinMut 30 >"$W/o/bin_var/sum_a2" 2>&1 || fail "bin variant A cache hit failed or invoked CC ($(cat "$W/o/bin_var/sum_a2"))"
norm_out "$BIN_DS/BinMut.out" > "$W/o/bin_var/a2.norm"
cmp -s "$W/o/bin_var/a1.norm" "$W/o/bin_var/a2.norm" || fail "bin variant A output differed on cache hit"
SN1=$(sed -n '7p' "$BIN_DS/model.replay")
[ -d "$SN1" ] && cmp -s "$SN1/BinMut.tla" "$W/bin_mut/BinMut.tla" && cmp -s "$SN1/BinMut.cfg" "$W/bin_mut/BinMut.cfg" || fail "bin variant A .replay snapshot wrong ($SN1)"

write_bin_a "$W/bin_mut_copy"
CC="$W/vcc/countcc" COUNTCC_FAIL=1 TLA_OUT="$W/o/bin_var_copy" TLAC_CACHE="$W/c_bin" TLAC_DAEMON_IDLE=10 "$T" "$W/bin_mut_copy" BinMut BinMut 30 >"$W/o/bin_var_copy/sum" 2>&1 || fail "bin cross-dir cache hit failed or invoked CC"
BIN_DS2=$(out_dir "$W/o/bin_var_copy" BinMut)
SN2=$(sed -n '7p' "$BIN_DS2/model.replay")
[ -d "$SN2" ] && cmp -s "$SN2/BinMut.tla" "$W/bin_mut_copy/BinMut.tla" && cmp -s "$SN2/BinMut.cfg" "$W/bin_mut_copy/BinMut.cfg" || fail "cross-dir bin hit .replay snapshot wrong ($SN2)"

: > "$W/nocache_cc.log"
CC="$W/vcc/countcc" COUNTCC_LOG="$W/nocache_cc.log" TLA_OUT="$W/o/bin_nocache" TLAC_CACHE="$W/c_nocache" TLAC_NO_CACHE=1 TLAC_NO_DAEMON=1 TLAC_BUILD_ONLY=1 "$T" "$W/bin_mut" BinMut BinMut >/dev/null 2>&1 || fail "TLAC_NO_CACHE build failed"
[ "$(ls "$W/c_nocache"/bin-* 2>/dev/null | wc -l)" -eq 0 ] || fail "TLAC_NO_CACHE=1 created bin-* cache entry"
: > "$W/nocache_cc.log"
CC="$W/vcc/countcc" COUNTCC_LOG="$W/nocache_cc.log" TLA_OUT="$W/o/bin_var" TLAC_CACHE="$W/c_bin" TLAC_NO_CACHE=1 TLAC_NO_DAEMON=1 TLAC_BUILD_ONLY=1 "$T" "$W/bin_mut" BinMut BinMut >/dev/null 2>&1 || fail "TLAC_NO_CACHE rebuild failed"
[ -s "$W/nocache_cc.log" ] || fail "TLAC_NO_CACHE=1 did not bypass cached binary"
echo "ok   bin_cache_variant_switch (A->B->A cache hit with 0 CC calls, fresh .replay, TLAC_NO_CACHE verified)"

seed_cache "$W/c_gc_bin"
mkdir -p "$W/o/gc_bin1" "$W/o/gc_bin2"
for k in 1 2 3 4 5 6; do
  printf 'x' > "$W/c_gc_bin/bin-000000000000000000000000000000000000000000000000000000000000000$k"
  touch -d "$((10 + k)) minutes ago" "$W/c_gc_bin/bin-000000000000000000000000000000000000000000000000000000000000000$k"
done
printf 'x' > "$W/c_gc_bin/bin-0000000000000000000000000000000000000000000000000000000000000007"
TLA_OUT="$W/o/gc_bin1" TLAC_CACHE="$W/c_gc_bin" TLAC_CACHE_MAX_BIN=4 TLAC_CACHE_GRACE_SEC=300 TLAC_NO_DAEMON=1 TLAC_BUILD_ONLY=1 "$T" "$SP_TP" TwoPhase TwoPhase >/dev/null 2>&1 || fail "bin gc_cache build failed"
[ -e "$W/c_gc_bin/bin-0000000000000000000000000000000000000000000000000000000000000007" ] || fail "fresh bin-* entry within grace window was deleted"
[ "$(ls "$W/c_gc_bin"/bin-* | wc -l)" -le 4 ] || fail "old bin-* entries were not pruned (count=$(ls "$W/c_gc_bin"/bin-* | wc -l))"
for k in 1 2 3 4 5; do
  printf 'x' > "$W/c_gc_bin/bin-fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff$k"
done
TLA_OUT="$W/o/gc_bin2" TLAC_CACHE="$W/c_gc_bin" TLAC_CACHE_MAX_BIN=2 TLAC_CACHE_GRACE_SEC=300 TLAC_NO_DAEMON=1 TLAC_BUILD_ONLY=1 "$T" "$W/bin_mut" BinMut BinMut >/dev/null 2>&1 || fail "bin gc_cache grace build failed"
for k in 1 2 3 4 5; do
  [ -e "$W/c_gc_bin/bin-fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff$k" ] || fail "grace-protected fresh bin-* $k was deleted"
done
echo "ok   bin_cache_eviction (old bin-* pruned to cap, fresh entries protected by grace window)"

seed_cache "$W/c_bkey"
mkdir -p "$W/o/bk1" "$W/o/bk2" "$W/o/bk3" "$W/o/bk4" "$W/o/bk5" "$W/o/bk_ck1" "$W/o/bk_ck2"
TLA_OUT="$W/o/bk1" TLAC_CACHE="$W/c_bkey" TLAC_NO_DAEMON=1 TLAC_BUILD_ONLY=1 "$T" "$SP_TP" TwoPhase TwoPhase >/dev/null 2>&1 || fail "bk baseline failed"
[ "$(ls "$W/c_bkey"/bin-* | wc -l)" -eq 1 ] || fail "bk baseline expected 1 bin"
TLA_OUT="$W/o/bk2" TLAC_CACHE="$W/c_bkey" TLAC_DISK="$W/dsk_flag" TLAC_NO_DAEMON=1 TLAC_BUILD_ONLY=1 "$T" "$SP_TP" TwoPhase TwoPhase >/dev/null 2>&1 || fail "bk TLAC_DISK failed"
[ "$(ls "$W/c_bkey"/bin-* | wc -l)" -eq 2 ] || fail "TLAC_DISK did not change BK"
TLA_OUT="$W/o/bk3" TLAC_CACHE="$W/c_bkey" TLAC_NOFAST=1 TLAC_NO_DAEMON=1 TLAC_BUILD_ONLY=1 "$T" "$SP_TP" TwoPhase TwoPhase >/dev/null 2>&1 || fail "bk TLAC_NOFAST failed"
[ "$(ls "$W/c_bkey"/bin-* | wc -l)" -eq 3 ] || fail "TLAC_NOFAST did not change BK"
TLA_OUT="$W/o/bk4" TLAC_CACHE="$W/c_bkey" TLAC_ASSERT_LAZY=1 TLAC_NO_DAEMON=1 TLAC_BUILD_ONLY=1 "$T" "$SP_TP" TwoPhase TwoPhase >/dev/null 2>&1 || fail "bk TLAC_ASSERT_LAZY failed"
[ "$(ls "$W/c_bkey"/bin-* | wc -l)" -eq 4 ] || fail "TLAC_ASSERT_LAZY did not change BK"
FAKE_JV=21.0.9-bintest PATH="$W/vjv:$PATH" TLA_OUT="$W/o/bk5" TLAC_CACHE="$W/c_bkey" TLAC_NO_DAEMON=1 TLAC_BUILD_ONLY=1 "$T" "$SP_TP" TwoPhase TwoPhase >/dev/null 2>&1 || fail "bk classes hash failed"
[ "$(ls "$W/c_bkey"/bin-* | wc -l)" -eq 5 ] || fail "classes dir hash did not change BK"

mkdir -p "$W/c_bkey_ck"
for p in "$W"/c/classes-*; do
  [ -d "$p" ] && cp -rL "$p" "$W/c_bkey_ck/"
done
for d in "$W"/c/rt-*; do
  [ -d "$d" ] || continue
  b=$(basename "$d")
  mkdir -p "$W/c_bkey_ck/$b"
  for f in "$d"/*.o; do
    [ -f "$f" ] && ln -s "$f" "$W/c_bkey_ck/$b/" 2>/dev/null || true
  done
done
TLA_OUT="$W/o/bk_ck1" TLAC_CACHE="$W/c_bkey_ck" TLAC_NO_DAEMON=1 TLAC_BUILD_ONLY=1 "$T" "$SP_TP" TwoPhase TwoPhase >/dev/null 2>&1 || fail "bk cls.key 1 failed"
[ "$(ls "$W/c_bkey_ck"/bin-* | wc -l)" -eq 1 ] || fail "bk cls.key 1 expected 1 bin"
RCP_CK=$(sed -n '6p' "$(out_dir "$W/o/bk_ck1" TwoPhase)/model.replay")
CKF="${RCP_CK##*:}/cls.key"
printf '0000000000000000\n' > "$CKF"
TLA_OUT="$W/o/bk_ck2" TLAC_CACHE="$W/c_bkey_ck" TLAC_NO_DAEMON=1 TLAC_BUILD_ONLY=1 "$T" "$SP_TP" TwoPhase TwoPhase >/dev/null 2>&1 || fail "bk cls.key 2 failed"
[ "$(ls "$W/c_bkey_ck"/bin-* | wc -l)" -eq 2 ] || fail "cls.key change did not change BK"
echo "ok   bin_cache_keys (TLAC_DISK, TLAC_NOFAST, TLAC_ASSERT_LAZY, classes dir, cls.key all distinct)"

mkdir -p "$W/snap_spec" "$W/o/snap" "$W/c_snap"
seed_cache "$W/c_snap"
cat > "$W/snap_spec/SnapErr.tla" <<'EOF'
---- MODULE SnapErr ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = x
Inv == (1 \div x) = 1
====
EOF
cat > "$W/snap_spec/SnapErr.cfg" <<'EOF'
INIT Init
NEXT Next
INVARIANT Inv
EOF
TLA_OUT="$W/o/snap" TLAC_CACHE="$W/c_snap" TLAC_DAEMON_IDLE=10 TLAC_BUILD_ONLY=1 "$T" "$W/snap_spec" SnapErr SnapErr >/dev/null 2>&1 || fail "snap build failed"
SNAP_DS=$(out_dir "$W/o/snap" SnapErr)
SNAP_D=$(sed -n '7p' "$SNAP_DS/model.replay")
[ -d "$SNAP_D" ] && [ "$SNAP_D" != "$W/snap_spec" ] || fail "replay did not point to snapshot dir ($SNAP_D)"
cat > "$W/snap_spec/SnapErr.tla" <<'EOF'
---- MODULE SnapErr ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = x
Inv == x = 0
====
EOF
cat > "$W/snap_spec/SnapErr.cfg" <<'EOF'
INIT Init
NEXT Next
EOF
RC=0
"$SNAP_DS/model" > "$W/o/snap/run_tlc.out" 2>&1 || RC=$?
[ "$RC" = 75 ] || fail "post-edit replay expected exit 75, got $RC: $(head -5 "$W/o/snap/run_tlc.out")"
grep -qF 'Error: The second argument of \div is 0.' "$W/o/snap/run_tlc.out" || fail "post-edit replay lost TLC error text: $(head -5 "$W/o/snap/run_tlc.out")"
RC=0
TLAC_NO_REPLAY=1 "$SNAP_DS/model" > "$W/o/snap/run_nr.out" 2>&1 || RC=$?
[ "$RC" = 75 ] || fail "no-replay expected exit 75, got $RC"
grep -qF 'Error: div by 0 (replay unavailable)' "$W/o/snap/run_nr.out" || fail "no-replay message wrong: $(head -5 "$W/o/snap/run_nr.out")"
cat > "$W/slow_client" <<'EOF'
#!/usr/bin/env bash
sleep 5
EOF
chmod +x "$W/slow_client"
cp "$SNAP_DS/model.replay" "$W/o/snap/model.replay.orig"
{ printf '%s\n' "$W/slow_client"; tail -n +2 "$W/o/snap/model.replay.orig"; } > "$SNAP_DS/model.replay"
RC=0
TLAC_REPLAY_TIMEOUT_MS=50 "$SNAP_DS/model" > "$W/o/snap/run_to.out" 2>&1 || RC=$?
mv "$W/o/snap/model.replay.orig" "$SNAP_DS/model.replay"
[ "$RC" = 75 ] || fail "timeout replay expected exit 75, got $RC"
grep -qF 'Error: div by 0 (replay timed out)' "$W/o/snap/run_to.out" || fail "timeout replay message wrong: $(head -5 "$W/o/snap/run_to.out")"
rm -rf "$SNAP_D"
RC=0
TLA_OUT="$W/o/snap" TLAC_CACHE="$W/c_snap" TLAC_DAEMON_IDLE=10 "$T" "$W/snap_spec" SnapErr SnapErr 30 > "$W/o/snap/rebuilt.out" 2>&1 || RC=$?
[ "$RC" = 0 ] || fail "evicted snapshot did not rebuild cleanly (rc=$RC)"
echo "ok   replay_snapshot_and_error_forms (post-edit snapshot replay, unavailable, timed out, evicted rebuild)"

mkdir -p "$W/snaplib_spec" "$W/o/snaplib" "$W/o/snaplib_nc" "$W/c_snaplib" "$W/c_snaplib_nc"
seed_cache "$W/c_snaplib"
seed_cache "$W/c_snaplib_nc"
cp "$W/libspec/LibM.tla" "$W/libspec/LibM.cfg" "$W/snaplib_spec/"
TLA_OUT="$W/o/snaplib" TLAC_CACHE="$W/c_snaplib" TLA_LIBRARY="$W/lib1:$W/lib2" TLAC_NO_DAEMON=1 TLAC_BUILD_ONLY=1 "$T" "$W/snaplib_spec" LibM LibM >/dev/null 2>&1 || fail "snaplib build 1 failed"
SL_DS=$(out_dir "$W/o/snaplib" LibM)
SL_L1=$(sed -n '10p' "$SL_DS/model.replay")
[ "$(ls -d "$W/c_snaplib"/snaplib-* 2>/dev/null | wc -l)" -eq 2 ] || fail "expected 2 snaplib-* entries"
SL_FIRST=${SL_L1%%:*}
[ -d "$SL_FIRST" ] && [ -f "$SL_FIRST/LibA.tla" ] || fail "snaplib dir missing LibA.tla ($SL_L1)"
sed -i 's/x <= 6/x <= 7/' "$W/snaplib_spec/LibM.tla"
TLA_OUT="$W/o/snaplib" TLAC_CACHE="$W/c_snaplib" TLA_LIBRARY="$W/lib1:$W/lib2" TLAC_NO_DAEMON=1 TLAC_BUILD_ONLY=1 "$T" "$W/snaplib_spec" LibM LibM >/dev/null 2>&1 || fail "snaplib build 2 failed"
SL_L2=$(sed -n '10p' "$SL_DS/model.replay")
[ "$SL_L1" = "$SL_L2" ] || fail "snaplib paths changed on spec edit ($SL_L1 vs $SL_L2)"
[ "$(ls -d "$W/c_snaplib"/snaplib-* 2>/dev/null | wc -l)" -eq 2 ] || fail "expected snaplib-* reuse on spec edit"
rm -rf "$SL_FIRST"
TLA_OUT="$W/o/snaplib" TLAC_CACHE="$W/c_snaplib" TLA_LIBRARY="$W/lib1:$W/lib2" TLAC_NO_DAEMON=1 TLAC_BUILD_ONLY=1 "$T" "$W/snaplib_spec" LibM LibM >/dev/null 2>&1 || fail "snaplib evicted rebuild failed"
[ -d "$SL_FIRST" ] && [ -f "$SL_FIRST/LibA.tla" ] || fail "evicted snaplib dir was not recreated ($SL_FIRST)"
for k in 1 2 3 4 5; do
  mkdir -p "$W/c_snaplib/snaplib-0000000000000000000000000000000$k"
  touch -d "$((10 + k)) minutes ago" "$W/c_snaplib/snaplib-0000000000000000000000000000000$k"
done
sed -i 's/x <= 7/x <= 8/' "$W/snaplib_spec/LibM.tla"
TLA_OUT="$W/o/snaplib" TLAC_CACHE="$W/c_snaplib" TLAC_CACHE_MAX_BIN=3 TLAC_CACHE_GRACE_SEC=300 TLA_LIBRARY="$W/lib1:$W/lib2" TLAC_NO_DAEMON=1 TLAC_BUILD_ONLY=1 "$T" "$W/snaplib_spec" LibM LibM >/dev/null 2>&1 || fail "snaplib gc build failed"
[ "$(ls -d "$W/c_snaplib"/snaplib-* 2>/dev/null | wc -l)" -le 3 ] || fail "old snaplib-* entries not pruned"
[ -d "$SL_FIRST" ] || fail "active snaplib-* entry was evicted"
TLA_OUT="$W/o/snaplib_nc" TLAC_CACHE="$W/c_snaplib_nc" TLA_LIBRARY="$W/lib1:$W/lib2" TLAC_NO_CACHE=1 TLAC_NO_DAEMON=1 TLAC_BUILD_ONLY=1 "$T" "$W/snaplib_spec" LibM LibM >/dev/null 2>&1 || fail "snaplib TLAC_NO_CACHE build failed"
SL_NC_DS=$(out_dir "$W/o/snaplib_nc" LibM)
SL_NC_L=$(sed -n '10p' "$SL_NC_DS/model.replay")
[ "$(ls -d "$W/c_snaplib_nc"/snaplib-* 2>/dev/null | wc -l)" -eq 0 ] || fail "TLAC_NO_CACHE created snaplib-* in cache"
[ "$SL_NC_L" = "$SL_NC_DS/snap/lib-0:$SL_NC_DS/snap/lib-1" ] && [ -f "$SL_NC_DS/snap/lib-0/LibA.tla" ] && [ -f "$SL_NC_DS/snap/lib-1/LibB.tla" ] || fail "TLAC_NO_CACHE snap lib layout wrong ($SL_NC_L)"
echo "ok   snaplib_cache_reuse_eviction_nocache (reuse, eviction rebuild, gc_cache, TLAC_NO_CACHE verified)"

mkdir -p "$W/run_only_spec" "$W/o/run_only" "$W/o/run_only_fb" "$W/c_run_only"
seed_cache "$W/c_run_only"
cat > "$W/run_only_spec/RunOnly.tla" <<'EOF'
---- MODULE RunOnly ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 4 /\ x' = x + 1
InvPass == x <= 4
InvFail == x < 3
====
EOF
cat > "$W/run_only_spec/RunPass.cfg" <<'EOF'
INIT Init
NEXT Next
INVARIANT InvPass
CHECK_DEADLOCK FALSE
EOF
cat > "$W/run_only_spec/RunFail.cfg" <<'EOF'
INIT Init
NEXT Next
INVARIANT InvFail
CHECK_DEADLOCK FALSE
EOF
norm_sum() { sed -E 's/search [0-9.]+s$/search Xs/'; }

TLA_OUT="$W/o/run_only" TLAC_CACHE="$W/c_run_only" TLAC_NO_DAEMON=1 TLAC_BUILD_ONLY=1 "$T" "$W/run_only_spec" RunOnly RunPass >/dev/null 2>&1 || fail "run_only pass build failed"
RO_PASS_DS=$(out_dir "$W/o/run_only" RunPass)
RC_PN=0
SUM_PN=$(TLA_OUT="$W/o/run_only" TLAC_CACHE="$W/c_run_only" TLAC_NO_DAEMON=1 "$T" "$W/run_only_spec" RunOnly RunPass 30) || RC_PN=$?
[ "$RC_PN" = 0 ] || fail "run_only pass normal run expected rc=0, got $RC_PN ($SUM_PN)"
norm_out "$RO_PASS_DS/RunPass.out" > "$W/o/run_only/pass_norm.out"
RC_PR=0
SUM_PR=$(CC="$W/vcc/countcc" COUNTCC_FAIL=1 TLA2TOOLS="/nonexistent/tla2tools.jar" TLA_OUT="$W/o/run_only" TLAC_CACHE="$W/c_run_only" TLAC_RUN_ONLY=1 "$T" "$W/run_only_spec" RunOnly RunPass 30) || RC_PR=$?
[ "$RC_PR" = "$RC_PN" ] || fail "run_only pass exit code mismatch: norm=$RC_PN fast=$RC_PR ($SUM_PR)"
[ "$(printf '%s\n' "$SUM_PN" | norm_sum)" = "$(printf '%s\n' "$SUM_PR" | norm_sum)" ] || fail "run_only pass summary mismatch: norm=[$SUM_PN] fast=[$SUM_PR]"
norm_out "$RO_PASS_DS/RunPass.out" > "$W/o/run_only/pass_fast.out"
cmp -s "$W/o/run_only/pass_norm.out" "$W/o/run_only/pass_fast.out" || fail "run_only pass .out differed"

TLA_OUT="$W/o/run_only" TLAC_CACHE="$W/c_run_only" TLAC_NO_DAEMON=1 TLAC_BUILD_ONLY=1 "$T" "$W/run_only_spec" RunOnly RunFail >/dev/null 2>&1 || fail "run_only fail build failed"
RO_FAIL_DS=$(out_dir "$W/o/run_only" RunFail)
RC_FN=0
SUM_FN=$(TLA_OUT="$W/o/run_only" TLAC_CACHE="$W/c_run_only" TLAC_NO_DAEMON=1 "$T" "$W/run_only_spec" RunOnly RunFail 30) || RC_FN=$?
[ "$RC_FN" -ne 0 ] || fail "run_only fail normal run expected non-zero rc ($SUM_FN)"
printf '%s\n' "$SUM_FN" | grep -q "Invariant InvFail is violated" || fail "run_only fail normal verdict wrong ($SUM_FN)"
norm_out "$RO_FAIL_DS/RunFail.out" > "$W/o/run_only/fail_norm.out"
RC_FR=0
SUM_FR=$(CC="$W/vcc/countcc" COUNTCC_FAIL=1 TLA2TOOLS="/nonexistent/tla2tools.jar" TLA_OUT="$W/o/run_only" TLAC_CACHE="$W/c_run_only" TLAC_RUN_ONLY=1 "$T" "$W/run_only_spec" RunOnly RunFail 30) || RC_FR=$?
[ "$RC_FR" = "$RC_FN" ] || fail "run_only fail exit code mismatch: norm=$RC_FN fast=$RC_FR ($SUM_FR)"
[ "$(printf '%s\n' "$SUM_FN" | norm_sum)" = "$(printf '%s\n' "$SUM_FR" | norm_sum)" ] || fail "run_only fail summary mismatch: norm=[$SUM_FN] fast=[$SUM_FR]"
norm_out "$RO_FAIL_DS/RunFail.out" > "$W/o/run_only/fail_fast.out"
cmp -s "$W/o/run_only/fail_norm.out" "$W/o/run_only/fail_fast.out" || fail "run_only fail .out differed"

RC_FB=0
SUM_FB=$(TLA_OUT="$W/o/run_only_fb" TLAC_CACHE="$W/c_run_only" TLAC_NO_DAEMON=1 TLAC_RUN_ONLY=1 "$T" "$W/run_only_spec" RunOnly RunPass 30) || RC_FB=$?
[ "$RC_FB" = 0 ] || fail "run_only fallback when model missing failed (rc=$RC_FB: $SUM_FB)"
echo "ok   run_only_fast_path (passing & failing configs match output/.out/rc without CC/JAR; missing model falls back)"

seed_cache "$W/c_skip_gc"
mkdir -p "$W/o/skip_gc1" "$W/o/skip_gc2"
for k in 1 2 3 4 5 6; do
  printf 'x' > "$W/c_skip_gc/bin-000000000000000000000000000000000000000000000000000000000000000$k"
  touch -d "$((10 + k)) minutes ago" "$W/c_skip_gc/bin-000000000000000000000000000000000000000000000000000000000000000$k"
done
TLA_OUT="$W/o/skip_gc1" TLAC_CACHE="$W/c_skip_gc" TLAC_SKIP_GC=1 TLAC_CACHE_MAX_BIN=2 TLAC_CACHE_GRACE_SEC=300 TLAC_NO_DAEMON=1 TLAC_BUILD_ONLY=1 "$T" "$SP_TP" TwoPhase TwoPhase >/dev/null 2>&1 || fail "TLAC_SKIP_GC build failed"
for k in 1 2 3 4 5 6; do
  [ -e "$W/c_skip_gc/bin-000000000000000000000000000000000000000000000000000000000000000$k" ] || fail "TLAC_SKIP_GC=1 evicted old bin-* $k"
done
TLA_OUT="$W/o/skip_gc2" TLAC_CACHE="$W/c_skip_gc" TLAC_CACHE_MAX_BIN=2 TLAC_CACHE_GRACE_SEC=300 TLAC_NO_DAEMON=1 TLAC_BUILD_ONLY=1 "$T" "$W/bin_mut" BinMut BinMut >/dev/null 2>&1 || fail "non-skip gc build failed"
[ "$(ls "$W/c_skip_gc"/bin-* | wc -l)" -le 2 ] || fail "gc_cache without TLAC_SKIP_GC did not prune old bin-* entries (count=$(ls "$W/c_skip_gc"/bin-* | wc -l))"
echo "ok   skip_gc (TLAC_SKIP_GC=1 preserves old cache entries; unset prunes normally)"

wait "$P_FZ"
echo "ok   fuzz_lib"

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
