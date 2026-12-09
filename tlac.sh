#!/bin/bash
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
MODEL=$1; M=$2; C=$3; CAP=${4:-300}
JAR=${TLA2TOOLS:-$ROOT/tools/tla2tools.jar}
SPECS=$(realpath -m "${TLAC_SPECS:-$ROOT/models/$MODEL/specs}")
O=$(realpath -m "${TLA_OUT:-$ROOT/out}")/tlac/$MODEL/$C
RT=$ROOT/tools/tlac/rt
CC=${CC:-cc}
CF="-O3 -std=gnu11 -pthread -w"
MF="-O1 -std=gnu11 -pthread -w"
[ -n "$TLAC_COUNT" ] && { CF="$CF -DTLAC_COUNT"; MF="$MF -DTLAC_COUNT"; }
mkdir -p "$O/tmp"
LK=$( (echo "$CC $CF"; cat "$RT"/*) | sha256sum | cut -c1-16)
LIB=$(realpath -m "${TLA_OUT:-$ROOT/out}")/tlac/.rt-$LK
[ -f "$SPECS/$C.cfg" ] || python3 "$SPECS/../cfgs.py" > /dev/null
K=$( (echo "$M $CC $LK"; cat "$JAR" "$ROOT/tools/tlac/Tlac.java" "$ROOT/tools/tlac/tlac.sh" "$SPECS"/*.tla "$SPECS/$C.cfg") | sha256sum | cut -c1-32)
if [ -x "$O/model" ] && [ "$(cut -d" " -f1 "$O/model.key" 2>/dev/null)" = "$K" ]; then
  BT=$(cut -d" " -f2 "$O/model.key")
else
  rm -f "$O/model.key"
  T0=$(date +%s.%N)
  H=$(sha256sum "$ROOT/tools/tlac/Tlac.java" | cut -c1-16)
  CLS=$(realpath -m "${TLA_OUT:-$ROOT/out}")/tlac/.classes-$H
  if [ ! -f "$CLS/Tlac.class" ]; then
    mkdir -p "$CLS.tmp$$"
    if command -v javac > /dev/null; then JC=(javac); else JC=(java -m jdk.compiler/com.sun.tools.javac.Main); fi
    "${JC[@]}" -source 21 -target 21 -nowarn -cp "$JAR" -d "$CLS.tmp$$" "$ROOT/tools/tlac/Tlac.java" > "$O/javac.log" 2>&1 && mv -T "$CLS.tmp$$" "$CLS" 2>/dev/null
    rm -rf "$CLS.tmp$$"
  fi
  java -Djava.io.tmpdir="$O/tmp" -cp "$JAR:$CLS" Tlac "$SPECS" "$M" "$C" "$O/model.c" > "$O/front.log" 2>&1
  RC=$?
  if [ $RC != 0 ]; then
    echo "$C | refused | $(grep -m1 -oE 'refused: .*|failed: .*' "$O/front.log" | head -c 300) | ? | trace 0 states"
    exit 4
  fi
  : > "$O/cc.log"
  if [ ! -f "$LIB/bfs.o" ]; then
    mkdir -p "$LIB.tmp$$"
    $CC $CF -c "$RT/tlac.c" -o "$LIB.tmp$$/tlac.o" >> "$O/cc.log" 2>&1 && $CC $CF -c "$RT/bfs.c" -o "$LIB.tmp$$/bfs.o" >> "$O/cc.log" 2>&1 && mv -T "$LIB.tmp$$" "$LIB" 2>/dev/null
    rm -rf "$LIB.tmp$$"
  fi
  $CC $MF -I "$RT" "$O/model.c" "$LIB/tlac.o" "$LIB/bfs.o" -o "$O/model" >> "$O/cc.log" 2>&1 || {
    echo "$C | compile error | $(head -c 300 "$O/cc.log" | tr '\n' ' ') | ? | trace 0 states"; exit 5; }
  T1=$(date +%s.%N)
  BT=$(awk "BEGIN{printf \"%.1f\", $T1 - $T0}")
  echo "$K $BT" > "$O/model.key"
fi
[ -n "$TLAC_BUILD_ONLY" ] && { echo "$C | built | $O/model | ? | trace 0 states | build ${BT}s"; exit 0; }
TLAC_FP_DIR=${TLAC_FP_DIR:-$O/tmp} timeout "$CAP" "$O/model" > "$O/$C.out" 2>&1
RC=$?
V=$(grep -m1 -oE "Model checking completed. No error has been found.|Invariant [A-Za-z0-9_]+ is violated|Action property [A-Za-z0-9_]+ is violated|Temporal properties were violated|Deadlock reached|Error: [^.]*" "$O/$C.out")
S=$(grep -oE "[0-9,]+ distinct states found" "$O/$C.out" | tail -1)
T=$(grep -cE "^State [0-9]+:" "$O/$C.out")
F=$(grep -oE "Finished in [0-9.]+s" "$O/$C.out" | grep -oE "[0-9.]+")
[ $RC = 124 ] && V="capped at ${CAP}s${V:+, $V}"
echo "$C | exit $RC | ${V:-?} | ${S:-?} | trace $T states | build ${BT}s search ${F:-?}s"
exit $RC
