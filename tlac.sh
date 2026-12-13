#!/usr/bin/env bash
HERE=$(cd "$(dirname "$0")" && pwd)
[ $# -ge 3 ] || { echo "usage: tlac.sh <specdir|model> <Module> <config> [cap s]"; exit 2; }
NAME=$1; M=$2; C=$(basename "${3%.cfg}"); CAP=${4:-300}
if [ -n "$TLAC_SPECS" ]; then SPECS=$TLAC_SPECS
elif [ -d "$NAME" ] && ls "$NAME"/*.tla > /dev/null 2>&1; then SPECS=$NAME; NAME=$(realpath "$NAME"); [ "$(basename "$NAME")" = specs ] && NAME=$(dirname "$NAME"); NAME=$(basename "$NAME")
else SPECS=$HERE/../../models/$NAME/specs
fi
SPECS=$(realpath -m "$SPECS")
[ -d "$SPECS" ] || { echo "no spec directory $SPECS"; exit 2; }
if [ -d "$HERE/../../models" ]; then OUTD=$HERE/../../out; else OUTD=$PWD/out; fi
OUTD=$(realpath -m "${TLA_OUT:-$OUTD}")
JAR=$TLA2TOOLS
[ -n "$JAR" ] || for J in "$HERE/tla2tools.jar" "$HERE/../tla2tools.jar"; do [ -f "$J" ] && { JAR=$J; break; }; done
[ -f "$JAR" ] || { echo "no tla2tools.jar: run $HERE/fetch-tlc.sh or set TLA2TOOLS"; exit 2; }
O=$OUTD/tlac/$NAME/$C
RT=$HERE/rt
CC=${CC:-cc}
CCV=$($CC --version 2>&1 | head -n 1)
JV=$(JAVA_TOOL_OPTIONS= java -version 2>&1 | head -n 1)
ARCHF=
if [ "$(uname -m)" = x86_64 ] && [ -r /proc/cpuinfo ]; then
  if grep -qE '\bavx2\b' /proc/cpuinfo && grep -qE '\bbmi2\b' /proc/cpuinfo && grep -qE '\bpopcnt\b' /proc/cpuinfo; then
    ARCHF="-march=x86-64-v3"
  elif grep -qE '\bpopcnt\b' /proc/cpuinfo; then
    ARCHF="-mpopcnt"
  fi
fi
CF="-O3 $ARCHF -std=gnu11 -pthread -w"
MF="-O1 $ARCHF -std=gnu11 -pthread -w"
FUZZ_LIB=${TLAC_FUZZ_LIB:-$TLAC_LIB_ONLY}
[ -n "$TLAC_LTO" ] && [ -z "$FUZZ_LIB" ] && $CC -flto=auto -x c - -c -o /dev/null < /dev/null > /dev/null 2>&1 && { CF="$CF -flto=auto"; MF="$CF"; }
CJ=${TLAC_CC_JOBS:-8}
case $CJ in ''|*[!0-9]*) echo "invalid TLAC_CC_JOBS: $CJ" >&2; exit 2 ;; esac
[ -n "$TLAC_COUNT" ] && { CF="$CF -DTLAC_COUNT"; MF="$MF -DTLAC_COUNT"; }
[ -n "$TLAC_STATS" ] && { CF="$CF -DTLAC_STATS"; MF="$MF -DTLAC_STATS"; }
[ -n "$TLAC_DUMP_DOT" ] && { CF="$CF -DTLAC_DUMP_DOT"; MF="$MF -DTLAC_DUMP_DOT"; }
[ -n "$TLAC_NOFAST" ] && { CF="$CF -DTLAC_NOFAST"; MF="$MF -DTLAC_NOFAST"; }
[ -n "$TLAC_ASSERT_LAZY" ] && { CF="$CF -DTLAC_ASSERT_LAZY"; MF="$MF -DTLAC_ASSERT_LAZY"; }
[ -n "$FUZZ_LIB" ] && { CF="$CF -DTLAC_FUZZ${TLAC_FUZZ_CFLAGS:+ $TLAC_FUZZ_CFLAGS}"; MF="$MF -DTLAC_FUZZ${TLAC_FUZZ_CFLAGS:+ $TLAC_FUZZ_CFLAGS}"; }
mkdir -p "$O/tmp"
LK=$( (echo "$CC $CCV $CF"; cat "$RT"/*) | sha256sum | cut -c1-16)
CACHE=${TLAC_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/tlac}
mkdir -p "$CACHE" 2> /dev/null && [ -w "$CACHE" ] || CACHE=$OUTD/tlac
LIB=$CACHE/rt-$LK
CLS=$CACHE/classes-$( (echo "$JV"; for f in "$HERE"/*.java; do printf '%s\n' "${f##*/}"; cat "$f"; done) | sha256sum | cut -c1-16)
CLIENT=$CACHE/client-$( (echo "$CC $CCV"; cat "$HERE/tlac_client.c") | sha256sum | cut -c1-16)
CCBIN=$CACHE/cc-$( (echo "$CC $CCV"; cat "$HERE/tlac_cc.c") | sha256sum | cut -c1-16)
kill_tree() { local c; for c in $(ps -o pid= --ppid "$1" 2> /dev/null); do kill_tree "$c" "$2"; done; kill -"$2" "$1" 2> /dev/null; }
stop() {
  trap 'for c in $(ps -o pid= --ppid $$); do kill_tree "$c" KILL; done; exit "$1"' INT TERM HUP
  for c in $(ps -o pid= --ppid $$); do kill_tree "$c" TERM; done
  wait
  rm -rf "$LIB.tmp$$" "$CLS.tmp$$" "$LIB"/tlac_*.o.tmp$$ "$LIB"/bfs_*.o.tmp$$ "$LIB"/fuzz_rt_*.o.tmp$$ "$CLIENT.tmp$$" "$CCBIN.tmp$$"
  echo "$C | interrupted"
  exit "$1"
}
trap 'stop 130' INT
trap 'stop 143' TERM HUP
gc_cache() {
  local grace=${TLAC_CACHE_GRACE_SEC:-300}
  (
    flock -n 9 || exit 0
    local now p k f mt
    now=$(date +%s)
    for p in classes rt cc client; do
      k=0
      while IFS= read -r f; do
        [ -n "$f" ] || continue
        case "$f" in *.tmp*) continue ;; esac
        k=$((k + 1))
        [ "$k" -le 6 ] && continue
        [ "$f" = "$CLS" ] || [ "$f" = "$LIB" ] || [ "$f" = "$CLIENT" ] || [ "$f" = "$CCBIN" ] && continue
        mt=$(stat -c '%Y' "$f" 2>/dev/null) || continue
        if [ "$grace" -eq 0 ] || [ $((now - mt)) -gt "$grace" ]; then
          rm -rf "$f"
        fi
      done < <(ls -1dt "$CACHE"/"$p"-* 2>/dev/null)
    done
  ) 9>"$CACHE/.gc.lock" 2>/dev/null || true
}
classes() {
  [ -f "$CLS/Tlac.class" ] && [ -f "$CLS/TlacDaemon.class" ] && [ -f "$CLS/cls.key" ] && return
  mkdir -p "$CLS.tmp$$"
  if command -v javac > /dev/null; then JC=(javac); else JC=(java -m jdk.compiler/com.sun.tools.javac.Main); fi
  "${JC[@]}" -source 21 -target 21 -nowarn -cp "$JAR" -d "$CLS.tmp$$" "$HERE"/*.java > "$O/javac.log" 2>&1 &&
    (LC_ALL=C cat "$CLS.tmp$$"/*.class | sha256sum | cut -c1-16 > "$CLS.tmp$$/cls.key") &&
    mv -T "$CLS.tmp$$" "$CLS" 2>/dev/null && gc_cache
  rm -rf "$CLS.tmp$$"
}
client_bin() {
  [ -x "$CLIENT" ] && return 0
  $CC -O2 -std=gnu11 "$HERE/tlac_client.c" -o "$CLIENT.tmp$$" > /dev/null 2>&1 && mv -f "$CLIENT.tmp$$" "$CLIENT" && gc_cache
  rm -f "$CLIENT.tmp$$"
  [ -x "$CLIENT" ]
}
cc_bin() {
  [ -x "$CCBIN" ] && return 0
  $CC -O2 -std=gnu11 "$HERE/tlac_cc.c" -o "$CCBIN.tmp$$" > /dev/null 2>&1 && mv -f "$CCBIN.tmp$$" "$CCBIN" && gc_cache
  rm -f "$CCBIN.tmp$$"
  [ -x "$CCBIN" ]
}
run_front() {
  classes
  if [ -z "$TLAC_NO_DAEMON" ] && [ -z "$TLAC_DEBUG" ] && client_bin; then
    local dk ddir sock lock std idle
    dk=$( (echo "$JH $JV"; cat "$CLS/cls.key") | sha256sum | cut -c1-16)
    ddir=$CACHE/d-$dk
    sock=$ddir/s
    lock=$ddir/l
    std=$CACHE/std-$JH
    idle=${TLAC_DAEMON_IDLE:-60}
    if [ ${#sock} -le 100 ]; then
      mkdir -m 0700 -p "$ddir" 2>/dev/null || true
      chmod 0700 "$ddir" 2>/dev/null || true
      "$CLIENT" "$sock" "$lock" "$std" "$idle" "$JAR:$CLS" "$SPECS" "$M" "$C" "$O/model.c" "$O/tmp" "$TLA_LIBRARY" "$TLAC_MAX" "${TLAC_NOFAST:+1}" > "$O/front.log" 2>&1 &
      wait $!
      RC=$?
      [ $RC != 125 ] && return 0
    fi
  fi
  java "${JOPTS[@]}" -cp "$JAR:$CLS" Tlac "$SPECS" "$M" "$C" "$O/model.c" > "$O/front.log" 2>&1 &
  wait $!
  RC=$?
}
[ -f "$SPECS/$C.cfg" ] || [ ! -f "$SPECS/../cfgs.py" ] || python3 "$SPECS/../cfgs.py" > /dev/null
[ -f "$SPECS/$C.cfg" ] || { echo "no $SPECS/$C.cfg"; exit 2; }
front_rc() {
  [ $RC = 0 ] && return 0
  if [ $RC = 3 ] || [ $RC = 4 ]; then
    echo "$C | refused | $(grep -m1 -oE 'refused: .*|failed: .*' "$O/front.log" | head -c 300) | ? | trace 0 states"
    exit 4
  fi
  echo "$C | front end crash | exit $RC: $(grep -m1 -E 'Exception|Error' "$O/front.log" | head -c 300) | ? | trace 0 states"
  exit 6
}
rt_obj() {
  local lazy= sf= suf=
  head -4 "$O/model.c" | grep -q '^#define TLAC_ANY' && { sf="$sf -DTLAC_ANY"; suf="${suf}_any"; }
  head -4 "$O/model.c" | grep -q '^#define TLAC_LAZY_FCN' && { lazy=1; sf="$sf -DTLAC_LAZY_FCN"; suf="${suf}_lazy"; }
  TO="tlac${suf}.o"
  BO="bfs${lazy:+_lazy}.o"
  FO="fuzz_rt${lazy:+_lazy}.o"
  if [ ! -f "$LIB/$TO" ]; then
    $CC $CF $sf -c "$RT/tlac.c" -o "$LIB/$TO.tmp$$" >> "$O/cc.log" 2>&1 && mv -f "$LIB/$TO.tmp$$" "$LIB/$TO"
    rm -f "$LIB/$TO.tmp$$"
  fi
  if [ -n "$FUZZ_LIB" ]; then
    if [ ! -f "$LIB/$FO" ]; then
      $CC $CF ${lazy:+-DTLAC_LAZY_FCN} -c "$RT/fuzz_rt.c" -o "$LIB/$FO.tmp$$" >> "$O/cc.log" 2>&1 && mv -f "$LIB/$FO.tmp$$" "$LIB/$FO"
      rm -f "$LIB/$FO.tmp$$"
    fi
  else
    if [ ! -f "$LIB/$BO" ]; then
      $CC $CF ${lazy:+-DTLAC_LAZY_FCN} -c "$RT/bfs.c" -o "$LIB/$BO.tmp$$" >> "$O/cc.log" 2>&1 && mv -f "$LIB/$BO.tmp$$" "$LIB/$BO"
      rm -f "$LIB/$BO.tmp$$"
    fi
  fi
}
lib_hash() {
  [ -n "$TLA_LIBRARY" ] || return 0
  local -a ds
  local d f
  IFS=: read -ra ds <<< "$TLA_LIBRARY"
  for d in "${ds[@]}"; do
    [ -d "$d" ] || continue
    for f in "$d"/*.tla; do [ -f "$f" ] && { printf '%s\n' "$f"; cat "$f"; }; done
  done
}
single_mf() {
  SMF=$MF
  if [ -z "$TLAC_LTO" ] && [ -z "$FUZZ_LIB" ] && [ "$CJ" -gt 1 ] && ! $CC -dM -E -x c /dev/null 2> /dev/null | grep -q __clang__ &&
    $CC -flto=2 -flto-partition=balanced -x c - -c -o /dev/null < /dev/null > /dev/null 2>&1; then
    SMF="$MF -flto=$CJ -flto-partition=balanced"
  fi
}
JOPTS=(-Xss16m -Djava.io.tmpdir="$O/tmp")
[ -n "$TLA_LIBRARY" ] && JOPTS+=(-DTLA-Library="$TLA_LIBRARY")
JH=$(sha256sum "$JAR" | cut -c1-16)
K=$( (echo "$M $CC $CCV $JV $LK $JH${TLAC_MAX:+ max $TLAC_MAX}${TLAC_NOFAST:+ nofast}${TLAC_ASSERT_LAZY:+ assertlazy}${FUZZ_LIB:+ fuzzlib}${TLA_LIBRARY:+ lib $TLA_LIBRARY}"; cat "$HERE"/*.java "$HERE/tlac_cc.c" "$HERE/tlac.sh" "$SPECS"/*.tla "$SPECS/$C.cfg"; lib_hash) | sha256sum | cut -c1-32)
if [ -n "$FUZZ_LIB" ]; then
  if [ -f "$O/libtlac_model.a" ] && [ -f "$O/fuzz_rt.h" ] && [ "$(cut -d" " -f1 "$O/fuzzlib.key" 2>/dev/null)" = "$K" ]; then
    BT=$(cut -d" " -f2 "$O/fuzzlib.key")
  else
    rm -f "$O/fuzzlib.key" "$O/libtlac_model.a"
    T0=$(date +%s.%N)
    RTP=
    if [ ! -f "$LIB/fuzz_rt.o" ]; then
      (
        mkdir -p "$LIB.tmp$$"
        $CC $CF -c "$RT/tlac.c" -o "$LIB.tmp$$/tlac.o" > "$O/rt1.log" 2>&1 &
        $CC $CF -c "$RT/fuzz_rt.c" -o "$LIB.tmp$$/fuzz_rt.o" > "$O/rt2.log" 2>&1
        B=$?; wait $! && [ $B = 0 ] && mv -T "$LIB.tmp$$" "$LIB" 2> /dev/null && gc_cache
        rm -rf "$LIB.tmp$$"
      ) &
      RTP=$!
    fi
    run_front
    [ -z "$RTP" ] || wait $RTP
    front_rc
    cat "$O"/rt?.log > "$O/cc.log" 2> /dev/null
    rm -f "$O"/rt?.log
    rt_obj
    CC_RC=75
    if [ -z "$TLAC_LTO" ] && [ -z "$TLAC_NO_FNCACHE" ] && { [ -n "$TLAC_FNCACHE" ] || [ -d "$CACHE/fn" ]; } && cc_bin; then
      FK=$(echo "$CC $CCV $MF $LK" | sha256sum | cut -c1-16)
      CM=ar-hit
      if [ -n "$TLAC_FNCACHE" ]; then CM=ar; fi
      "$CCBIN" "$CACHE/fn" "$CJ" "$FK" "$O/model.c" "$O/libtlac_model.a" "$CM" "$CC" "${AR:-ar}" -- $MF -I "$RT" -- "$LIB/$TO" "$LIB/$FO" >> "$O/cc.log" 2>&1 &
      wait $!
      CC_RC=$?
    fi
    if [ "$CC_RC" = 75 ]; then
      $CC $MF -I "$RT" -c "$O/model.c" -o "$O/model.o" >> "$O/cc.log" 2>&1 &
      wait $! || {
        echo "$C | compile error | $(head -c 300 "$O/cc.log" | tr '\n' ' ') | ? | trace 0 states"; exit 5; }
      ${AR:-ar} rcs "$O/libtlac_model.a" "$O/model.o" "$LIB/$TO" "$LIB/$FO" >> "$O/cc.log" 2>&1 || {
        echo "$C | archive error | $(head -c 300 "$O/cc.log" | tr '\n' ' ') | ? | trace 0 states"; exit 5; }
    elif [ "$CC_RC" != 0 ]; then
      echo "$C | compile error | $(head -c 300 "$O/cc.log" | tr '\n' ' ') | ? | trace 0 states"; exit 5
    fi
    cp "$RT/fuzz_rt.h" "$O/fuzz_rt.h"
    T1=$(date +%s.%N)
    BT=$(awk "BEGIN{printf \"%.1f\", $T1 - $T0}")
    echo "$K $BT" > "$O/fuzzlib.key"
  fi
  echo "$C | fuzz-lib | $O/libtlac_model.a | build ${BT}s"
  exit 0
fi
if [ -x "$O/model" ] && [ "$(cut -d" " -f1 "$O/model.key" 2>/dev/null)" = "$K" ]; then
  BT=$(cut -d" " -f2 "$O/model.key")
else
  rm -f "$O/model.key"
  T0=$(date +%s.%N)
  RTP=
  if [ ! -f "$LIB/bfs.o" ]; then
    (
      mkdir -p "$LIB.tmp$$"
      $CC $CF -c "$RT/tlac.c" -o "$LIB.tmp$$/tlac.o" > "$O/rt1.log" 2>&1 &
      $CC $CF -c "$RT/bfs.c" -o "$LIB.tmp$$/bfs.o" > "$O/rt2.log" 2>&1
      B=$?; wait $! && [ $B = 0 ] && mv -T "$LIB.tmp$$" "$LIB" 2> /dev/null && gc_cache
      rm -rf "$LIB.tmp$$"
    ) &
    RTP=$!
  fi
  run_front
  [ -z "$RTP" ] || wait $RTP
  front_rc
  cat "$O"/rt?.log > "$O/cc.log" 2> /dev/null
  rm -f "$O"/rt?.log
  rt_obj
  CC_RC=75
  if [ -z "$TLAC_LTO" ] && [ -z "$TLAC_NO_FNCACHE" ] && { [ -n "$TLAC_FNCACHE" ] || [ -d "$CACHE/fn" ]; } && cc_bin; then
    FK=$(echo "$CC $CCV $MF $LK" | sha256sum | cut -c1-16)
    CM=bin-hit
    if [ -n "$TLAC_FNCACHE" ]; then CM=bin; fi
    "$CCBIN" "$CACHE/fn" "$CJ" "$FK" "$O/model.c" "$O/model" "$CM" "$CC" "${AR:-ar}" -- $MF -I "$RT" -- "$LIB/$TO" "$LIB/$BO" >> "$O/cc.log" 2>&1 &
    wait $!
    CC_RC=$?
  fi
  if [ "$CC_RC" = 75 ]; then
    single_mf
    $CC $SMF -I "$RT" "$O/model.c" "$LIB/$TO" "$LIB/$BO" -o "$O/model" >> "$O/cc.log" 2>&1 &
    wait $! || {
      echo "$C | compile error | $(head -c 300 "$O/cc.log" | tr '\n' ' ') | ? | trace 0 states"; exit 5; }
  elif [ "$CC_RC" != 0 ]; then
    echo "$C | compile error | $(head -c 300 "$O/cc.log" | tr '\n' ' ') | ? | trace 0 states"; exit 5
  fi
  T1=$(date +%s.%N)
  BT=$(awk "BEGIN{printf \"%.1f\", $T1 - $T0}")
  echo "$K $BT" > "$O/model.key"
fi
[ -n "$TLAC_BUILD_ONLY" ] && { echo "$C | built | $O/model | ? | trace 0 states | build ${BT}s"; exit 0; }
[ -n "$TLAC_ORACLE" ] && { classes; export TLAC_ORACLE_CMD="$(printf '%q ' java "${JOPTS[@]}" -cp "$JAR:$CLS" Tlac --oracle "$SPECS" "$M" "$C")"; }
[ -n "$TLAC_DISK_MEM" ] && [ -z "$TLAC_DISK" ] && export TLAC_DISK="$O/tmp"
[ -n "$TLAC_DUMP_DOT" ] && mkdir -p "$(dirname "$TLAC_DUMP_DOT")"
timeout "$CAP" "$O/model" > "$O/$C.out" 2>&1 &
wait $!
RC=$?
V=$(grep -m1 -oE "Model checking completed. No error has been found.|Invariant [A-Za-z0-9_]+ is violated|Action property [A-Za-z0-9_]+ is violated|Temporal properties were violated|Deadlock reached|Error: [^.]*|TLAC_DISK: [^;]*" "$O/$C.out")
S=$(grep -oE "[0-9,]+ distinct states found" "$O/$C.out" | tail -1)
T=$(grep -cE "^State [0-9]+:" "$O/$C.out")
F=$(grep -oE "Finished in [0-9.]+s" "$O/$C.out" | grep -oE "[0-9.]+")
[ $RC = 124 ] && V="capped at ${CAP}s${V:+, $V}"
echo "$C | exit $RC | ${V:-?} | ${S:-?} | trace $T states | build ${BT}s search ${F:-?}s"
exit $RC
