#!/usr/bin/env bash
_d=${0%/*}; [ "$_d" = "$0" ] && _d=.; [ -z "$_d" ] && _d=/
HERE=$(cd "$_d" && pwd)
[ $# -ge 3 ] || { echo "usage: tlac.sh <specdir|model> <Module> <config> [cap s]"; exit 2; }
NAME=$1; M=$2; _c=${3%.cfg}; _c=${_c%/}; C=${_c##*/}; CAP=${4:-300}
if [ -n "$TLAC_SPECS" ]; then SPECS=$TLAC_SPECS
elif [ -d "$HERE/../../$NAME/specs" ]; then SPECS=$HERE/../../$NAME/specs
elif [ -d "$HERE/../../components/$NAME/specs" ]; then SPECS=$HERE/../../components/$NAME/specs
elif [ -d "$NAME" ] && ls "$NAME"/*.tla > /dev/null 2>&1; then SPECS=$NAME; NAME=$(realpath "$NAME"); [ "$(basename "$NAME")" = specs ] && NAME=$(dirname "$NAME"); NAME=$(basename "$NAME")
else SPECS=$HERE/../../models/$NAME/specs
fi
if [ -d "$HERE/../../models" ]; then OUTD=$HERE/../../out; else OUTD=$PWD/out; fi
{ IFS= read -r SPECS; IFS= read -r OUTD; } < <(realpath -m "$SPECS" "${TLA_OUT:-$OUTD}")
[ -d "$SPECS" ] || { echo "no spec directory $SPECS"; exit 2; }
O=$OUTD/tlac/$NAME/$C
LIB=
CLS=
CLIENT=
CACHE=
ORACLE_CLS=
TARGET=
BIN_CACHE=
SNAP=
SNAP_LIB=
SNAP_LIBS=()
SNAP_LIB_TMP=
LIBH_FILE=
LIBH_TMP=
kill_tree() { local c; for c in $(ps -o pid= --ppid "$1" 2> /dev/null); do kill_tree "$c" "$2"; done; kill -"$2" "$1" 2> /dev/null; }
stop() {
  trap 'for c in $(ps -o pid= --ppid $$); do kill_tree "$c" KILL; done; exit "$1"' INT TERM HUP
  for c in $(ps -o pid= --ppid $$); do kill_tree "$c" TERM; done
  wait
  [ -n "$LIB" ] && rm -rf "$LIB.tmp$$" "$LIB"/tlac_*.o.tmp$$ "$LIB"/bfs_*.o.tmp$$ "$LIB"/fuzz_rt_*.o.tmp$$ "$LIB"/lto.tmp$$
  [ -n "$CACHE" ] && rm -rf "$CACHE/jv.cache.tmp.$$" "$CACHE/jh.cache.tmp.$$" "$CACHE/cls.cache.tmp.$$"
  local -a _rm=()
  [ -n "$CLS" ] && _rm+=("$CLS.tmp$$")
  [ -n "$CLIENT" ] && _rm+=("$CLIENT.tmp$$")
  [ -n "$ORACLE_CLS" ] && _rm+=("$ORACLE_CLS.tmp$$")
  [ -n "$TARGET" ] && _rm+=("$TARGET.tmp.$$")
  [ -n "$BIN_CACHE" ] && _rm+=("$BIN_CACHE.tmp.$$")
  [ -n "$SNAP" ] && _rm+=("$SNAP.tmp$$")
  [ -n "$SNAP_LIB_TMP" ] && _rm+=("$SNAP_LIB_TMP")
  [ -n "$LIBH_TMP" ] && _rm+=("$LIBH_TMP")
  [ ${#_rm[@]} -gt 0 ] && rm -rf "${_rm[@]}"
  echo "$C | interrupted"
  exit "$1"
}
trap 'stop 130' INT
trap 'stop 143' TERM HUP
run_model() {
  [ -n "${TLAC_DISK_MEM:-}" ] && [ -z "${TLAC_DISK:-}" ] && { mkdir -p "$O/tmp"; export TLAC_DISK="$O/tmp"; }
  [ -n "${TLAC_DUMP_DOT:-}" ] && mkdir -p "$(dirname "$TLAC_DUMP_DOT")"
  timeout "$CAP" "$O/model" > "$O/$C.out" 2>&1 &
  wait $!
  RC=$?
  if [ $RC = 4 ]; then
    echo "$C | refused | $(grep -m1 -oE 'TLAC_FP refused: .*|TLAC_DISK refused: .*|refused: .*' "$O/$C.out" | head -c 300) | ? | trace 0 states"
    exit 4
  fi
  V= S= T=0 F=
  { IFS= read -r V; IFS= read -r S; IFS= read -r T; IFS= read -r F; } < <(awk '
    !v && match($0, /Model checking completed\. No error has been found\.|Stopped at [^.]*|Invariant [A-Za-z0-9_]+ is violated|Action property [A-Za-z0-9_]+ is violated|Temporal properties were violated|Deadlock reached|Error: [^.]*|TLAC_DISK: [^;]*|TLAC_FP: [^;]*/) {
      v = substr($0, RSTART, RLENGTH)
    }
    match($0, /[0-9,]+ distinct states found/) {
      s = substr($0, RSTART, RLENGTH)
    }
    /^State [0-9]+:/ { t++ }
    match($0, /Finished in [0-9.]+s/) {
      f = substr($0, RSTART + 12, RLENGTH - 13)
    }
    END { printf "%s\n%s\n%d\n%s\n", v, s, t + 0, f }
  ' "$O/$C.out")
  [ $RC = 124 ] && V="capped at ${CAP}s${V:+, $V}"
  echo "$C | exit $RC | ${V:-?} | ${S:-?} | trace $T states | build ${BT}s search ${F:-?}s"
  exit $RC
}
if [ -n "${TLAC_RUN_ONLY:-}" ] && [ -z "${TLAC_BUILD_ONLY:-}" ] && [ -z "${TLAC_ORACLE:-}" ] && [ -z "${TLAC_FUZZ_LIB:-}" ] && [ -z "${TLAC_LIB_ONLY:-}" ] && [ -x "$O/model" ]; then
  BT=0.0
  if [ -r "$O/model.key" ]; then
    read -r _ _bt < "$O/model.key" 2>/dev/null || true
    [ -n "${_bt:-}" ] && BT=$_bt
  fi
  run_model
fi
JAR=$TLA2TOOLS
[ -n "$JAR" ] || for J in "$HERE/tla2tools.jar" "$HERE/../tla2tools.jar"; do [ -f "$J" ] && { JAR=$J; break; }; done
[ -f "$JAR" ] || { echo "no tla2tools.jar: run $HERE/fetch-tlc.sh or set TLA2TOOLS"; exit 2; }
RT=$HERE/rt
CC=${CC:-cc}
CCV=$($CC --version 2>&1 | head -n 1)
ARCHF=
if [ -n "${TLAC_ARCH:-}" ]; then
  case $TLAC_ARCH in
    none) ARCHF= ;;
    -*) ARCHF=$TLAC_ARCH ;;
    *) ARCHF="-march=$TLAC_ARCH" ;;
  esac
elif [ "$(uname -m)" = x86_64 ] && [ -r /proc/cpuinfo ]; then
  if grep -qE '\bavx512f\b' /proc/cpuinfo && grep -qE '\bavx512bw\b' /proc/cpuinfo && grep -qE '\bavx512vl\b' /proc/cpuinfo && grep -qE '\bavx512dq\b' /proc/cpuinfo && grep -qE '\bavx512cd\b' /proc/cpuinfo && grep -qE '\bavx2\b' /proc/cpuinfo && grep -qE '\bbmi2\b' /proc/cpuinfo && grep -qE '\bpopcnt\b' /proc/cpuinfo && $CC -march=x86-64-v4 -x c - -c -o /dev/null < /dev/null > /dev/null 2>&1; then
    ARCHF="-march=x86-64-v4"
  elif grep -qE '\bavx2\b' /proc/cpuinfo && grep -qE '\bbmi2\b' /proc/cpuinfo && grep -qE '\bpopcnt\b' /proc/cpuinfo && $CC -march=x86-64-v3 -x c - -c -o /dev/null < /dev/null > /dev/null 2>&1; then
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
[ -n "$TLAC_ORACLE" ] && { CF="$CF -DTLAC_ORACLE"; MF="$MF -DTLAC_ORACLE"; }
WORK_ON=
WORK64_ON=
if [ -z "$FUZZ_LIB" ] && { [ -n "$TLAC_WORK_CYCLE" ] || [ -n "$TLAC_WORK_MACRO" ] || [ -n "$TLAC_WORK_ACTION" ]; }; then
  WORK_ON=1
  CF="$CF -DTLAC_WORK"
  MF="$MF -DTLAC_WORK"
  if [ -n "${TLAC_WORK64:-}" ] && [ "$TLAC_WORK64" != 0 ]; then
    WORK64_ON=1
    CF="$CF -DTLAC_WORK64"
    MF="$MF -DTLAC_WORK64"
  fi
fi
[ -n "$FUZZ_LIB" ] && { CF="$CF -DTLAC_FUZZ${TLAC_FUZZ_CFLAGS:+ $TLAC_FUZZ_CFLAGS}"; MF="$MF -DTLAC_FUZZ${TLAC_FUZZ_CFLAGS:+ $TLAC_FUZZ_CFLAGS}"; }
mkdir -p "$O/tmp"
LK=$( (echo "$CC $CCV $CF"; cat "$RT"/*) | sha256sum | cut -c1-16)
CACHE=${TLAC_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/tlac}
mkdir -p "$CACHE" 2> /dev/null && [ -w "$CACHE" ] || CACHE=$OUTD/tlac
LIB=$CACHE/rt-$LK
_jp=$(command -v java 2>/dev/null || true)
_jrp=
_jarrp=
_jst=
_jarst=
_javast=
_jm=
_jfs=()
_old_lc=${LC_ALL-}
_had_lc=${LC_ALL+1}
LC_ALL=C
for _f in "$HERE"/*.java; do [ -f "$_f" ] && _jfs+=("$_f"); done
if [ -n "$_had_lc" ]; then LC_ALL=$_old_lc; else unset LC_ALL; fi
if [ -n "$_jp" ]; then
  { IFS= read -r _jrp; IFS= read -r _jarrp; } < <(realpath -m "$_jp" "$JAR" 2>/dev/null)
  IFS= read -r -n 4 _jm < "$_jrp" 2>/dev/null || true
  _st_lines=()
  mapfile -t _st_lines < <(stat -L -c '%s:%.Y:%.Z:%i' -- "$_jrp" "$_jarrp" "${_jfs[@]}" 2>/dev/null)
  if [ "${#_st_lines[@]}" -eq $(( 2 + ${#_jfs[@]} )) ]; then
    _jst=${_st_lines[0]}
    _jarst=${_st_lines[1]}
    if [ ${#_jfs[@]} -gt 0 ]; then
      for _i in "${!_jfs[@]}"; do
        _javast+="${_jfs[$_i]##*/}=${_st_lines[$((_i + 2))]};"
      done
    fi
  fi
else
  _jarrp=$(realpath -m "$JAR" 2>/dev/null)
  _st_lines=()
  mapfile -t _st_lines < <(stat -L -c '%s:%.Y:%.Z:%i' -- "$_jarrp" "${_jfs[@]}" 2>/dev/null)
  if [ "${#_st_lines[@]}" -eq $(( 1 + ${#_jfs[@]} )) ]; then
    _jarst=${_st_lines[0]}
    if [ ${#_jfs[@]} -gt 0 ]; then
      for _i in "${!_jfs[@]}"; do
        _javast+="${_jfs[$_i]##*/}=${_st_lines[$((_i + 1))]};"
      done
    fi
  fi
fi
JV=
_jkey=
if [ -z "$TLAC_NO_CACHE" ] && [ -n "$_jrp" ] && [ -n "$_jst" ] && [ "$_jm" = $'\x7fELF' ]; then
  _jkey="$_jrp|$_jst"
  if [ -r "$CACHE/jv.cache" ]; then
    _ck= _cv=
    { IFS= read -r _ck; IFS= read -r _cv; } < "$CACHE/jv.cache" 2>/dev/null || true
    [ "$_ck" = "$_jkey" ] && [ -n "$_cv" ] && JV=$_cv
  fi
fi
if [ -z "$JV" ]; then
  JV=$(JAVA_TOOL_OPTIONS= java -version 2>&1 | head -n 1)
  if [ -n "$_jkey" ] && [ -n "$JV" ] && [ -d "$CACHE" ] && [ -w "$CACHE" ]; then
    printf '%s\n%s\n' "$_jkey" "$JV" > "$CACHE/jv.cache.tmp.$$" 2>/dev/null && mv -f "$CACHE/jv.cache.tmp.$$" "$CACHE/jv.cache" 2>/dev/null || rm -f "$CACHE/jv.cache.tmp.$$"
  fi
fi
_jh=
_jarkey=
if [ -z "$TLAC_NO_CACHE" ] && [ -n "$_jarrp" ] && [ -n "$_jarst" ]; then
  _jarkey="$_jarrp|$_jarst"
  if [ -r "$CACHE/jh.cache" ]; then
    _ck= _cv=
    { IFS= read -r _ck; IFS= read -r _cv; } < "$CACHE/jh.cache" 2>/dev/null || true
    [ "$_ck" = "$_jarkey" ] && [ -n "$_cv" ] && _jh=$_cv
  fi
fi
JH=${_jh:-$(sha256sum "$JAR" | cut -c1-16)}
if [ -z "$_jh" ] && [ -n "$_jarkey" ] && [ -n "$JH" ] && [ -d "$CACHE" ] && [ -w "$CACHE" ]; then
  printf '%s\n%s\n' "$_jarkey" "$JH" > "$CACHE/jh.cache.tmp.$$" 2>/dev/null && mv -f "$CACHE/jh.cache.tmp.$$" "$CACHE/jh.cache" 2>/dev/null || rm -f "$CACHE/jh.cache.tmp.$$"
fi
_clsh=
_clskey=
if [ -z "$TLAC_NO_CACHE" ] && [ -n "$_javast" ]; then
  _clskey="$JV|$JH|$_javast"
  if [ -r "$CACHE/cls.cache" ]; then
    _ck= _cv=
    { IFS= read -r _ck; IFS= read -r _cv; } < "$CACHE/cls.cache" 2>/dev/null || true
    [ "$_ck" = "$_clskey" ] && [ -n "$_cv" ] && _clsh=$_cv
  fi
fi
CLS=$CACHE/classes-${_clsh:-$( (echo "$JV $JH"; for f in "$HERE"/*.java; do printf '%s\n' "${f##*/}"; cat "$f"; done) | sha256sum | cut -c1-16)}
if [ -z "$_clsh" ] && [ -n "$_clskey" ] && [ -d "$CACHE" ] && [ -w "$CACHE" ]; then
  printf '%s\n%s\n' "$_clskey" "${CLS##*-}" > "$CACHE/cls.cache.tmp.$$" 2>/dev/null && mv -f "$CACHE/cls.cache.tmp.$$" "$CACHE/cls.cache" 2>/dev/null || rm -f "$CACHE/cls.cache.tmp.$$"
fi
CLIENT=$CACHE/client-$( (echo "$CC $CCV"; cat "$HERE/tlac_client.c") | sha256sum | cut -c1-16)
gc_cache() {
  [ -n "${TLAC_SKIP_GC:-}" ] && return 0
  local grace=${TLAC_CACHE_GRACE_SEC:-300}
  local max_bin=${TLAC_CACHE_MAX_BIN:-128}
  (
    flock -n 9 || exit 0
    local now p k f mt lim keep _sl
    now=$(date +%s)
    for p in classes rt client oracle bin snap snaplib libh; do
      lim=6
      [ "$p" = bin ] || [ "$p" = snap ] || [ "$p" = snaplib ] || [ "$p" = libh ] && lim=$max_bin
      k=0
      while IFS= read -r f; do
        [ -n "$f" ] || continue
        case "$f" in *.tmp*) continue ;; esac
        k=$((k + 1))
        [ "$k" -le "$lim" ] && continue
        [ "$f" = "$CLS" ] || [ "$f" = "$LIB" ] || [ "$f" = "$CLIENT" ] || [ "$f" = "$ORACLE_CLS" ] || [ "$f" = "$BIN_CACHE" ] || [ "$f" = "$SNAP" ] || [ "$f" = "$LIBH_FILE" ] && continue
        keep=0
        for _sl in "${SNAP_LIBS[@]}"; do
          [ "$f" = "$_sl" ] && { keep=1; break; }
        done
        [ "$keep" = 1 ] && continue
        mt=$(stat -c '%Y' "$f" 2>/dev/null) || continue
        if [ "$grace" -eq 0 ] || [ $((now - mt)) -gt "$grace" ]; then
          rm -rf "$f"
        fi
      done < <(ls -1dt "$CACHE"/"$p"-* 2>/dev/null)
    done
  ) 9>"$CACHE/.gc.lock" 2>/dev/null || true
}
javac_cmd() {
  if command -v javac > /dev/null; then JC=(javac); else JC=(java -m jdk.compiler/com.sun.tools.javac.Main); fi
}
classes() {
  [ -f "$CLS/Tlac.class" ] && [ -f "$CLS/TlacDaemon.class" ] && [ -f "$CLS/TlacReplay.class" ] && [ -f "$CLS/cls.key" ] && return
  mkdir -p "$CLS.tmp$$"
  javac_cmd
  "${JC[@]}" -source 21 -target 21 -nowarn -cp "$JAR" -d "$CLS.tmp$$" "$HERE"/*.java > "$O/javac.log" 2>&1 &&
    (LC_ALL=C cat "$CLS.tmp$$"/*.class | sha256sum | cut -c1-16 > "$CLS.tmp$$/cls.key") &&
    mv -T "$CLS.tmp$$" "$CLS" 2>/dev/null && gc_cache
  rm -rf "$CLS.tmp$$"
}
oracle_classes() {
  local src="$HERE/tests/Oracle.java"
  ORACLE_CLS=$CACHE/oracle-$( (echo "$JV $JH"; cat "$src") | sha256sum | cut -c1-16)
  [ -f "$ORACLE_CLS/Oracle.class" ] && return
  mkdir -p "$ORACLE_CLS.tmp$$"
  javac_cmd
  "${JC[@]}" -source 21 -target 21 -nowarn -cp "$JAR" -d "$ORACLE_CLS.tmp$$" "$src" > "$O/javac.log" 2>&1 &&
    mv -T "$ORACLE_CLS.tmp$$" "$ORACLE_CLS" 2>/dev/null && gc_cache
  rm -rf "$ORACLE_CLS.tmp$$"
}
client_bin() {
  [ -x "$CLIENT" ] && return 0
  $CC -O2 -std=gnu11 "$HERE/tlac_client.c" -o "$CLIENT.tmp$$" > /dev/null 2>&1 && mv -f "$CLIENT.tmp$$" "$CLIENT" && gc_cache
  rm -f "$CLIENT.tmp$$"
  [ -x "$CLIENT" ]
}
daemon_paths() {
  local dk
  dk=$( (echo "$JH $JV"; cat "$CLS/cls.key") | sha256sum | cut -c1-16)
  DDIR=$CACHE/d-$dk
  SOCK=$DDIR/s
  LOCK=$DDIR/l
  STD=$CACHE/std-$JH
  IDLE=${TLAC_DAEMON_IDLE:-60}
}
run_front() {
  classes
  local wf_ok=1 f6="${TLAC_NOFAST:+1}"
  if [ -n "$WORK_ON" ]; then
    case "$TLAC_WORK_CYCLE$TLAC_WORK_MACRO$TLAC_WORK_ACTION" in *$'\x1f'*) wf_ok=0 ;; esac
    f6="${TLAC_NOFAST:+1}"$'\x1f'"$TLAC_WORK_CYCLE"$'\x1f'"$TLAC_WORK_MACRO"$'\x1f'"$TLAC_WORK_ACTION"
  fi
  if [ -z "$TLAC_NO_DAEMON" ] && [ -z "$TLAC_DEBUG" ] && [ -z "$TLAC_EAGER_FCN" ] && [ "$wf_ok" = 1 ] && client_bin; then
    daemon_paths
    if [ ${#SOCK} -le 100 ]; then
      mkdir -m 0700 -p "$DDIR" 2>/dev/null || true
      chmod 0700 "$DDIR" 2>/dev/null || true
      "$CLIENT" "$SOCK" "$LOCK" "$STD" "$IDLE" "$JAR:$CLS" "$SPECS" "$M" "$C" "$O/model.c" "$TLA_LIBRARY" "$TLAC_MAX" "$f6" > "$O/front.log" 2>&1 &
      wait $!
      RC=$?
      [ $RC != 125 ] && return 0
    fi
  fi
  java "${JOPTS[@]}" -cp "$JAR:$CLS" Tlac "$SPECS" "$M" "$C" "$O/model.c" > "$O/front.log" 2>&1 &
  wait $!
  RC=$?
}
snapshot_spec() {
  SNAP_LIBS=()
  local f i slib=""
  local -a sfs=() lfs=()
  for f in "$SPECS"/*.tla; do [ -f "$f" ] && sfs+=("$f"); done
  if [ -z "$TLAC_NO_CACHE" ] && [ -d "$CACHE" ] && [ -w "$CACHE" ]; then
    local new_cache=0
    for i in "${!LIB_DIRS[@]}"; do
      local sl="$CACHE/snaplib-${LIB_HASHES[$i]}"
      if [ ! -d "$sl" ]; then
        local ltmp="$sl.tmp$$"
        SNAP_LIB_TMP="$ltmp"
        rm -rf "$ltmp" && mkdir -p "$ltmp"
        lfs=()
        for f in "${LIB_DIRS[$i]}"/*.tla; do [ -f "$f" ] && lfs+=("$f"); done
        [ ${#lfs[@]} -gt 0 ] && cp -L "${lfs[@]}" "$ltmp/"
        mv -T "$ltmp" "$sl" 2>/dev/null && new_cache=1
        rm -rf "$ltmp"
        SNAP_LIB_TMP=
      else
        touch -c "$sl" 2>/dev/null || true
      fi
      SNAP_LIBS+=("$sl")
      slib="${slib:+$slib:}$sl"
    done
    local sk
    sk=$( (printf 'cfg=%s\nlib=%s\n' "$C" "$LH"; for f in "${sfs[@]}" "$SPECS/$C.cfg"; do [ -f "$f" ] && { printf '%s\n' "${f##*/}"; cat "$f"; }; done) | sha256sum | cut -c1-32)
    SNAP="$CACHE/snap-$sk"
    if [ ! -d "$SNAP" ] || [ ! -f "$SNAP/$C.cfg" ]; then
      local tmp="$SNAP.tmp$$"
      rm -rf "$tmp" && mkdir -p "$tmp"
      [ ${#sfs[@]} -gt 0 ] && cp -L "${sfs[@]}" "$tmp/"
      cp -L "$SPECS/$C.cfg" "$tmp/$C.cfg"
      printf '%s\n' "$slib" > "$tmp/.lib"
      mv -T "$tmp" "$SNAP" 2>/dev/null && new_cache=1
      rm -rf "$tmp"
    else
      touch -c "$SNAP" 2>/dev/null || true
    fi
    [ "$new_cache" = 1 ] && gc_cache
  else
    SNAP="$O/snap"
    local tmp="$SNAP.tmp$$"
    rm -rf "$tmp" && mkdir -p "$tmp"
    [ ${#sfs[@]} -gt 0 ] && cp -L "${sfs[@]}" "$tmp/"
    cp -L "$SPECS/$C.cfg" "$tmp/$C.cfg"
    for i in "${!LIB_DIRS[@]}"; do
      mkdir -p "$tmp/lib-$i"
      lfs=()
      for f in "${LIB_DIRS[$i]}"/*.tla; do [ -f "$f" ] && lfs+=("$f"); done
      [ ${#lfs[@]} -gt 0 ] && cp -L "${lfs[@]}" "$tmp/lib-$i/"
      slib="${slib:+$slib:}$SNAP/lib-$i"
    done
    printf '%s\n' "$slib" > "$tmp/.lib"
    rm -rf "$SNAP" && mv "$tmp" "$SNAP"
  fi
  SNAP_LIB=$(cat "$SNAP/.lib" 2>/dev/null || true)
}
write_replay() {
  classes
  client_bin || true
  daemon_paths
  snapshot_spec
  printf '%s\n' "$CLIENT" "$SOCK" "$LOCK" "$STD" "$IDLE" "$JAR:$CLS" "$SNAP" "$M" "$C" "$SNAP_LIB" > "$TARGET.replay"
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
init_lib_hashes() {
  LIB_DIRS=()
  LIB_HASHES=()
  LH=
  LIBH_FILE=
  [ -n "$TLA_LIBRARY" ] || return 0
  local -a ds=() all_fs=() dir_cnt=()
  local d f i j idx cnt dh
  local _ng=0 _old_lc=${LC_ALL-} _had_lc=${LC_ALL+1}
  shopt -q nullglob && _ng=1 || shopt -s nullglob
  LC_ALL=C
  IFS=: read -ra ds <<< "$TLA_LIBRARY"
  for d in "${ds[@]}"; do
    [ -d "$d" ] || continue
    LIB_DIRS+=("$d")
    cnt=0
    for f in "$d"/*.tla; do
      if [ -f "$f" ]; then
        all_fs+=("$f")
        cnt=$((cnt + 1))
      fi
    done
    dir_cnt+=("$cnt")
  done
  if [ -n "$_had_lc" ]; then LC_ALL=$_old_lc; else unset LC_ALL; fi
  [ "$_ng" = 1 ] || shopt -u nullglob
  [ ${#LIB_DIRS[@]} -gt 0 ] || return 0

  local _sig= _cf=
  if [ -z "$TLAC_NO_CACHE" ] && [ -d "$CACHE" ]; then
    local _st_ok=1 _st_out=
    if [ ${#all_fs[@]} -gt 0 ]; then
      _st_out=$(stat -L -c 'F %s:%.Y:%.Z:%i:%n' -- "${all_fs[@]}" 2>/dev/null) || _st_ok=0
    fi
    if [ "$_st_ok" = 1 ]; then
      _sig=$( (
        for i in "${!LIB_DIRS[@]}"; do printf 'D\t%d\t%s\n' "${dir_cnt[$i]}" "${LIB_DIRS[$i]}"; done
        printf '%s\n' "$_st_out"
      ) | sha256sum | cut -c1-32)
      _cf="$CACHE/libh-$_sig"
      if [ -r "$_cf" ]; then
        local -a _lines=()
        if mapfile -t _lines < "$_cf" 2>/dev/null && [ "${#_lines[@]}" -eq $(( ${#LIB_DIRS[@]} + 1 )) ] && [ -n "${_lines[0]}" ]; then
          LH=${_lines[0]}
          LIB_HASHES=("${_lines[@]:1}")
          LIBH_FILE=$_cf
          return 0
        fi
      fi
    fi
  fi

  local -a _fhs=()
  if [ ${#all_fs[@]} -gt 0 ]; then
    mapfile -t _fhs < <(sha256sum -- "${all_fs[@]}" 2>/dev/null)
  fi
  local _batch_ok=0
  [ "${#_fhs[@]}" -eq "${#all_fs[@]}" ] && _batch_ok=1
  idx=0
  for i in "${!LIB_DIRS[@]}"; do
    d=${LIB_DIRS[$i]}
    cnt=${dir_cnt[$i]}
    if [ "$cnt" -eq 0 ]; then
      dh=e3b0c44298fc1c149afbf4c8996fb924
    elif [ "$_batch_ok" = 1 ]; then
      local _esc=0
      for ((j = 0; j < cnt; j++)); do
        case "${_fhs[$((idx + j))]}" in \\*) _esc=1; break ;; esac
      done
      if [ "$_esc" = 0 ]; then
        dh=$(for ((j = 0; j < cnt; j++)); do
          f=${all_fs[$((idx + j))]}
          printf '%s  %s\n' "${_fhs[$((idx + j))]%% *}" "${f##*/}"
        done | sha256sum | cut -c1-32)
      else
        dh=$( (
          LC_ALL=C
          cd "$d" || exit 0
          shopt -s nullglob
          fs=()
          for f in *.tla; do [ -f "$f" ] && fs+=("$f"); done
          [ ${#fs[@]} -gt 0 ] && sha256sum -- "${fs[@]}"
        ) | sha256sum | cut -c1-32)
      fi
    else
      dh=$( (
        LC_ALL=C
        cd "$d" || exit 0
        shopt -s nullglob
        fs=()
        for f in *.tla; do [ -f "$f" ] && fs+=("$f"); done
        [ ${#fs[@]} -gt 0 ] && sha256sum -- "${fs[@]}"
      ) | sha256sum | cut -c1-32)
    fi
    idx=$((idx + cnt))
    LIB_HASHES+=("$dh")
  done
  LH=$(printf '%s\n' "${LIB_HASHES[@]}" | sha256sum | cut -c1-32)
  if [ -n "$_cf" ] && [ -w "$CACHE" ]; then
    LIBH_TMP="$_cf.tmp.$$"
    if printf '%s\n' "$LH" "${LIB_HASHES[@]}" > "$LIBH_TMP" 2>/dev/null && mv -f "$LIBH_TMP" "$_cf" 2>/dev/null; then
      LIBH_FILE=$_cf
      LIBH_TMP=
    else
      rm -f "$LIBH_TMP"
      LIBH_TMP=
    fi
  fi
}
probe_lto() {
  if [ ! -f "$LIB/lto" ]; then
    local v=0
    if ! $CC -dM -E -x c /dev/null 2> /dev/null | grep -q __clang__ &&
      $CC -flto=2 -flto-partition=balanced -x c - -c -o /dev/null < /dev/null > /dev/null 2>&1; then
      v=1
    fi
    if [ -d "$LIB" ] && [ -w "$LIB" ]; then
      printf '%s\n' "$v" > "$LIB/lto.tmp$$" 2>/dev/null && mv -f "$LIB/lto.tmp$$" "$LIB/lto" 2>/dev/null || rm -f "$LIB/lto.tmp$$"
    fi
    LTO_OK=$v
  else
    read -r LTO_OK < "$LIB/lto" 2>/dev/null || LTO_OK=0
  fi
}
single_mf() {
  SMF=$MF
  local sz
  sz=$(stat -c '%s' "$O/model.c" 2>/dev/null || wc -c < "$O/model.c")
  if [ -z "$TLAC_LTO" ] && [ -z "$FUZZ_LIB" ] && [ "$CJ" -gt 1 ] && [ "${sz:-0}" -ge 102400 ]; then
    probe_lto
    [ "$LTO_OK" = 1 ] && SMF="$MF -flto=$CJ -flto-partition=balanced"
  fi
}
JOPTS=(-Xss16m -Djava.io.tmpdir="$O/tmp")
[ -n "$TLA_LIBRARY" ] && JOPTS+=(-DTLA-Library="$TLA_LIBRARY")
init_lib_hashes
K=$( (echo "$M $CC $CCV $JV $LK $JH${TLAC_MAX:+ max $TLAC_MAX}${TLAC_WORK_CYCLE:+ wc $TLAC_WORK_CYCLE}${TLAC_WORK_MACRO:+ wm $TLAC_WORK_MACRO}${TLAC_WORK_ACTION:+ wa $TLAC_WORK_ACTION}${WORK64_ON:+ w64}${TLAC_NOFAST:+ nofast}${TLAC_EAGER_FCN:+ eagerfcn}${TLAC_ASSERT_LAZY:+ assertlazy}${TLAC_ORACLE:+ oracle}${FUZZ_LIB:+ fuzzlib}${TLA_LIBRARY:+ lib $TLA_LIBRARY $LH}"; cat "$HERE"/*.java "$HERE/tlac.sh" "$SPECS"/*.tla "$SPECS/$C.cfg") | sha256sum | cut -c1-32)
if [ -n "$FUZZ_LIB" ]; then
  TARGET="$O/libtlac_model.a"; KEYF="$O/fuzzlib.key"; RT_B=fuzz_rt.o; RT_C=fuzz_rt.c
else
  TARGET="$O/model"; KEYF="$O/model.key"; RT_B=bfs.o; RT_C=bfs.c
fi
NEED_BUILD=1
if [ -n "$TLAC_NO_CACHE" ]; then
  :
elif [ -n "$FUZZ_LIB" ]; then
  [ -f "$TARGET" ] && [ -f "$O/fuzz_rt.h" ] && [ "$(cut -d" " -f1 "$KEYF" 2>/dev/null)" = "$K" ] && NEED_BUILD=0
else
  if [ -x "$TARGET" ] && [ -f "$TARGET.replay" ] && [ "$(cut -d" " -f1 "$KEYF" 2>/dev/null)" = "$K" ]; then
    RCP=$(sed -n '6p' "$TARGET.replay")
    RCLS=${RCP##*:}
    RSNAP=$(sed -n '7p' "$TARGET.replay")
    RLIB=$(sed -n '10p' "$TARGET.replay")
    if [ -n "$RCLS" ] && [ -d "$RCLS" ] && [ -f "$RCLS/TlacReplay.class" ] && [ -n "$RSNAP" ] && [ -d "$RSNAP" ] && [ -f "$RSNAP/$C.cfg" ]; then
      NEED_BUILD=0
      if [ -n "$RLIB" ]; then
        IFS=: read -ra _rls <<< "$RLIB"
        for _rd in "${_rls[@]}"; do
          [ -d "$_rd" ] || { NEED_BUILD=1; break; }
        done
      fi
    fi
  fi
fi
if [ "$NEED_BUILD" = 0 ]; then
  BT=$(cut -d" " -f2 "$KEYF")
else
  rm -f "$KEYF"
  [ -n "$FUZZ_LIB" ] && rm -f "$TARGET"
  T0=$(date +%s.%N)
  RTP=
  if [ ! -f "$LIB/$RT_B" ]; then
    (
      mkdir -p "$LIB.tmp$$"
      $CC $CF -c "$RT/tlac.c" -o "$LIB.tmp$$/tlac.o" > "$O/rt1.log" 2>&1 &
      P1=$!
      $CC $CF -c "$RT/$RT_C" -o "$LIB.tmp$$/$RT_B" > "$O/rt2.log" 2>&1 &
      P2=$!
      v=0
      if ! $CC -dM -E -x c /dev/null 2> /dev/null | grep -q __clang__ &&
        $CC -flto=2 -flto-partition=balanced -x c - -c -o /dev/null < /dev/null > /dev/null 2>&1; then
        v=1
      fi
      printf '%s\n' "$v" > "$LIB.tmp$$/lto"
      wait $P1; A=$?; wait $P2; B=$?
      [ $A = 0 ] && [ $B = 0 ] && mv -T "$LIB.tmp$$" "$LIB" 2> /dev/null && gc_cache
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
  if [ -n "$FUZZ_LIB" ]; then
    $CC $MF -I "$RT" -c "$O/model.c" -o "$O/model.o" >> "$O/cc.log" 2>&1 &
    wait $! || {
      echo "$C | compile error | $(head -c 300 "$O/cc.log" | tr '\n' ' ') | ? | trace 0 states"; exit 5; }
    ${AR:-ar} rcs "$TARGET" "$O/model.o" "$LIB/$TO" "$LIB/$FO" >> "$O/cc.log" 2>&1 || {
      echo "$C | archive error | $(head -c 300 "$O/cc.log" | tr '\n' ' ') | ? | trace 0 states"; exit 5; }
    cp "$RT/fuzz_rt.h" "$O/fuzz_rt.h"
  else
    single_mf
    BK=
    BIN_CACHE=
    if [ -z "$TLAC_NO_CACHE" ] && [ -d "$CACHE" ]; then
      BK=$( (
        printf 'cc=%s\nccv=%s\ncf=%s\nmf=%s\nsmf=%s\nlk=%s\nto=%s\nbo=%s\nlto=%s\ncflags=%s\ndisk=%s\ndm=%s\nnf=%s\nst=%s\ndot=%s\ncnt=%s\nal=%s\nor=%s\nw64=%s\ncls=%s\nck=%s\njh=%s\n' \
          "$CC" "$CCV" "$CF" "$MF" "$SMF" "$LK" "$TO" "$BO" "${TLAC_LTO:+1}" "${CFLAGS:-}" \
          "${TLAC_DISK:+1}" "${TLAC_DISK_MEM:+1}" "${TLAC_NOFAST:+1}" "${TLAC_STATS:+1}" \
          "${TLAC_DUMP_DOT:+1}" "${TLAC_COUNT:+1}" "${TLAC_ASSERT_LAZY:+1}" "${TLAC_ORACLE:+1}" \
          "${WORK64_ON:+1}" \
          "$(basename "$CLS")" "$(cat "$CLS/cls.key" 2>/dev/null)" "$JH"
        cat "$O/model.c"
      ) | sha256sum | cut -d' ' -f1 )
      BIN_CACHE="$CACHE/bin-$BK"
    fi
    BIN_HIT=0
    if [ -n "$BIN_CACHE" ] && [ -s "$BIN_CACHE" ]; then
      if cp "$BIN_CACHE" "$TARGET.tmp.$$" 2>/dev/null && chmod +x "$TARGET.tmp.$$" && mv -f "$TARGET.tmp.$$" "$TARGET"; then
        touch -c "$BIN_CACHE" 2>/dev/null || true
        BIN_HIT=1
      else
        rm -f "$TARGET.tmp.$$"
      fi
    fi
    if [ "$BIN_HIT" = 0 ]; then
      $CC $SMF -I "$RT" "$O/model.c" "$LIB/$TO" "$LIB/$BO" -o "$TARGET.tmp.$$" >> "$O/cc.log" 2>&1 &
      wait $! || {
        rm -f "$TARGET.tmp.$$"
        echo "$C | compile error | $(head -c 300 "$O/cc.log" | tr '\n' ' ') | ? | trace 0 states"; exit 5; }
      mv -f "$TARGET.tmp.$$" "$TARGET"
      if [ -n "$BIN_CACHE" ] && [ -d "$CACHE" ] && [ -w "$CACHE" ]; then
        if cp "$TARGET" "$BIN_CACHE.tmp.$$" 2>/dev/null && chmod +x "$BIN_CACHE.tmp.$$" 2>/dev/null && mv -f "$BIN_CACHE.tmp.$$" "$BIN_CACHE" 2>/dev/null; then
          gc_cache
        else
          rm -f "$BIN_CACHE.tmp.$$"
        fi
      fi
    fi
    write_replay
  fi
  T1=$(date +%s.%N)
  BT=$(awk "BEGIN{printf \"%.1f\", $T1 - $T0}")
  echo "$K $BT" > "$KEYF"
fi
[ -n "$FUZZ_LIB" ] && { echo "$C | fuzz-lib | $TARGET | build ${BT}s"; exit 0; }
[ -n "$TLAC_BUILD_ONLY" ] && { echo "$C | built | $O/model | ? | trace 0 states | build ${BT}s"; exit 0; }
[ -n "$TLAC_ORACLE" ] && { oracle_classes; export TLAC_ORACLE_CMD="$(printf '%q ' java -XX:+UseSerialGC -Xmx2g "${JOPTS[@]}" -cp "$JAR:$ORACLE_CLS" Oracle "$SPECS" "$M" "$C")"; }
run_model
