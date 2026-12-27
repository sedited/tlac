#!/usr/bin/env bash
_d=${0%/*}; [ "$_d" = "$0" ] && _d=.; [ -z "$_d" ] && _d=/
case "$_d" in
  /*) case "$_d/" in */./*|*/../*) HERE=$(cd "$_d" && pwd) ;; *) HERE=$_d ;; esac ;;
  *) HERE=$(cd "$_d" && pwd) ;;
esac
[ $# -ge 3 ] || { echo "usage: tlac.sh <specdir|model> <Module> <config> [cap s]"; exit 2; }
NAME_ARG=$1; NAME=$1; M=$2; _c=${3%.cfg}; _c=${_c%/}; C=${_c##*/}; CAP=${4:-300}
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
DK=
kill_tree() { local c; for c in $(ps -o pid= --ppid "$1" 2> /dev/null); do kill_tree "$c" "$2"; done; kill -"$2" "$1" 2> /dev/null; }
stop() {
  trap 'for c in $(ps -o pid= --ppid $$); do kill_tree "$c" KILL; done; exit "$1"' INT TERM HUP
  for c in $(ps -o pid= --ppid $$); do kill_tree "$c" TERM; done
  wait
  [ -n "$LIB" ] && rm -rf "$LIB.tmp$$" "$LIB"/tlac_*.o.tmp$$ "$LIB"/bfs_*.o.tmp$$ "$LIB"/fuzz_rt_*.o.tmp$$ "$LIB"/lto.tmp$$
  [ -n "$CACHE" ] && rm -rf "$CACHE"/*.cache.tmp.$$ "$CACHE/client.cur.tmp.$$"
  local -a _rm=()
  [ -n "$CLS" ] && _rm+=("$CLS.tmp$$")
  [ -n "$CLIENT" ] && _rm+=("$CLIENT.tmp$$")
  [ -n "$ORACLE_CLS" ] && _rm+=("$ORACLE_CLS.tmp$$")
  [ -n "$TARGET" ] && _rm+=("$TARGET.tmp.$$")
  [ -n "$BIN_CACHE" ] && _rm+=("$BIN_CACHE.tmp.$$")
  [ -n "$SNAP" ] && _rm+=("$SNAP.tmp$$")
  [ -n "$SNAP_LIB_TMP" ] && _rm+=("$SNAP_LIB_TMP")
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
if [ -n "${TLAC_RUN_ONLY:-}" ] && [ -z "${TLAC_BUILD_ONLY:-}" ] && [ -z "${TLAC_ORACLE:-}" ] && [ -z "${TLAC_FUZZ_LIB:-}" ] && [ -z "${TLAC_LIB_ONLY:-}" ]; then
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
  if [ -x "$O/model" ]; then
    BT=0.0
    if [ -r "$O/model.key" ]; then
      read -r _ _bt < "$O/model.key" 2>/dev/null || true
      [ -n "${_bt:-}" ] && BT=$_bt
    fi
    run_model
  fi
  NAME=$NAME_ARG
fi
JAR=$TLA2TOOLS
[ -n "$JAR" ] || for J in "$HERE/tla2tools.jar" "$HERE/../tla2tools.jar"; do [ -f "$J" ] && { JAR=$J; break; }; done
[ -f "$JAR" ] || { echo "no tla2tools.jar: run $HERE/fetch-tlc.sh or set TLA2TOOLS"; exit 2; }
RT=$HERE/rt
CC=${CC:-cc}
FUZZ_LIB=${TLAC_FUZZ_LIB:-$TLAC_LIB_ONLY}
CJ=${TLAC_CC_JOBS:-8}
case $CJ in ''|*[!0-9]*) echo "invalid TLAC_CC_JOBS: $CJ" >&2; exit 2 ;; esac
CACHE=${TLAC_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/tlac}
if [ ! -d "$CACHE" ] || [ ! -w "$CACHE" ]; then
  mkdir -p "$CACHE" 2> /dev/null && [ -w "$CACHE" ] || {
    if [ -d "$HERE/../../models" ]; then _od=$HERE/../../out; else _od=$PWD/out; fi
    _od=$(realpath -m "${TLA_OUT:-$_od}")
    CACHE=$_od/tlac
    mkdir -p "$CACHE" 2> /dev/null || true
  }
fi
_CLIENT_SRCH=
compile_client() {
  local dst=$1
  [ -n "$_CLIENT_SRCH" ] || _CLIENT_SRCH=$(sha256sum "$HERE/tlac_client.c" | cut -c1-64)
  $CC -O2 -std=gnu11 -DTLAC_CLIENT_SRC_HASH="\"$_CLIENT_SRCH\"" "$HERE/tlac_client.c" -o "$dst.tmp$$" > /dev/null 2>&1 && mv -f "$dst.tmp$$" "$dst"
  rm -f "$dst.tmp$$"
  if [ -x "$dst" ]; then
    if [ -z "$TLAC_NO_CACHE" ] && [ -d "$CACHE" ] && [ -w "$CACHE" ]; then
      printf '%s\n' "$dst" > "$CACHE/client.cur.tmp.$$" 2>/dev/null && mv -f "$CACHE/client.cur.tmp.$$" "$CACHE/client.cur" 2>/dev/null || rm -f "$CACHE/client.cur.tmp.$$"
    fi
    return 0
  fi
  return 1
}
_PREP_STATUS=
_PREP_ERR=
run_prep() {
  _PREP_STATUS=
  _PREP_ERR=
  local -a _p=()
  mapfile -d '' -t _p < <("$1" --prep "$HERE" "$CACHE" "$NAME_ARG" "$M" "$C" "$JAR" "$PWD" 2>/dev/null)
  _PREP_STATUS=${_p[0]:-}
  if [ "$_PREP_STATUS" = ERR ]; then
    _PREP_ERR=${_p[1]:-}
    return 0
  elif [ "$_PREP_STATUS" = OK ] && [ "${#_p[@]}" -ge 28 ]; then
    SPECS=${_p[1]}; NAME=${_p[2]}; OUTD=${_p[3]}; O=${_p[4]}
    CCV=${_p[5]}; ARCHF=${_p[6]}; CF=${_p[7]}; MF=${_p[8]}; LDF=${_p[9]}
    LK=${_p[10]}; LIB=${_p[11]}; JV=${_p[12]}; JH=${_p[13]}; CLS=${_p[14]}
    DK=${_p[15]}; CLIENT=${_p[16]}; WORK_ON=${_p[17]}; WORK64_ON=${_p[18]}
    LH=${_p[19]}; K=${_p[20]}; TARGET=${_p[21]}; KEYF=${_p[22]}
    RT_B=${_p[23]}; RT_C=${_p[24]}; NEED_BUILD=${_p[25]}; BT=${_p[26]}
    local _nlib=${_p[27]} _i
    LIB_DIRS=()
    LIB_HASHES=()
    for ((_i = 0; _i < _nlib; _i++)); do
      LIB_DIRS+=("${_p[$((28 + _i * 2))]}")
      LIB_HASHES+=("${_p[$((29 + _i * 2))]}")
    done
    return 0
  fi
  return 1
}
_PREPC=
_NEED_GC_CLIENT=0
if [ -r "$CACHE/client.cur" ]; then
  IFS= read -r _PREPC < "$CACHE/client.cur" 2>/dev/null || _PREPC=
  case "$_PREPC" in *.tmp*) _PREPC= ;; esac
  if [ -n "$_PREPC" ] && [ -x "$_PREPC" ] && [ -f "$_PREPC" ]; then
    if run_prep "$_PREPC"; then
      touch -c "$_PREPC" 2>/dev/null || true
    else
      _PREPC=
    fi
  else
    _PREPC=
  fi
fi
if [ -z "$_PREPC" ]; then
  for _f in "$CACHE"/client-*; do
    case "$_f" in *.tmp*) continue ;; esac
    if [ -x "$_f" ] && [ -f "$_f" ]; then
      if run_prep "$_f"; then
        _PREPC=$_f
        touch -c "$_PREPC" 2>/dev/null || true
        if [ -z "$TLAC_NO_CACHE" ] && [ -d "$CACHE" ] && [ -w "$CACHE" ]; then
          printf '%s\n' "$_PREPC" > "$CACHE/client.cur.tmp.$$" 2>/dev/null && mv -f "$CACHE/client.cur.tmp.$$" "$CACHE/client.cur" 2>/dev/null || rm -f "$CACHE/client.cur.tmp.$$"
        fi
        break
      fi
    fi
  done
fi
if [ -z "$_PREPC" ]; then
  _bccv=$($CC --version 2>&1 | head -n 1)
  _bck=$( (echo "$CC $_bccv"; cat "$HERE/tlac_client.c") | sha256sum | cut -c1-16)
  CLIENT=$CACHE/client-$_bck
  compile_client "$CLIENT" || { echo "failed to compile tlac_client.c" >&2; exit 5; }
  _NEED_GC_CLIENT=1
  _PREPC=$CLIENT
  run_prep "$_PREPC" || { echo "tlac_client --prep failed" >&2; exit 5; }
fi
if [ "$_PREP_STATUS" = ERR ]; then
  echo "$_PREP_ERR"
  exit 2
fi
gc_cache() {
  [ -n "${TLAC_SKIP_GC:-}" ] && return 0
  local grace=${TLAC_CACHE_GRACE_SEC:-300}
  local max_bin=${TLAC_CACHE_MAX_BIN:-128}
  local max_pch=${TLAC_CACHE_MAX_PCH:-128}
  local max_obj=${TLAC_CACHE_MAX_OBJ:-2048}
  (
    flock -n 9 || exit 0
    local now p k f mt lim keep _sl
    now=$(date +%s)
    for p in classes rt client oracle bin snap snaplib libh obj; do
      lim=6
      case "$p" in
        bin|snap|snaplib|libh) lim=$max_bin ;;
        obj) lim=$max_obj ;;
      esac
      k=0
      while IFS= read -r f; do
        [ -n "$f" ] || continue
        case "$f" in
          *.tmp*)
            mt=$(stat -c '%Y' "$f" 2>/dev/null) || continue
            if [ "$grace" -eq 0 ] || [ $((now - mt)) -gt "$grace" ]; then
              rm -rf "$f"
            fi
            continue
            ;;
        esac
        k=$((k + 1))
        [ "$k" -le "$lim" ] && continue
        [ "$f" = "$CLS" ] || [ "$f" = "$LIB" ] || [ "$f" = "$CLIENT" ] || [ "$f" = "$_PREPC" ] || [ "$f" = "$ORACLE_CLS" ] || [ "$f" = "$BIN_CACHE" ] || [ "$f" = "$SNAP" ] && continue
        keep=0
        for _sl in "${SNAP_LIBS[@]}"; do
          [ "$f" = "$_sl" ] && { keep=1; break; }
        done
        [ "$keep" = 1 ] && continue
        mt=$(stat -c '%Y' "$f" 2>/dev/null) || continue
        if [ "$grace" -eq 0 ] || [ $((now - mt)) -gt "$grace" ]; then
          rm -rf "$f"
        fi
      done < <(find "$CACHE" -maxdepth 1 -mindepth 1 -name "$p-*" -printf '%T@\t%p\n' 2>/dev/null | LC_ALL=C sort -t$'\t' -k1,1rn | cut -f2-)
    done
    k=0
    while IFS= read -r f; do
      [ -n "$f" ] || continue
      case "$f" in
        *.tmp*)
          mt=$(stat -c '%Y' "$f" 2>/dev/null) || continue
          if [ "$grace" -eq 0 ] || [ $((now - mt)) -gt "$grace" ]; then
            rm -rf "$f"
          fi
          continue
          ;;
      esac
      k=$((k + 1))
      [ "$k" -le "$max_pch" ] && continue
      mt=$(stat -c '%Y' "$f" 2>/dev/null) || continue
      if [ "$grace" -eq 0 ] || [ $((now - mt)) -gt "$grace" ]; then
        rm -rf "$f" "${f%.pch}.h"
      fi
    done < <(find "$CACHE" -maxdepth 1 -mindepth 1 \( -name 'pch-*.pch' -o -name 'pch-*.tmp*' \) -printf '%T@\t%p\n' 2>/dev/null | LC_ALL=C sort -t$'\t' -k1,1rn | cut -f2-)
    while IFS= read -r f; do
      [ -n "$f" ] || continue
      [ -e "${f%.h}.pch" ] && continue
      mt=$(stat -c '%Y' "$f" 2>/dev/null) || continue
      if [ "$grace" -eq 0 ] || [ $((now - mt)) -gt "$grace" ]; then
        rm -rf "$f"
      fi
    done < <(find "$CACHE" -maxdepth 1 -mindepth 1 -name 'pch-*.h' 2>/dev/null)
  ) 9>"$CACHE/.gc.lock" 2>/dev/null || true
}
[ "$_NEED_GC_CLIENT" = 1 ] && gc_cache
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
  DK=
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
  if [ -x "$CLIENT" ]; then
    touch -c "$CLIENT" 2>/dev/null || true
    return 0
  fi
  compile_client "$CLIENT" && gc_cache
  [ -x "$CLIENT" ]
}
daemon_paths() {
  local dk=$DK
  if [ -z "$dk" ]; then
    dk=$( (echo "$JH $JV"; cat "$CLS/cls.key") | sha256sum | cut -c1-16)
    DK=$dk
  fi
  DDIR=$CACHE/d-$dk
  SOCK=$DDIR/s
  LOCK=$DDIR/l
  STD=$CACHE/std-$JH
  IDLE=${TLAC_DAEMON_IDLE:-60}
}
run_front() {
  classes
  local wf_ok=1 ns= f6="${TLAC_NOFAST:+1}"
  [ -n "${TLAC_NO_SHARD:-}" ] && [ "$TLAC_NO_SHARD" != 0 ] && ns=1
  if [ -n "$WORK_ON" ]; then
    case "$TLAC_WORK_CYCLE$TLAC_WORK_MACRO$TLAC_WORK_ACTION" in *$'\x1f'*) wf_ok=0 ;; esac
    f6="${TLAC_NOFAST:+1}"$'\x1f'"$TLAC_WORK_CYCLE"$'\x1f'"$TLAC_WORK_MACRO"$'\x1f'"$TLAC_WORK_ACTION"$'\x1f'"$ns"
  elif [ -n "$ns" ]; then
    f6="${TLAC_NOFAST:+1}"$'\x1f\x1f\x1f\x1f'"$ns"
  fi
  if [ -z "$TLAC_NO_DAEMON" ] && [ -z "$TLAC_DEBUG" ] && [ -z "$TLAC_EAGER_FCN" ] && [ "$wf_ok" = 1 ] && client_bin; then
    daemon_paths
    if [ ${#SOCK} -le 100 ]; then
      [ -d "$DDIR" ] || { mkdir -m 0700 -p "$DDIR" 2>/dev/null || true; chmod 0700 "$DDIR" 2>/dev/null || true; }
      "$CLIENT" "$SOCK" "$LOCK" "$STD" "$IDLE" "$JAR:$CLS" "$SPECS" "$M" "$C" "$O/model.c" "$TLA_LIBRARY" "$TLAC_MAX" "$f6" > "$O/front.log" 2>&1 &
      wait $!
      RC=$?
      [ $RC != 125 ] && return 0
    fi
  fi
  local -a tlac_cli=()
  [ -n "$ns" ] && tlac_cli+=(--no-shard)
  java "${JOPTS[@]}" -cp "$JAR:$CLS" Tlac "${tlac_cli[@]}" "$SPECS" "$M" "$C" "$O/model.c" > "$O/front.log" 2>&1 &
  wait $!
  RC=$?
}
snapshot_spec() {
  SNAP_LIBS=()
  client_bin || { echo "$C | snapshot failed: cannot build tlac_client" >&2; exit 5; }
  local _newc=0 _nsl=0 _i
  local -a _sargs=() _s=()
  for _i in "${!LIB_DIRS[@]}"; do
    _sargs+=("${LIB_DIRS[$_i]}" "${LIB_HASHES[$_i]}")
  done
  mapfile -d '' -t _s < <("$CLIENT" --snap "$CACHE" "$O" "$SPECS" "$C" "$LH" "${_sargs[@]}" 2>/dev/null)
  if [ "${_s[0]:-}" = OK ] && [ "${#_s[@]}" -ge 5 ] && [ -n "${_s[1]}" ]; then
    SNAP=${_s[1]}
    SNAP_LIB=${_s[2]}
    _newc=${_s[3]}
    _nsl=${_s[4]}
    for ((_i = 0; _i < _nsl; _i++)); do
      SNAP_LIBS+=("${_s[$((5 + _i))]}")
    done
  else
    echo "$C | snapshot failed" >&2
    exit 5
  fi
  [ "$_newc" = 1 ] && gc_cache
}
write_replay() {
  classes
  client_bin || true
  daemon_paths
  snapshot_spec
  printf '%s\n' "$CLIENT" "$SOCK" "$LOCK" "$STD" "$IDLE" "$JAR:$CLS" "$SNAP" "$M" "$C" "$SNAP_LIB" > "$TARGET.replay"
}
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
  local any= lazy= sf= suf= _i _l _tok
  local -a _toks=()
  if [ -r "$O/shards/manifest.txt" ]; then
    while IFS= read -r _l || [ -n "$_l" ]; do
      _l=${_l%$'\r'}
      case "$_l" in
        FLAGS=*)
          IFS=$' \t' read -ra _toks <<< "${_l#FLAGS=}"
          for _tok in "${_toks[@]}"; do
            case "$_tok" in
              -DTLAC_ANY|-DTLAC_ANY=*) any=1 ;;
              -DTLAC_LAZY_FCN|-DTLAC_LAZY_FCN=*) lazy=1 ;;
            esac
          done
          ;;
      esac
    done < "$O/shards/manifest.txt"
  elif [ -r "$O/model.c" ]; then
    {
      for _i in 1 2 3 4; do
        IFS= read -r _l || break
        _l=${_l%$'\r'}
        case "$_l" in
          "#define TLAC_ANY"*) any=1 ;;
          "#define TLAC_LAZY_FCN"*) lazy=1 ;;
        esac
      done
    } < "$O/model.c"
  fi
  [ -n "$any" ] && { sf="$sf -DTLAC_ANY"; suf="${suf}_any"; }
  [ -n "$lazy" ] && { sf="$sf -DTLAC_LAZY_FCN"; suf="${suf}_lazy"; }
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
  LINK_LDF=$LDF
  if [ -z "$TLAC_LTO" ] && [ -z "$FUZZ_LIB" ] && [ "$CJ" -gt 1 ]; then
    if [ -r "$LIB/lto" ]; then
      read -r LTO_OK < "$LIB/lto" 2>/dev/null || LTO_OK=0
      [ "$LTO_OK" = 1 ] || return 0
    fi
    local sz
    sz=$(stat -c '%s' "$O/model.c" 2>/dev/null || wc -c < "$O/model.c")
    if [ "${sz:-0}" -ge 102400 ]; then
      probe_lto
      if [ "$LTO_OK" = 1 ]; then
        SMF="$MF -flto=$CJ -flto-partition=balanced"
        LINK_LDF=
      fi
    fi
  fi
}
now_us() {
  if [ -n "${EPOCHREALTIME:-}" ]; then
    local _t=$EPOCHREALTIME
    _NOW_US=${_t%.*}${_t#*.}
  else
    local _t _ns
    _t=$(date +%s.%N)
    _ns=${_t#*.}
    _NOW_US=$(( ${_t%.*} * 1000000 + 10#${_ns:0:6} ))
  fi
}
JOPTS=(-Xss16m -Djava.io.tmpdir="$O/tmp")
[ -n "$TLA_LIBRARY" ] && JOPTS+=(-DTLA-Library="$TLA_LIBRARY")
if [ "$NEED_BUILD" != 0 ]; then
  rm -f "$KEYF"
  [ -n "$FUZZ_LIB" ] && rm -f "$TARGET"
  now_us; _T0_US=$_NOW_US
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
  rm -rf "$O/shards" "$O/model.c"
  run_front
  [ -z "$RTP" ] || wait $RTP
  front_rc
  if [ -n "$RTP" ]; then
    cat "$O"/rt?.log > "$O/cc.log" 2> /dev/null
    rm -f "$O"/rt?.log
  else
    : > "$O/cc.log"
  fi
  rt_obj
  if [ -n "$FUZZ_LIB" ]; then
    if [ -f "$O/shards/manifest.txt" ]; then
      client_bin || true
      _scli=$CLIENT
      [ -x "$_scli" ] || _scli=$_PREPC
      "$_scli" --build-shards "$O/shards/manifest.txt" "$TARGET" fuzz_lib "$CACHE" "$CCV" "$MF" "$RT" "" "$LIB/$TO" "$LIB/$FO" "$O/cc.log" "${TLAC_CC_JOBS:-0}" &
      wait $! || {
        echo "$C | compile error | $(head -c 300 "$O/cc.log" | tr '\n' ' ') | ? | trace 0 states"; exit 5; }
      cp "$RT/fuzz_rt.h" "$O/fuzz_rt.h"
      [ -z "$TLAC_NO_CACHE" ] && gc_cache
    else
      $CC $MF -I "$RT" -c "$O/model.c" -o "$O/model.o" >> "$O/cc.log" 2>&1 &
      wait $! || {
        echo "$C | compile error | $(head -c 300 "$O/cc.log" | tr '\n' ' ') | ? | trace 0 states"; exit 5; }
      ${AR:-ar} rcs "$TARGET" "$O/model.o" "$LIB/$TO" "$LIB/$FO" >> "$O/cc.log" 2>&1 || {
        echo "$C | archive error | $(head -c 300 "$O/cc.log" | tr '\n' ' ') | ? | trace 0 states"; exit 5; }
      cp "$RT/fuzz_rt.h" "$O/fuzz_rt.h"
    fi
  else
    _SHARDED=0
    if [ -f "$O/shards/manifest.txt" ]; then
      _SHARDED=1
      SMF=$MF
      LINK_LDF=$LDF
    else
      single_mf
    fi
    BK=
    BIN_CACHE=
    if [ -z "$TLAC_NO_CACHE" ] && [ -d "$CACHE" ]; then
      _clsk=
      [ -r "$CLS/cls.key" ] && IFS= read -r _clsk < "$CLS/cls.key" 2>/dev/null || true
      _sh_ok=1
      _sh_digest=
      if [ "$_SHARDED" = 1 ]; then
        client_bin || true
        _hcli=$CLIENT
        [ -x "$_hcli" ] || _hcli=$_PREPC
        _sh_digest=$("$_hcli" --hash-shards "$O/shards/manifest.txt" "$MF" 2>/dev/null) || _sh_ok=0
        [ -n "$_sh_digest" ] || _sh_ok=0
      fi
      if [ "$_sh_ok" = 1 ]; then
        BK=$( (
          printf 'cc=%s\nccv=%s\ncf=%s\nmf=%s\nsmf=%s\nlk=%s\nto=%s\nbo=%s\nlto=%s\ncflags=%s\ncpath=%s\ncinc=%s\ncomp=%s\nnixcc=%s\nnixcf=%s\nnixld=%s\nnixh=%s\nnixnn=%s\ndisk=%s\ndm=%s\nnf=%s\nst=%s\ndot=%s\ncnt=%s\nal=%s\nor=%s\nw64=%s\ncls=%s\nck=%s\njh=%s\nsh=%s\nshd=%s\n' \
            "$CC" "$CCV" "$CF" "$MF" "$SMF" "$LK" "$TO" "$BO" "${TLAC_LTO:+1}" "${CFLAGS:-}" \
            "${CPATH:-}" "${C_INCLUDE_PATH:-}" "${COMPILER_PATH:-}" \
            "${NIX_CC:-}" "${NIX_CFLAGS_COMPILE:-}" "${NIX_LDFLAGS:-}" \
            "${NIX_HARDENING_ENABLE:-}" "${NIX_ENFORCE_NO_NATIVE:-}" \
            "${TLAC_DISK:+1}" "${TLAC_DISK_MEM:+1}" "${TLAC_NOFAST:+1}" "${TLAC_STATS:+1}" \
            "${TLAC_DUMP_DOT:+1}" "${TLAC_COUNT:+1}" "${TLAC_ASSERT_LAZY:+1}" "${TLAC_ORACLE:+1}" \
            "${WORK64_ON:+1}" \
            "${CLS##*/}" "$_clsk" "$JH" "$_SHARDED" "$_sh_digest"
          [ "$_SHARDED" = 0 ] && [ -r "$O/model.c" ] && cat "$O/model.c"
        ) | sha256sum | cut -d' ' -f1 )
        BIN_CACHE="$CACHE/bin-$BK"
      fi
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
      if [ "$LINK_LDF" = "__PROBE__" ]; then
        _lto_act=0
        case "$CF" in *-flto=auto*) _lto_act=1 ;; esac
        client_bin || true
        _pbin=$CLIENT
        [ -x "$_pbin" ] || _pbin=$_PREPC
        LINK_LDF=$("$_pbin" --probe-lld "$CACHE" "$LIB" "$CCV" "$O/tmp" "$_lto_act" 2>/dev/null || true)
        LDF=$LINK_LDF
      fi
      if [ "$_SHARDED" = 1 ]; then
        client_bin || true
        _scli=$CLIENT
        [ -x "$_scli" ] || _scli=$_PREPC
        "$_scli" --build-shards "$O/shards/manifest.txt" "$TARGET" bin "$CACHE" "$CCV" "$MF" "$RT" "$LINK_LDF" "$LIB/$TO" "$LIB/$BO" "$O/cc.log" "${TLAC_CC_JOBS:-0}" &
        wait $! || {
          echo "$C | compile error | $(head -c 300 "$O/cc.log" | tr '\n' ' ') | ? | trace 0 states"; exit 5; }
      else
        $CC $SMF $LINK_LDF -I "$RT" "$O/model.c" "$LIB/$TO" "$LIB/$BO" -o "$TARGET.tmp.$$" >> "$O/cc.log" 2>&1 &
        wait $! || {
          rm -f "$TARGET.tmp.$$"
          echo "$C | compile error | $(head -c 300 "$O/cc.log" | tr '\n' ' ') | ? | trace 0 states"; exit 5; }
        mv -f "$TARGET.tmp.$$" "$TARGET"
      fi
      if [ -n "$BIN_CACHE" ] && [ -d "$CACHE" ] && [ -w "$CACHE" ]; then
        if cp "$TARGET" "$BIN_CACHE.tmp.$$" 2>/dev/null && chmod +x "$BIN_CACHE.tmp.$$" 2>/dev/null && mv -f "$BIN_CACHE.tmp.$$" "$BIN_CACHE" 2>/dev/null; then
          gc_cache
        else
          rm -f "$BIN_CACHE.tmp.$$"
        fi
      elif [ "$_SHARDED" = 1 ] && [ -z "$TLAC_NO_CACHE" ]; then
        gc_cache
      fi
    fi
    write_replay
  fi
  now_us; _T1_US=$_NOW_US
  _dt=$(( (_T1_US - _T0_US + 50000) / 100000 ))
  [ "$_dt" -lt 0 ] && _dt=0
  BT="$(( _dt / 10 )).$(( _dt % 10 ))"
  echo "$K $BT" > "$KEYF"
fi
[ -n "$FUZZ_LIB" ] && { echo "$C | fuzz-lib | $TARGET | build ${BT}s"; exit 0; }
[ -n "$TLAC_BUILD_ONLY" ] && { echo "$C | built | $O/model | ? | trace 0 states | build ${BT}s"; exit 0; }
[ -n "$TLAC_ORACLE" ] && { oracle_classes; export TLAC_ORACLE_CMD="$(printf '%q ' java -XX:+UseSerialGC -Xmx2g "${JOPTS[@]}" -cp "$JAR:$ORACLE_CLS" Oracle "$SPECS" "$M" "$C")"; }
run_model
