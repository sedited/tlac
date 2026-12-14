#!/usr/bin/env bash
D=$(cd "$(dirname "$0")" && pwd)
T=$D/../tlac.sh
CAP=${CAP:-60}
E=$D/expect.tsv
class() {
  case "$1" in
    "Model checking completed"*) echo pass ;;
    *"Invariant "*" is violated"*) echo "invariant $(echo "$1" | grep -oE 'Invariant [A-Za-z0-9_]+' | cut -d' ' -f2)" ;;
    *"Action property "*) echo "property $(echo "$1" | grep -oE 'property [A-Za-z0-9_]+' | cut -d' ' -f2)" ;;
    *"Temporal properties were violated"*) echo temporal ;;
    *"Deadlock reached"*) echo deadlock ;;
    *Assert*) echo assert ;;
    "Error:"*) echo error ;;
    *) echo "other: $1" ;;
  esac
}
th() { case "$1" in *_w1) echo 1 ;; *) echo "${TLAC_THREADS:-2}" ;; esac; }
sp() { case "$1" in */*) echo "$D/specs/${1%/*} ${1##*/}" ;; *) echo "$D/specs $1" ;; esac; }
mcpath() { local N; N=$(basename "$1"); [ "$N" = specs ] && N=$(basename "$(dirname "$1")"); echo "$2/tlac/$N/$3/model.c"; }
trace_ok() {
  case "$1" in
    pass) [ "$2" = 0 ] && [ "${3:-0}" = 0 ] ;;
    temporal) [ "${3:-0}" -gt 0 ] && [ "${3:-0}" -le "$2" ] ;;
    *) [ "${3:-0}" = "$2" ] ;;
  esac
}
if [ "$1" = --one ]; then
  IDX=$2
  IFS=$'\t' read -r C M V N R WF _ < <(sed -n "${IDX}p" "$W/rows")
  read -r SD MM <<< "$(sp "$M")"
  L=$(TLA_OUT="$W/out" TLAC_ASSERT_LAZY=1 TLAC_CC_JOBS=${TLAC_CC_JOBS:-1} TLAC_THREADS=$(th "$C") "$T" "$SD" "$MM" "$C" "$CAP" < /dev/null)
  RC=$?
  IFS='|' read -r _ _ GV GS GT _ <<< "$L"
  GV=$(echo $GV)
  GN=$(echo "$GS" | grep -oE '[0-9,]+' | tr -d ,); GR=$(echo "$GT" | grep -oE '[0-9]+')
  EC=$(class "$V")
  WHY=
  [ "$RC" = 6 ] && WHY="internal error (exit 6)"
  [ "$RC" -ge 129 ] && [ "$RC" -le 192 ] && WHY="signal $((RC - 128)) (exit $RC)"
  if [ -z "$WHY" ]; then
    [ "$(class "$GV")" = "$EC" ] || WHY="class $(class "$GV"), expected $EC"
  fi
  if [ -z "$WHY" ] && { [ "$EC" = pass ] || [ "$C" != "${C%_w1}" ]; } && [ "$GN" != "$N" ]; then
    WHY="distinct ${GN:-?}, expected $N"
  fi
  if [ -z "$WHY" ] && ! trace_ok "$EC" "$R" "$GR"; then
    WHY="trace ${GR:-0}, expected $R"
  fi
  if [ -z "$WHY" ]; then
    echo "1 0" > "$W/res/$IDX.st"
    echo "ok   $C" > "$W/res/$IDX.out"
  else
    echo "0 1" > "$W/res/$IDX.st"
    { echo "FAIL $C | expected $EC | $N | trace $R | $WHY"; echo "     $L"; } > "$W/res/$IDX.out"
  fi
  exit 0
fi
J=${TLAC_BUILD_JOBS:-$(nproc)}
RJ=${TLAC_RUN_JOBS:-$(( J > 48 ? 48 : J ))}
if [ -z "$TLA_OUT" ]; then if [ -d "$D/../../../models" ]; then TLA_OUT=$D/../../../out; else TLA_OUT=$PWD/out; fi; fi
TLA_OUT=$(realpath -m "$TLA_OUT")
export W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
export CAP
mkdir -p "$W/res" "$W/out"
: > "$W/missing"
while IFS=$'\t' read -r C M V N R WF REST; do
  [ -n "$C" ] && [ "$WF" != refused ] || continue
  read -r SD MM <<< "$(sp "$M")"
  MC=$(mcpath "$SD" "$TLA_OUT" "$C")
  [ -f "$MC" ] || printf '%s\n%s\n%s\n' "$SD" "$MM" "$C" >> "$W/missing"
done < <(tail -n +2 "$E")
if [ -s "$W/missing" ]; then
  xargs -P "$J" -n 3 env TLA_OUT="$TLA_OUT" TLAC_CC_JOBS=${TLAC_CC_JOBS:-1} TLAC_BUILD_ONLY=1 "$T" < "$W/missing" > /dev/null
fi
: > "$W/rows"
while IFS=$'\t' read -r C M V N R WF REST; do
  [ -n "$C" ] && [ "$WF" != refused ] || continue
  read -r SD MM <<< "$(sp "$M")"
  MC=$(mcpath "$SD" "$TLA_OUT" "$C")
  if [ -f "$MC" ] && head -4 "$MC" | grep -q '^#define TLAC_LAZY_FCN'; then
    printf '%s\t%s\t%s\t%s\t%s\t%s\n' "$C" "$M" "$V" "$N" "$R" "$WF" >> "$W/rows"
  fi
done < <(tail -n +2 "$E")
CNT=$(wc -l < "$W/rows")
[ "$CNT" -gt 0 ] || { echo "FAIL no TLAC_LAZY_FCN rows found"; exit 1; }
awk -F'\t' '{print $2, $1}' "$W/rows" | while read -r M C; do echo $(sp "$M") "$C"; done | xargs -P "$J" -n 3 env TLA_OUT="$W/out" TLAC_ASSERT_LAZY=1 TLAC_CC_JOBS=${TLAC_CC_JOBS:-1} TLAC_BUILD_ONLY=1 "$T" > /dev/null
seq 1 "$CNT" | xargs -P "$RJ" -n 1 "$0" --one
P=0; F=0
for ((i = 1; i <= CNT; i++)); do
  cat "$W/res/$i.out"
  read -r p f < "$W/res/$i.st"
  P=$((P + p)); F=$((F + f))
done
echo "$P passed, $F failed ($CNT lazy configs)"
[ $F = 0 ]
