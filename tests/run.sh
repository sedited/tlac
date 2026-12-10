#!/usr/bin/env bash
D=$(cd "$(dirname "$0")" && pwd)
T=$D/../tlac.sh
CAP=${CAP:-60}
E=$D/expect.tsv
J=${TLAC_BUILD_JOBS:-$(nproc)}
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
th() { case "$1" in *_w1) echo 1 ;; *) echo "$TLAC_THREADS" ;; esac; }
sp() { case "$1" in */*) echo "$D/specs/${1%/*} ${1##*/}" ;; *) echo "$D/specs $1" ;; esac; }
tail -n +2 "$E" | awk -F'\t' '$6 != "refused" {print $2, $1}' | while read -r M C; do echo $(sp "$M") "$C"; done | xargs -P "$J" -n 3 env TLAC_BUILD_ONLY=1 "$T" > /dev/null
P=0; F=0
while IFS=$'\t' read -r C M V N R W; do
  read -r SD MM <<< "$(sp "$M")"
  L=$(TLAC_THREADS=$(th "$C") "$T" "$SD" "$MM" "$C" "$CAP" < /dev/null)
  RC=$?
  IFS='|' read -r _ A GV GS GT _ <<< "$L"
  A=$(echo $A); GV=$(echo $GV)
  GN=$(echo "$GS" | grep -oE '[0-9,]+' | tr -d ,); GR=$(echo "$GT" | grep -oE '[0-9]+')
  if [ "$W" = refused ]; then
    OK=$([ $RC = 4 ] && [ "$A" = refused ] && echo y)
  else
    EC=$(class "$V")
    OK=$([ "$(class "$GV")" = "$EC" ] && { { [ "$EC" != pass ] && [ "$C" = "${C%_w1}" ]; } || [ "$GN" = "$N" ]; } && { [ "$R" = 0 ] || [ "${GR:-0}" -le "$R" ]; } && echo y)
  fi
  if [ -n "$OK" ]; then P=$((P + 1)); echo "ok   $C"; else F=$((F + 1)); echo "FAIL $C | expected $V | $N | trace $R | $W"; echo "     $L"; fi
done < <(tail -n +2 "$E")
echo "$P passed, $F failed"
[ $F = 0 ]
