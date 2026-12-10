#!/usr/bin/env bash
D=$(cd "$(dirname "$0")" && pwd)
T=$D/../tlac.sh
CAP=${CAP:-60}
E=$D/expect.tsv
J=${TLAC_BUILD_JOBS:-$(nproc)}
if [ -z "$TLA_OUT" ]; then if [ -d "$D/../../../models" ]; then TLA_OUT=$D/../../../out; else TLA_OUT=$PWD/out; fi; fi
export TLA_OUT=$(realpath -m "$TLA_OUT")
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
declare -A XC XL TE TT
while IFS=$'\t' read -r C X L; do XC[$C]=$X; XL[$C]=$L; done < <(tail -n +2 "$D/errors.tsv")
while IFS=$'\t' read -r C F _; do TE[$C]=$F; done < <(tail -n +2 "$D/error-tolerated.tsv")
while IFS=$'\t' read -r C _; do TT[$C]=1; done < <(tail -n +2 "$D/trace-tolerated.tsv")
th() { case "$1" in *_w1) echo 1 ;; *) echo "$TLAC_THREADS" ;; esac; }
sp() { case "$1" in */*) echo "$D/specs/${1%/*} ${1##*/}" ;; *) echo "$D/specs $1" ;; esac; }
outf() { local N; N=$(basename "$1"); [ "$N" = specs ] && N=$(basename "$(dirname "$1")"); echo "$TLA_OUT/tlac/$N/$2/$2.out"; }
tail -n +2 "$E" | awk -F'\t' '$6 != "refused" {print $2, $1}' | while read -r M C; do echo $(sp "$M") "$C"; done | xargs -P "$J" -n 3 env TLAC_BUILD_ONLY=1 "$T" > /dev/null
P=0; F=0; NE=0; NT=0
while IFS=$'\t' read -r C M V N R W; do
  read -r SD MM <<< "$(sp "$M")"
  L=$(TLAC_THREADS=$(th "$C") "$T" "$SD" "$MM" "$C" "$CAP" < /dev/null)
  RC=$?
  IFS='|' read -r _ A GV GS GT _ <<< "$L"
  A=$(echo $A); GV=$(echo $GV)
  GN=$(echo "$GS" | grep -oE '[0-9,]+' | tr -d ,); GR=$(echo "$GT" | grep -oE '[0-9]+')
  WHY=
  if [ "$W" = refused ]; then
    OK=$([ $RC = 4 ] && [ "$A" = refused ] && echo y)
  else
    EC=$(class "$V")
    OK=$([ "$(class "$GV")" = "$EC" ] && { { [ "$EC" != pass ] && [ "$C" = "${C%_w1}" ]; } || [ "$GN" = "$N" ]; } && { [ "$R" = 0 ] || [ "${GR:-0}" -le "$R" ]; } && echo y)
    O=$(outf "$SD" "$C")
    if [ -n "$OK" ] && [ -n "${XC[$C]}" ]; then
      case "${TE[$C]}" in exit|both) ;; *) [ "$RC" = "${XC[$C]}" ] || { OK=; WHY="exit $RC, TLC ${XC[$C]}"; } ;; esac
      case "${TE[$C]}" in line|both) ;; *) GL=$(grep -m1 -E '^Error: |^Model checking completed' "$O"); [ "$GL" = "${XL[$C]}" ] || { OK=; WHY="${WHY:+$WHY; }first line: $GL"; } ;; esac
      [ -n "$OK" ] && [ -z "${TE[$C]}" ] && NE=$((NE + 1))
    fi
    if [ -n "$OK" ] && [ -f "$D/traces/$C.txt" ] && [ -z "${TT[$C]}" ]; then
      if diff <(awk -f "$D/trace.awk" "$D/traces/$C.txt") <(awk -f "$D/trace.awk" "$O") > /dev/null; then NT=$((NT + 1)); else OK=; WHY="trace differs from traces/$C.txt"; fi
    fi
  fi
  if [ -n "$OK" ]; then P=$((P + 1)); echo "ok   $C"; else F=$((F + 1)); echo "FAIL $C | expected $V | $N | trace $R | $W${WHY:+ | $WHY}"; echo "     $L"; fi
done < <(tail -n +2 "$E")
echo "$P passed, $F failed ($NE exact errors, $NT exact traces)"
[ $F = 0 ]
