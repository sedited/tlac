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
K=$D/known-mismatch.tsv
{ tail -n +2 "$E" | awk -F'\t' '$6 != "refused" {print $2, $1}'; tail -n +2 "$K" | awk -F'\t' '{print $2, $1}'; } | while read -r M C; do echo $(sp "$M") "$C"; done | xargs -P "$J" -n 3 env TLAC_BUILD_ONLY=1 "$T" > /dev/null
trace_ok() {
  case "$1" in
    pass) [ "$2" = 0 ] && [ "${3:-0}" = 0 ] ;;
    temporal) [ "${3:-0}" -gt 0 ] && [ "${3:-0}" -le "$2" ] ;;
    *) [ "${3:-0}" = "$2" ] ;;
  esac
}
P=0; F=0; NE=0; NB=0; NT=0; NK=0
declare -A SEEN
while IFS=$'\t' read -r C M V N R W; do
  read -r SD MM <<< "$(sp "$M")"
  L=$(TLAC_THREADS=$(th "$C") "$T" "$SD" "$MM" "$C" "$CAP" < /dev/null)
  RC=$?
  IFS='|' read -r _ A GV GS GT _ <<< "$L"
  A=$(echo $A); GV=$(echo $GV)
  GN=$(echo "$GS" | grep -oE '[0-9,]+' | tr -d ,); GR=$(echo "$GT" | grep -oE '[0-9]+')
  WHY=
  SEEN[$C]=1
  if [ "$W" = refused ]; then
    OK=$([ $RC = 4 ] && [ "$A" = refused ] && echo y)
    case "$(echo $GV)" in "refused: front end error: java."*) OK=; WHY="front end crashed" ;; refused:*|failed:*) ;; *) OK=; WHY="front end crashed" ;; esac
  else
    EC=$(class "$V")
    OK=$([ "$RC" != 6 ] && [ "$(class "$GV")" = "$EC" ] && { { [ "$EC" != pass ] && [ "$C" = "${C%_w1}" ]; } || [ "$GN" = "$N" ]; } && trace_ok "$EC" "$R" "$GR" && echo y)
    [ "$RC" = 6 ] && WHY="internal error (exit 6)"
    O=$(outf "$SD" "$C")
    if [ -n "$OK" ] && [ -n "${XC[$C]}" ]; then
      case "${TE[$C]}" in exit|both) ;; *) [ "$RC" = "${XC[$C]}" ] || { OK=; WHY="exit $RC, TLC ${XC[$C]}"; } ;; esac
      case "${TE[$C]}" in line|both) ;; *) GL=$(grep -m1 -E '^Error: |^Model checking completed' "$O"); [ "$GL" = "${XL[$C]}" ] || { OK=; WHY="${WHY:+$WHY; }first line: $GL"; } ;; esac
      [ -n "$OK" ] && [ -z "${TE[$C]}" ] && NE=$((NE + 1))
    fi
    if [ -n "$OK" ] && [ -f "$D/traces/$C.txt" ] && [ -z "${TT[$C]}" ]; then
      if diff <(awk -f "$D/trace.awk" "$D/traces/$C.txt") <(awk -f "$D/trace.awk" "$O") > /dev/null; then NT=$((NT + 1)); else OK=; WHY="trace differs from traces/$C.txt"; fi
    fi
    if [ -n "$OK" ] && [ -f "$D/errbody/$C.txt" ]; then
      if diff "$D/errbody/$C.txt" <(awk '
        !s && /^Error: / { s = 1; a[++n] = $0; next }
        s && (/^Error: The error occurred when TLC was evaluating/ || /^Error: The behavior up to this point is:/ || /^Error: The following behavior constitutes/ || /^While working on the initial state:/ || /^Finished in / || /^Finished checking / || /^[0-9,]+ states generated/ || /^The depth of the complete/ || /^The average outdegree/ || /^  Estimates of /) { exit }
        s { a[++n] = $0 }
        END { while (n > 0 && a[n] ~ /^[[:space:]]*$/) n--; for (i = 1; i <= n; i++) print a[i] }
      ' "$O") > /dev/null; then NB=$((NB + 1)); else OK=; WHY="error body differs from errbody/$C.txt"; fi
    fi
    if [ -n "$OK" ] && [ -f "$D/stdout/$C.txt" ]; then
      if ! awk 'NR==FNR{a[++n]=$0;want[$0]=1;if($0~/^(<<|")/)pm=1;next} ($0 in want)||(pm&&$0~/^(<<|")/){b[++m]=$0} END{if(m!=n)exit 1; for(k=1;k<=n;k++)if(b[k]!=a[k])exit 1}' "$D/stdout/$C.txt" "$O"; then OK=; WHY="stdout differs from stdout/$C.txt"; fi
    fi
  fi
  if [ -n "$OK" ]; then P=$((P + 1)); echo "ok   $C"; else F=$((F + 1)); echo "FAIL $C | expected $V | $N | trace $R | $W${WHY:+ | $WHY}"; echo "     $L"; fi
done < <(tail -n +2 "$E")
while IFS=$'\t' read -r C M TV TN TR LV LN LR _; do
  read -r SD MM <<< "$(sp "$M")"
  L=$(TLAC_THREADS=1 "$T" "$SD" "$MM" "$C" "$CAP" < /dev/null)
  RC=$?
  IFS='|' read -r _ _ _ GS GT _ <<< "$L"
  GN=$(echo "$GS" | grep -oE '[0-9,]+' | tr -d ,); GR=$(echo "$GT" | grep -oE '[0-9]+')
  GL=$(grep -m1 -E '^Error: |^Model checking completed' "$(outf "$SD" "$C")" 2> /dev/null)
  case $RC in 4) GN=; GR=; GL=refused ;; 5) GN=; GR=; GL="compile error" ;; esac
  G="exit $RC: $GL"$'\t'"${GN:--}"$'\t'"${GR:-0}"
  WHY=
  [ -n "${SEEN[$C]}" ] && WHY="also in expect.tsv"
  [ "$TV"$'\t'"$TN"$'\t'"$TR" = "$LV"$'\t'"$LN"$'\t'"$LR" ] && WHY="TLC and tlac rows agree: move it to expect.tsv"
  [ "$G" = "$LV"$'\t'"$LN"$'\t'"$LR" ] || WHY="${WHY:+$WHY; }tlac now gives $G"
  if [ -z "$WHY" ]; then P=$((P + 1)); NK=$((NK + 1)); echo "ok   $C (known mismatch)"; else F=$((F + 1)); echo "FAIL $C | known mismatch: expected $LV | $LN | trace $LR | $WHY"; fi
done < <(tail -n +2 "$K")
echo "$P passed, $F failed ($NE exact errors, $NB exact errbodies, $NT exact traces, $NK known mismatches)"
[ $F = 0 ]
