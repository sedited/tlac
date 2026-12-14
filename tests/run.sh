#!/usr/bin/env bash
D=$(cd "$(dirname "$0")" && pwd)
T=$D/../tlac.sh
CAP=${CAP:-60}
E=$D/expect.tsv
K=$D/known-mismatch.tsv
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
outf() { local N; N=$(basename "$1"); [ "$N" = specs ] && N=$(basename "$(dirname "$1")"); echo "$TLA_OUT/tlac/$N/$2/$2.out"; }
trace_ok() {
  case "$1" in
    pass) [ "$2" = 0 ] && [ "${3:-0}" = 0 ] ;;
    temporal) [ "${3:-0}" -gt 0 ] && [ "${3:-0}" -le "$2" ] ;;
    *) [ "${3:-0}" = "$2" ] ;;
  esac
}
if [ "$1" = --one ]; then
  KIND=$2; IDX=$3; SEENF=$4
  P=0; F=0; NE=0; NB=0; NT=0; NK=0
  if [ "$KIND" = e ]; then
    IFS=$'\t' read -r C M V N R W REAS < <(sed -n "$((IDX + 1))p" "$E")
    read -r SD MM <<< "$(sp "$M")"
    L=$(TLAC_CC_JOBS=${TLAC_CC_JOBS:-1} TLAC_THREADS=$(th "$C") "$T" "$SD" "$MM" "$C" "$CAP" < /dev/null)
    RC=$?
    IFS='|' read -r _ A GV GS GT _ <<< "$L"
    A=$(echo $A); GV=$(echo $GV)
    GN=$(echo "$GS" | grep -oE '[0-9,]+' | tr -d ,); GR=$(echo "$GT" | grep -oE '[0-9]+')
    WHY=
    if [ "$W" = refused ]; then
      OK=$([ $RC = 4 ] && [ "$A" = refused ] && echo y)
      case "$(echo $GV)" in "refused: front end error: java."*) OK=; WHY="front end crashed" ;; refused:*|failed:*) ;; *) OK=; WHY="front end crashed" ;; esac
      if [ -n "$OK" ]; then
        GRV=${GV%% at line [0-9]*}
        if [ -z "$REAS" ]; then OK=; WHY="missing expected refusal reason"
        elif [ "$GRV" != "$REAS" ]; then OK=; WHY="refusal reason: $GRV (expected $REAS)"; fi
      fi
    else
      EC=$(class "$V")
      OK=$([ "$RC" != 6 ] && [ "$(class "$GV")" = "$EC" ] && { { [ "$EC" != pass ] && [ "$C" = "${C%_w1}" ]; } || [ "$GN" = "$N" ]; } && trace_ok "$EC" "$R" "$GR" && echo y)
      [ "$RC" = 6 ] && WHY="internal error (exit 6)"
      O=$(outf "$SD" "$C")
      if [ -n "$OK" ]; then
        IFS=$'\t' read -r XCC XLL < <(awk -F'\t' -v c="$C" 'NR>1 && $1==c {printf "%s\t%s\n", $2, $3; exit}' "$D/errors.tsv")
        if [ -n "$XCC" ]; then
          TEE=$(awk -F'\t' -v c="$C" 'NR>1 && $1==c {print $2; exit}' "$D/error-tolerated.tsv")
          case "$TEE" in exit|both) ;; *) [ "$RC" = "$XCC" ] || { OK=; WHY="exit $RC, TLC $XCC"; } ;; esac
          case "$TEE" in line|both) ;; *) GL=$(grep -m1 -E '^Error: |^Model checking completed' "$O"); [ "$GL" = "$XLL" ] || { OK=; WHY="${WHY:+$WHY; }first line: $GL"; } ;; esac
          [ -n "$OK" ] && [ -z "$TEE" ] && NE=1
        fi
      fi
      if [ -n "$OK" ] && [ -f "$D/traces/$C.txt" ]; then
        TTT=$(awk -F'\t' -v c="$C" 'NR>1 && $1==c {print 1; exit}' "$D/trace-tolerated.tsv")
        if [ -z "$TTT" ]; then
          if diff <(awk -f "$D/trace.awk" "$D/traces/$C.txt") <(awk -f "$D/trace.awk" "$O") > /dev/null; then NT=1; else OK=; WHY="trace differs from traces/$C.txt"; fi
        fi
      fi
      if [ -n "$OK" ] && [ -f "$D/errbody/$C.txt" ]; then
        if diff "$D/errbody/$C.txt" <(awk '
          !s && /^Error: / { s = 1; a[++n] = $0; next }
          s && (/^Error: The error occurred when TLC was evaluating/ || /^Error: The behavior up to this point is:/ || /^Error: The following behavior constitutes/ || /^While working on the initial state:/ || /^Finished in / || /^Finished checking / || /^[0-9,]+ states generated/ || /^The depth of the complete/ || /^The average outdegree/ || /^  Estimates of /) { exit }
          s { a[++n] = $0 }
          END { while (n > 0 && a[n] ~ /^[[:space:]]*$/) n--; for (i = 1; i <= n; i++) print a[i] }
        ' "$O") > /dev/null; then NB=1; else OK=; WHY="error body differs from errbody/$C.txt"; fi
      fi
      if [ -n "$OK" ] && [ -f "$D/stdout/$C.txt" ]; then
        if ! awk 'NR==FNR{a[++n]=$0;want[$0]=1;if($0~/^(<<|")/)pm=1;next} ($0 in want)||(pm&&$0~/^(<<|")/){b[++m]=$0} END{if(m!=n)exit 1; for(k=1;k<=n;k++)if(b[k]!=a[k])exit 1}' "$D/stdout/$C.txt" "$O"; then OK=; WHY="stdout differs from stdout/$C.txt"; fi
      fi
    fi
    if [ -n "$OK" ]; then P=1; echo "ok   $C" > "$RW/o.e.$IDX"; else F=1; { echo "FAIL $C | expected $V | $N | trace $R | $W${WHY:+ | $WHY}"; echo "     $L"; } > "$RW/o.e.$IDX"; fi
    echo "$P $F $NE $NB $NT $NK" > "$RW/s.e.$IDX"
  else
    IFS=$'\t' read -r C M TV TN TR LV LN LR _ < <(sed -n "$((IDX + 1))p" "$K")
    read -r SD MM <<< "$(sp "$M")"
    L=$(TLAC_CC_JOBS=${TLAC_CC_JOBS:-1} TLAC_THREADS=1 "$T" "$SD" "$MM" "$C" "$CAP" < /dev/null)
    RC=$?
    IFS='|' read -r _ _ _ GS GT _ <<< "$L"
    GN=$(echo "$GS" | grep -oE '[0-9,]+' | tr -d ,); GR=$(echo "$GT" | grep -oE '[0-9]+')
    GL=$(grep -m1 -E '^Error: |^Model checking completed' "$(outf "$SD" "$C")" 2> /dev/null)
    case $RC in 4) GN=; GR=; GL=refused ;; 5) GN=; GR=; GL="compile error" ;; esac
    G="exit $RC: $GL"$'\t'"${GN:--}"$'\t'"${GR:-0}"
    WHY=
    [ "$SEENF" = 1 ] && WHY="also in expect.tsv"
    [ "$TV"$'\t'"$TN"$'\t'"$TR" = "$LV"$'\t'"$LN"$'\t'"$LR" ] && WHY="TLC and tlac rows agree: move it to expect.tsv"
    [ "$G" = "$LV"$'\t'"$LN"$'\t'"$LR" ] || WHY="${WHY:+$WHY; }tlac now gives $G"
    if [ -z "$WHY" ]; then P=1; NK=1; echo "ok   $C (known mismatch)" > "$RW/o.k.$IDX"; else F=1; echo "FAIL $C | known mismatch: expected $LV | $LN | trace $LR | $WHY" > "$RW/o.k.$IDX"; fi
    echo "$P $F $NE $NB $NT $NK" > "$RW/s.k.$IDX"
  fi
  exit 0
fi
J=${TLAC_BUILD_JOBS:-$(nproc)}
RJ=${TLAC_RUN_JOBS:-$(( J > 48 ? 48 : J ))}
if [ -z "$TLA_OUT" ]; then if [ -d "$D/../../../models" ]; then TLA_OUT=$D/../../../out; else TLA_OUT=$PWD/out; fi; fi
export TLA_OUT=$(realpath -m "$TLA_OUT")
export CAP
export RW=$(mktemp -d)
trap 'rm -rf "$RW"' EXIT
{ tail -n +2 "$E" | awk -F'\t' '$6 != "refused" {print $2, $1}'; tail -n +2 "$K" | awk -F'\t' '{print $2, $1}'; } | while read -r M C; do echo $(sp "$M") "$C"; done | xargs -P "$J" -n 3 env TLAC_CC_JOBS=${TLAC_CC_JOBS:-1} TLAC_BUILD_ONLY=1 "$T" > /dev/null
declare -A SEEN
EN=0
while IFS=$'\t' read -r C _; do
  [ -n "$C" ] || continue
  EN=$((EN + 1))
  SEEN[$C]=1
done < <(tail -n +2 "$E")
KN=0
: > "$RW/ktasks"
while IFS=$'\t' read -r C _; do
  [ -n "$C" ] || continue
  KN=$((KN + 1))
  echo "k $KN ${SEEN[$C]:-0}" >> "$RW/ktasks"
done < <(tail -n +2 "$K")
[ "$EN" -gt 0 ] && seq 1 "$EN" | awk '{print "e", $1, 0}' | xargs -P "$RJ" -L1 "$0" --one
[ "$KN" -gt 0 ] && xargs -P "$RJ" -L1 "$0" --one < "$RW/ktasks"
P=0; F=0; NE=0; NB=0; NT=0; NK=0
for ((i = 1; i <= EN; i++)); do
  cat "$RW/o.e.$i"
  read -r p f ne nb nt nk < "$RW/s.e.$i"
  P=$((P + p)); F=$((F + f)); NE=$((NE + ne)); NB=$((NB + nb)); NT=$((NT + nt)); NK=$((NK + nk))
done
for ((i = 1; i <= KN; i++)); do
  cat "$RW/o.k.$i"
  read -r p f ne nb nt nk < "$RW/s.k.$i"
  P=$((P + p)); F=$((F + f)); NE=$((NE + ne)); NB=$((NB + nb)); NT=$((NT + nt)); NK=$((NK + nk))
done
echo "$P passed, $F failed ($NE exact errors, $NB exact errbodies, $NT exact traces, $NK known mismatches)"
[ $F = 0 ]
