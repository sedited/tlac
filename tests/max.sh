#!/usr/bin/env bash
D=$(cd "$(dirname "$0")" && pwd)
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
P=0; F=0
while IFS=$'\t' read -r C M FP X E; do
  TLA_OUT=$W TLAC_FP=$FP TLAC_MAX=$X "$D/../tlac.sh" "$D/specs" "$M" "$C" 60 > /dev/null < /dev/null
  RC=$?
  if [ $RC = 0 ]; then
    G=$(awk '/^Maximum of /{n=$3; sub(/:$/, "", n); v[++k]=n " " $4; c[k]=0; next} /^State [0-9]+:/{if (k) c[k]++; next} /^Model checking/{exit} END{for (i = 1; i <= k; i++) printf "%s%s %d", (i > 1 ? "," : ""), v[i], c[i]}' "$W"/tlac/*/"$C/$C.out")
  else G="exit $RC"; fi
  if [ "$G" = "$E" ]; then P=$((P + 1)); echo "ok   $C fp=$FP $X"; else F=$((F + 1)); echo "FAIL $C fp=$FP $X | expected $E | got $G"; fi
done < <(tail -n +2 "$D/max.tsv")
echo "$P passed, $F failed"
[ $F = 0 ]
