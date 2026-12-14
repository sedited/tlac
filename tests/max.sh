#!/usr/bin/env bash
D=$(cd "$(dirname "$0")" && pwd)
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
mkdir -p "$W/res"
PIDS=()
I=0
while IFS=$'\t' read -r C M X E; do
  [ -n "$C" ] || continue
  I=$((I + 1))
  (
    TLA_OUT="$W/$I" TLAC_THREADS=1 TLAC_CC_JOBS=${TLAC_CC_JOBS:-1} TLAC_MAX=$X "$D/../tlac.sh" "$D/specs" "$M" "$C" 60 > /dev/null < /dev/null
    RC=$?
    if [ $RC = 0 ]; then
      G=$(awk '/^Maximum of /{n=$3; sub(/:$/, "", n); v[++k]=n " " $4; c[k]=0; next} /^State [0-9]+:/{if (k) c[k]++; next} /^Model checking/{exit} END{for (i = 1; i <= k; i++) printf "%s%s %d", (i > 1 ? "," : ""), v[i], c[i]}' "$W/$I"/tlac/*/"$C/$C.out")
    elif [[ "$E" == *": "* ]]; then
      GL=$(grep -m1 '^Error: ' "$W/$I"/tlac/*/"$C/$C.out" 2>/dev/null)
      G="exit $RC: $GL"
    else G="exit $RC"; fi
    if [ "$G" = "$E" ]; then
      echo "1 0" > "$W/res/$I.st"
      echo "ok   $C $X" > "$W/res/$I.out"
    else
      echo "0 1" > "$W/res/$I.st"
      echo "FAIL $C $X | expected $E | got $G" > "$W/res/$I.out"
    fi
  ) &
  PIDS+=($!)
done < <(tail -n +2 "$D/max.tsv")
for pid in "${PIDS[@]}"; do wait "$pid"; done
P=0; F=0
for ((k = 1; k <= I; k++)); do
  cat "$W/res/$k.out"
  read -r p f < "$W/res/$k.st"
  P=$((P + p)); F=$((F + f))
done
echo "$P passed, $F failed"
[ $F = 0 ]
