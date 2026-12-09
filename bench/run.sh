#!/usr/bin/env bash
set -u
D=$(cd "$(dirname "$0")" && pwd)
T=$D/../tlac.sh
E=$D/expect.tsv
REPS=${REPS:-3}
CAP=${CAP:-120}
J=${TLAC_BUILD_JOBS:-$(nproc)}
FILTER=${1:-}

tail -n +2 "$E" | awk -F'\t' '{print $2, $3}' | sort -u | xargs -P "$J" -n 2 env TLAC_BUILD_ONLY=1 "$T" "$D/specs" > /dev/null

OUTD=${TLA_OUT:-$PWD/out}
printf "%-14s %10s %8s %11s %8s %9s %s\n" "bench" "distinct" "med_s" "states/s" "rss_MB" "B/state" "status"

FAIL=0
while IFS=$'\t' read -r NAME MOD CFG EXP_DIST EXTRA_ENV; do
  [ -n "$FILTER" ] && [ "$NAME" != "$FILTER" ] && continue
  TIMES=()
  RSS=""
  BPS=""
  RATE=""
  GOT_DIST=""
  OK=1
  for ((r = 1; r <= REPS; r++)); do
    L=$(env TLAC_MEMSTATS=1 $EXTRA_ENV "$T" "$D/specs" "$MOD" "$CFG" "$CAP" < /dev/null)
    RC=$?
    OFILE="$OUTD/tlac/bench/$CFG/$CFG.out"
    DCOUNT=$(grep -oE '[0-9,]+ distinct states found' "$OFILE" | tail -1 | grep -oE '[0-9,]+' | tr -d ,)
    FSEC=$(grep -oE 'Finished in [0-9.]+s' "$OFILE" | tail -1 | grep -oE '[0-9.]+')
    if [ $RC -ne 0 ] || [ "$DCOUNT" != "$EXP_DIST" ]; then
      OK=0
      GOT_DIST="${DCOUNT:-err:$RC}"
      break
    fi
    GOT_DIST="$DCOUNT"
    TIMES+=("$FSEC")
    if [ $r -eq "$REPS" ]; then
      RSS=$(grep -oE 'RSS [0-9]+ [0-9.]+' "$OFILE" | tail -1 | awk '{print $2}')
      BPS=$(grep -oE 'RSS [0-9]+ [0-9.]+' "$OFILE" | tail -1 | awk '{print $3}')
    fi
  done
  if [ $OK -eq 1 ]; then
    MED=$(printf '%s\n' "${TIMES[@]}" | sort -n | awk -v n="${#TIMES[@]}" 'NR==int((n+1)/2){print}')
    RATE=$(awk -v d="$EXP_DIST" -v t="$MED" 'BEGIN{printf "%.0f", (t>0 ? d/t : 0)}')
    printf "%-14s %10s %8s %11s %8s %9s ok\n" "$NAME" "$GOT_DIST" "${MED}s" "$RATE" "${RSS:-?}" "${BPS:-?}"
  else
    FAIL=$((FAIL + 1))
    printf "%-14s %10s %8s %11s %8s %9s FAIL (expected %s)\n" "$NAME" "$GOT_DIST" "-" "-" "-" "-" "$EXP_DIST"
  fi
done < <(tail -n +2 "$E")
exit $FAIL
