#!/usr/bin/env bash
D=$(cd "$(dirname "$0")/../.." && pwd)
[ -n "$TLA2TOOLS" ] || for J in "$D/tla2tools.jar" "$D/../tla2tools.jar"; do [ -f "$J" ] && export TLA2TOOLS=$J && break; done
FULL=; REGEN=
while [ $# -gt 0 ]; do
  case "$1" in
    --full) FULL=1; shift ;;
    --regen) REGEN=1; shift ;;
    *) break ;;
  esac
done
SUB=$D/tests/mutation/subsets.tsv
[ -n "$FULL" ] || python3 -I "$D/tests/mutation/subset.py" --sync ${REGEN:+--force} "$SUB" "$D" || exit 1
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
C=0; S=0
for m in ${*:-$(python3 -I "$D/tests/mutation/muts.py" list)}; do
  rm -rf "$W/t"; mkdir -p "$W/t"
  cp -a "$D"/*.java "$D"/*.c "$D/tlac.sh" "$D/rt" "$D/tests" "$W/t/"
  python3 -I "$D/tests/mutation/muts.py" "$m" "$W/t" || { echo "$m | mutation does not apply"; continue; }
  [ -n "$FULL" ] || python3 -I "$D/tests/mutation/subset.py" "$SUB" "$m" "$W/t/tests" || { echo "$m | no subset in $SUB"; continue; }
  case "$m" in
  n*) N=$(TLAC_NO_DAEMON=1 NOFAST_NO_MICRO=1 "$W/t/tests/nofast.sh" 2>&1 | grep -c '^DIFF') ;;
  *) N=$(TLAC_NO_DAEMON=1 TLAC_THREADS=${TLAC_THREADS:-1} TLA_OUT=$W/out "$W/t/tests/run.sh" 2>&1 | grep -c '^FAIL') ;;
  esac
  if [ "$m" = m00_control ]; then echo "$m | $N failures"
  elif [ "$N" -gt 0 ]; then C=$((C + 1)); echo "$m | caught, $N failures"
  else S=$((S + 1)); echo "$m | survived"; fi
done
echo "$C caught, $S survived"
[ "$S" = 0 ]
