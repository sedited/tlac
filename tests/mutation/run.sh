#!/usr/bin/env bash
D=$(cd "$(dirname "$0")/../.." && pwd)
[ -n "$TLA2TOOLS" ] || for J in "$D/tla2tools.jar" "$D/../tla2tools.jar"; do [ -f "$J" ] && export TLA2TOOLS=$J && break; done
if [ "$1" = --one ]; then
  m=$2
  mkdir -p "$W/$m/t/tests" "$W/$m/out"
  cp -a "$D"/*.java "$D"/*.c "$D/tlac.sh" "$D/rt" "$W/$m/t/"
  for f in "$D/tests"/*; do
    b=$(basename "$f")
    case "$b" in
      specs|traces|errbody|stdout) ln -s "$f" "$W/$m/t/tests/$b" ;;
      *) cp -a "$f" "$W/$m/t/tests/$b" ;;
    esac
  done
  if ! python3 -I "$D/tests/mutation/muts.py" "$m" "$W/$m/t" > /dev/null 2>&1; then
    echo "0 0" > "$W/res/$m.st"
    echo "$m | mutation does not apply" > "$W/res/$m.out"
    rm -rf "$W/$m"
    exit 0
  fi
  if [ -z "$FULL" ] && ! python3 -I "$D/tests/mutation/subset.py" "$SUB" "$m" "$W/$m/t/tests" > /dev/null 2>&1; then
    echo "0 0" > "$W/res/$m.st"
    echo "$m | no subset in $SUB" > "$W/res/$m.out"
    rm -rf "$W/$m"
    exit 0
  fi
  case "$m" in
    n*) N=$(TLAC_NO_DAEMON=1 TLAC_BUILD_JOBS=${TLAC_MUT_BUILD_JOBS:-3} TLAC_CC_JOBS=1 TLAC_THREADS=1 TLAC_CACHE_GRACE_SEC=${TLAC_CACHE_GRACE_SEC:-3600} NOFAST_NO_MICRO=1 "$W/$m/t/tests/nofast.sh" 2>&1 | grep -c '^DIFF') ;;
    *) N=$(TLAC_NO_DAEMON=1 TLAC_BUILD_JOBS=${TLAC_MUT_BUILD_JOBS:-3} TLAC_CC_JOBS=1 TLAC_THREADS=${TLAC_THREADS:-1} TLAC_CACHE_GRACE_SEC=${TLAC_CACHE_GRACE_SEC:-3600} TLA_OUT="$W/$m/out" "$W/$m/t/tests/run.sh" 2>&1 | grep -c '^FAIL') ;;
  esac
  if [ "$m" = m00_control ]; then
    echo "0 0" > "$W/res/$m.st"
    echo "$m | $N failures" > "$W/res/$m.out"
  elif [ "$N" -gt 0 ]; then
    echo "1 0" > "$W/res/$m.st"
    echo "$m | caught, $N failures" > "$W/res/$m.out"
  else
    echo "0 1" > "$W/res/$m.st"
    echo "$m | survived" > "$W/res/$m.out"
  fi
  rm -rf "$W/$m"
  exit 0
fi
FULL=; REGEN=
while [ $# -gt 0 ]; do
  case "$1" in
    --full) FULL=1; shift ;;
    --regen) REGEN=1; shift ;;
    *) break ;;
  esac
done
export FULL
export SUB=$D/tests/mutation/subsets.tsv
export TLAC_CACHE_GRACE_SEC=${TLAC_CACHE_GRACE_SEC:-3600}
[ -n "$FULL" ] || python3 -I "$D/tests/mutation/subset.py" --sync ${REGEN:+--force} "$SUB" "$D" || exit 1
export W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
mkdir -p "$W/res"
MUTS=(${*:-$(python3 -I "$D/tests/mutation/muts.py" list)})
MJ=${TLAC_MUT_JOBS:-24}
CPU=$(nproc 2>/dev/null || echo 4)
[ "$MJ" -gt "$CPU" ] && MJ=$CPU
printf '%s\n' "${MUTS[@]}" | xargs -P "$MJ" -n 1 "$0" --one
C=0; S=0
for m in "${MUTS[@]}"; do
  cat "$W/res/$m.out"
  read -r c s < "$W/res/$m.st"
  C=$((C + c)); S=$((S + s))
done
echo "$C caught, $S survived"
[ "$S" = 0 ]
