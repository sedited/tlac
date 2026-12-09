#!/bin/bash
D=$(cd "$(dirname "$0")" && pwd)
R=$(dirname "$D")
BASE=${1:-$(git -C "$R" rev-parse -q --verify origin/master > /dev/null && echo origin/master || echo master)}
REPS=${BENCH_REPS:-1}
NT=$(nproc)
export TLA2TOOLS=${TLA2TOOLS:-$R/tla2tools.jar}
W=$(mktemp -d)
trap 'git -C "$R" worktree remove --force "$W/base" > /dev/null 2>&1; rm -rf "$W"' EXIT
git -C "$R" worktree add -q --detach "$W/base" "$BASE" || exit 2
declare -A TL=([base]=$W/base/$(git -C "$R" rev-parse --show-prefix)tlac.sh [head]=$R/tlac.sh)
run() {
  local S=$1 K=$2 CAP=$3
  shift 3
  L=$(env TLA_OUT="$W/out-$S$K" TLAC_MEMSTATS=1 "$@" "${TL[$S]}" "$D/$DIR" "$M" "$C" "$CAP" < /dev/null)
  N=$(echo "$L" | grep -oE '[0-9,]+ distinct' | tr -d ,)
  [ "${N% distinct}" = "$X" ] || { echo "$S $C: expected $X distinct, got: $L" >&2; exit 1; }
  echo "$L" | grep -oE 'search [0-9.]+' | cut -d' ' -f2
}
out() { echo "$W/out-$1/tlac/$DIR/$C/$C.out"; }
med() { tr ' ' '\n' | sort -g | awk '{a[NR]=$1} END {print a[int((NR + 1) / 2)]}'; }
r() { awk "BEGIN{printf \"%.3f\", $1 / $2}"; }
for S in base head; do
  T0=$(date +%s.%N)
  while IFS=$'\t' read -r DIR M C X; do
    env TLA_OUT="$W/out-$S" TLAC_BUILD_ONLY=1 "${TL[$S]}" "$D/$DIR" "$M" "$C" > /dev/null || exit 1
    [ -z "$BENCH_FULL" ] || env TLA_OUT="$W/out-${S}c" TLAC_COUNT=1 TLAC_BUILD_ONLY=1 "${TL[$S]}" "$D/$DIR" "$M" "$C" > /dev/null || exit 1
  done < "$D/configs.tsv"
  echo "build $S $(awk "BEGIN{printf \"%.1f\", $(date +%s.%N) - $T0}")s"
done
printf '%-18s %9s %8s %10s %9s %9s' config distinct "t$NT h/b" "states/s" "B/st base" "B/st head"
[ -z "$BENCH_FULL" ] || printf ' %8s %9s %9s' "t1 h/b" "ops base" "ops head"
echo
while IFS=$'\t' read -r DIR M C X; do
  declare -A TN=() T1=() B=() OPS=()
  for ((i = 0; i < REPS; i++)); do
    for S in base head; do
      t=$(run $S "" 600 TLAC_THREADS=$NT) || exit 1
      TN[$S]="${TN[$S]} $t"
      B[$S]=$(grep -oE 'RSS [0-9]+ [0-9.]+' "$(out $S)" | cut -d' ' -f3)
    done
  done
  bn=$(echo ${TN[base]} | med); hn=$(echo ${TN[head]} | med)
  printf '%-18s %9s %8s %10.0f %9s %9s' "$C" "$X" "$(r $hn $bn)" "$(awk "BEGIN{print $X / $hn}")" "${B[base]}" "${B[head]}"
  if [ -n "$BENCH_FULL" ]; then
    for S in base head; do
      T1[$S]=$(run $S "" 1800 TLAC_THREADS=1) || exit 1
      run $S c 1800 TLAC_THREADS=1 TLAC_COUNT=1 > /dev/null || exit 1
      OPS[$S]=$(sed -n '/^Work counters/,/^Top sites/p' "$(out ${S}c)" | awk 'NR > 1 && !/^Top/ {s += $NF} END {printf "%.1f", s}')
    done
    printf ' %8s %9s %9s' "$(r ${T1[head]} ${T1[base]})" "${OPS[base]}" "${OPS[head]}"
  fi
  echo
done < "$D/configs.tsv"
