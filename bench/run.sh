#!/usr/bin/env bash
D=$(cd "$(dirname "$0")" && pwd)
R=$(dirname "$D")
BASE=${1:-$(git -C "$R" rev-parse -q --verify origin/master > /dev/null && echo origin/master || echo master)}
REPS=${BENCH_REPS:-1}
MREPS=${BENCH_MEM_REPS:-3}
NT=$(nproc)
export TLA2TOOLS=${TLA2TOOLS:-$R/tla2tools.jar}
W=$(mktemp -d)
trap 'git -C "$R" worktree remove --force "$W/base" > /dev/null 2>&1; rm -rf "$W"' EXIT
git -C "$R" worktree add -q --detach "$W/base" "$BASE" || exit 2
declare -A TL=([base]=$W/base/$(git -C "$R" rev-parse --show-prefix)tlac.sh [head]=$R/tlac.sh)
T0=$(date +%s.%N)
for S in base head; do
  while IFS=$'\t' read -r DIR M C X; do echo "$W/out-$S ${TL[$S]} $D/$DIR $M $C"; done < "$D/configs.tsv"
done | xargs -P "$NT" -L1 sh -c 'TLA_OUT=$0 TLAC_BUILD_ONLY=1 "$1" "$2" "$3" "$4" > /dev/null' || exit 1
echo "build $(awk "BEGIN{printf \"%.1f\", $(date +%s.%N) - $T0}")s"
run() {
  L=$(env TLA_OUT="$W/out-$1" TLAC_MEMSTATS=1 TLAC_THREADS=$NT "${TL[$1]}" "$D/$DIR" "$M" "$C" 600 < /dev/null)
  N=$(echo "$L" | grep -oE '[0-9,]+ distinct' | tr -d ,)
  [ "${N% distinct}" = "$X" ] || { echo "$1 $C: expected $X distinct, got: $L" >&2; exit 1; }
  echo "$L" | grep -oE 'search [0-9.]+' | cut -d' ' -f2
}
med() { tr ' ' '\n' | sort -g | awk '{a[NR]=$1} END {print a[int((NR + 1) / 2)]}'; }
grown() { [ -n "$bb" ] && [ -n "$bh" ] && awk "BEGIN{exit !($bh > $bb * 1.05)}"; }
printf '%-18s %9s %8s %10s %9s %9s\n' config distinct "t$NT h/b" "states/s" "B/st base" "B/st head"
while IFS=$'\t' read -r DIR M C X; do
  declare -A T=() B=()
  i=0
  while ((i < REPS)) || { ((i < MREPS)) && grown; }; do
    for S in base head; do
      t=$(run $S) || exit 1
      T[$S]="${T[$S]} $t"
      B[$S]="${B[$S]} $(grep -oE 'RSS [0-9]+ [0-9.]+' "$W/out-$S/tlac/$DIR/$C/$C.out" | cut -d' ' -f3)"
    done
    bb=$(echo ${B[base]} | med); bh=$(echo ${B[head]} | med); i=$((i + 1))
  done
  b=$(echo ${T[base]} | med); h=$(echo ${T[head]} | med)
  printf '%-18s %9s %8.3f %10.0f %9s %9s\n' "$C" "$X" "$(awk "BEGIN{print $h / $b}")" "$(awk "BEGIN{print $X / $h}")" "$bb" "$bh"
  grown && GROWN="$GROWN $C"
done < "$D/configs.tsv"
[ -z "$GROWN" ] || { echo "memory per state grew over 5%:$GROWN" >&2; exit 3; }
