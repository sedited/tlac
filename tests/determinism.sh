#!/usr/bin/env bash
D=$(cd "$(dirname "$0")" && pwd)
R=$(dirname "$D")
T=$R/tlac.sh
CAP=${CAP:-600}
REPS=${REPS:-3}
THREADS=${THREADS:-1 2 7 16}
J=${TLAC_BUILD_JOBS:-$(nproc)}
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
TESTS="SymT a_sym k_symcanon r_sym_union R_F1_P1 R_F1_P4 R_Spec_P4 j_live j_live2 s_conslive_L2 s_conslive_bL2 V2_live_v1_no_retry V2_live_v1first
s_cons1 s_cons2 s_cons5 t_cons MC ACP_NB_WRONG_TLC m_flight_lt DieHard MCMajorityDeadlock MCChangRoberts Chameneos k_recintern c_short2 t_err"
sp() { case "$1" in */*) echo "$D/specs/${1%/*} ${1##*/}" ;; *) echo "$D/specs $1" ;; esac; }
{
  while IFS=$'\t' read -r DIR M C X; do echo "- $R/bench/$DIR $M $C"; done < "$R/bench/configs.tsv"
  for C in $TESTS; do
    M=$(awk -F'\t' -v c="$C" '$1 == c {print $2}' "$D/expect.tsv")
    [ -n "$M" ] && echo "- $(sp "$M") $C"
  done
  tail -n +2 "$D/max.tsv" | while IFS=$'\t' read -r C M X E; do [ "${E%% *}" = exit ] || echo "$X $(sp "$M") $C"; done
} > "$W/list"
build() {
  if [ "$2" = - ]; then TLA_OUT=$W/$1 TLAC_BUILD_ONLY=1 "$T" "$3" "$4" "$5" > /dev/null 2>&1
  else TLA_OUT=$W/$1 TLAC_MAX=$2 TLAC_BUILD_ONLY=1 "$T" "$3" "$4" "$5" > /dev/null 2>&1; fi
}
export -f build
export W T
awk '{print NR, $0}' "$W/list" | xargs -P "$J" -L1 bash -c 'build "$@"' _
run() {
  local N=$1 X=$2 S=$3 M=$4 C=$5 TH=$6
  local O=$W/$N
  if [ "$X" = - ]; then L=$(TLA_OUT=$O TLAC_THREADS=$TH "$T" "$S" "$M" "$C" "$CAP" < /dev/null 2>&1 | tail -1)
  else L=$(TLA_OUT=$O TLAC_MAX=$X TLAC_THREADS=$TH "$T" "$S" "$M" "$C" "$CAP" < /dev/null 2>&1 | tail -1); fi
  F=$(ls "$O"/tlac/*/"$C/$C.out" 2> /dev/null | head -1)
  IFS='|' read -r _ A V G TR _ <<< "$L"
  A=$(echo $A); V=$(echo $V); G=$(echo "$G" | grep -oE '[0-9,]+' | tr -d ,); TR=$(echo "$TR" | grep -oE '[0-9]+')
  MX=$( [ -n "$F" ] && grep '^Maximum of' "$F" | tr '\n' ';')
  NAME=$(echo "$V" | grep -oE '(Invariant|property) [A-Za-z0-9_]+' | cut -d' ' -f2)
  H=$( [ -n "$F" ] && awk '/^Error/{p=1} /states generated/{p=0} p' "$F" | sha256sum | cut -c1-16)
  echo "$A|$V|$G|$TR|$MX|$NAME|$H"
}
P=0; F=0; N=0
while read -r X S M C; do
  N=$((N + 1))
  B=$(run $N "$X" "$S" "$M" "$C" 1)
  IFS='|' read -r BA BV BG BT BM BN BH <<< "$B"
  case "$BV" in *capped*|"") echo "skip $C | $B"; continue ;; esac
  BAD=
  for TH in $THREADS; do
    [ "$TH" = 1 ] && continue
    for ((r = 0; r < REPS; r++)); do
      G=$(run $N "$X" "$S" "$M" "$C" "$TH")
      IFS='|' read -r GA GV GG GT GM GN GH <<< "$G"
      if [ "$GA" != "$BA" ]; then BAD="$BAD; t$TH: $G"
      elif [ "$GA" = "exit 0" ] && [ "$GV|$GG|$GT|$GM" != "$BV|$BG|$BT|$BM" ]; then BAD="$BAD; t$TH: $G"
      elif [ "$GA" != "exit 0" ] && { [ "$GT" != "$BT" ] || { [ "$GN" != "$BN" ] && ! grep -qw "$GN" "$S/$C.cfg"; } || { [ "$GN" = "$BN" ] && [ "$GV" != "$BV" ]; } || [ "$GM" != "$BM" ]; }; then BAD="$BAD; t$TH: $G"
      elif [ "$GA" != "exit 0" ] && [ "$GH" != "$BH" ]; then echo "alt  $C t$TH | $G"; fi
    done
  done
  if [ -z "$BAD" ]; then P=$((P + 1)); echo "ok   $C | $B"; else F=$((F + 1)); echo "DIFF $C | t1: $B$BAD"; fi
done < "$W/list"
echo "$P deterministic, $F differ"
[ $F = 0 ]
