#!/usr/bin/env bash
D=$(cd "$(dirname "$0")" && pwd)
T=$D/../tlac.sh
CAP=${CAP:-60}
E=$D/expect.tsv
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
trace_ok() {
  case "$1" in
    pass) [ "$2" = 0 ] && [ "${3:-0}" = 0 ] ;;
    temporal) [ "${3:-0}" -gt 0 ] && [ "${3:-0}" -le "$2" ] ;;
    *) [ "${3:-0}" = "$2" ] ;;
  esac
}
sp() { case "$1" in */*) echo "$D/specs/${1%/*} ${1##*/}" ;; *) echo "$D/specs $1" ;; esac; }
outf() { local N; N=$(basename "$1"); [ "$N" = specs ] && N=$(basename "$(dirname "$1")"); echo "$TLA_OUT/tlac/$N/$2/$2.out"; }
if [ "$1" = --one ]; then
  IDX=$2
  IFS=$'\t' read -r C M V N R WF _ < <(sed -n "${IDX}p" "$W/rows")
  read -r SD MM <<< "$(sp "$M")"
  L=$(TLAC_CC_JOBS=${TLAC_CC_JOBS:-1} TLAC_NO_REPLAY=1 TLAC_THREADS=1 "$T" "$SD" "$MM" "$C" "$CAP" < /dev/null)
  IFS='|' read -r _ A GV GS GT _ <<< "$L"
  GV=$(echo $GV)
  GN=$(echo "$GS" | grep -oE '[0-9,]+' | tr -d ,); GR=$(echo "$GT" | grep -oE '[0-9]+')
  EC=$(class "$V")
  GC=$(class "$GV")
  WHY=
  [ "$GC" = "$EC" ] || WHY="class $GC, expected $EC"
  if [ -z "$WHY" ] && [ "$GN" != "$N" ]; then WHY="distinct ${GN:-?}, expected $N"; fi
  if [ -z "$WHY" ] && ! trace_ok "$EC" "$R" "$GR"; then WHY="trace ${GR:-0}, expected $R"; fi
  O=$(outf "$SD" "$C")
  NT=0
  if [ -z "$WHY" ] && [ -f "$D/traces/$C.txt" ]; then
    TTT=$(awk -F'\t' -v c="$C" 'NR>1 && $1==c {print 1; exit}' "$D/trace-tolerated.tsv")
    if [ -z "$TTT" ]; then
      if diff <(awk -f "$D/trace.awk" "$D/traces/$C.txt") <(awk -f "$D/trace.awk" "$O") > /dev/null; then NT=1
      else WHY="trace differs from traces/$C.txt"; fi
    fi
  fi
  if [ -z "$WHY" ]; then
    echo "1 0 $NT" > "$W/res/$IDX.st"
    echo "ok   $C" > "$W/res/$IDX.out"
  else
    echo "0 1 0" > "$W/res/$IDX.st"
    { echo "FAIL $C | expected $EC | $N | trace $R | $WHY"; echo "     $L"; } > "$W/res/$IDX.out"
  fi
  exit 0
fi
J=${TLAC_BUILD_JOBS:-$(nproc)}
export W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
export TLA_OUT=$W
export CAP
mkdir -p "$W/res"
declare -A WANT
for C in \
  TwoPhase R_F1_P4 vw_init AssignmentInit oa_forall_init e2_fcnsub e4_init_disj_sc rf_eq \
  DieHard vw_inv e2_fcnsub_oot e4_inv_live_trunc d_except r2_init_forall_print_inv \
  ac_propbad_w1 vw_act e2_act_sa R_F1_P1 ac_dead_w1 \
  cnt2_inv_w1 rp_inve_w1 e4_inv_replay_cnt_w1 e2_batch_inv_w1 r2_sym_inv_err_w1 c_short2 cx_inv_div_w1 \
  e2_act_err e4_lz_act_div0 \
  ar_div0 ar_addstr st_eqint fn_appint ch_nowit rf_err \
  cx_next_app_w1 e4_lz_next_div0 e4_fcn_sub_assert r2_infexc_val \
  ac_partial_w1 e2_incomp_ty e2_incomp_agg e4_incomp_typed \
  e4_cons_next_err e4_cons_next_div0 e4_acons_div0 \
  fi_empty_err FingerprintExceptionInit cp_bad_used \
  le_en_init_div0 le_en_srch_div0 r2_sf_sub_div0 r2_init_forall_so; do
  WANT[$C]=1
done
: > "$W/rows"
while IFS=$'\t' read -r C M V N R WF _; do
  [ -n "${WANT[$C]}" ] && printf '%s\t%s\t%s\t%s\t%s\t%s\n' "$C" "$M" "$V" "$N" "$R" "$WF" >> "$W/rows"
done < <(tail -n +2 "$E")
awk -F'\t' '{print $2, $1}' "$W/rows" | while read -r M C; do echo $(sp "$M") "$C"; done | xargs -P "$J" -n 3 env TLAC_CC_JOBS=${TLAC_CC_JOBS:-1} TLAC_BUILD_ONLY=1 "$T" > /dev/null
CNT=$(wc -l < "$W/rows")
[ "$CNT" -gt 0 ] && seq 1 "$CNT" | xargs -P "$J" -n 1 "$0" --one
P=0; F=0; NT=0
for ((i = 1; i <= CNT; i++)); do
  cat "$W/res/$i.out"
  read -r p f nt < "$W/res/$i.st"
  P=$((P + p)); F=$((F + f)); NT=$((NT + nt))
done
echo "$P passed, $F failed ($NT exact traces)"
[ $F = 0 ]
