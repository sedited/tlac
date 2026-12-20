#!/usr/bin/env bash
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd)
R=$(dirname "$D")
T=$R/tlac.sh
REPS=${REPS:-5}
THREADS=${THREADS:-1 8 32}
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT

CASES=(
  "det_inv_order|12|Error: Invariant InvA is violated.|3"
  "det_init_order|12|Error: Invariant InvA is violated by the initial state:|0"
  "det_deadlock_order|11|Error: Deadlock reached.|2"
  "det_inv_vs_dead|12|Error: Invariant InvA is violated.|3"
  "det_act_order|13|Error: Action property ActA is violated.|3"
)

for item in "${CASES[@]}"; do
  IFS='|' read -r CFG _ _ _ <<< "$item"
  TLA_OUT="$W/b_$CFG" TLAC_CC_JOBS=${TLAC_CC_JOBS:-4} TLAC_BUILD_ONLY=1 "$T" "$D/specs" det_tiebreak "$CFG" > /dev/null
done

extract_block() {
  awk '/^Error:/{p=1} /states generated/{p=0} p{print}' "$1"
}

P=0
F=0
for item in "${CASES[@]}"; do
  IFS='|' read -r CFG EXP_RC EXP_LINE EXP_TR <<< "$item"
  BIN=$(ls "$W/b_$CFG"/tlac/*/"$CFG"/model)
  BASE_BLOCK=""
  BASE_HASH=""
  BAD=""
  for TH in $THREADS; do
    for ((r = 1; r <= REPS; r++)); do
      OUT="$W/out_${CFG}_t${TH}_r${r}"
      set +e
      TLAC_THREADS=$TH "$BIN" > "$OUT" 2>&1
      RC=$?
      set -e
      FIRST=$(grep -m1 '^Error:' "$OUT" || true)
      TR=$(grep -c '^State [0-9]\+:' "$OUT" || true)
      BLK=$(extract_block "$OUT")
      H=$(printf '%s\n' "$BLK" | sha256sum | cut -c1-16)
      if [ "$RC" != "$EXP_RC" ] || [ "$FIRST" != "$EXP_LINE" ] || [ "$TR" != "$EXP_TR" ]; then
        BAD="${BAD}; t${TH}#${r}: rc=${RC} line='${FIRST}' tr=${TR}"
      elif [ -z "$BASE_HASH" ]; then
        BASE_HASH="$H"
        BASE_BLOCK="$BLK"
      elif [ "$H" != "$BASE_HASH" ]; then
        BAD="${BAD}; t${TH}#${r}: hash=${H} != ${BASE_HASH}"
      fi
    done
  done
  DISK_DIR="$W/disk_${CFG}"
  mkdir -p "$DISK_DIR"
  OUT="$W/out_${CFG}_disk"
  set +e
  TLAC_THREADS=8 TLAC_DISK="$DISK_DIR" TLAC_DISK_MEM=0.001 "$BIN" > "$OUT" 2>&1
  RC=$?
  set -e
  FIRST=$(grep -m1 '^Error:' "$OUT" || true)
  TR=$(grep -c '^State [0-9]\+:' "$OUT" || true)
  BLK=$(extract_block "$OUT")
  H=$(printf '%s\n' "$BLK" | sha256sum | cut -c1-16)
  if [ "$RC" != "$EXP_RC" ] || [ "$FIRST" != "$EXP_LINE" ] || [ "$TR" != "$EXP_TR" ]; then
    BAD="${BAD}; disk: rc=${RC} line='${FIRST}' tr=${TR}"
  elif [ "$H" != "$BASE_HASH" ]; then
    BAD="${BAD}; disk: hash=${H} != ${BASE_HASH}"
  fi
  rm -rf "$DISK_DIR"
  if [ -z "$BAD" ]; then
    P=$((P + 1))
    echo "ok   $CFG (rc=$EXP_RC tr=$EXP_TR hash=$BASE_HASH across threads={$THREADS} x$REPS + disk)"
  else
    F=$((F + 1))
    echo "FAIL $CFG$BAD"
  fi
done

echo "$P passed, $F failed"
[ "$F" = 0 ]
