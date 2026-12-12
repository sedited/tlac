#!/usr/bin/env bash
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd)
N=${1:-${TLAC_VALIDATE_FUZZ:-200}}
SEED=${2:-${TLAC_VALIDATE_SEED:-1}}
[ $# -ge 1 ] && shift || true
[ $# -ge 1 ] && shift || true
CPU=$(nproc 2>/dev/null || echo 4)
DEFJ=$(( CPU > 48 ? 48 : CPU ))
J=${TLAC_VALIDATE_JOBS:-$DEFJ}
if [ -n "${TLAC_VALIDATE_WORK:-}" ]; then
  W=$TLAC_VALIDATE_WORK
elif [ -d /home/dev/.work-tmp ] && [ -w /home/dev/.work-tmp ]; then
  W=/home/dev/.work-tmp/tlac-trace-validator
else
  W=$D/../out/validate-traces
fi
mkdir -p "$W"
exec python3 "$D/validate_trace.py" --self-test --expect-tsv "$D/expect.tsv" --fuzz "$N" --seed "$SEED" --jobs "$J" --work-dir "$W" "$@"
