#!/usr/bin/env bash
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd)
R=$(dirname "$D")
JAR=${TLA2TOOLS:-}
[ -n "$JAR" ] || for J in "$R/tla2tools.jar" "$R/../tla2tools.jar"; do [ -f "$J" ] && { JAR=$J; break; }; done
[ -f "$JAR" ] || { echo "no tla2tools.jar: run $R/fetch-tlc.sh or set TLA2TOOLS" >&2; exit 2; }
SEED=${1:-${TLAC_ORDER_SEED:-1}}
COUNT=${2:-${TLAC_ORDER_COUNT:-400}}
CC=${CC:-cc}
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
mkdir -p "$W/cls"
if command -v javac > /dev/null; then JC=(javac); else JC=(java -m jdk.compiler/com.sun.tools.javac.Main); fi
"${JC[@]}" -source 21 -target 21 -nowarn -cp "$JAR" -d "$W/cls" "$D/OrderOracle.java" &
P1=$!
"$CC" -O1 -std=gnu11 -pthread -w -I "$R/rt" "$D/order_oracle.c" "$R/rt/tlac.c" -o "$W/fast" &
P2=$!
"$CC" -O1 -std=gnu11 -pthread -w -DTLAC_NOFAST -I "$R/rt" "$D/order_oracle.c" "$R/rt/tlac.c" -o "$W/nofast" &
P3=$!
wait "$P1" "$P2" "$P3"
java -cp "$JAR:$W/cls" OrderOracle "$SEED" "$COUNT" > "$W/cases.txt"
printf 'fast   '
"$W/fast" "$W/cases.txt"
printf 'nofast '
"$W/nofast" "$W/cases.txt"
