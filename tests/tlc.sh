#!/usr/bin/env bash
D=$(cd "$(dirname "$0")" && pwd)
[ $# -ge 2 ] || { echo "usage: tlc.sh <module> <config> [rawdir]"; exit 2; }
M=$1; C=$2
JAR=${TLA2TOOLS:-$D/../tla2tools.jar}
case "$M" in */*) SD=$D/specs/${M%/*}; MM=${M##*/} ;; *) SD=$D/specs; MM=$M ;; esac
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
(cd "$SD" && timeout "${CAP:-600}" java -XX:+UseSerialGC -Djava.io.tmpdir="$W" -cp "$JAR" tlc2.TLC -workers 1 -nowarning -metadir "$W/m" -config "$C.cfg" "$MM" > "$W/out" 2>&1)
RC=$?
[ -n "$3" ] && cp "$W/out" "$3/$C.out"
[ -n "$TRACES" ] && [ $RC != 0 ] && awk -f "$D/traceblock.awk" "$W/out" > "$TRACES/$C.txt"
V=$(grep -m1 -E '^Error: |^Model checking completed' "$W/out")
[ -n "$V" ] || V="other: $(grep -m1 -v -E '^(TLC2|Running|Parsing|Semantic|Starting|Computing|Finished computing|Implied|Checking)' "$W/out")"
N=$(grep -oE '[0-9]+ distinct states found' "$W/out" | tail -1 | cut -d' ' -f1)
case "$V" in *"by the initial state"*) N=0 ;; esac
T=$(grep -cE '^State [0-9]+:' "$W/out")
printf '%s\t%s\t%s\t%s\t%s\tsame\t%s\n' "$C" "$M" "$V" "${N:-0}" "$T" "$RC"
