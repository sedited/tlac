#!/usr/bin/env bash
D=$(cd "$(dirname "$0")" && pwd)
T=$D/../tlac.sh
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
N=${TLAC_ORACLE:-1000}
J=${TLAC_BUILD_JOBS:-$(nproc)}
th() { case "$1" in *_w1) echo 1 ;; *) echo "$TLAC_THREADS" ;; esac; }
cap() { awk -F'\t' -v c="$1" '$1 == c {print $2; f = 1} END {if (!f) print 60}' "$D/oracle_caps.tsv"; }
sp() { case "$1" in */*) echo "$D/specs/${1%/*} ${1##*/}" ;; *) echo "$D/specs $1" ;; esac; }
tail -n +2 "$D/expect.tsv" | awk -F'\t' '$6 != "refused" {print $2, $1}' | while read -r M C; do echo $(sp "$M") "$C"; done > "$W/list"
xargs -P "$J" -n 3 env TLA_OUT="$W" TLAC_BUILD_ONLY=1 "$T" < "$W/list" > /dev/null
P=0; F=0
while read -r SD MM C; do
  L=$(TLAC_THREADS=$(th "$C") TLA_OUT="$W" TLAC_ORACLE=$N "$T" "$SD" "$MM" "$C" "$(cap "$C")" < /dev/null)
  RC=$?
  O=$(ls "$W"/tlac/*/"$C/$C.out" 2> /dev/null | head -1)
  if [ $RC != 7 ] && grep -q "^Oracle: .*no mismatch" "$O"; then P=$((P + 1)); echo "ok   $C $(grep -oE '^Oracle: [0-9]+ states' "$O" | cut -d' ' -f2)"
  else F=$((F + 1)); echo "FAIL $C | $L"; sed -n '/oracle/,$p' "$O" | head -40; fi
done < "$W/list"
echo "$P passed, $F failed"
[ $F = 0 ]
