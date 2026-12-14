#!/usr/bin/env bash
D=$(cd "$(dirname "$0")" && pwd)
T=$D/../tlac.sh
th() { case "$1" in *_w1) echo 1 ;; *) echo "${TLAC_THREADS:-2}" ;; esac; }
cap() { awk -F'\t' -v c="$1" '$1 == c {print $2; f = 1} END {if (!f) print 60}' "$D/oracle_caps.tsv"; }
sp() { case "$1" in */*) echo "$D/specs/${1%/*} ${1##*/}" ;; *) echo "$D/specs $1" ;; esac; }
outf() { local P N; P=$(realpath "$1"); N=$(basename "$P"); [ "$N" = specs ] && N=$(basename "$(dirname "$P")"); echo "$2/tlac/$N/$3/$3.out"; }
if [ "$1" = --one ]; then
  I=$2 SD=$3 MM=$4 C=$5
  OD="$W/r/$I"
  P_SD=$(realpath "$SD")
  SN=$(basename "$P_SD"); [ "$SN" = specs ] && SN=$(basename "$(dirname "$P_SD")")
  B="$W/tlac/$SN/$C"
  if [ -d "$B" ]; then
    mkdir -p "$OD/tlac/$SN"
    cp -a "$B" "$OD/tlac/$SN/"
  fi
  L=$(TLAC_CC_JOBS=${TLAC_CC_JOBS:-1} TLAC_THREADS=$(th "$C") TLA_OUT="$OD" TLAC_ORACLE=$N "$T" "$SD" "$MM" "$C" "$(cap "$C")" < /dev/null)
  RC=$?
  O=$(outf "$SD" "$OD" "$C")
  if [ $RC != 7 ] && grep -q "^Oracle: .*no mismatch" "$O"; then
    echo "1 0" > "$W/res/$I.st"
    echo "ok   $C $(grep -oE '^Oracle: [0-9]+ states' "$O" | cut -d' ' -f2)" > "$W/res/$I.out"
  else
    echo "0 1" > "$W/res/$I.st"
    { echo "FAIL $C | $L"; sed -n '/oracle/,$p' "$O" | head -40; } > "$W/res/$I.out"
  fi
  rm -rf "$OD"
  exit 0
fi
export W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
export N=${TLAC_ORACLE:-1000}
J=${TLAC_BUILD_JOBS:-$(nproc)}
RJ=${TLAC_ORACLE_JOBS:-$(( J > 48 ? 48 : J ))}
mkdir -p "$W/res" "$W/r"
tail -n +2 "$D/expect.tsv" | awk -F'\t' '$6 != "refused" {print $2, $1}' | while read -r M C; do echo $(sp "$M") "$C"; done > "$W/list"
xargs -P "$J" -n 3 env TLA_OUT="$W" TLAC_CC_JOBS=${TLAC_CC_JOBS:-1} TLAC_BUILD_ONLY=1 "$T" < "$W/list" > /dev/null
CNT=$(wc -l < "$W/list")
if [ "$CNT" -ge 1 ]; then
  read -r SD1 MM1 C1 < "$W/list"
  "$0" --one 1 "$SD1" "$MM1" "$C1"
  if [ "$CNT" -ge 2 ]; then
    awk 'NR==FNR{split($0,a,"\t"); cap[a[1]]=1; next} FNR>1{print (cap[$3]?0:1), FNR, $0}' "$D/oracle_caps.tsv" "$W/list" | sort -s -k1,1n | cut -d' ' -f2- | xargs -P "$RJ" -L1 "$0" --one
  fi
fi
P=0; F=0
for ((i = 1; i <= CNT; i++)); do
  cat "$W/res/$i.out"
  read -r p f < "$W/res/$i.st"
  P=$((P + p)); F=$((F + f))
done
M=$(ls "$W"/tlac/*/q_tstr3/model | head -1)
TLAC_ORACLE=1 TLAC_THREADS=2 TLAC_ORACLE_CMD='cat > /dev/null' timeout 30 env --ignore-signal=CHLD "$M" > /dev/null
if [ $? = 75 ]; then P=$((P + 1)); echo "ok   sidecar wait with SIGCHLD ignored"; else F=$((F + 1)); echo "FAIL sidecar wait with SIGCHLD ignored"; fi
if [ "$(uname)" = Linux ]; then
  TLAC_ORACLE=1 TLAC_THREADS=2 TLAC_ORACLE_CMD='sleep 60' "$M" > /dev/null &
  K=$!
  sleep 1
  S=$(ps -o pid= --ppid $K)
  kill -9 $K
  wait $K 2> /dev/null
  sleep 1
  if [ -n "$S" ] && [ -z "$(ps -o stat= -p $S | grep -v Z)" ]; then P=$((P + 1)); echo "ok   sidecar ends with the checker"; else F=$((F + 1)); echo "FAIL sidecar ends with the checker"; [ -n "$S" ] && kill $S; fi
fi
echo "$P passed, $F failed"
[ $F = 0 ]
