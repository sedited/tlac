#!/usr/bin/env bash
D=$(cd "$(dirname "$0")" && pwd)
T=$D/../tlac.sh
if [ "$1" = --one ]; then
  shift
  I=$1 MODE=$2 SD=$3 M=$4 C=$5 O=$W/$2/$1
  [ -n "$BUILD" ] && { [ "$MODE" = mem ] && TLA_OUT=$W/b TLAC_CC_JOBS=${TLAC_CC_JOBS:-1} TLAC_BUILD_ONLY=1 "$T" "$SD" "$M" "$C" > /dev/null 2>&1; exit 0; }
  B=$(ls -d "$W"/b/tlac/*/"$C" 2> /dev/null | head -1)
  [ -n "$B" ] && mkdir -p "$O/tlac/$(basename "$(dirname "$B")")" && cp -r "$B" "$O/tlac/$(basename "$(dirname "$B")")/"
  if [ "$MODE" = disk ]; then mkdir -p "$W/d/$I"; export TLAC_DISK=$W/d/$I TLAC_DISK_MEM=${TLAC_DISK_MEM:-0.001} TH=${DISK_THREADS:-4}; else TH=1; fi
  L=$(TLA_OUT=$O TLAC_CC_JOBS=${TLAC_CC_JOBS:-1} TLAC_THREADS=$TH "$T" "$SD" "$M" "$C" "$CAP" < /dev/null 2>&1 | tail -1)
  F=$(ls "$O"/tlac/*/"$C/$C.out" 2> /dev/null | head -1)
  E=$( [ -n "$F" ] && grep -m1 '^Error' "$F")
  H=$( [ -n "$F" ] && awk '/^Error/{p=1} /states generated/{p=0} p{if(/StackOverflowError/)so=1; if(so && /^\tat /)next; if(so && /^Error: The error occurred when TLC was evaluating/){p=0;next} gsub(/@[0-9a-f]+/,"@ADDR"); print}' "$F" | sha256sum | cut -c1-16)
  IFS='|' read -r _ A V S R _ <<< "$L"
  grep -q '^TLAC_DISK refused' "$F" 2> /dev/null && A=refused
  printf '%s|%s|%s|%s|%s|%s\n' "$(echo $A)" "$(echo $V)" "$(echo $S)" "$(echo $R)" "$E" "$H" > "$W/res/$I.$MODE"
  rm -rf "$O"
  [ "$MODE" = disk ] && rm -rf "$W/d/$I"
  exit 0
fi
export CAP=${CAP:-120}
J=${TLAC_BUILD_JOBS:-$(nproc)}
DJ=${DISK_JOBS:-$(( (J + 3) / 4 ))}
FM=${FM:-$D/../../..}
export W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
mkdir -p "$W/res"
sp() { case "$1" in */*) echo "$D/specs/${1%/*} ${1##*/}" ;; *) echo "$D/specs $1" ;; esac; }
tail -n +2 "$D/expect.tsv" | awk -F'\t' '$6 != "refused" {print $2, $1}' | while read -r M C; do echo $(sp "$M") "$C"; done > "$W/list"
if [ -f "$FM/tools/check/micro.txt" ] && [ -z "$DISK_NO_MICRO" ]; then
  while read -r MD C; do
    [ -n "$MD" ] || continue
    if [ -d "$FM/components/$MD/specs" ]; then MDIR=$FM/components/$MD; else MDIR=$FM/models/$MD; fi
    S=$MDIR/specs
    [ -f "$S/$C.cfg" ] || python3 -I "$MDIR/cfgs.py" > /dev/null
    M=$(python3 -I "$FM/tools/tlcmod.py" "$S" "$S/$C.cfg")
    echo "$S $M $C"
  done < "$FM/tools/check/micro.txt" >> "$W/list"
else
  echo "skip micro configs: no $FM/tools/check/micro.txt (set FM=<formal-methods checkout>)"
fi
awk '{print NR, "mem", $0}' "$W/list" | tac | BUILD=1 xargs -P "$J" -L1 "$0" --one
awk '{print NR, "mem", $0; print NR, "disk", $0}' "$W/list" | tac | xargs -P "$DJ" -L1 "$0" --one
P=0; F=0; K=0; N=0; X=0
while read -r SD M C; do
  N=$((N + 1))
  A=$(cat "$W/res/$N.mem" 2> /dev/null); B=$(cat "$W/res/$N.disk" 2> /dev/null)
  case "$A$B" in *capped*) K=$((K + 1)); echo "slow $C"; continue ;; esac
  case "$B" in refused*) X=$((X + 1)); echo "refused $C"; continue ;; esac
  if [ -n "$A" ] && [ "$A" = "$B" ]; then P=$((P + 1)); echo "same $C"
  else F=$((F + 1)); echo "DIFF $C"; echo "     mem  $A"; echo "     disk $B"; fi
done < "$W/list"
echo "$P same, $F differ, $K capped, $X refused"
[ $F = 0 ]
