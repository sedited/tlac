#!/usr/bin/env bash
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd)
R=$(dirname "$D")
T=$R/tlac.sh
CC=${CC:-cc}
export TLAC_CC_JOBS=${TLAC_CC_JOBS:-1}

W=$(mktemp -d)
cleanup() {
  local p
  for p in $(ps -eo pid=,comm=,args= | awk -v w="$W/" '$2 == "java" && index($0, "TlacDaemon " w) {print $1}'); do
    kill -9 "$p" 2>/dev/null || true
  done
  rm -rf "$W"
}
trap cleanup EXIT

fail() { echo "FAIL: $*" >&2; exit 1; }
out_dir() { find "$1/tlac" -type d -name "$2" | head -1; }

SP_TP=$R/tests/specs/examples/transaction_commit
REAL_CC=$(command -v "$CC")
JAR=${TLA2TOOLS:-}
[ -n "$JAR" ] || for J in "$R/tla2tools.jar" "$R/../tla2tools.jar"; do [ -f "$J" ] && { JAR=$J; break; }; done
[ -f "$JAR" ] || fail "no tla2tools.jar"

mkdir -p "$W/c" "$W/o" "$W/spec" "$W/lib space" "$W/bin"

# -------------------------------------------------------------------------
# (a) Same-second edit invalidation (.tla, .cfg, TLA_LIBRARY same-size edit)
# -------------------------------------------------------------------------
cat > "$W/lib space/LibV.tla" <<'EOF'
---- MODULE LibV ----
EXTENDS Naturals
V == 2
====
EOF
cat > "$W/spec/EditTest.tla" <<'EOF'
---- MODULE EditTest ----
EXTENDS Naturals, LibV
CONSTANT M
VARIABLE x
Init == x = 0
Next == x < M + V /\ x' = x + 1
Inv == x <= 9
====
EOF
cat > "$W/spec/EditTest.cfg" <<'EOF'
CONSTANT M = 2
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
EOF

# Build + run initial (M=2, V=2 -> 5 states: 0..4)
out1=$(TLA_OUT="$W/o/ed" TLAC_CACHE="$W/c" TLA_LIBRARY="$W/lib space" TLAC_NO_DAEMON=1 "$T" "$W/spec" EditTest EditTest 30)
echo "$out1" | grep -q "5 distinct states found" || fail "initial edit test wrong: $out1"
ED_DS=$(out_dir "$W/o/ed" EditTest)
K1=$(cut -d' ' -f1 "$ED_DS/model.key")

# Same-second, same-byte-length in-place edit of .tla (Inv x <= 9 -> x <= 3, fails invariant!)
sed -i 's/x <= 9/x <= 3/' "$W/spec/EditTest.tla"
rc=0
out2=$(TLA_OUT="$W/o/ed" TLAC_CACHE="$W/c" TLA_LIBRARY="$W/lib space" TLAC_NO_DAEMON=1 "$T" "$W/spec" EditTest EditTest 30) || rc=$?
[ "$rc" -ne 0 ] || fail "same-second .tla edit did not invalidate cache ($out2)"
echo "$out2" | grep -q "Invariant Inv is violated" || fail "same-second .tla edit wrong verdict: $out2"
K2=$(cut -d' ' -f1 "$ED_DS/model.key")
[ "$K1" != "$K2" ] || fail "same-second .tla edit kept same key"

# Restore .tla and do same-second same-length edit of .cfg (M = 2 -> M = 4 -> 7 states)
sed -i 's/x <= 3/x <= 9/' "$W/spec/EditTest.tla"
sed -i 's/CONSTANT M = 2/CONSTANT M = 4/' "$W/spec/EditTest.cfg"
out3=$(TLA_OUT="$W/o/ed" TLAC_CACHE="$W/c" TLA_LIBRARY="$W/lib space" TLAC_NO_DAEMON=1 "$T" "$W/spec" EditTest EditTest 30)
echo "$out3" | grep -q "7 distinct states found" || fail "same-second .cfg edit did not invalidate cache: $out3"
K3=$(cut -d' ' -f1 "$ED_DS/model.key")
[ "$K2" != "$K3" ] || fail "same-second .cfg edit kept same key"

# Same-second, same-byte-length in-place edit of TLA_LIBRARY file (V == 2 -> V == 4 -> 9 states)
sed -i 's/V == 2/V == 4/' "$W/lib space/LibV.tla"
out4=$(TLA_OUT="$W/o/ed" TLAC_CACHE="$W/c" TLA_LIBRARY="$W/lib space" TLAC_NO_DAEMON=1 "$T" "$W/spec" EditTest EditTest 30)
echo "$out4" | grep -q "9 distinct states found" || fail "same-second TLA_LIBRARY edit did not invalidate cache: $out4"
K4=$(cut -d' ' -f1 "$ED_DS/model.key")
[ "$K3" != "$K4" ] || fail "same-second TLA_LIBRARY edit kept same key"
echo "ok   same_second_edit_invalidation (.tla, .cfg, TLA_LIBRARY with spaces)"

# -------------------------------------------------------------------------
# (b) TLAC_NO_CACHE=1 bypasses stat caches & forces rebuild without writing caches
# -------------------------------------------------------------------------
mkdir -p "$W/c_nc" "$W/o/nc"
# Seed only compiled client & classes/rt so test is fast
for p in "$W"/c/classes-* "$W"/c/client-* "$W"/c/rt-*; do
  [ -e "$p" ] && ln -s "$p" "$W/c_nc/" 2>/dev/null || true
done
cat > "$W/bin/logcc" <<EOF
#!/usr/bin/env bash
[ -n "\${LOGCC_FILE:-}" ] && echo "\$*" >> "\$LOGCC_FILE"
exec "$REAL_CC" "\$@"
EOF
chmod +x "$W/bin/logcc"

# Warm hit with TLAC_NO_CACHE unset should NOT invoke CC when model is already built
: > "$W/nc_hit.log"
TLA_OUT="$W/o/ed" TLAC_CACHE="$W/c" TLA_LIBRARY="$W/lib space" TLAC_NO_DAEMON=1 TLAC_BUILD_ONLY=1 "$T" "$W/spec" EditTest EditTest >/dev/null
K_BEFORE=$(cut -d' ' -f1 "$ED_DS/model.key")
MTIME_BEFORE=$(stat -c '%Y.%y' "$ED_DS/model")
TLA_OUT="$W/o/ed" TLAC_CACHE="$W/c" TLA_LIBRARY="$W/lib space" TLAC_NO_DAEMON=1 TLAC_BUILD_ONLY=1 "$T" "$W/spec" EditTest EditTest >/dev/null
MTIME_HIT=$(stat -c '%Y.%y' "$ED_DS/model")
[ "$MTIME_BEFORE" = "$MTIME_HIT" ] || fail "warm hit unexpectedly rebuilt model"

# Now with TLAC_NO_CACHE=1: MUST force rebuild and NOT create *.cache / bin-* / snap-* in $W/c_nc
: > "$W/nc_run.log"
CC="$W/bin/logcc" LOGCC_FILE="$W/nc_run.log" TLA_OUT="$W/o/nc" TLAC_CACHE="$W/c_nc" TLA_LIBRARY="$W/lib space" TLAC_NO_CACHE=1 TLAC_NO_DAEMON=1 TLAC_BUILD_ONLY=1 "$T" "$W/spec" EditTest EditTest >/dev/null
[ -s "$W/nc_run.log" ] || fail "TLAC_NO_CACHE=1 did not invoke CC"
[ "$(ls "$W/c_nc"/*.cache "$W/c_nc"/bin-* "$W/c_nc"/snap-* "$W/c_nc"/snaplib-* 2>/dev/null | wc -l)" -eq 0 ] || fail "TLAC_NO_CACHE=1 wrote cache files"
# Second run with TLAC_NO_CACHE=1 on same output dir MUST still rebuild (ignore model.key)
: > "$W/nc_run2.log"
CC="$W/bin/logcc" LOGCC_FILE="$W/nc_run2.log" TLA_OUT="$W/o/nc" TLAC_CACHE="$W/c_nc" TLA_LIBRARY="$W/lib space" TLAC_NO_CACHE=1 TLAC_NO_DAEMON=1 TLAC_BUILD_ONLY=1 "$T" "$W/spec" EditTest EditTest >/dev/null
[ -s "$W/nc_run2.log" ] || fail "second TLAC_NO_CACHE=1 did not force rebuild"
echo "ok   tlac_no_cache (bypasses stat/key caches, forces rebuild, writes no cache entries)"

# -------------------------------------------------------------------------
# (c) TLAC_ARCH override isolation
# -------------------------------------------------------------------------
mkdir -p "$W/c_arch" "$W/o/a1" "$W/o/a2" "$W/o/a3"
for p in "$W"/c/classes-* "$W"/c/client-*; do
  [ -e "$p" ] && ln -s "$p" "$W/c_arch/" 2>/dev/null || true
done
TLAC_ARCH=none TLA_OUT="$W/o/a1" TLAC_CACHE="$W/c_arch" TLAC_NO_DAEMON=1 TLAC_BUILD_ONLY=1 "$T" "$SP_TP" TwoPhase TwoPhase >/dev/null
TLAC_ARCH=-mpopcnt TLA_OUT="$W/o/a2" TLAC_CACHE="$W/c_arch" TLAC_NO_DAEMON=1 TLAC_BUILD_ONLY=1 "$T" "$SP_TP" TwoPhase TwoPhase >/dev/null
TLAC_ARCH=x86-64-v3 TLA_OUT="$W/o/a3" TLAC_CACHE="$W/c_arch" TLAC_NO_DAEMON=1 TLAC_BUILD_ONLY=1 "$T" "$SP_TP" TwoPhase TwoPhase >/dev/null
KA1=$(cut -d' ' -f1 "$(out_dir "$W/o/a1" TwoPhase)/model.key")
KA2=$(cut -d' ' -f1 "$(out_dir "$W/o/a2" TwoPhase)/model.key")
KA3=$(cut -d' ' -f1 "$(out_dir "$W/o/a3" TwoPhase)/model.key")
[ "$KA1" != "$KA2" ] && [ "$KA2" != "$KA3" ] && [ "$KA1" != "$KA3" ] || fail "TLAC_ARCH overrides did not produce distinct keys ($KA1 $KA2 $KA3)"
[ "$(ls -d "$W/c_arch"/rt-* | wc -l)" -eq 3 ] || fail "TLAC_ARCH did not isolate rt-* dirs"
echo "ok   tlac_arch_override (none, -mpopcnt, x86-64-v3 isolated)"

# -------------------------------------------------------------------------
# (d) CFLAGS / TLAC_NOFAST / TLAC_WORK* cache-key isolation
# -------------------------------------------------------------------------
mkdir -p "$W/wspec" "$W/c_iso" "$W/o/i_base" "$W/o/i_cf" "$W/o/i_nf" "$W/o/i_wc" "$W/o/i_wm" "$W/o/i_wa" "$W/o/i_w64"
cat > "$W/wspec/WorkIso.tla" <<'EOF'
---- MODULE WorkIso ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
WorkOp == 1
CostOp == 1
Idle == x = 0
====
EOF
cat > "$W/wspec/WorkIso.cfg" <<'EOF'
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
EOF
for p in "$W"/c/classes-* "$W"/c/client-* "$W"/c/rt-*; do
  [ -e "$p" ] && ln -s "$p" "$W/c_iso/" 2>/dev/null || true
done
iso_key() {
  local od=$1; shift
  env "$@" TLA_OUT="$od" TLAC_CACHE="$W/c_iso" TLAC_NO_DAEMON=1 TLAC_BUILD_ONLY=1 "$T" "$W/wspec" WorkIso WorkIso >/dev/null
  cut -d' ' -f1 "$(out_dir "$od" WorkIso)/model.key"
}
KI_BASE=$(iso_key "$W/o/i_base")
KI_CF=$(iso_key "$W/o/i_cf" CFLAGS="-DTEST_ISO_1")
KI_NF=$(iso_key "$W/o/i_nf" TLAC_NOFAST=1)
KI_WC=$(iso_key "$W/o/i_wc" TLAC_WORK_CYCLE="WorkOp/CostOp")
KI_WM=$(iso_key "$W/o/i_wm" TLAC_WORK_MACRO="WorkOp:Idle")
KI_WA=$(iso_key "$W/o/i_wa" TLAC_WORK_ACTION="WorkOp")
KI_W64=$(iso_key "$W/o/i_w64" TLAC_WORK_CYCLE="WorkOp/CostOp" TLAC_WORK64=1)
UNIQ_KEYS=$(printf '%s\n' "$KI_BASE" "$KI_CF" "$KI_NF" "$KI_WC" "$KI_WM" "$KI_WA" "$KI_W64" | sort -u | wc -l)
[ "$UNIQ_KEYS" -eq 7 ] || fail "expected 7 distinct keys for isolation matrix, got $UNIQ_KEYS"
echo "ok   cache_key_isolation (CFLAGS, TLAC_NOFAST, TLAC_WORK_CYCLE/MACRO/ACTION, TLAC_WORK64)"

# -------------------------------------------------------------------------
# (e) lld wiring, caching, LTO compatibility, and graceful fallback when unavailable
# -------------------------------------------------------------------------
mkdir -p "$W/c_lld" "$W/c_nolld" "$W/o/lld1" "$W/o/lld_lto" "$W/o/nolld1" "$W/o/fuzz_nolld"
for p in "$W"/c/classes-* "$W"/c/client-*; do
  [ -e "$p" ] && ln -s "$p" "$W/c_lld/" 2>/dev/null || true
  [ -e "$p" ] && ln -s "$p" "$W/c_nolld/" 2>/dev/null || true
done

# 1. Verify lld flag is probed & used when available (wrapper CC must NOT pollute lld.cache/rt-*/lld),
#    and real CC DOES cache lld.cache & rt-*/lld, and works with TLAC_LTO=1
: > "$W/lld_cc.log"
CC="$W/bin/logcc" LOGCC_FILE="$W/lld_cc.log" TLA_OUT="$W/o/lld1" TLAC_CACHE="$W/c_lld" TLAC_NO_DAEMON=1 "$T" "$SP_TP" TwoPhase TwoPhase 30 >/dev/null
grep -q -- "-fuse-ld=lld" "$W/lld_cc.log" || fail "lld was not used when available"
# Verify -fuse-ld=lld was NEVER passed with -c
if grep -E -- '(^| )-c( |$)' "$W/lld_cc.log" | grep -q -- '-fuse-ld=lld'; then
  fail "-fuse-ld=lld was erroneously passed during -c compilation"
fi
[ ! -f "$W/c_lld/lld.cache" ] || fail "non-cacheable wrapper CC should not write lld.cache"
[ ! -f "$W/c_lld/arch.cache" ] || fail "non-cacheable wrapper CC should not write arch.cache"

# Now run with real CC and verify lld.cache & rt-*/lld ARE created
TLA_OUT="$W/o/lld_real" TLAC_CACHE="$W/c_lld" TLAC_NO_DAEMON=1 "$T" "$SP_TP" TwoPhase TwoPhase 30 >/dev/null
[ -f "$W/c_lld/lld.cache" ] || fail "lld.cache not created for real CC"
[ "$(ls "$W/c_lld"/rt-*/lld 2>/dev/null | wc -l)" -ge 1 ] || fail "rt-*/lld not created for real CC"

# Verify TLAC_LTO=1 works cleanly
out_lto=$(TLA_OUT="$W/o/lld_lto" TLAC_CACHE="$W/c_lld" TLAC_LTO=1 TLAC_NO_DAEMON=1 "$T" "$SP_TP" TwoPhase TwoPhase 30)
echo "$out_lto" | grep -q "Model checking completed. No error has been found." || fail "TLAC_LTO=1 run failed: $out_lto"

# 2. Verify graceful fallback when -fuse-ld=lld fails
cat > "$W/bin/nolld_cc" <<EOF
#!/usr/bin/env bash
for a in "\$@"; do
  if [ "\$a" = "-fuse-ld=lld" ]; then
    echo "nolld_cc: lld unavailable" >&2
    exit 1
  fi
done
exec "$REAL_CC" "\$@"
EOF
chmod +x "$W/bin/nolld_cc"
out_nl=$(CC="$W/bin/nolld_cc" TLA_OUT="$W/o/nolld1" TLAC_CACHE="$W/c_nolld" TLAC_NO_DAEMON=1 "$T" "$SP_TP" TwoPhase TwoPhase 30)
echo "$out_nl" | grep -q "Model checking completed. No error has been found." || fail "lld fallback failed: $out_nl"

# 3. Verify FUZZ_LIB never passes -fuse-ld=lld
: > "$W/fuzz_cc.log"
CC="$W/bin/logcc" LOGCC_FILE="$W/fuzz_cc.log" TLA_OUT="$W/o/fuzz_nolld" TLAC_CACHE="$W/c_lld" TLAC_FUZZ_LIB=1 TLAC_NO_DAEMON=1 "$T" "$SP_TP" TwoPhase TwoPhase >/dev/null
if grep -q -- "-fuse-ld=lld" "$W/fuzz_cc.log"; then
  fail "-fuse-ld=lld was passed under TLAC_FUZZ_LIB=1"
fi
echo "ok   lld_and_fallback (cached lld, TLAC_LTO=1, graceful fallback, never on -c or FUZZ_LIB)"

# -------------------------------------------------------------------------
# (f) ASan + UBSan on tlac_client.c itself
# -------------------------------------------------------------------------
SRCH=$(sha256sum "$R/tlac_client.c" | cut -c1-64)
SAN_FLAGS="-fsanitize=address,undefined -fno-sanitize-recover=all -Wall -Wextra -Werror -g -O1"
"$CC" $SAN_FLAGS -std=gnu11 -DTLAC_CLIENT_SRC_HASH="\"$SRCH\"" "$R/tlac_client.c" -o "$W/client_san"
"$CC" $SAN_FLAGS -std=gnu11 -DTLAC_CLIENT_SRC_HASH="\"0000000000000000\"" "$R/tlac_client.c" -o "$W/client_stale"

export ASAN_OPTIONS=detect_leaks=1
export UBSAN_OPTIONS=print_stacktrace=1:halt_on_error=1

mkdir -p "$W/c_san" "$W/o_san"
# 1. Stale hash must return exit code 124
rc=0
"$W/client_stale" --prep "$R" "$W/c_san" "$W/spec" EditTest EditTest "$JAR" "$PWD" >/dev/null 2>&1 || rc=$?
[ "$rc" = 124 ] || fail "stale client expected rc=124, got $rc"

# 2. --prep cold & warm with TLA_LIBRARY containing spaces + symlinked spec file
mkdir -p "$W/sym_spec"
ln -s "$W/spec/EditTest.tla" "$W/sym_spec/EditTest.tla"
ln -s "$W/spec/EditTest.cfg" "$W/sym_spec/EditTest.cfg"
TLA_LIBRARY="$W/lib space" TLA_OUT="$W/o_san" "$W/client_san" --prep "$R" "$W/c_san" "$W/sym_spec" EditTest EditTest "$JAR" "$PWD" > "$W/prep1.out"
TLA_LIBRARY="$W/lib space" TLA_OUT="$W/o_san" "$W/client_san" --prep "$R" "$W/c_san" "$W/sym_spec" EditTest EditTest "$JAR" "$PWD" > "$W/prep2.out"
cmp -s "$W/prep1.out" "$W/prep2.out" || fail "ASan --prep cold vs warm output differed"

# 3. --prep with TLAC_NO_CACHE=1
TLAC_NO_CACHE=1 TLA_LIBRARY="$W/lib space" TLA_OUT="$W/o_san" "$W/client_san" --prep "$R" "$W/c_san" "$W/sym_spec" EditTest EditTest "$JAR" "$PWD" >/dev/null

# 4. --prep missing spec dir & missing cfg error paths
"$W/client_san" --prep "$R" "$W/c_san" "$W/nonexistent_dir_xyz" Foo Foo "$JAR" "$PWD" | tr '\0' '\n' | head -n 1 | grep -qx "ERR" || fail "missing spec dir did not emit ERR"
"$W/client_san" --prep "$R" "$W/c_san" "$W/sym_spec" EditTest NoSuchCfg "$JAR" "$PWD" | tr '\0' '\n' | head -n 1 | grep -qx "ERR" || fail "missing cfg did not emit ERR"

# 5. --probe-lld under ASan+UBSan
mkdir -p "$W/c_san/rt-dummy" "$W/o_san/tmp"
"$W/client_san" --probe-lld "$W/c_san" "$W/c_san/rt-dummy" "test-ccv" "$W/o_san/tmp" 0 >/dev/null
TLAC_NO_CACHE=1 "$W/client_san" --probe-lld "$W/c_san" "$W/c_san/rt-dummy" "test-ccv" "$W/o_san/tmp" 0 >/dev/null

# 6. --snap cached & TLAC_NO_CACHE=1 under ASan+UBSan (with symlinked .tla & library with spaces)
"$W/client_san" --snap "$W/c_san" "$W/o_san" "$W/sym_spec" EditTest "0123456789abcdef0123456789abcdef" "$W/lib space" "fedcba9876543210fedcba9876543210" > "$W/snap1.out"
"$W/client_san" --snap "$W/c_san" "$W/o_san" "$W/sym_spec" EditTest "0123456789abcdef0123456789abcdef" "$W/lib space" "fedcba9876543210fedcba9876543210" > "$W/snap2.out"
TLAC_NO_CACHE=1 "$W/client_san" --snap "$W/c_san" "$W/o_san" "$W/sym_spec" EditTest "0123456789abcdef0123456789abcdef" "$W/lib space" "fedcba9876543210fedcba9876543210" > "$W/snap_nc.out"
[ -f "$W/o_san/snap/EditTest.tla" ] && [ ! -L "$W/o_san/snap/EditTest.tla" ] || fail "--snap did not dereference symlinked .tla"
[ -f "$W/o_san/snap/lib-0/LibV.tla" ] || fail "--snap TLAC_NO_CACHE missing lib-0/LibV.tla"
echo "ok   asan_ubsan_tlac_client (0 ASan/LSan/UBSan findings across --prep, --probe-lld, --snap)"

# -------------------------------------------------------------------------
# (g) Red-team driver regressions: C2 (*.tmp* glob skip), H3 (replay client path validation),
#     H4 (NIX_CFLAGS_COMPILE/NIX_LDFLAGS key isolation), H5 (same-tick rt/tlac.c overwrite)
# -------------------------------------------------------------------------
# C2: stray client-*.tmp* file in cache must be skipped
mkdir -p "$W/c_c2" "$W/o/c2"
cat > "$W/c_c2/client-0000000000000000.tmp999999" <<'EOF'
#!/bin/sh
echo "BROKEN_TMP_CLIENT" >&2
exit 99
EOF
chmod +x "$W/c_c2/client-0000000000000000.tmp999999"
TLA_OUT="$W/o/c2" TLAC_CACHE="$W/c_c2" TLAC_NO_DAEMON=1 TLAC_BUILD_ONLY=1 "$T" "$SP_TP" TwoPhase TwoPhase >/dev/null || fail "C2: stray client-*.tmp* broke tlac.sh"

# H3: stale/missing client binary on line 1 of .replay must force NEED_BUILD=1 and refresh .replay
d_c2=$(out_dir "$W/o/c2" TwoPhase)
sed -i '1s|.*|/nonexistent/old-client|' "$d_c2/model.replay"
TLA_OUT="$W/o/c2" TLAC_CACHE="$W/c_c2" TLAC_NO_DAEMON=1 TLAC_BUILD_ONLY=1 "$T" "$SP_TP" TwoPhase TwoPhase >/dev/null
new_cl=$(head -n 1 "$d_c2/model.replay")
[ -x "$new_cl" ] && [ "$new_cl" != "/nonexistent/old-client" ] || fail "H3: .replay line 1 was not refreshed (got '$new_cl')"

# H4: NIX_CFLAGS_COMPILE and NIX_LDFLAGS must change LK and K
prep_lk_k() {
  local -a p=()
  mapfile -d '' -t p < <(env "$@" "$W/client_san" --prep "$R" "$W/c_san" "$W/spec" EditTest EditTest "$JAR" "$PWD" 2>/dev/null)
  printf '%s|%s\n' "${p[10]}" "${p[20]}"
}
nk0=$(prep_lk_k NIX_CFLAGS_COMPILE="" NIX_LDFLAGS="")
nk1=$(prep_lk_k NIX_CFLAGS_COMPILE="-DTEST_NIX_CF=1" NIX_LDFLAGS="")
nk2=$(prep_lk_k NIX_CFLAGS_COMPILE="" NIX_LDFLAGS="-L/tmp/test-nix-ld")
[ "$nk0" != "$nk1" ] || fail "H4: NIX_CFLAGS_COMPILE did not isolate LK/K"
[ "$nk0" != "$nk2" ] || fail "H4: NIX_LDFLAGS did not isolate LK/K"
[ "${nk0%|*}" != "${nk1%|*}" ] || fail "H4: NIX_CFLAGS_COMPILE did not isolate LK"
[ "${nk0%|*}" != "${nk2%|*}" ] || fail "H4: NIX_LDFLAGS did not isolate LK"

# H5: same-tick, same-size overwrite of rt/tlac.c must immediately change LK (no rt.cache racy-clean bug)
mkdir -p "$W/fake_tlac/rt"
cp "$R/tlac.sh" "$R/tlac_client.c" "$W/fake_tlac/"
cp "$R"/*.java "$W/fake_tlac/"
cp "$R"/rt/* "$W/fake_tlac/rt/"
printf '/* AAAA */\n' >> "$W/fake_tlac/rt/tlac.c"
touch -r "$R/rt/tlac.c" "$W/fake_tlac/rt/tlac.c"
mapfile -d '' -t hp1 < <("$W/client_san" --prep "$W/fake_tlac" "$W/c_san" "$W/spec" EditTest EditTest "$JAR" "$PWD" 2>/dev/null)
sed -i 's|/\* AAAA \*/|/* BBBB */|' "$W/fake_tlac/rt/tlac.c"
touch -r "$R/rt/tlac.c" "$W/fake_tlac/rt/tlac.c"
mapfile -d '' -t hp2 < <("$W/client_san" --prep "$W/fake_tlac" "$W/c_san" "$W/spec" EditTest EditTest "$JAR" "$PWD" 2>/dev/null)
[ "${hp1[10]}" != "${hp2[10]}" ] || fail "H5: same-tick same-size edit to rt/tlac.c produced identical LK=${hp1[10]}"
echo "ok   redteam_driver_regressions (C2 *.tmp* skip, H3 .replay client refresh, H4 NIX_* LK/K isolation, H5 same-tick rt/tlac.c hash)"

echo "ALL FAST DRIVER TESTS PASSED"
