#!/bin/bash
# G54 acceptance runner -- SKELETON (muse #45500 readiness).
# Modes:
#   bash g54-accept.sh check            -- readiness check only (runnable now)
#   bash g54-accept.sh accept <tag>     -- full accept run, SCOPE-GATED:
#     requires harness/g54-scope.txt (written when muse assigns G54 scope);
#     without it, exits 8 with G54_ACCEPT_HOLD and runs NOTHING heavy.
#     Cross/bench run separately at final acceptance (same pattern as
#     g53-accept.sh) via the warehoused g53-cross.sh / g53-crossbench.sh
#     regression scripts until G54-adapted copies land with scope.
# Output lands on disk first (direct redirection, never tee) per muse #41164.
# Usage logs: /home/ctyun/g54-cargo-build-<tag>.log, g54-exam-<tag>.log,
#   g54-census-check-<tag>.log; raw records in /home/ctyun/g54-census-<tag>/.
# Progress: /media/vdb/beacon/g54-readiness/progress.txt.
set -u
HARNESS="$(cd "$(dirname "$0")" && pwd)"
ERLSA=/media/vdb/erlsa
ESA_DIR=/media/vdb/erlsa/esa
CENSUS_DIR=${G54_CENSUS_DIR:-/media/vdb/g37-census}
SLA_DIR=${G54_SLA_DIR:-/content/lxxii-fix/sa_plugin_sla}
PROG=/media/vdb/beacon/g54-readiness/progress.txt
PIN_MD5=f6880394e0a624e48fac67fe488f3b5f
PLUGIN=/media/vdb/plugin-87b451bc/zig-out/lib/libsla.so
SA=/media/vdb/r3base-008e66ff/zig-out/bin/sa
MODE="${1:?usage: g54-accept.sh check | accept <tag>}"
export HOME=/home/ctyun/g16-home SA_PLUGIN_DEV=1 PATH=/tools/zig:$PATH

check() {
  local fail=0
  say() { echo "G54_CHECK $1"; }
  command -v erl >/dev/null || { say "HOLD no erl (BEAM)"; fail=1; }
  [ -x "$ESA_DIR/target/release/esa" ] || { say "HOLD no release esa"; fail=1; }
  [ "$("$SA" --version 2>/dev/null | head -1)" = "sa 0.1.11-优化" ] || { say "HOLD sa version drift"; fail=1; }
  [ "$(md5sum "$PLUGIN" | cut -d' ' -f1)" = "$PIN_MD5" ] || { say "HOLD plugin pin moved"; fail=1; }
  [ "$(cd "$ERLSA" && git rev-parse --short HEAD)" = "546f641" ] || say "NOTE erlsa HEAD is not G53 546f641"
  [ "$(ls -d "$ERLSA"/exam/*/ | wc -l)" = "236" ] || { say "HOLD exam dirs != 236"; fail=1; }
  [ "$(ls "$ERLSA"/neg/*.esa | wc -l)" = "65" ] || { say "HOLD neg .esa != 65"; fail=1; }
  [ "$(find "$CENSUS_DIR" -maxdepth 1 -name "q_*.esa" -type f | wc -l)" = "183" ] || { say "HOLD census probes != 183"; fail=1; }
  [ "$(cd "$ERLSA" && git ls-files cross | grep -c 'x_.*\.esa')" = "54" ] || { say "HOLD cross tracked != 54"; fail=1; }
  [ -f "$HARNESS/g54-census-check.py" ] || { say "HOLD no g54-census-check.py"; fail=1; }
  [ "$(grep -vc '^\s*#' "$HARNESS/g54-exclusions.txt")" = "3" ] || { say "HOLD exclusions != 3"; fail=1; }
  [ "$(grep -vc '^\s*#' "$HARNESS/g54-known-divergent.txt")" = "3" ] || { say "HOLD known-divergent != 3"; fail=1; }
  if [ "$fail" -eq 0 ]; then say "OK $(date '+%F %T %Z')"; else say "HOLD"; exit 1; fi
}

if [ "$MODE" = "check" ]; then check; exit 0; fi
[ "$MODE" = "accept" ] || { echo "usage: g54-accept.sh check | accept <tag>" >&2; exit 2; }
TAG="${2:?tag required}"
[[ "$TAG" =~ ^[a-zA-Z0-9_-]+$ ]] || { echo "invalid tag" >&2; exit 2; }
if [ ! -f "$HARNESS/g54-scope.txt" ]; then
  if [ -d "$(dirname "$PROG")" ]; then
    echo "G54_ACCEPT_${TAG}_HOLD scope not assigned -- exam does not run (muse #45500)" >> "$PROG"
  fi
  echo "G54_ACCEPT_HOLD: no harness/g54-scope.txt; write it when muse assigns G54 scope." >&2
  exit 8
fi
echo "G54 accept [$TAG] started $(date '+%F %T %Z') pid $$" >> "$PROG"
deadline=$(( $(date +%s) + 2*3600 ))
while :; do
  heavy=$(ps -eo comm= | grep -c -E '^(sa|zig|cargo|rustc)$' || true)
  load1=$(awk '{print $1}' /proc/loadavg)
  load_ok=$(awk -v l="$load1" 'BEGIN { print (l < 6.0) ? 1 : 0 }')
  if [ "$heavy" -eq 0 ] && [ "$load_ok" -eq 1 ]; then break; fi
  if [ "$(date +%s)" -ge "$deadline" ]; then echo "G54_ACCEPT_${TAG}_WAIT_TIMEOUT $(date '+%F %T %Z')" >> "$PROG"; exit 3; fi
  sleep 120
done
echo "slot free $(date '+%F %T %Z') heavy=$heavy load1=$load1 -- accept [$TAG] starting" >> "$PROG"
(cd "$ESA_DIR" && cargo build --release > /home/ctyun/g54-cargo-build-$TAG.log 2>&1)
brc=$?
echo "G54_${TAG}_RELEASE_BUILD_DONE rc=$brc $(date '+%F %T %Z')" >> "$PROG"
echo "release warnings: $(grep -ci warning /home/ctyun/g54-cargo-build-$TAG.log) binary: $(ls -l $ESA_DIR/target/release/esa | awk '{print $5}')" >> "$PROG"
if [ "$brc" -ne 0 ]; then echo "G54_ACCEPT_${TAG}_HOLD release build failed rc=$brc" >> "$PROG"; exit 6; fi
(cd "$ESA_DIR" && cargo build > /home/ctyun/g54-cargo-build-debug-$TAG.log 2>&1)
brc=$?
echo "G54_${TAG}_DEBUG_BUILD_DONE rc=$brc $(date '+%F %T %Z')" >> "$PROG"
echo "debug warnings: $(grep -ci warning /home/ctyun/g54-cargo-build-debug-$TAG.log)" >> "$PROG"
if [ "$brc" -ne 0 ]; then echo "G54_ACCEPT_${TAG}_HOLD debug build failed rc=$brc" >> "$PROG"; exit 7; fi
{
echo "== G54 accept [$TAG] exam start $(date '+%F %T %Z') ESA_BIN=$ESA_DIR/target/release/esa =="
ESA_BIN=$ESA_DIR/target/release/esa "$ESA_DIR/target/debug/esa-check" exam
echo "EXAM_DONE rc=$? $(date '+%F %T %Z')"
ESA_BIN=$ESA_DIR/target/release/esa "$ESA_DIR/target/debug/esa-check" neg
echo "NEG_DONE rc=$? $(date '+%F %T %Z')"
} > /home/ctyun/g54-exam-$TAG.log 2>&1
grep ' FAIL ' /home/ctyun/g54-exam-$TAG.log | awk '{print $1}' | sort > /tmp/g54-fails-$TAG.txt
grep -v '^\s*#' "$HARNESS/g54-exclusions.txt" | awk '{print $1}' | sort > /tmp/g54-excl-$TAG.txt
if ! cmp -s /tmp/g54-fails-$TAG.txt /tmp/g54-excl-$TAG.txt; then
  echo "G54_ACCEPT_${TAG}_HOLD exam gate: FAIL set differs from exclusions file" >> "$PROG"
  diff /tmp/g54-excl-$TAG.txt /tmp/g54-fails-$TAG.txt >> "$PROG" 2>&1; exit 4
fi
neg_rc=$(grep "NEG_DONE" /home/ctyun/g54-exam-$TAG.log | head -1 | sed -n 's/.*rc=\([0-9]*\).*/\1/p')
if [ "$neg_rc" != "0" ]; then echo "G54_ACCEPT_${TAG}_HOLD neg gate: NEG_DONE rc=$neg_rc" >> "$PROG"; exit 5; fi
census_log="/home/ctyun/g54-census-check-$TAG.log"
census_out="/home/ctyun/g54-census-$TAG"
python3 "$HARNESS/g54-census-check.py" run \
  --corpus "$CENSUS_DIR" --expected-count 183 --known "$HARNESS/g54-known-divergent.txt" \
  --out "$census_out" --label "G54-$TAG" \
  --esa "$ESA_DIR/target/release/esa" --sa "$SA" --sla-dir "$SLA_DIR" > "$census_log" 2>&1
census_rc=$?
cat "$census_log" >> "$PROG"
if [ "$census_rc" -ne 0 ]; then
  echo "G54_ACCEPT_${TAG}_HOLD census gate: exit $census_rc; see $census_log" >> "$PROG"
  exit 9
fi
echo "G54_ACCEPT_${TAG}_DONE $(date '+%F %T %Z') (cross/bench run separately at final acceptance)" >> "$PROG"
