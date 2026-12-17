#!/usr/bin/env bash
# Plant control for scripts/macos_report.sh (#383), offline: DRY_RUN=1 with
# fixture runs in place of the API, so nothing is posted and no token is used.
#   1. Fork and pull_request shapes print "not reported" and exit 0.
#   2. The real no-show (run 49657019993), a failure, a success and a manual
#      cancel give the expected verdicts.
#   3. Mutant: the same script with the event and repository filter removed
#      must FAIL check 1. A filter that changes nothing would pass check 1
#      vacuously; this proves it is load-bearing.
set -euo pipefail
cd "$(dirname "$0")/.."
F=scripts/fixtures/macos-report
S=scripts/macos_report.sh
command -v jq >/dev/null || { echo "FAIL: jq is required"; exit 1; }

run_case() { # script run-fixture jobs-fixture -> stdout; exit code in $rc
  out=$(DRY_RUN=1 GH_REPO=pulseengine/ordeal RUN_ID=49657019993 \
        RUN_FIXTURE="$2" JOBS_FIXTURE="$3" bash "$1" 2>&1) && rc=0 || rc=$?
}

shapes() { # script -> number of fork/PR shapes NOT skipped
  local bad=0 f
  for f in run-fork-pr run-same-repo-pr run-fork-head; do
    run_case "$1" "$F/$f.json" "$F/jobs-noshow.json"
    if [ "$rc" -eq 0 ] && grep -q 'not reported' <<<"$out"; then
      echo "  skip  $f: $out"
    else
      echo "  REPORTED $f (exit $rc): $out"; bad=$((bad + 1))
    fi
  done
  return "$bad"
}

fail=0
echo "1. fork and pull_request shapes are skipped"
shapes "$S" || fail=1

echo "2. same-repo verdicts"
expect() { # run jobs pattern
  run_case "$S" "$F/$1.json" "$F/$2.json"
  if [ "$rc" -eq 0 ] && grep -q "$3" <<<"$out"; then echo "  ok    $1 + $2: $out"
  else echo "  FAIL  $1 + $2 (exit $rc): $out"; fail=1; fi
}
expect run-schedule-noshow jobs-noshow 'runner no-show (cancelled with 0 steps)'
expect run-schedule-noshow jobs-failure 'macOS build + smoke: failed'
expect run-schedule-noshow jobs-manual-cancel 'manual cancel); not reported'
jq '.jobs[0].conclusion="success"' "$F/jobs-noshow.json" > "${TMPDIR:-/tmp}/jobs-success.$$.json"
run_case "$S" "$F/run-schedule-noshow.json" "${TMPDIR:-/tmp}/jobs-success.$$.json"
rm -f "${TMPDIR:-/tmp}/jobs-success.$$.json"
if [ "$rc" -eq 0 ] && grep -q 'nothing to report' <<<"$out"; then echo "  ok    success: $out"
else echo "  FAIL  success (exit $rc): $out"; fail=1; fi

echo "3. mutant without the filter must report the fork shapes"
M="${TMPDIR:-/tmp}/macos_report_mutant.$$.sh"
sed -e 's/case "\$event" in push|schedule|workflow_dispatch) ;; \*)/case "$event" in *) ;; __never__)/' \
    -e 's/if \[ "\$head_repo" != "\$GH_REPO" \]; then/if false; then/' "$S" > "$M"
if cmp -s "$S" "$M"; then echo "  FAIL  the mutant is identical to the script (sed matched nothing)"; fail=1
elif shapes "$M"; then echo "  FAIL  the mutant still skips every shape: the filter is not what skips them"; fail=1
else echo "  ok    the mutant reports the shapes, so the filter is load-bearing"; fi
rm -f "$M"

[ "$fail" -eq 0 ] && echo "check_macos_report: PASS" || echo "check_macos_report: FAIL"
exit "$fail"
