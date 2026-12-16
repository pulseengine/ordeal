#!/usr/bin/env bash
# Open or update the macOS tracking issue for one run of the "macOS" workflow
# (#383). Called by .github/workflows/macos-report.yml with GH_REPO and
# RUN_ID set; tested by scripts/check_macos_report.sh with DRY_RUN=1 and the
# RUN_FIXTURE / JOBS_FIXTURE files in place of the API.
#
# Reported: the macOS job failed, or it was cancelled with 0 steps (no
# runner picked it up). Not reported: success, a cancel after steps ran, and
# any run not triggered by push, schedule or workflow_dispatch in this
# repository. The workflow's if: applies the same event and repository
# filter; it is repeated here so a workflow_dispatch replay cannot report a
# fork or pull_request run.
set -euo pipefail
case "${RUN_ID:-}" in ''|*[!0-9]*) echo "run id must be numeric: '${RUN_ID:-}'"; exit 1 ;; esac
: "${GH_REPO:?GH_REPO must be set}"
if [ -n "${DRY_RUN:-}" ] && [ -n "${RUN_FIXTURE:-}" ]; then run=$(cat "$RUN_FIXTURE")
else run=$(gh api "repos/$GH_REPO/actions/runs/$RUN_ID"); fi
event=$(jq -r .event <<<"$run")
head_repo=$(jq -r '.head_repository.full_name // ""' <<<"$run")
case "$event" in push|schedule|workflow_dispatch) ;; *)
  echo "run $RUN_ID was triggered by '$event'; only push, schedule and workflow_dispatch runs are reported, not reported"; exit 0 ;; esac
if [ "$head_repo" != "$GH_REPO" ]; then
  echo "run $RUN_ID is from '$head_repo', not $GH_REPO; not reported"; exit 0
fi
name=$(jq -r .name <<<"$run")
if [ "$name" != macOS ]; then echo "run $RUN_ID is '$name', not macOS"; exit 1; fi
attempt=$(jq -r .run_attempt <<<"$run")
sha=$(jq -r .head_sha <<<"$run")
url=$(jq -r .html_url <<<"$run")
if [ -n "${DRY_RUN:-}" ] && [ -n "${JOBS_FIXTURE:-}" ]; then jobs=$(cat "$JOBS_FIXTURE")
else jobs=$(gh api "repos/$GH_REPO/actions/runs/$RUN_ID/attempts/$attempt/jobs"); fi
job=$(jq '[.jobs[] | select(.name == "macOS build + smoke")] | first // {}' <<<"$jobs")
result=$(jq -r '.conclusion // "none"' <<<"$job")
steps=$(jq -r '.steps // [] | length' <<<"$job")
case "$result" in
  success)
    echo "macOS build + smoke succeeded in run $RUN_ID; nothing to report"; exit 0 ;;
  cancelled)
    if [ "$steps" -eq 0 ]; then
      kind="runner no-show (cancelled with 0 steps)"
    else
      echo "cancelled after $steps steps (manual cancel); not reported"; exit 0
    fi ;;
  failure) kind="failed" ;;
  *) kind="$result (run conclusion $(jq -r .conclusion <<<"$run"))" ;;
esac
title="macOS build + smoke: failing outside the merge gate"
body="macOS build + smoke: $kind. Event: $event, commit $sha, run $url"
echo "$body"
if [ -n "${DRY_RUN:-}" ]; then exit 0; fi
n=$(gh issue list --state open --search "\"$title\" in:title" --json number,title \
  | jq -r --arg t "$title" '[.[] | select(.title == $t) | .number] | first // empty')
if [ -n "$n" ]; then
  gh issue comment "$n" --body "$body"
  echo "commented on #$n"
else
  gh issue create --title "$title" --body "$body"
fi
