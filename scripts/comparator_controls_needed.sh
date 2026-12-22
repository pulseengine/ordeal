#!/usr/bin/env bash
# Decide whether the comparator planted controls (scripts/comparator_controls.sh)
# run in this CI event. They cost about 2.5 min, so a pull request runs them
# only when it touches what they exercise: the Lean tree, the comparator
# scripts, or the workflow that wires them. Every push to main runs them, so
# each commit that lands is covered.
#
#   scripts/comparator_controls_needed.sh EVENT [BASE_SHA HEAD_SHA]
#   scripts/comparator_controls_needed.sh --self-test
#
# Prints run=true|false (for $GITHUB_OUTPUT). Fails closed: an unknown event
# or a failed diff prints run=true.
set -uo pipefail

RELEVANT_RE='^"?(lean/|scripts/comparator_|\.github/workflows/ci\.yml$)'

decide() { # stdin: changed paths
  if grep -qE "$RELEVANT_RE"; then echo run=true; else echo run=false; fi
}

# --no-renames: with rename detection a moved file is listed only under its new
# path, so moving a watched file away would go unseen. Not -z: git's quoting
# keeps one path per line and escapes control characters, which must not reach
# the CI log raw. The pattern therefore allows a leading quote.
changed_paths() { # $1 BASE, $2 HEAD
  git diff --no-renames --name-only "$1" "$2"
}

pr_decision() { # $1 BASE, $2 HEAD
  local changed
  changed=$(changed_paths "$1" "$2") || { echo "git diff failed; running the controls" >&2; echo run=true; return 0; }
  printf '%s\n' "$changed" | decide
}

# Planted git history, through the same path as a pull request.
git_self_test() {
  local d rc=0 g h
  d=$(mktemp -d) || return 1
  g() { git -C "$d" -c user.name=t -c user.email=t@t -c commit.gpgsign=false "$@" >/dev/null 2>&1; }
  h() { local want=$1 head=$2 got; got=$(cd "$d" && pr_decision main "$head" 2>/dev/null)
        [ "$got" = "run=$want" ] || { echo "self-test FAIL: $3: want run=$want got $got"; rc=1; }; }
  g init -q -b main && mkdir -p "$d/lean" "$d/scripts" "$d/old" && echo r > "$d/README.md" && echo k > "$d/old/keep" &&
  seq 50 > "$d/lean/X.lean" && seq 60 110 > "$d/scripts/comparator_x.sh" && g add -A && g commit -qm base &&
  g checkout -q -b lean-out && g mv lean/X.lean old/X.lean && g commit -qm m &&
  g checkout -q main && g checkout -q -b script-out && g mv scripts/comparator_x.sh old/x.sh && g commit -qm m &&
  g checkout -q main && g checkout -q -b quoted && echo x > "$d/lean/é.lean" && g add -A && g commit -qm m &&
  g checkout -q main && g checkout -q -b split && mkdir -p "$d/old/a"$'\n'"lean" && echo x > "$d/old/a"$'\n'"lean/b" && g add -A && g commit -qm m &&
  g checkout -q main && g checkout -q -b unrelated && echo s > "$d/README.md" && g commit -qam m || { echo "self-test FAIL: fixture"; rm -rf "$d"; return 1; }
  h true  lean-out   "watched lean file moved out"
  h true  script-out "watched comparator script moved out"
  h true  quoted     "non-ASCII watched path"
  h false split      "unwatched path with a line break before lean/"
  h false unrelated  "unrelated change"
  h true  no-such    "failed diff"
  [ "$(cd "$d" && git -c diff.renames=true diff --name-only main lean-out)" = old/X.lean ] ||
    { echo "self-test FAIL: fixture does not reproduce the hidden move"; rc=1; }
  rm -rf "$d"
  return $rc
}

if [ "${1:-}" = --self-test ]; then
  bad=0
  t() { local want=$1; shift; local got; got=$(printf '%s\n' "$@" | decide)
        [ "$got" = "run=$want" ] || { echo "self-test FAIL: [$*] want run=$want got $got"; bad=1; }; }
  t true  "lean/Sound.lean"
  t true  "crates/ordeal/src/lib.rs" "lean/Challenge/LratCheckSound.lean"
  t true  "scripts/comparator_check.sh"
  t true  ".github/workflows/ci.yml"
  t false "crates/ordeal/src/lib.rs" "README.md"
  t false ".github/workflows/ci.yml.bak" "scripts/check_challenge_files.sh"
  t false ""
  git_self_test || bad=1
  [ $bad -eq 0 ] && echo "self-test: 7/7 path cases and 7/7 git-history cases hold"
  exit $bad
fi

case "${1:-}" in
  push) echo run=true ;;
  pull_request)
    [ $# -eq 3 ] || { echo "usage: $0 pull_request BASE_SHA HEAD_SHA" >&2; echo run=true; exit 0; }
    pr_decision "$2" "$3" ;;
  *) echo "unknown event '${1:-}'; running the controls" >&2; echo run=true ;;
esac
