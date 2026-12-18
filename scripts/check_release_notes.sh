#!/usr/bin/env bash
# Is a release body complete enough to publish?
#   scripts/check_release_notes.sh BODY.md
#   scripts/check_release_notes.sh --self-test
# Fails when the falsification section is missing or has no text (v0.38.2 and
# v0.39.0 shipped with the heading alone), or unless every artifact under
# "Functionalities provided" is verified or accepted and there is at least one
# (v0.39.0 listed 5, none verified: `rivet verify` was not run before the tag).
# Used by release.yml before anything is built, again on the body it
# publishes, and by verify_release.sh on the published body.
set -uo pipefail

check() {
  local rc=0 text
  text="$(awk '/^## /{on=($0=="## Falsification statement"); next} on' "$1" | tr -d '[:space:]')"
  if [ -n "$text" ]; then echo "PASS falsification statement has text"
  else echo "FAIL falsification statement missing or empty (it comes from the tag message, below its subject line)"; rc=1; fi
  local listed open
  listed="$(awk '/^## /{on=($0=="## Functionalities provided"); next} on' "$1" | grep -oE '`[A-Z]+(-[A-Z]+)*-[0-9]+` \([a-z-]+\)')"
  open="$(grep -vE '\((verified|accepted)\)$' <<<"$listed" | tr '\n' ' ')"
  if [ -z "$listed" ]; then echo "FAIL notes list no artifact under Functionalities provided"; rc=1
  elif [ -n "${open// /}" ]; then echo "FAIL notes list unverified artifacts (run rivet verify before the tag): $open"; rc=1
  else echo "PASS all $(wc -l <<<"$listed" | tr -d ' ') listed artifacts verified"; fi
  return $rc
}

self_test() {
  local d bad=0; d="$(mktemp -d)"
  body() { printf '## Falsification statement\n%b\n## Release note (rivet, from the trace)\n\n## Functionalities provided\n\n- `TR-001` (verified) — x\n- `VER-001` (%s) — y\n\n## Prose\n' "$1" "$2"; }
  body '\nWrong if x.\n' verified > "$d/good"
  body '\n\n' verified > "$d/empty"
  body '\n \t\r\n' verified > "$d/blank"
  body '\nWrong if x.\n' verified | sed 1d > "$d/no-heading"
  body '\nWrong if x.\n' implemented > "$d/unverified"
  body '\nWrong if x.\n' verified | grep -v '^- ' > "$d/no-artifacts"
  expect() { # file, wanted exit, wanted FAIL line
    local out rc; out="$(check "$d/$1")"; rc=$?
    if [ $rc = "$2" ] && { [ -z "$3" ] || grep -q "^FAIL $3" <<<"$out"; } && [ "$(grep -c '^FAIL' <<<"$out")" = "$2" ]; then echo "ok   $1"
    else echo "BAD  $1: exit $rc, $out"; bad=1; fi
  }
  expect good 0 ''
  expect empty 1 falsification
  expect blank 1 falsification
  expect no-heading 1 falsification
  expect unverified 1 'notes list unverified artifacts'
  expect no-artifacts 1 'notes list no artifact'
  rm -rf "$d"; return $bad
}

case "${1:?usage: $0 BODY.md | --self-test}" in
  --self-test) self_test ;;
  *) [ -r "$1" ] || { echo "FAIL cannot read $1"; exit 1; }; check "$1" ;;
esac
