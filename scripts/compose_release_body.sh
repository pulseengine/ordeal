#!/usr/bin/env bash
# Compose the GitHub Release body for a tag, on stdout:
#   scripts/compose_release_body.sh vX.Y.Z
# (1) the tag annotation minus its subject line: the falsification statement
# the maintainer signed at cut time; (2) `rivet release notes`, computed from
# the artifact store and commit trailers; (3) a pointer to CHANGELOG.md.
# release.yml calls this twice: in the gate, where check_release_notes.sh
# must accept the result before anything is built, and for the release itself.
set -euo pipefail
VERSION="${1:?usage: $0 vX.Y.Z}"
REPO="${GITHUB_REPOSITORY:-pulseengine/ordeal}"
PREV=$(git describe --tags --abbrev=0 "${VERSION}^" 2>/dev/null || true)
SINCE=(); [ -z "$PREV" ] || SINCE=(--since "$PREV")
NOTES="$(rivet release notes "$VERSION" --format markdown ${SINCE[@]+"${SINCE[@]}"})"
echo "## Falsification statement"
echo
git tag -l --format='%(contents:body)' "$VERSION" | sed '/^$/N;/^\n$/D'
echo
echo "## Release note (rivet, from the trace)"
echo
printf '%s\n' "$NOTES" | sed '1{/^# /d;}'
echo
echo "## Prose"
echo
echo "See [CHANGELOG.md](https://github.com/${REPO}/blob/${VERSION}/CHANGELOG.md) for the narrative of this release."
