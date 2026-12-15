#!/bin/sh
set -eu
cd "$(dirname "$0")"
LOCKDIR="/tmp/math-sprint-lean-build.lock"
while ! mkdir "$LOCKDIR" 2>/dev/null; do sleep 5; done
trap 'rmdir "$LOCKDIR" 2>/dev/null || true' EXIT
printf '$ lake build\n'
lake build
rmdir "$LOCKDIR"
trap - EXIT
printf '$ lake env lean Audit.lean\n'
lake env lean Audit.lean
