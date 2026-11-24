#!/usr/bin/env bash
# The oracle entrypoint that `.exophial/config.yaml` oracle_entrypoints declares. An oracle runs
# a tracked file, so this file runs the Lean executable `decls` (Tools/Decls.lean), which holds
# all the logic. Usage: scripts/decls.sh MODULE NAME...
#
# `decls` imports MODULE from the package's build output at run time, and `lake exe` builds only
# the executable. The gate container holds a fresh copy of the tree with no build output, so
# this file builds MODULE first. The build log goes to stderr: stdout is the JSON report only.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build "$1" >&2
exec lake exe decls "$@"
