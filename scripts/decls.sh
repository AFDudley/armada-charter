#!/usr/bin/env bash
# The oracle entrypoint that `.exophial/config.yaml` oracle_entrypoints declares. An oracle runs
# a tracked file, so this file runs the Lean executable `decls` (Tools/Decls.lean), which holds
# all the logic. Usage: scripts/decls.sh MODULE NAME...
set -euo pipefail
cd "$(dirname "$0")/.."
exec lake exe decls "$@"
