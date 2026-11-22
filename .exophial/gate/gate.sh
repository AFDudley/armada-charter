#!/usr/bin/env bash
# armada-charter's commit-boundary gate: the command that `.exophial/config.yaml` gate.command
# runs, inside the image of nix/gate.nix. It lives under .exophial/gate/ because exophial counts
# that directory as the judging environment.
#
# Two gates, in order: `lake build` of the default target, the library Charter; and
# `lake build decls`, the oracle entrypoint's executable (scripts/decls.sh runs it). A failed
# build ends the gate with exit 1.
set -euo pipefail
cd "$(dirname "$0")/../.."
echo "== lake build"
lake build
echo "== lake build decls"
lake build decls
echo "== gate passed"
