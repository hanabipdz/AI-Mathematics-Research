#!/usr/bin/env bash
# Build the partial Lean 4 formalization for the Graham audit.
set -euo pipefail
export LEAN_PATH="$(pwd)${LEAN_PATH:+:$LEAN_PATH}"
for module in GrahamDefs GrahamGeometry GrahamArithmetic GrahamFinite \
  GrahamModelData GrahamTwoTail GrahamAudit; do
  echo "=== $module ==="
  lake env lean -o "$module.olean" "$module.lean"
done
