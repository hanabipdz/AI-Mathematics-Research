#!/usr/bin/env bash
# Build the complete weak tree(3) Lean formalization from a compatible
# Mathlib Lake project directory (dependencies pinned by lean-toolchain,
# lakefile.toml and lake-manifest.json).
set -euo pipefail
export LEAN_PATH="$(pwd)${LEAN_PATH:+:$LEAN_PATH}"
for module in \
  Tree3Core Tree3Certificates Tree3Target Tree3Shapes Tree3ShapeOrder \
  Tree3Lower Tree3General Tree3UpperTools Tree3ShapeSuff Tree3ForkSimulation \
  Tree3Forbidden Tree3TwoChains Tree3RowII1 Tree3Double Tree3RowIII1 \
  Tree3III1Structure Tree3III1Canonical Tree3Mixed Tree3III2Structure \
  Tree3III2Canonical Tree3RowIII2 Tree3RowII23 Tree3RowII5 Tree3CoarseChains \
  Tree3RowII46 Tree3QPrefix Tree3Openings Tree3GlobalReduction \
  Tree3ThirdOpening Tree3ThirdReduction Tree3Shallow Tree3ShallowBound \
  Tree3ShallowDeep Tree3BranchHeight Tree3MixedSize Tree3Brooms \
  Tree3BroomBound Tree3CrownStructure Tree3Crown Tree3Colored \
  Tree3ForkWitnesses Tree3SpineStructure Tree3Spine Tree3SpineBound \
  Tree3ParentMaps Tree3RemainingWitnesses Tree3Layouts Tree3ShortBranches \
  Tree3RootSplit Tree3SplitConstruction Tree3ShortClassification \
  Tree3F131Bound Tree3ThinBranches Tree3F122Structure Tree3TerminalSplit \
  Tree3TerminalCodes Tree3TerminalCertificates Tree3TerminalArithmetic \
  Tree3Comb Tree3HeightTwo Tree3Progress Tree3ProofTools Tree3BoundTools \
  Tree3HeightEmbed Tree3Profiles Tree3HeightCases Tree3DegreeTools \
  Tree3PairBound Tree3Path3Setup Tree3Path3Canon Tree3StarTools \
  Tree3Path3Tail Tree3Path3Bound Tree3SpiderTools Tree3F111Bound \
  Tree3WordTools Tree3WordBound Tree3F022Bound Tree3F022Reflect \
  Tree3F022Tail Tree3PatternHelpers Tree3F022Bound110 \
  Tree3F022Reflect110 Tree3F022Bound011 Tree3F022Reflect011 \
  Tree3F022Generic Tree3F022Main Tree3F022Finish Tree3F122Norm \
  Tree3F122Embed Tree3F122Cross Tree3F122Controlled Tree3F122Bound \
  Tree3Final Tree3Audit; do
  echo "=== $module ==="
  lake env lean -o "$module.olean" "$module.lean"
done
