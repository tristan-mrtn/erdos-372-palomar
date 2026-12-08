#!/usr/bin/env bash
# Replays every declaration of the proof and of `Solution.lean` in the Lean kernel with
# `leanchecker`. `lake build` and `#print axioms` do not catch a declaration added to the
# environment without the kernel check (for instance with `debug.skipKernelTC`); this does.
# One module at a time: each run loads all of Mathlib, and parallel runs exhaust the memory.
# The root module `Erdos372.lean` only imports the others. Run it from the repository root.
set -euo pipefail
for module in $(ls Erdos372/*.lean | sed 's/\.lean$//; s|/|.|g') Solution; do
  lake env leanchecker "$module"
  echo "OK: $module"
done
echo "OK: every declaration replayed in the kernel."
