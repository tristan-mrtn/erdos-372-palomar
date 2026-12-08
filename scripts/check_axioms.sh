#!/usr/bin/env bash
# Prints the axioms of the finished theorems (Verify.lean) and fails if one of them
# depends on `sorryAx` or on an axiom other than propext, Classical.choice, Quot.sound.
# Run it from the repository root.
set -euo pipefail
output=$(lake env lean Verify.lean 2>&1)
echo "$output"
if echo "$output" | grep -q "sorryAx"; then
  echo "FAILURE: a finished theorem uses sorry." >&2
  exit 1
fi
# Each line "depends on axioms: [...]" may contain only the three standard axioms.
others=$(echo "$output" | grep "depends on axioms" | sed 's/.*\[\(.*\)\].*/\1/' | tr ',' '\n' \
  | sed 's/ //g' | grep -v -E '^(propext|Classical.choice|Quot.sound)$' || true)
if [ -n "$others" ]; then
  echo "FAILURE: non-standard axioms: $others" >&2
  exit 1
fi
echo "OK: standard axioms only."
