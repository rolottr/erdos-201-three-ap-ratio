#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
export PYTHONDONTWRITEBYTECODE=1

echo "== checking the statements: definitions copied word for word, identical statements, no banned construct"
python3 -B scripts/verify_statements.py

tmpdir="$(mktemp -d)"
trap 'rm -rf "$tmpdir"' EXIT

if [ ! -d ".lake/packages/mathlib/.lake/build" ]; then
  echo "== fetching Mathlib build cache"
  lake exe cache get || echo "(cache fetch unavailable; building from source)"
fi

n_expected="$(python3 -B -c 'import json; print(len(json.load(open("comparator.json"))["theorem_names"]))')"
echo "== elaborating Challenge.lean (exactly $n_expected deliberate sorry warnings, nothing else)"
rc=0
lake env lean Challenge.lean > "$tmpdir/challenge.log" 2>&1 || rc=$?
cat "$tmpdir/challenge.log"
[ "$rc" -eq 0 ] || { echo "FAIL: Challenge.lean did not elaborate (exit $rc)"; exit 1; }
n_sorry="$(grep -cE "declaration uses .sorry." "$tmpdir/challenge.log" || true)"
[ "$n_sorry" -eq "$n_expected" ] || { echo "FAIL: expected $n_expected sorry warnings in Challenge.lean, found $n_sorry"; exit 1; }
if grep -E "error|warning" "$tmpdir/challenge.log" | grep -Ev "declaration uses .sorry." | grep -q .; then
  echo "FAIL: unexpected diagnostics in Challenge.lean"
  exit 1
fi
echo "PASS: Challenge.lean elaborates with exactly the $n_expected statement holes"

echo "== running Lean 4 gate (build, leanchecker kernel replay of the local modules, axiom audit of the compared theorems)"
gate_args="--root $PWD --module Erdos201.Structural --module Solution"
for name in $(python3 -B -c 'import json; print(" ".join(json.load(open("comparator.json"))["theorem_names"]))'); do
  gate_args="$gate_args --theorem $name"
done
python3 -B scripts/lean_gate.py $gate_args
