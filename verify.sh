#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"

if [ ! -d ".lake/packages/mathlib/.lake/build" ]; then
  echo "== fetching Mathlib build cache"
  lake exe cache get || echo "(cache fetch unavailable; building from source)"
fi

python3 scripts/lean_gate.py \
  --root . \
  --module Erdos201.Uniform \
  --theorem Erdos201.uniform \
  --theorem Erdos201.elementary
