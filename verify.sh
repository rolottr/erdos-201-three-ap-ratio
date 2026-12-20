#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
export PYTHONDONTWRITEBYTECODE=1

echo "== checking that Challenge.lean copies the six upstream definitions of Erdos201/Pinned.lean word for word"
python3 -B - <<'PY'
import re
from pathlib import Path

def norm(s):
    return re.sub(r"\s+", " ", s).strip()

def declarations(path):
    text = Path(path).read_text(encoding="utf-8")
    assert "variable {α : Type*} [AddCommMonoid α]" in text, f"{path}: the variable line before the definitions is missing"
    text = re.sub(r"(?m)^\s*--.*$", "", text)       # line comments
    return re.sub(r"/--.*?-/\n", "", text, flags=re.S)  # docstrings

def decl(text, name):
    m = re.search(r"(?m)^(?:noncomputable\s+)?def\s+" + re.escape(name) + r"(?![\w.])", text)
    assert m, f"definition {name} not found"
    rest = text[m.end():]
    e = re.search(r"(?m)^(?:@\[|end\b|namespace\b|(?:noncomputable\s+)?(?:def|theorem|lemma)\b)", rest)
    return norm(text[m.start():m.end() + (e.start() if e else len(rest))])

names = ["Set.IsAPOfLengthWith", "Set.IsAPOfLength", "Set.IsAPOfLengthFree", "Finset.maxAPFreeCard", "R", "G"]
pinned, challenge = declarations("Erdos201/Pinned.lean"), declarations("Challenge.lean")
for name in names:
    assert decl(pinned, name) == decl(challenge, name), f"Challenge.lean: definition {name} differs from Erdos201/Pinned.lean"
print("PASS: the six definitions are identical in Erdos201/Pinned.lean and Challenge.lean")
PY

echo "== checking that Challenge.lean states and Solution.lean proves the same two theorems"
python3 -B - <<'PY'
import re
from pathlib import Path
def norm(s):
    return re.sub(r"\s+", " ", s).strip()
challenge = {m.group(1): norm(m.group(2)) for m in
             re.finditer(r"(?m)^theorem (\w+) (.*?):= by\n  sorry$", Path("Challenge.lean").read_text(), re.S)}
solution = {m.group(1): norm(m.group(2)) for m in
            re.finditer(r"(?m)^theorem (\w+) (.*?) :=", Path("Solution.lean").read_text(), re.S)}
expected = ["elementary", "uniform"]
assert sorted(challenge) == expected, f"Challenge.lean states {sorted(challenge)}"
assert sorted(solution) == expected, f"Solution.lean proves {sorted(solution)}"
for name in expected:
    assert challenge[name] == solution[name], (name, challenge[name], solution[name])
print("PASS: the two statements are identical in Challenge.lean and Solution.lean")
PY

tmpdir="$(mktemp -d)"
trap 'rm -rf "$tmpdir"' EXIT

if [ ! -d ".lake/packages/mathlib/.lake/build" ]; then
  echo "== fetching Mathlib build cache"
  lake exe cache get || echo "(cache fetch unavailable; building from source)"
fi

echo "== elaborating Challenge.lean (exactly two deliberate sorry warnings, nothing else)"
rc=0
lake env lean Challenge.lean > "$tmpdir/challenge.log" 2>&1 || rc=$?
cat "$tmpdir/challenge.log"
[ "$rc" -eq 0 ] || { echo "FAIL: Challenge.lean did not elaborate (exit $rc)"; exit 1; }
n_sorry="$(grep -cE "declaration uses .sorry." "$tmpdir/challenge.log" || true)"
[ "$n_sorry" -eq 2 ] || { echo "FAIL: expected 2 sorry warnings in Challenge.lean, found $n_sorry"; exit 1; }
if grep -E "error|warning" "$tmpdir/challenge.log" | grep -Ev "declaration uses .sorry." | grep -q .; then
  echo "FAIL: unexpected diagnostics in Challenge.lean"
  exit 1
fi
echo "PASS: Challenge.lean elaborates with exactly the two statement holes"

echo "== running Lean 4 gate (build, leanchecker kernel replay of the 11 local modules, axiom audit of the four theorems)"
python3 -B scripts/lean_gate.py \
  --root "$PWD" \
  --module Erdos201.Uniform \
  --module Solution \
  --theorem Erdos201.uniform_thm \
  --theorem Erdos201.elementary_thm \
  --theorem Erdos201.uniform \
  --theorem Erdos201.elementary
