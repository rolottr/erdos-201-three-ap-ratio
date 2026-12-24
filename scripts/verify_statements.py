#!/usr/bin/env python3
"""Textual checks on Challenge.lean and Solution.lean (no Lean needed).

1. The six upstream definitions are identical in Erdos201/Pinned.lean and Challenge.lean.
2. The thirteen further definitions of Challenge.lean are identical, word for word, to the
   declarations of the proof modules Erdos201/Level.lean to Erdos201/Dilated.lean.
3. Challenge.lean and Solution.lean are exactly what scripts/gen_statements.py writes.
4. Every theorem of comparator.json is stated once in Challenge.lean (with `sorry`) and once in
   Solution.lean (without), with identical statements; no other theorem is stated.
5. Neither Solution.lean nor any module it imports contains `sorry`, `admit`, `native_decide`,
   `ofReduceBool`, `trustCompiler` or `debug.skipKernelTC`; Challenge.lean contains `sorry` only as
   the proof of a compared theorem.
"""
import json
import re
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import gen_statements  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
UPSTREAM = ["Set.IsAPOfLengthWith", "Set.IsAPOfLength", "Set.IsAPOfLengthFree", "Finset.maxAPFreeCard", "R", "G"]
BANNED = ["sorry", "admit", "native_decide", "ofReduceBool", "trustCompiler", "debug.skipKernelTC", "axiom"]


def norm(s):
    return re.sub(r"\s+", " ", s).strip()


def strip_comments(text):
    text = re.sub(r"(?m)^\s*--.*$", "", text)  # line comments
    text = re.sub(r"/--.*?-/", "", text, flags=re.S)  # docstrings
    return re.sub(r"/-(?!/).*?-/", "", text, flags=re.S)  # block comments


def decl(text, name):
    m = re.search(r"(?m)^(?:noncomputable\s+)?def\s+" + re.escape(name) + r"(?![\w.])", text)
    if not m:
        sys.exit(f"FAIL: definition {name} not found")
    rest = text[m.end():]
    e = re.search(r"(?m)^(?:@\[|end\b|namespace\b|(?:noncomputable\s+)?(?:def|theorem|lemma)\b)", rest)
    return norm(text[m.start():m.end() + (e.start() if e else len(rest))])


def main():
    challenge = (ROOT / "Challenge.lean").read_text(encoding="utf-8")
    solution = (ROOT / "Solution.lean").read_text(encoding="utf-8")
    pinned = (ROOT / "Erdos201/Pinned.lean").read_text(encoding="utf-8")
    comparator = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))
    names = [n.split(".", 1)[1] for n in comparator["theorem_names"]]

    # 1. the six upstream definitions
    p, c = strip_comments(pinned), strip_comments(challenge)
    for name in UPSTREAM:
        if decl(p, name) != decl(c, name):
            sys.exit(f"FAIL: Challenge.lean: definition {name} differs from Erdos201/Pinned.lean")
    print(f"PASS: the {len(UPSTREAM)} upstream definitions are identical in Erdos201/Pinned.lean and Challenge.lean")

    # 2. the further definitions, word for word
    for path, name in gen_statements.DEFINITIONS:
        expected = gen_statements.declaration(path, name).strip()
        if expected not in challenge:
            sys.exit(f"FAIL: Challenge.lean does not contain the declaration of {name} of {path} word for word")
    print(f"PASS: the {len(gen_statements.DEFINITIONS)} further definitions of Challenge.lean are word for word those of the proof modules")

    # 3. the generator reproduces both files
    if subprocess.run([sys.executable, str(ROOT / "scripts/gen_statements.py"), "--check"], capture_output=True, text=True).returncode:
        sys.exit("FAIL: Challenge.lean or Solution.lean differs from scripts/gen_statements.py")
    print("PASS: Challenge.lean and Solution.lean are what scripts/gen_statements.py writes")

    # 4. the statements
    ch = {m.group(1): norm(m.group(2)) for m in re.finditer(r"(?m)^theorem (\w+) (.*?):= by\n  sorry$", challenge, re.S)}
    so = {m.group(1): norm(m.group(2)) for m in re.finditer(r"(?m)^theorem (\w+) (.*?) :=", solution, re.S)}
    if sorted(ch) != sorted(names):
        sys.exit(f"FAIL: Challenge.lean states {sorted(ch)}, comparator.json names {sorted(names)}")
    if sorted(so) != sorted(names):
        sys.exit(f"FAIL: Solution.lean proves {sorted(so)}, comparator.json names {sorted(names)}")
    for name in names:
        if ch[name] != so[name]:
            sys.exit(f"FAIL: statement {name} differs between Challenge.lean and Solution.lean")
    print(f"PASS: the {len(names)} statements are identical in Challenge.lean and Solution.lean and are those of comparator.json")

    # 5. banned constructs
    challenge_proofs = strip_comments(challenge)
    n_sorry = len(re.findall(r"\bsorry\b", challenge_proofs))
    if n_sorry != len(names):
        sys.exit(f"FAIL: Challenge.lean has {n_sorry} sorry, expected {len(names)}")
    modules = sorted((ROOT / "Erdos201").glob("*.lean"))
    for text, label in [(solution, "Solution.lean")] + [(m.read_text(encoding="utf-8"), m.name) for m in modules]:
        code = strip_comments(text)
        for word in BANNED[:-1]:
            if re.search(r"\b" + re.escape(word) + r"\b", code):
                sys.exit(f"FAIL: {label} contains {word}")
        if re.search(r"(?m)^\s*(?:private\s+)?axiom\b", code):
            sys.exit(f"FAIL: {label} declares an axiom")
    print(f"PASS: no sorry, admit, native_decide, ofReduceBool, trustCompiler, debug.skipKernelTC or axiom in Solution.lean or the {len(modules)} modules")
    print("RESULT: PASS")


if __name__ == "__main__":
    main()
