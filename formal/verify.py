#!/usr/bin/env python3
"""Check axiom sets and altered public signatures after building the Lean package."""
from pathlib import Path
import re
import subprocess as sp
import tempfile

names = set('''Erdos950Reward.pairs
Erdos950Reward.narrow
Erdos950Reward.two
Erdos950Reward.local_count
Erdos950Reward.tangent
Erdos950Reward.spread
Erdos950Reward.capped
Erdos950Reward.last_step
Erdos950Reward.gain_nonneg
Erdos950Reward.reward
Erdos950Reward.past_le
Erdos950Reward.split_gain
Erdos950Reward.empty_window
Erdos950Reward.transfer
Audit950.credit_pair
Audit950.large
Audit950.finite'''.split())
standard = {"propext", "Classical.choice", "Quot.sound"}
source = Path("Audit.lean").read_text(encoding="utf-8")


def run(path):
    return sp.run(["lean", "-j1", "-s65536", "-DwarningAsError=true", str(path)],
                  text=True, stdout=sp.PIPE, stderr=sp.STDOUT, timeout=300)


result = run("Audit.lean")
print(result.stdout, end="")
if result.returncode:
    raise SystemExit("positive control failed")
rows = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", result.stdout)
if len(rows) != len(names) or {n for n, _ in rows} != names:
    raise SystemExit("incomplete axiom reports")
if any(set(s.split(", ")) != standard for _, s in rows):
    raise SystemExit("unexpected axioms")
for label, old, new in [
    ("pair", "1 / (y + 1 - x)", "1 / (y + 2 - x)"),
    ("count", "(A.card : ℝ) / b ≤", "((A.card : ℝ) + 1) / b ≤"),
    ("taper", "4 * (D+2) ≤ 5 * b", "3 * (D+2) ≤ 5 * b"),
    ("union", "(A ∪ B).filter", "A.filter"),
    ("past", "1 / (D + 1 - q)", "1 / (D + 2 - q)"),
    ("window", "y ≤ -H", "y ≤ H"),
    ("boundary", "R + 1/H + 1/b", "R + 1/b"),
]:
    if source.count(old) != 1:
        raise SystemExit(f"ambiguous mutation for {label}")
    with tempfile.TemporaryDirectory(dir=".") as d:
        path = Path(d, "Control.lean")
        path.write_text(source.replace(old, new), encoding="utf-8")
        bad = run(path)
        message = bad.stdout.lower()
        if bad.returncode != 1 or "type mismatch" not in message or "unknown" in message:
            print(bad.stdout)
            raise SystemExit(f"unexpected result for {label}")
        print(f"Rejected altered interface: {label}")
