#!/usr/bin/env bash
# Check the sources, build the proof and check the statement against MathDB's module.
# Needs: git, curl, python3 and elan (lake on PATH). See README.md for time and memory.
set -euo pipefail
cd "$(dirname "$0")/.."

problems_commit=a112aa3920fb2ca51721c59b0fb85732c340fe72
base=https://raw.githubusercontent.com/mathdb-lean/problems/$problems_commit/problems/355259
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT

echo "== MathDB's files are byte copies"
curl -fsSL "$base/Sun_TateShafarevich.lean" -o "$tmp/module.lean"
curl -fsSL "$base/Sun_TateShafarevich/Challenge.lean" -o "$tmp/challenge.lean"
cmp "$tmp/module.lean" mathdb/Sun_TateShafarevich.lean
cmp "$tmp/challenge.lean" mathdb/Challenge.lean

echo "== OpenAI's files are unchanged"
python3 - <<'PY'
import hashlib, pathlib
listed = dict(reversed(l.split(maxsplit=1)) for l in pathlib.Path("Verification/oai-sha256.txt").read_text().splitlines())
found = {p.as_posix(): hashlib.sha256(p.read_bytes()).hexdigest() for p in pathlib.Path("OAI").rglob("*.lean")}
if listed != found:
    raise SystemExit("OAI/ differs from Verification/oai-sha256.txt")
print(len(found), "files")
PY

echo "== Build"
lake exe cache get
lake build Submission

check() { # file, theorem
  lake env lean "$1" 2>&1 | tee "$tmp/out" | grep "depends on axioms"
  grep -qF "'$2' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/out"
  if grep -q "error" "$tmp/out"; then cat "$tmp/out"; exit 1; fi
}

echo "== Axioms"
check Verification/Axioms.lean Submission.solution

echo "== The proof solves MathDB's own statement"
python3 scripts/official_statement.py
check Verification/Official.lean MathDBOfficial.solution

echo "== Kernel replay of the bridge"
for m in ShaBridge.Target ShaBridge.Cohomology ShaBridge.Points ShaBridge.Geometric ShaBridge.Places ShaBridge.Main Submission; do
  lake env leanchecker "$m"; echo "$m ok"
done
echo "ALL CHECKS PASSED"
