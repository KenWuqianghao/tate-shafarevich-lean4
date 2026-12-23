#!/usr/bin/env python3
"""Write Verification/Official.lean: MathDB's own module, renamed so that it can sit next to this proof.

MathDB's file does not compile on Mathlib v4.34.1, because it holds a copy of
`Field.absoluteGaloisGroup.map` that this Mathlib already provides. The script renames every
declaration of MathDB's file and changes nothing else. Lean's kernel then checks that
`Submission.solution` proves MathDB's `Target`, including MathDB's own copy of that map.
"""
import pathlib
import re

root = pathlib.Path(__file__).resolve().parent.parent
text = (root / "mathdb/Sun_TateShafarevich.lean").read_text()
renames = [
    (r"\bimport FormalConjecturesUtil\b", "import Mathlib\nimport Submission", 1),
    (r"absoluteGaloisGroup\.mapOfAlgebra\b", "absoluteGaloisGroup.mathdbMapOfAlgebra", None),
    (r"absoluteGaloisGroup\.map\b", "absoluteGaloisGroup.mathdbMap", None),
    (r"\b(mem_)?tateShafarevich", r"\1mathdbTateShafarevich", None),
    (r"\bgaloisRepresentation\b", "mathdbGaloisRepresentation", None),
    (r"absoluteGaloisGroup\.(one|mul)_toAlgHom\b", r"absoluteGaloisGroup.mathdb_\1_toAlgHom", None),
    (r"Point\.map_id'", "Point.mathdb_map_id'", None),
    (r"ContinuousLinearMap\.mk_apply\b", "ContinuousLinearMap.mathdb_mk_apply", None),
    (r"\b(namespace|end) Problem\b", r"\1 MathDBOfficial", 2),
]
for pattern, new, expected in renames:
    text, count = re.subn(pattern, new, text)
    if count == 0 or (expected is not None and count != expected):
        raise SystemExit(f"unexpected number of matches for {pattern}: {count}")
text += """
theorem MathDBOfficial.solution : MathDBOfficial.Target := Submission.solution

#print axioms MathDBOfficial.solution
"""
(root / "Verification/Official.lean").write_text(text)
