# Verification record

Machine: Linux x86-64, 8 threads, 16 GB of memory. Date: 23 December 2026.
Toolchain: `leanprover/lean4:v4.34.1`. Mathlib: `d13f23b723b8a846827a245b89c10fc7d3f11612`.

| Check | Result |
|---|---|
| `lake build Submission` | exit 0, 10,489 jobs. The first build took 99 minutes with 4 threads and used at most 9 GB of memory. 284 of the 5,598 OpenAI modules came from an earlier build of the same sources with the same toolchain. |
| Axioms of `Submission.solution` | `propext`, `Classical.choice`, `Quot.sound` |
| Axioms of `MathDBOfficial.solution` (MathDB's own file, renamed) | `propext`, `Classical.choice`, `Quot.sound` |
| MathDB's files | byte copies of commit `a112aa39` |
| OpenAI's files | 5,598 files, hashes agree with `Verification/oai-sha256.txt` |
| `leanchecker` on `Submission` and the six `ShaBridge` modules | accepted |
| `leanchecker` on a sample of 40 OpenAI modules | 39 accepted. `RankCircuits.Rich.Tactic` reached the time limit of 300 seconds and gave no result. |

`scripts/verify.sh` ran without its `lake exe cache get` step, because the compiled Mathlib was already present.

Not done: a `leanchecker` run on all OpenAI modules, a build from an empty clone, and an independent kernel.
