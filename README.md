# Finiteness of the Tate–Shafarevich group in Lean 4

This repository proves MathDB's formal statement of problem [355259](https://mathdb.com/p/355259) (JSP-001043): for every number field `K` and every elliptic curve `E` over `K`, the Tate–Shafarevich group of `E` is finite.

```lean
theorem Submission.solution : Problem.Target
-- Problem.Target.{u} := ∀ (K : Type u) [Field K] [NumberField K]
--   (W : WeierstrassCurve.Affine K) [W.IsElliptic], Finite W.tateShafarevich
```

The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Who did what

- **OpenAI** did the mathematics and the main formal proof. Their theorem `SAV.main` in [openai/math](https://github.com/openai/math) (commit `25d68c071b4859f800ddbe07a3d51f37830104d2`) proves finiteness for abelian varieties over number fields. `OAI/` holds the 5,598 files that this proof needs, with no changes.
- **This repository** adds the bridge in `ShaBridge/`. It connects OpenAI's theorem to MathDB's statement. Author: Qianghao Wu. Claude (Anthropic) wrote the Lean code of the bridge under the author's direction.

## What the bridge proves

OpenAI's theorem and MathDB's statement use different objects:

| | OpenAI's theorem | MathDB's statement |
|---|---|---|
| Object | an abelian variety, as a group scheme | a Weierstrass curve and its points |
| Cohomology | crossed homomorphisms modulo principal ones | Mathlib's `continuousCohomology` in degree 1 |
| Local condition | restriction to the points over each local algebraic closure | restriction with the global points as coefficients |
| Field | `k : Type` | `K : Type u`, for every universe `u` |

The bridge builds an injective map from MathDB's group into OpenAI's group. A set that injects into a finite set is finite.

| File | Content |
|---|---|
| `ShaBridge/Target.lean` | MathDB's statement |
| `ShaBridge/Cohomology.lean` | degree 1 continuous cohomology as crossed homomorphisms |
| `ShaBridge/Points.lean` | the curve as an abelian variety, and its points over a field |
| `ShaBridge/Geometric.lean` | the change to a field in `Type`, and the Galois action on geometric points |
| `ShaBridge/Places.lean` | infinite and finite places of the two fields |
| `ShaBridge/Main.lean` | the injective map and the bridge theorem |
| `Submission.lean` | the final theorem |

## Check the proof

You need git, curl, python3, [elan](https://github.com/leanprover/elan), 16 GB of memory and about 25 GB of disk.

```sh
./scripts/verify.sh
```

The script does these checks:

1. The files in `mathdb/` are byte copies of MathDB's files.
2. The files in `OAI/` agree with `Verification/oai-sha256.txt`.
3. `Submission` builds.
4. The final theorem uses only the three standard axioms.
5. The theorem also proves the statement in MathDB's own file (see the next section).
6. `leanchecker` accepts the bridge and the final theorem.

The recorded results are in [docs/verification.md](docs/verification.md).

## Lean version

The proof uses Lean 4.34.1 and Mathlib `d13f23b7`, as OpenAI's repository does. MathDB's file is written for Lean 4.33.1. It holds a copy of `Field.absoluteGaloisGroup.map`, and Mathlib v4.34.1 already has this definition. The two names collide, so MathDB's file does not compile here without a change.

`ShaBridge/Target.lean` omits that copy and uses Mathlib's definition. To show that this does not change the statement, `scripts/official_statement.py` renames the declarations of MathDB's file and keeps everything else. Lean then accepts `Submission.solution` as a proof of that statement also.

## Limit: MathDB's automatic checker

MathDB's automatic checker does not accept this repository in its present form. It rejects custom tactics, `partial def` and `opaque`. 130 of OpenAI's files use them.

## License

Apache License 2.0. See [LICENSE](LICENSE) and [THIRD_PARTY.md](THIRD_PARTY.md).
