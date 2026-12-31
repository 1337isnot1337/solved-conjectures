# Lean formalization

[`TuzaInterfaces.lean`](../../lean/Conjectures/TuzaInterfaces.lean) checks the gluing theorems of the [written proof](PROOF.md) for pieces that share a set of edges. It is partial, and Tuza's conjecture remains open.

## Definitions

A graph enters only through its edges and the family `Tri` of edge sets of its triangles. `nu Tri F` is the largest number of disjoint members of `Tri` inside `F`, and `Tuza Tri F` says that at most `2 nu` edges of `F` meet all of them. `Gluing` consists of pieces `P i ∪ S` with disjoint private sets `P i`, with every triangle inside one piece. The theorems hold for every finite family of nonempty edge sets.

## Checked statements

Names are in the namespace `TuzaInterfaces.Gluing`, except `not_submodular`.

| Theorem | Statement |
| --- | --- |
| `nu_glue` | The packing number is the sum of the baselines plus the best gain from disjoint interface sets. |
| `tau_le` | If every piece with every interface restriction satisfies Tuza, the covering number is at most `\|S \ T\| + 2B + 2 Σ f i T`. |
| `g_le_q`, `certificate` | The gain is at most the profile-union bound `q`, and a minimizer bounds the excess over `2 nu`. |
| `tuza_of_exact` | If the gain equals `q`, Tuza transfers across an interface of any size. |
| `tuza_of_card_le_two`, `tuza_of_triangle` | Tuza transfers across at most two edges, or across the edges of a triangle. |
| `tau_le_succ` | Across three edges the covering number is at most `2 nu + 1`. |
| `obstruction` | A failure across three edges forces gain one, one piece active on every edge, and the stated tight covering numbers. |
| `tuza_hereditary` | The property that every edge subgraph satisfies Tuza survives these small gluings. |
| `TuzaInterfaces.not_submodular` | The chordal example whose gain is zero on each interface edge and one on both. |

## Not formalized

- Edmonds' matroid-union theorem. The submodular case enters as the hypothesis `g = q` of `tuza_of_exact`.
- The iteration which forgets some ports and keeps others.
- The private-edge deletion statements in the last paragraph of the obstruction analysis.
- The [claw-free anti-Gallai graphs](CLAW-FREE-ANTI-GALLAI.md) and [mixed interface gains](MIXED-INTERFACE-GAINS.md) supplements.

## Existing Lean search

On 31 December 2026 we searched the shared `lean` package, `integrations/` and `research/` on `main` and `research`, and Mathlib at the pinned revision, for these gluing statements. No formalization of them was found. The module uses Mathlib and new code only.

## Checks

The module builds with warnings as errors, and `scripts/verify_lean_target.py` passes on the theorems above: only `propext`, `Classical.choice` and `Quot.sound`, with stock-kernel replay. No independent review of the statements has been made.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3954) with Claude.
