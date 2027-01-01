# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3954) with Claude Sonnet 5.6.

**Status: partial.** [`TuzaInterfaces.lean`](../../lean/Conjectures/TuzaInterfaces.lean) checks the packing formula and several transfer criteria in the [written proof](PROOF.md). Tuza’s conjecture remains open.

## Definitions

The ground set consists of edge labels. Each member of `Tri` is a nonempty set of labels. For a graph, these sets are its triangles. In `F`, the number `nu Tri F` is the largest size of a pairwise disjoint collection of members contained in `F`. A cover is a subset of `F` meeting each such member. The assertion `Tuza Tri F` asks for a cover of size at most twice that packing number.

The pieces have a common interface `S` and private sets `P i`. Each private set is disjoint from `S` and from all other private sets. Every member of `Tri` lies in at least one piece. A member contained in `S` may lie in several pieces.

Write `b i` for the packing number on `P i` and `B` for their sum. Restoring an interface subset `T` increases this packing number by `f i T`. The best total gain from assigning pairwise disjoint subsets to the pieces is `g`. The number `q` is the minimum, over `T ⊆ S`, of the number of omitted interface edges plus the sum of all gains on the same `T`.

## Checked statements

The first ten names below belong to `TuzaInterfaces.Gluing`. The first two need only the gluing assumptions.

| Theorem | Statement |
| --- | --- |
| `nu_glue` | The packing number of the union is `B + g`. |
| `g_le_q` | The best disjoint gain satisfies `g ≤ q`. |

The following seven results also assume `Local`. For every piece and every `T ⊆ S`, the edges in `P i ∪ T` must satisfy Tuza’s bound.

| Theorem | Statement |
| --- | --- |
| `tau_le` | For each `T ⊆ S` there is a cover of size at most the number of omitted edges plus `2B + 2 Σ f i T`. |
| `certificate` | For a minimizer `T`, the minimum cover size plus the number of omitted edges is at most twice the packing number plus `2(q − g)`. |
| `tuza_of_exact` | The equality `g = q` implies Tuza’s bound for the union, with no bound on the interface size. |
| `tuza_of_card_le_two` | Tuza’s bound transfers when the interface has at most two edges. |
| `tuza_of_triangle` | It also transfers when `S` has three edges and belongs to `Tri`. |
| `tau_le_succ` | With any three shared edges, a cover has size at most twice the packing number plus one. |
| `obstruction` | If the bound fails with three shared edges, then `g = 1`. One piece gains on every singleton. Every other piece has zero gain on proper subsets, and at least one gains on the whole interface. |

The obstruction also gives lower bounds on cover sizes. In the active piece the lower bound is `2 b i + min(2, card T)`. Every cover of size `2 b i + 2` on that full piece avoids the interface. In any other piece the lower bound is `2 b j` on proper restrictions. The matching upper bounds follow from `Local`. In the active piece one can either add `T` to a private cover or use the fact that the gain is at most one. In any other piece the gain on a proper restriction is zero.

The theorem `tuza_hereditary` assumes `Hereditary`. Every edge subset of each piece must satisfy the bound. The conclusion then holds on every edge subset of the union when the interface has at most two edges or consists of the three edges of a triangle.

Finally, `TuzaInterfaces.not_submodular` checks the three gains in the example from the written proof. Each singleton gains zero, and the pair gains one. Lean uses the specified family of three edge sets. It does not check chordality of the graph.

## Not formalized

- Edmonds’ matroid-union theorem and the deduction of `g = q` from submodularity. The theorem `tuza_of_exact` takes the equality as a hypothesis.
- The iteration which forgets some ports and keeps others.
- The private-edge deletion statements in the last paragraph of the obstruction analysis.
- The [claw-free anti-Gallai graphs](CLAW-FREE-ANTI-GALLAI.md) and [mixed interface gains](MIXED-INTERFACE-GAINS.md) supplements.

## Existing Lean search

On 31 December 2026 we searched the shared `lean` package, `integrations/` and `research/` on `main` and `research`, and Mathlib at the pinned revision, for these gluing statements. No formalization of them was found. The module uses Mathlib and new code only.

## Checks

The module builds with warnings as errors, and `scripts/verify_lean_target.py` passes on the theorems above: only `propext`, `Classical.choice` and `Quot.sound`, with stock-kernel replay. No independent review of the statements has been made.
