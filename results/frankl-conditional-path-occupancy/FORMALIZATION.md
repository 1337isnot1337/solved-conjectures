# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed this formalization with Claude Sonnet 5.6 in [#3985](https://github.com/1337isnot1337/solved-conjectures/pull/3985).

**Status: partial.** [`FranklStrips.lean`](../../lean/Conjectures/FranklStrips.lean) checks the [repeated-layer theorem](LAYER-INTERFACES.md), which contains the [Cartesian strips](CARTESIAN-STRIPS.md) as the diagonal interface. Frankl’s conjecture remains open.

## Model

The cross-section `H` is a graph on a finite type `V`. An `Interface H J` is a relation `J` between consecutive columns that contains the diagonal, together with a two-colouring of `V` that is proper for `H` and preserved by `J`. A `Strip H J G n` is an induced copy of the `n` columns in a finite graph `G`, numbered from 0, in which only the two end columns may have neighbours outside the strip. `fiber P D` is the family of maximal independent sets with given outside vertices and given columns 0, 1, 2, n − 3, n − 2 and n − 1. `load P z S` is `z` to the number of vertices of `S` in the strip.

## Checked statements

| Theorem | Statement |
| --- | --- |
| `FranklStrips.exists_rare_label` | For a fixed interface as above, with a nonempty finite vertex set and `z > 0` there are a label `x`, a deficit `η > 0` and a margin `m`, the same for every host, such that at every column `k` with `m + 1 ≤ k` and `k + m + 3 ≤ n` in every nonempty fiber the weighted share of sets containing the copy of `x` in column `k` is at most `1/2 − η`. |
| `FranklStrips.exists_rare_edge` | Every host with a long enough strip has two adjacent vertices that each lie in at most half of its maximal independent sets. |

Lean compares weighted sums. Both sides vanish for an empty fiber. For arbitrary nonnegative weights on the outside and end data, multiply each fiber inequality by its weight and add. This last step is a written consequence.

The proof needs Perron–Frobenius facts about a nonnegative matrix with a positive fifth power. The module proves them: a positive eigenvector by maximising the Collatz–Wielandt ratio, and convergence of the powers of the stochastic matrix by contraction of the spread of a column.

## Outside this module

- The [conditional bounds along induced paths](PROOF.md) with 11 or 16 vertices and the weighted path limit. The [separate path proofs](https://github.com/1337isnot1337/solved-conjectures/blob/19cd50c37ece52c412f1e9433ed1701d2fc1e1e1/research/frankl-conditional-path-occupancy/PathFibres.lean#L189-L208) on the research branch cover the half and 16/37 bounds.
- The effective margin and deficit in terms of the number of states.
- The [balanced complete bipartite refinement](BALANCED-STRIPS.md), which bounds every label.
- The counterexample to the heavy-column step, credited on its own page.

## Existing Lean search

On 1 January 2027 we searched the shared `lean` package on `main` and `research`, and Mathlib at the pinned revision, for these strip theorems and for a Perron–Frobenius limit theorem. No formalization of the strip statements was found, and we found no such limit theorem to reuse. The `research` branch has Lean for the path thresholds, which this module does not repeat.

## Checks

The module builds without warnings, and `scripts/verify_lean_target.py` passes on the two theorems above: only `propext`, `Classical.choice` and `Quot.sound`, with stock-kernel replay. No independent review of the statements has been made.
