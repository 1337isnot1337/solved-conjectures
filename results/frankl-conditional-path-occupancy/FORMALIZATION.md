# Lean formalization

[`PathOccupancy.lean`](../../lean/Conjectures/PathOccupancy.lean) checks the two finite conditional bounds of the [written proof](PROOF.md). It is partial, and Frankl's conjecture remains open.

## Definitions

`MaxInd G S` says that `S` is a maximal independent set. `Corridor G n p` says that `p 0, …, p (n − 1)` are distinct and joined in order, that every internal vertex has no other neighbour, and that the two ends are not adjacent. `fiber G n p T` is the set of maximal independent sets whose part outside the path is `T`. Vertices are numbered from zero, so `p 3` is the written `v₄`.

## Checked statements

| Theorem | Statement |
| --- | --- |
| `PathOccupancy.card_fiber` | The counts in a fibre equal counts of binary words satisfying the end conditions. |
| `PathOccupancy.half_of_corridor` | On 11 vertices, `p 3` and `p 4` lie in at most half of every fibre. Bipartiteness is not used. |
| `PathOccupancy.sixteen_of_corridor` | On 16 vertices, if no outside vertex sees both ends, `p 8` and `p 9` lie in at most 16/37 of every fibre. |
| `PathOccupancy.sixteen_of_bipartite` | The same in every bipartite graph. |
| `PathOccupancy.half_of_maxInd` | `p 3` and `p 4` lie in at most half of all maximal independent sets. |

The finite certificates are proved with `decide +kernel` over all end conditions. They enumerate words where the written proof multiplies transfer matrices.

## Not formalized

- The uniform weighted limit.
- The [Cartesian strip](CARTESIAN-STRIPS.md), [balanced strip](BALANCED-STRIPS.md) and [repeated interface](LAYER-INTERFACES.md) theorems.
- The graph formulation's equivalence with union-closed families.
- The [heavy-column counterexample](HEAVY-COLUMN-COUNTEREXAMPLE.md), which is due to another author.

## Existing Lean search

On 31 December 2026 we searched the shared `lean` package and `integrations/` on `main` and `research`, and Mathlib at the pinned revision, for maximal independent sets on degree-two paths. No formalization of these bounds was found. The module uses Mathlib and new code only.

## Checks

The module builds with warnings as errors, and `scripts/verify_lean_target.py` passes on the five theorems above: only `propext`, `Classical.choice` and `Quot.sound`, with stock-kernel replay. No independent review of the statements has been made.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3946) with Claude.
