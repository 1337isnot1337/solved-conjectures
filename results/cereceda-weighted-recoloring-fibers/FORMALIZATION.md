# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the original [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3939) with Claude Sonnet 5.6. During integration, OpenAI Codex and Cinna Davis retained the exact-cost theorem `Merges.bound` and added `Merges.bound_le`, which lets quotient path costs vary with the endpoints under a common upper bound.

**Status: partial.** [`RecoloringFibers.lean`](../../lean/Conjectures/RecoloringFibers.lean) checks the distance and normalization arguments of the [written proof](PROOF.md). The unrestricted Cereceda conjecture remains open.

## Definitions

A `Path G price σ τ d` is a sequence of single-vertex moves between proper colourings with **exact** total cost `d`. Assigning the current colour still incurs the vertex price. For nonnegative prices, deleting such moves preserves a cost upper bound but can change the exact cost. On one isolated vertex with price 2, every pair can be joined within cost 3, although no path costs exactly 3.

A `Fibered G Q π` has a nonempty fibre over each template vertex. Every edge of `G` maps to an edge of `Q`, so the fibres are independent. A `Section` chooses one vertex per fibre and realizes every template edge. A `Balanced` distribution on sections satisfies `Pr[x is chosen] * w_i = c(x)` for each vertex `x` in fibre `i` with total price `w_i`. For positive prices this gives the marginal `c(x) / w_i`.

A representative dominates its fibre if it is adjacent to every neighbour of every vertex in that fibre. Let `n` be the number of vertices of `G` and `m` the number of fibres, or the number of final blocks after merging. For a fixed sequence of dominated block identifications, `A` is the sum of the prices of the losing blocks at the time of each merge.

## Checked statements

| Theorem | Statement |
| --- | --- |
| `RecoloringFibers.Fibered.distance_eq` | With a balanced distribution, the lifts of two colourings of `Q` are within cost `d` in `G` exactly when the colourings are within cost `d` in the weighted template. |
| `RecoloringFibers.Fibered.balanced_of_complete` | Complete joins along the edges of `Q`, with positive prices, give a balanced distribution. |
| `RecoloringFibers.Fibered.dominated_path` | If a representative dominates each fibre, a template path between the representative colourings lifts at the extra cost of two passes over the nonrepresentatives. |
| `RecoloringFibers.Fibered.dominated_bound` | Assume a dominating representative in each fibre and an edge of `G` above every edge of `Q`. If every pair of proper template colourings can be joined using at most `L` moves per vertex, the unit-cost bound on `G` is `n L + 2 (n − m)`. |
| `RecoloringFibers.Merges.normalize` | After a fixed sequence of dominated identifications, every proper colouring can be made constant on the final blocks at cost `A`, counting paid moves that preserve the current colour. |
| `RecoloringFibers.Merges.bound` | Assume every pair of proper quotient colourings admits a path costing exactly `d`. Every pair of proper colourings of `G` then admits a path costing exactly `A + d + A`. |
| `RecoloringFibers.Merges.unit_cost` | With unit prices, `2 A ≤ k (k + 1)` where `k = n − m`. |
| `RecoloringFibers.Merges.bound_le` | Suppose addition respects the cost order. If every pair of proper quotient colourings can be joined within cost `d`, the bound on `G` is `A + d + A`. The quotient path cost may vary with the pair. |

## Not formalized

- For chordal and chordal bipartite templates with at least one more colour than the chromatic number, `L = 2m` follows from the individual move bound in the proof of Theorem 2.1 of Bonamy, Johnson, Lignos, Patel and Paulusma and their Sections 3.1 and 3.2. The written proof cites the paper. Lean takes the move bound as a hypothesis.
- The forest and tree-decomposition criteria for balance and the NP-completeness of recognizing it.
- The cyclic example showing that edge marginals are not enough.
- The [chordal substitution theorem](CHORDAL-SUBSTITUTION.md).

## Existing Lean search

On 31 December 2026 we searched the shared `lean` package and `integrations/` on `main` and `research`, and Mathlib at the pinned revision, for recolouring and reconfiguration. No formalization of these statements was found. The module uses Mathlib and new code only.

## Checks

`scripts/verify_lean_target.py` checks the module with warnings as errors, audits its declarations and replays the proof with the stock kernel. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. No independent review of the statements has been made.
