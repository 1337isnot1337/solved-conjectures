# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3945) with Claude Sonnet 5.6.

**Status: partial.** [`KernelBarrier.lean`](../../lean/Conjectures/KernelBarrier.lean) checks the obstruction in the [written proof](PROOF.md). A kernel-perfect orientation within the half-degree budget can exist only when the original graph is bipartite. A graph without this certificate may still be list edge-colourable.

## Definitions

Let `G` be a finite simple graph. The vertices of its line graph are the edges of `G`. Two such vertices are adjacent when `Meet e f` holds, meaning the edges are distinct and share an endpoint.

An `Orientation G Arc` directs each adjacent pair in at least one direction. It may direct a pair both ways. The number `out G Arc e` counts the out-neighbours of `e`. The condition `KernelPerfect G Arc` requires every subset of edges to contain an independent subset such that each remaining edge in the subset sends an arc into it.

## Checked statements

| Theorem | Statement |
| --- | --- |
| `KernelBarrier.bipartite_of_half_budget` | In a kernel-perfect orientation, suppose every edge `uv` has at most `(d(u) + d(v) − 2)/2` out-neighbours. Then `G` is bipartite and the degrees at the two ends of every edge have the same parity. |
| `KernelBarrier.bipartite_of_regular` | If `G` is `k`-regular and a kernel-perfect orientation of its line graph has outdegree at most `k − 1` at each edge, then `G` is bipartite. |

On a triangle, orienting the line graph as a directed cycle gives outdegree one everywhere. This meets the budget for `k = 2`, but the full directed cycle has no kernel. Both theorems need the kernel hypothesis.

## Not formalized

- The converse for regular bipartite graphs, which follows from Galvin’s construction.
- The factor characterization of irregular graphs with such an orientation.
- The [quantitative defect bounds](PROOF.md), the [prefix slack](PREFIX-SLACK.md) theorem and the [absorbing bands](ABSORBING-BANDS.md) theorem.

## Existing Lean search

On 31 December 2026 we searched the shared `lean` package and `integrations/` on `main` and `research`, and Mathlib at the pinned revision, for kernel-perfect orientations and list edge-colouring. No formalization of this obstruction was found. The module uses Mathlib and new code only.

## Checks

The module builds with warnings as errors, and `scripts/verify_lean_target.py` passes on the two theorems above: only `propext`, `Classical.choice` and `Quot.sound`, with stock-kernel replay. No independent review of the statements has been made.
