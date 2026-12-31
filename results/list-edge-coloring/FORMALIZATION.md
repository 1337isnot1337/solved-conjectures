# Lean formalization

[`KernelBarrier.lean`](../../lean/Conjectures/KernelBarrier.lean) checks the obstruction of the [written proof](PROOF.md): a kernel-perfect line-graph orientation within the half-degree budget exists only on bipartite graphs. It is partial. It concerns a certificate, not list edge-colourability, and the conjecture remains open.

## Definitions

`Meet e f` says that two distinct edges share an end. `Orientation G Arc` says that `Arc` joins only meeting edges of `G` and at least one way for every meeting pair; arcs in both directions are allowed. `KernelPerfect G Arc` says that every set of edges contains an independent subset which every other member of the set has an arc into. `out G Arc e` counts the out-neighbours of `e`.

## Checked statements

| Theorem | Statement |
| --- | --- |
| `KernelBarrier.bipartite_of_half_budget` | If every edge `uv` has at most `(d(u) + d(v) − 2)/2` out-neighbours, `G` is bipartite and `d(u)`, `d(v)` have the same parity. |
| `KernelBarrier.bipartite_of_regular` | On a `k`-regular graph, outdegree at most `k − 1` forces `G` to be bipartite. |

## Not formalized

- The converse on bipartite graphs, which is Galvin's theorem.
- The factor characterization of irregular graphs with such an orientation.
- The [quantitative defect bounds](PROOF.md), the [prefix slack](PREFIX-SLACK.md) theorem and the [absorbing bands](ABSORBING-BANDS.md) theorem.

## Existing Lean search

On 31 December 2026 we searched the shared `lean` package and `integrations/` on `main` and `research`, and Mathlib at the pinned revision, for kernel-perfect orientations and list edge-colouring. No formalization of this obstruction was found. The module uses Mathlib and new code only.

## Checks

The module builds with warnings as errors, and `scripts/verify_lean_target.py` passes on the two theorems above: only `propext`, `Classical.choice` and `Quot.sound`, with stock-kernel replay. No independent review of the statements has been made.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3945) with Claude.
