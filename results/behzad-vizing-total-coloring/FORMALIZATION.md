# Lean formalization

[`TotalColouringMatching.lean`](../../lean/Conjectures/TotalColouringMatching.lean) checks the theorem of the [matching certificate proof](PROOF.md). The status is partial and the conjecture remains open. The other notes in this folder are not formalized.

## Statement

`G` is a finite simple graph, `d` bounds its degrees, `Y` is an independent set, and `inner G Y`, the edges of `G` with both ends outside `Y`, has degree at most 2. `TotalColouring G vertex edge` says that adjacent vertices, edges sharing a vertex, and an edge and its ends get different colours. The conclusion is a total colouring in `Fin (d + 2)`.

The choice of one edge on each odd cycle is given by a graph `T`:

- `T` is a matching contained in `inner G Y`;
- its ends have two inner neighbours;
- the ends of each edge of `T` stay connected in `inner G Y \ T`;
- a two-colouring `χ` is proper on `inner G Y \ T` and gives both ends of an edge of `T` the same value.

Choosing one edge on every odd cycle of a graph of maximum degree 2 gives these four properties. The matching condition is Hall's inequality for every set of vertices of `Y` of degree `d > 0`, using neighbours that are not ends of `T`.

## Checked statements

| Theorem | Statement |
| --- | --- |
| `total_colouring` | Under these conditions `G` has a total colouring with `d + 2` colours. |
| `of_bipartite` | If `inner G Y` is bipartite, no matching condition is needed. |
| `konig` | A bipartite graph of maximum degree `k` has a proper edge colouring with `k` colours. |
| `combine` | In a bipartite graph, two matchings covering sets on opposite sides give one covering both. |
| `two_regular` | A component with two neighbours and two colours everywhere, in a bipartite graph, is list colourable. |

## Differences from the written proof

The paths and cycles are not coloured one at a time. The two extra colours are placed on the inner edges outside `T` so that one of them is used at as many vertices as possible, and the vertices are then coloured by a single greedy argument on lists. `combine` and `konig` are proved by choosing a matching that is extremal, without alternating paths.

## Not formalized

- The reduction from the condition `|N_F(S)| ≥ |S| + 2ℓ` for `ℓ` odd cycles.
- The rank criterion through Rado's theorem.

## Existing Lean search

On 31 December 2026 we searched the shared `lean` package, `integrations/`, both permanent branches, Mathlib and upstream issues and pull requests. We found no Lean for this theorem.

## Checks

The module builds with warnings as errors, and `scripts/verify_lean_target.py` passes on the theorems above: only `propext`, `Classical.choice` and `Quot.sound`, with stock-kernel replay. No independent review of the statements has been made.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the Lean formalization with Claude.
