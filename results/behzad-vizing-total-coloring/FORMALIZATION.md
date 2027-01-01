# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3963) with Claude Sonnet 5.6.

[`TotalColouringMatching.lean`](../../lean/Conjectures/TotalColouringMatching.lean) checks the theorem of the [matching certificate proof](PROOF.md). The status is partial and the conjecture remains open. The other notes in this folder remain outside Lean. The original proof and audit describe their status at the time of writing. This module proves an ordinary total colouring result using a different argument.

## Statement

`G` is a finite simple graph, `d` bounds its degrees, `Y` is an independent set, and `inner G Y`, the edges of `G` with both ends outside `Y`, has degree at most 2. `TotalColouring G vertex edge` says that adjacent vertices, edges sharing a vertex, and an edge and its ends get different colours. The conclusion is a total colouring in `Fin (d + 2)`.

The certificate consists of a graph `T` and a two-colouring `χ` with the following properties.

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
| `konig` | With maximum degree at most `k`, a bipartite graph has a proper edge colouring in `Fin (k + 1)` that avoids the last colour on every edge. |
| `combine` | A matching covering a specified set on one side and an injective choice of neighbours for a specified set on the other side give a matching covering both sets. |
| `two_regular` | In a nonempty bipartite set where every vertex has two neighbours in the set and two colours on its list, some nonempty subset closed under adjacency in the set admits a list colouring. |

## Differences from the written proof

The Lean proof colours the inner edges outside `T` with two extra colours, maximizing the number of vertices incident to one of them. It then uses a greedy list-colouring argument for the vertices. `combine` and `konig` are proved by choosing a matching that is extremal, without alternating paths.

## Not formalized

- The reduction from the condition `|N_F(S)| ≥ |S| + 2ℓ` for `ℓ` odd cycles.
- The rank criterion through Rado's theorem.

## Existing Lean search

On 31 December 2026 we searched the shared `lean` package, `integrations/`, both permanent branches, Mathlib and upstream issues and pull requests. We found no earlier Lean formalization of this theorem.

## Checks

The module builds with warnings as errors. The target audit checks the owned declarations and replays the module in the Lean kernel. A separate Lean check restated all five signatures, verified incidence at the second endpoint by symmetry and applied the bipartite theorem to the edgeless case with `d = 0`. Only `propext`, `Classical.choice` and `Quot.sound` were used.
