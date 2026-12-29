# Lean formalization of the lower bound for grids

[Farzan Ahmed Hossain](https://github.com/1337isnot1337/solved-conjectures/pull/3812) contributed the Lean formalization with Claude Opus 5.6. The written proof is by Claude and Cinna Davis.

The Lean development proves Lemma 1, Theorem 1, Theorem 2 and the upper bound $`4n-1`$ of the [written proof](PROOF.md) without unproved assumptions. Corollary 3 has two parts. The bound for the published graphs $`G_n`$ is proved from the properties that the written proof quotes, and these properties are hypotheses in Lean. The conclusion that graphs of maximum degree seven have unbounded tree-treewidth is proved without hypotheses, by means of a different family of graphs.

The main module is [TreeTreewidthGrids.lean](../../lean/Conjectures/TreeTreewidthGrids.lean). All names below are in the namespace `TreeTreewidthGrids`.

## Definitions

- `treeTreewidth G` is the smallest $`k`$ such that $`G`$ has a tree-decomposition with a finite tree in which every bag induces a subgraph of treewidth at most $`k`$. It is defined in [Hitting.lean](../../lean/Conjectures/TreeTreewidthGrids/Hitting.lean). The theorems `treeTreewidth_le_treewidth`, `card_clique_le` and `treeTreewidth_top` check the definition: it is at most the treewidth, a clique with $`m`$ vertices forces at least $`m-1`$, and a complete graph with $`m+1`$ vertices has the value $`m`$. Tree-decompositions and treewidth come from a [shared module](../../lean/Conjectures/NearestNeighbourProducts/Treewidth.lean).
- `IsTriangulation H₁ H₂ H₃ G` says that $`G`$ contains the Cartesian product of the three graphs, that it contains exactly one diagonal of each of the $`4`$-cycles in the definition, and that it has no other edges. The product is Mathlib's `□`.
- A finite simplicial complex is a Mathlib `PreAbstractSimplicialComplex` on a finite set. `realization K` is its geometric realization, the set of barycentric coordinates of the points in its faces. "Simply connected" and "contractible" are the Mathlib notions for this topological space.

## Theorems

| Written result | Lean theorem | Source |
|---|---|---|
| Lemma 1 | `exists_common_point_of_complexes` | [Overlap.lean](../../lean/Conjectures/TreeTreewidthGrids/Overlap.lean) |
| Theorem 2 | `exists_vertex_set` | [Theorems.lean](../../lean/Conjectures/TreeTreewidthGrids/Theorems.lean) |
| Theorem 1 | `le_treeTreewidth` | [Theorems.lean](../../lean/Conjectures/TreeTreewidthGrids/Theorems.lean) |
| Upper bound | `treeTreewidth_le_of_grid` | [Theorems.lean](../../lean/Conjectures/TreeTreewidthGrids/Theorems.lean) |
| Answer to Open Problem 4.30 | `not_bounded_grids` | [Theorems.lean](../../lean/Conjectures/TreeTreewidthGrids/Theorems.lean) |
| Corollary 3, the bound | `le_treeTreewidth_of_bramble` | [Theorems.lean](../../lean/Conjectures/TreeTreewidthGrids/Theorems.lean) |
| Corollary 3, maximum degree seven | `le_treeTreewidth_foam`, `not_bounded_degree_seven` | [DegreeSeven.lean](../../lean/Conjectures/TreeTreewidthGrids/DegreeSeven.lean) |

**Lemma 1.** Let $`f`$ be a continuous map from a finite complex to a contractible finite complex of dimension at most two. If the union of any three members of a family of subcomplexes is simply connected, then the images of all members have a common point. The three members need not be distinct, so this is the condition on at most three members.

**Theorem 2.** The Lean statement is slightly more general. The edges of the complexes must be edges of $`G`$, but there is no condition on their dimension.

**Theorem 1.** The three graphs are finite and connected, and each has at least $`n`$ vertices. The conclusion for every triangulation $`G`$ of their product is

```math
\frac n2-1\ \le\ \text{tree-tw}(G).
```

The condition $`n\ge2`$ is not needed. The three vertex types lie in the same Lean universe, which is no restriction for finite graphs.

**Upper bound.** Let $`n\ge1`$. If the coordinates of adjacent points of $`[n]^3`$ differ by at most one, then the tree-treewidth is at most $`4n-1`$. The theorem `triangulated_grid_bounds` states both bounds for triangulated grids.

**Open Problem 4.30.** For every $`C`$ and every $`n\ge2C+3`$ there is a triangulated $`n\times n\times n`$ grid, and all of them have tree-treewidth greater than $`C`$.

**Corollary 3.** The theorem `le_treeTreewidth_of_bramble` proves the bound $`n/2-1`$ for every finite graph with the properties that the written proof quotes from the literature. These properties are hypotheses of the theorem. The published construction of such graphs with maximum degree seven is not formalized.

The second statement of the corollary does not depend on it. The graph `foam n` has $`408n^3`$ vertices. Its maximum degree is at most seven, and its tree-treewidth is at least $`n/2-1`$ for every $`n\ge1`$. So graphs of maximum degree seven have unbounded tree-treewidth, without hypotheses. The graph is periodic and is given by an explicit [table of neighbours](../../lean/Conjectures/TreeTreewidthGrids/Gadget.lean). It was found by a computer search. The required finite properties are checked by the Lean kernel, without native computation.

## Differences from the written proof

- **Lemma 1.** The written proof uses the Lefschetz fixed-point theorem. In Lean the map goes from $`Y`$ through $`X`$ back to $`Y`$. A continuous map of a contractible finite complex to itself has a fixed point by Brouwer's theorem, because the complex is a retract of a simplex. Both facts are proved in [FixedPoint.lean](../../lean/Conjectures/TreeTreewidthGrids/FixedPoint.lean), using an existing smooth fixed-point theorem of this repository.
- **Theorem 2.** The complex $`Y`$ and its subcomplexes are those of the written proof up to small changes. The continuous maps are replaced by chains modulo two, and the fixed-point argument by a computation of traces. So Theorem 2 does not use Lemma 1. It uses only that a simply connected complex is connected with vanishing first cohomology modulo two. This is proved with covering spaces in [Realization.lean](../../lean/Conjectures/TreeTreewidthGrids/Realization.lean).
- **Theorem 1.** The unions of coordinate planes are shown to have this homological property directly, in place of van Kampen's theorem.

## Not covered

The remarks on related results are not formalized. These are the bounds for planar graphs, for classes with an excluded minor and for maximum degree five, and the statement on random regular graphs.
