import Conjectures.TreeTreewidthGrids.DegreeSeven
import Conjectures.TreeTreewidthGrids.Overlap
import Conjectures.TreeTreewidthGrids.Theorems

/-!
# Tree-decompositions of three-dimensional grids have a bag of large treewidth

The tree-treewidth of a graph `G` is the smallest `k` such that `G` has a tree-decomposition in which
every bag induces a subgraph of treewidth at most `k`. This module contains the results of
`results/tree-treewidth-3d-grids/PROOF.md`.

* `treeTreewidth` is defined in `Conjectures.TreeTreewidthGrids.Hitting`, and `IsTriangulation` in
  `Conjectures.TreeTreewidthGrids.Theorems`.
* `exists_common_point_of_complexes`: Lemma 1, the overlap lemma.
* `exists_vertex_set`: Theorem 2, on families of simplicial complexes whose edges are edges of `G`.
* `le_treeTreewidth`: Theorem 1. Every triangulation of the Cartesian product of three connected graphs
  with at least `n` vertices has tree-treewidth at least `n / 2 - 1`.
* `treeTreewidth_le_of_grid`: the upper bound `4 n - 1` for the `n × n × n` grid with all diagonals.
* `not_bounded_grids`: the answer to Open Problem 4.30 of Liu, Norin and Wood is no.
* `le_treeTreewidth_of_bramble`: the bound of Corollary 3, for every graph with the properties that are
  quoted there.
* `le_treeTreewidth_foam`, `not_bounded_degree_seven`: an explicit family of graphs of maximum degree at
  most seven with unbounded tree-treewidth.

## The proofs

The Lefschetz fixed-point theorem is not used. In Lemma 1 the map factors through the contractible
complex `Y`, so it is enough to know that a continuous map of `Y` to itself has a fixed point. This
follows from Brouwer's theorem, because `Y` is a retract of a simplex.

Theorem 2 does not use Lemma 1. Its proof is the written one with chains modulo two in place of
continuous maps. A simply connected complex is connected and has vanishing first cohomology modulo two
(`good_of_simplyConnected`), and only this property is used. The fixed-point argument becomes a
computation of traces (`overlap`).
-/
