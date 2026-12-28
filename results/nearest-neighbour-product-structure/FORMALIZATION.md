# Lean formalization of nearest-neighbour graphs and products with grids

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3682) with Claude Opus 5.6.

The main Lean source is [NearestNeighbourProducts.lean](../../lean/Conjectures/NearestNeighbourProducts.lean). It imports seven parts:

- [Treewidth](../../lean/Conjectures/NearestNeighbourProducts/Treewidth.lean): tree-decompositions, subtrees of a tree, and clique-sums of two graphs.
- [Products](../../lean/Conjectures/NearestNeighbourProducts/Products.lean): strong products, joins with a complete graph, and repeated clique-sums.
- [Construction](../../lean/Conjectures/NearestNeighbourProducts/Construction.lean): the graph $`G_L`$ and Lemma 2.
- [Geometry](../../lean/Conjectures/NearestNeighbourProducts/Geometry.lean): the comparisons of distances, as inequalities between integers.
- [Grid](../../lean/Conjectures/NearestNeighbourProducts/Grid.lean): Lemma 1.
- [Placement](../../lean/Conjectures/NearestNeighbourProducts/Placement.lean): the points, the balls and Lemma 3.
- [Positive](../../lean/Conjectures/NearestNeighbourProducts/Positive.lean): the cases in which Conjecture 28 is true.

All names below are in the namespace `NearestNeighbourProducts`.

## Coverage

Theorems 1 and 2, Lemmas 1, 2 and 3, and Remarks 1 and 2 of the [written proof](PROOF.md) are proved without unproved hypotheses. Facts that the written proof cites are proved in Lean as well: the lower bound for the treewidth of the grid, the fact that a clique lies in a bag, and the bound for the treewidth of a clique-sum.

One sentence of the written proof uses an earlier theorem. The statement that Conjecture 28 holds exactly when $`d\le2`$ or $`k=1`$ needs the case $`d=2`$, which is a theorem of Dujmović, Morin and Wood. `conjecture28_iff` has this case as an explicit hypothesis. For $`d\ne2`$ the statement is proved without a hypothesis.

The program in Section 4 of the written proof is not formalized. The proof does not depend on it.

## Main statements

**Theorem 1**, `exists_nnGraph_not_isContained`. Let $`d\ge3`$ and $`k\ge2`$. For all $`m`$ and $`t`$ there is a finite set of points in $`\mathbb R^d`$ such that no $`k`$-nearest-neighbour graph of it is contained in $`H\boxtimes\mathbb Z^m`$ for a finite graph $`H`$ of treewidth at most $`t`$. This holds for every way to break ties, and at least one choice of nearest neighbours exists.

**Lean excerpt**

```lean
theorem exists_nnGraph_not_isContained {d k : ℕ} (hd : 3 ≤ d) (hk : 2 ≤ k) (m t : ℕ) :
    ∃ P : Finset (Space d), (∃ N, IsNearestChoice P k N) ∧ ∀ N, IsNearestChoice P k N →
      ∀ (W : Type*) [Finite W] (H : SimpleGraph W), treewidth H ≤ t →
        ¬ (nnGraph N).IsContained (strongProduct H (gridPower m))
```

**Conjecture 28.** `Conjecture28 d k` says that some number $`t`$ works for all $`k`$-nearest-neighbour graphs in $`\mathbb R^d`$, with $`d-1`$ paths.

- `not_conjecture28`: it is false for $`d\ge3`$ and $`k\ge2`$.
- `not_exists_treewidth_bound`: the form in the source, with one function of $`k`$ and $`d`$ as the bound, is false.
- `conjecture28_one`: it is true for $`k=1`$, with treewidth at most two.
- `conjecture28_line`: it is true for $`d=1`$, with treewidth at most $`k`$.
- `conjecture28_iff_of_ne_two` and `conjecture28_iff`: the characterizations described above.

**Theorem 2**, `exists_ballPacking_not_cliqueSum`. Let $`d\ge3`$. For all $`m`$, $`t`$ and $`a`$ there is a finite family of balls in $`\mathbb R^d`$ with disjoint interiors, no three of which have a common point, whose touching graph cannot be obtained by clique-sums from graphs that are contained in $`(H\boxtimes\mathbb Z^m)+K_a`$ for finite graphs $`H`$ of treewidth at most $`t`$.

**Lean excerpt**

```lean
theorem exists_ballPacking_not_cliqueSum {d : ℕ} (hd : 3 ≤ d) (m t a : ℕ) :
    ∃ (V : Type) (_ : Finite V) (c : V → Space d) (ρ : V → ℝ), IsBallPacking c ρ ∧
      ¬ CliqueSumClosure (InProductPlus (gridPower m) t a) (ballGraph c ρ)
```

**Open Problem 29**, `not_openProblem29`. For $`d\ge3`$, $`k\ge2`$ and every bound $`t`$ on the treewidth, no number $`a`$ works for all $`(d,k)`$-neighbourhood systems. Here the second factor is a product of $`d-1`$ copies of a finite path, as in the source, and different parts may use different paths. `not_openProblem29_self` is the case $`t=k`$, which is the bound in the source.

**Remarks.** `layeredPoints_bounds` is Remark 1. `exists_nnGraph_not_isContained_general` is Remark 2: the second factor can be any graph in which balls of radius $`r`$ have at most $`g(r)`$ vertices, where $`g(r)=2^{o(r)}`$. In this theorem the graphs $`H`$ and $`Q`$ and the tree may be infinite. `exists_ballPacking_not_cliqueSum_general` is the same extension of Theorem 2, which the written proof does not state.

**Lemmas.**

- Lemma 1: `gridPoints_disjoint`, `le_doubleSq`, `existsUnique_parent`, `le_doubleSq_of_ne_parent` and `ncard_children`. The distances are stated as twice their squares, which are integers. Part 3 is stated for the levels $`j`$ and $`j+1`$ in place of $`j-1`$ and $`j`$.
- Lemma 2: `exists_walk_root`, `maxDegree_layeredGraph_le` and `two_pow_le_treewidth`.
- Lemma 3: `layeredGraph_eq_ballGraph`.

## Definitions

- `TreeDecomposition` consists of a tree and finite bags. The nodes whose bags contain a given vertex induce a nonempty connected subgraph, and both ends of every edge lie in a common bag. `treewidth G` is the least $`k`$ for which there is such a decomposition with a finite tree and at most $`k+1`$ vertices in every bag. It is used for finite graphs only. By `treewidth_top` the complete graph on $`n+1`$ vertices has treewidth $`n`$.
- `strongProduct` is the strong product of two graphs, and `gridPower m` is the strong product of $`m`$ two-way infinite paths. By `gridPower_adj`, two different integer points are adjacent if all their coordinates differ by at most one.
- `addComplete G a` is the graph $`G+K_a`$. Containment is `SimpleGraph.IsContained` of Mathlib.
- `IsNearestChoice P k N` says that every point of the finite set `P` chooses exactly $`k`$ other points of `P`, and that no other point which it does not choose is closer than a chosen one. `nnGraph N` joins two points if at least one of them chooses the other. By `exists_nearestChoice` such a choice exists if there are more than $`k`$ points.
- `ballGraph` joins two balls if the closed balls intersect. `IsBallPacking` says that the radii are positive, the open balls are pairwise disjoint, and no point lies in three of the closed balls.
- `IsCliqueSum` says that two graphs are glued along a common clique, which may be empty, and that then only edges of this clique are deleted. `CliqueSumClosure P` contains the graphs that are obtained from graphs with the property `P` by repeating this operation.

## Differences from the written proof

- The coordinates $`u`$ and $`v`$ of the points of $`N_j`$ are given by two indices from $`0`$ to $`2^{L-j}-1`$. `mem_gridPoints_iff` shows that these are the points of $`N_j`$ as defined in the written proof.
- The bound for the treewidth of the grid is proved directly for $`G_L`$. The last row, the last column and the crosses of the other rows and columns touch pairwise, so one bag meets all of them. Such a bag has at least $`2^L+1`$ vertices.
- For Theorem 2, no tree of all parts of the clique-sum is built. The property that vertices of the same class are close after the deletion of $`a`$ vertices is passed on to the two parts of each clique-sum.
- The bags in the proof of Theorem 2 are bounded by counting, for each class, the vertices of the second factor that it uses. This gives the bound $`(t+1)(4a+1)(8L+5)^m+a`$ for the size of the bags in place of the bound in the written proof. The components of the parts are not needed.
- For $`k=1`$ the bound two is proved by eliminating a vertex that is chosen by at most one other vertex.

The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
