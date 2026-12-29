# Lean formalization of the blowup theorem for touching graphs of balls

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3684) with Claude Opus 5.6.

The main file is [BallTouchingBlowups.lean](../../lean/Conjectures/BallTouchingBlowups.lean). All names below are in the namespace `BallTouchingBlowups`. The proofs use no `sorry` and only the axioms `propext`, `Classical.choice` and `Quot.sound`. No published theorem is assumed.

## Results

**Theorem 1** is `fat_body_blowup`. For all natural numbers $`d\ge2`$ and $`k\ge1`$ and every real $`\alpha\ge2`$ there is a constant $`C\gt0`$ such that the following holds for every $`n`$ and every family of $`n`$ convex bodies in $`\mathbb R^d`$ that are $`\alpha`$-fat and have ply at most $`k`$. There are an apex-forest $`H`$, a number $`b`$ and a map $`f`$ from the bodies to the vertices of $`H`$ such that at most $`b`$ bodies go to each vertex, bodies with a common point go to equal or adjacent vertices, and

```math
b\le C\,n^{1-1/d}.
```

**Lean excerpt**

```lean
theorem fat_body_blowup (d k : ℕ) (α : ℝ) (hd : 2 ≤ d) (hk : 1 ≤ k) (ha : 2 ≤ α) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (A : Fin n → Set (Space d)),
      (∀ i, Fat α (A i)) →
      (∀ x : Space d, (Finset.univ.filter fun i => x ∈ interior (A i)).card ≤ k) →
      ∃ (q b : ℕ) (H : SimpleGraph (Fin q)) (f : Fin n → Fin q),
        ApexForest H ∧ (∀ j, (Finset.univ.filter fun i => f i = j).card ≤ b) ∧
        (∀ i j, (A i ∩ A j).Nonempty → f i = f j ∨ H.Adj (f i) (f j)) ∧
        (b : ℝ) ≤ C * (n : ℝ) ^ (1 - 1 / (d : ℝ))
```

- `ball_blowup` is the case of closed balls of any positive radii with disjoint interiors, for every $`d\ge2`$. The case $`d=3`$ answers the question of Dvořák and Wood. The constant depends only on $`d`$.
- `touchingGraph_isContained` states the same for the touching graph itself. It is contained in the strong product of a graph of treewidth at most two and a complete graph with $`b\le Cn^{1-1/d}`$ vertices.
- `nearest_neighbour_blowup` is Remark 1 of the written proof. It is about $`n`$ distinct points in $`\mathbb R^d`$ and any choice of $`k`$ nearest other points for each of them, with $`d\ge2`$ and $`k\ge1`$. The constant depends only on $`d`$ and $`k`$.
- `HasCuts.exists_treePartition` is **Theorem 2**. If a class of graphs has cuts of exponent $`p\ge2`$, then there is a constant $`c`$ such that every graph with $`n`$ vertices in the class has a set $`X`$ of at most $`cn^{1-1/p}`$ vertices for which $`G-X`$ has a tree-partition of width at most $`cn^{1-1/p}`$. Here $`p`$ is any real number that is at least two.
- `HasCuts.exists_blowup` is the form of Theorem 2 with an apex-forest.
- `hasCuts_fatGraph` is **Lemma 1**. For $`d\ge2`$, $`k\ge1`$ and $`\alpha\ge2`$ the intersection graphs of finite families of $`\alpha`$-fat convex bodies of ply at most $`k`$ have cuts of exponent $`d`$.
- `grid_le` shows that the order is best possible. For all $`d,N\ge1`$ there are $`n=N^d`$ balls of radius $`\frac12`$ in $`\mathbb R^d`$ with disjoint interiors such that every $`b`$ as above, with a graph $`H`$ of treewidth at most $`w`$ in place of the apex-forest, satisfies

```math
n^{1-1/d}\le 2d(w+1)\,b.
```

- `ApexForest.treewidthLE_two` states that an apex-forest has treewidth at most two.
- `isContained_strongProduct_iff` states that a finite graph is contained in the strong product of $`H`$ and a complete graph with $`b`$ vertices exactly if there is a map $`f`$ as in the theorems.

## Definitions

- `Space d` is Mathlib's Euclidean space of dimension $`d`$. `Fat α A` means that $`A`$ is compact and convex, has nonempty interior, and contains a closed ball whose radius is the diameter of $`A`$ divided by $`\alpha`$.
- `ApexForest H` means that $`H`$ has a vertex for which the subgraph induced on the other vertices is acyclic.
- `HasCuts 𝒢 p` is the definition in Section 1 of the written proof. The class is closed under taking induced subgraphs, the number of edges is at most $`e_0`$ times half the number of vertices, and all nonempty finite graphs of the class have property (P) with the same constants. `PropertyP` is property (P). The interval of a vertex is given by its two ends.
- In Theorem 2 the tree is a graph on finitely many nodes with Mathlib's property `IsTree`, and the partition is given by the map from the vertices outside $`X`$ to the nodes. Bags may be empty.
- `TreewidthLE H w` means that there is a tree-decomposition of $`H`$ with a finite tree and with bags of at most $`w+1`$ vertices. `IsTreeDecomposition` states the usual conditions.
- `IsNearest k x N` means that $`N(i)`$ is a set of $`k`$ indices other than $`i`$ and that no other point is closer to $`x_i`$ than a point of $`N(i)`$.

## Differences from the written proof

The construction is the same: rounds of random cuts with parallel copies, degree thresholds, and Hölder's inequality. Some steps are organized in another way.

- Every region carries its own part of the fronts and slabs. A local invariant takes the place of the depths in Lemmas 5 and 6.
- A potential function on the measures replaces the chains and antichains in Lemma 8.
- One dyadic argument proves Lemma 4 for all exponents $`p\ge2`$. So the case $`d=2`$ does not need the proof for minor-closed classes.
- All rounds use the same distance between parallel copies.
- In Lemma 1, a ball that is smallest up to a factor $`\frac43`$ takes the place of the smallest ball.

The written proof only cites the treewidth of grids for the lower bound. The Lean proof of `grid_le` is direct. It counts the paths that change one coordinate after the other, and it uses that connected sets with more than half of the points meet.

## Not covered

- Remark 2, that for $`d=2`$ the graph $`H`$ cannot always be a forest.
- The statement in Remark 3 that proper minor-closed classes have cuts of exponent two. It is proved in another module, as `ApexForestBlowups.hasCuts_noMinor` for graphs without a complete minor of given order. See the [apex-forest page](../apex-forest-blowups/FORMALIZATION.md).
- Open Problem 6 of Dvořák and Wood for other classes, which the written proof does not answer either.

## Files

- [Numeric.lean](../../lean/Conjectures/BallTouchingBlowups/Numeric.lean): Hölder's inequality for lists and the potential function.
- [Cut.lean](../../lean/Conjectures/BallTouchingBlowups/Cut.lean): a random cut with its parallel copies, Lemma 2.
- [Split.lean](../../lean/Conjectures/BallTouchingBlowups/Split.lean): small components, Lemma 3.
- [Schedule.lean](../../lean/Conjectures/BallTouchingBlowups/Schedule.lean): the rounds and the degree thresholds, Lemma 4.
- [State.lean](../../lean/Conjectures/BallTouchingBlowups/State.lean), [Weight.lean](../../lean/Conjectures/BallTouchingBlowups/Weight.lean) and [CutStep.lean](../../lean/Conjectures/BallTouchingBlowups/CutStep.lean): regions, their measures, and one cut.
- [Round.lean](../../lean/Conjectures/BallTouchingBlowups/Round.lean) and [Tree.lean](../../lean/Conjectures/BallTouchingBlowups/Tree.lean): one round in one region, and the tree-partition.
- [Levels.lean](../../lean/Conjectures/BallTouchingBlowups/Levels.lean) and [Count.lean](../../lean/Conjectures/BallTouchingBlowups/Count.lean): all regions of a round together, Lemma 9, and the number of deleted vertices.
- [Core.lean](../../lean/Conjectures/BallTouchingBlowups/Core.lean): the theorem for one graph, with a constant that depends only on the constants of property (P), the exponent and the edge density.
- [Class.lean](../../lean/Conjectures/BallTouchingBlowups/Class.lean): Theorem 2 for classes of graphs, and strong products.
- [Fat.lean](../../lean/Conjectures/BallTouchingBlowups/Fat.lean): Lemma 1.
- [Treewidth.lean](../../lean/Conjectures/BallTouchingBlowups/Treewidth.lean) and [Grid.lean](../../lean/Conjectures/BallTouchingBlowups/Grid.lean): the lower bound.
