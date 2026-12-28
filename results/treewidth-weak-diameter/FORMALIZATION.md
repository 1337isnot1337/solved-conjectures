# Lean formalization of the quadratic weak diameter bound

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3680) with Claude Opus 5.6.

The module [TreewidthWeakDiameter.lean](../../lean/Conjectures/TreewidthWeakDiameter.lean) proves Theorems 1, 2 and 3 of the [written proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/treewidth-weak-diameter/PROOF.md), and Remarks 1 and 2 of its last section. No published theorem is assumed. The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`. All names below are in the namespace `TreewidthWeakDiameter`.

## Definitions

- `TreeDecomposition G ι` is a tree-decomposition of the graph $`G`$ with node set `ι`: a tree with a finite bag of vertices at each node. The nodes whose bags contain a given vertex induce a nonempty connected subgraph of the tree, and both ends of every edge lie in a common bag.
- For a finite graph, `treewidth G` is the least $`k`$ such that $`G`$ has a tree-decomposition with a finite tree and at most $`k+1`$ vertices in every bag. The lemma `treewidth_le_iff` shows that this minimum is attained. It is used only for finite graphs. The infinite version (Remark 2) takes the tree-decomposition itself as hypothesis.
- `Dominated D k` says that every bag of `D` contains a set of at most $`k`$ vertices such that every vertex of the bag is in the set or adjacent to a vertex of it.
- Distances in graphs are Mathlib's `SimpleGraph.edist`, which is infinite if the vertices are in different components.
- `weightedDist G len` is the distance in a graph whose edges have real lengths `len`: the infimum of the lengths of the walks between two vertices, and infinite if there is no walk.

## Theorems

**Theorem 1.** Let $`k\ge1`$. The vertices of every finite graph of treewidth at most $`k`$ can be colored with two colors such that any two vertices joined by a walk of one color are at distance at most $`4k^2+3k-2`$ in the whole graph. Walks include paths, so this is the written statement.

**Lean excerpt**

```lean
theorem two_coloring_of_treewidth_le {V : Type u} [Finite V] (G : SimpleGraph V) {k : ℕ}
    (hk : 1 ≤ k) (hG : treewidth G ≤ k) :
    ∃ c : V → Bool, ∀ u v (p : G.Walk u v), (∀ x ∈ p.support, c x = c u) →
      G.edist u v ≤ ((4 * k ^ 2 + 3 * k - 2 : ℕ) : ℕ∞)
```

**Theorem 2.** Let $`k\ge1`$. Every finite graph with a $`k`$-dominated tree-decomposition has such a coloring with the bound $`8k^2+k-1`$. The tree may be infinite.

**Lean excerpt**

```lean
theorem two_coloring_of_dominated {V : Type*} [Finite V] {G : SimpleGraph V} {ι : Type*}
    (D : TreeDecomposition G ι) {k : ℕ} (hk : 1 ≤ k) (hD : Dominated D k) :
    ∃ c : V → Bool, ∀ u v (p : G.Walk u v), (∀ x ∈ p.support, c x = c u) →
      G.edist u v ≤ ((8 * k ^ 2 + k - 1 : ℕ) : ℕ∞)
```

**Theorem 3.** Let $`k\ge1`$, let $`G`$ be a finite graph of treewidth at most $`k`$ whose edges have positive lengths, and let $`r\gt0`$. There is a 2-coloring such that $`d(x_0,x_m)\le(14k^2+13k)r`$ for all vertices $`x_0,\dots,x_m`$ of one color with $`d(x_i,x_{i+1})\le r`$ for all $`i\lt m`$. The coloring may depend on $`r`$, as in the written theorem.

**Lean excerpt**

```lean
theorem weighted_two_coloring {V : Type u} [Finite V] (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k)
    (hG : treewidth G ≤ k) (len : Sym2 V → ℝ) (hlen : ∀ e ∈ G.edgeSet, 0 < len e) {r : ℝ}
    (hr : 0 < r) :
    ∃ c : V → Bool, ∀ (m : ℕ) (x : ℕ → V), (∀ i ≤ m, c (x i) = c (x 0)) →
      (∀ i < m, weightedDist G len (x i) (x (i + 1)) ≤ ENNReal.ofReal r) →
      weightedDist G len (x 0) (x m) ≤ ENNReal.ofReal ((14 * k ^ 2 + 13 * k) * r)
```

The theorem `weighted_cover` restates this in the form that is used for the Assouad–Nagata dimension: at every scale $`r`$ there are two families of sets that together cover the graph, every set has diameter at most $`(14k^2+13k)r`$, and different sets of one family are more than $`r`$ apart. If all edges have length 1, then by `weightedDist_one_le_iff` the weighted distance and the usual distance have the same integer bounds.

**Remark 2.** `two_coloring_of_treeDecomposition` is Theorem 1 for graphs that may be infinite. The hypothesis is a tree-decomposition, possibly with an infinite tree, in which every bag has at most $`k+1`$ vertices.

**Remark 1.** `lower_bound` treats the triangulated $`k\times k`$ grid for $`k\ge1`$. Its treewidth is at most $`k`$, and every 2-coloring of it has a path of one color whose ends are at distance at least $`k-1`$. The written remark uses a grid with $`k-1`$ rows and gets $`k-2`$. The improvement by one comes from a better tree-decomposition of the grid: in the row by row order of the vertices, the ends of an edge are at most $`k`$ places apart, so sets of $`k+1`$ consecutive vertices can serve as bags. The form of the Hex theorem that is needed is proved in the module, as `hex`.

**Lean excerpt**

```lean
theorem lower_bound {k : ℕ} (hk : 1 ≤ k) :
    treewidth (triGrid k) ≤ k ∧ ∀ c : Fin k × Fin k → Bool,
      ∃ (u v : Fin k × Fin k) (p : (triGrid k).Walk u v),
        p.IsPath ∧ (∀ x ∈ p.support, c x = c u) ∧ ((k - 1 : ℕ) : ℕ∞) ≤ (triGrid k).edist u v
```

For the least number $`f(k)`$ that works in Theorem 1, `optimalBound_bounds` states $`k-1\le f(k)\le 4k^2+3k-2`$ for $`k\ge1`$.

## Differences from the written proof

- The rooted forest of Section 1 is given by its ancestor order (`Rooted`). Consequence (A) of condition (D1) is part of the definition. Lemma 1 is `exists_rooted`.
- Lemmas 3 and 3′, and Lemmas 4 and 4′, are proved together for labels in an ordered ring: `label_sub_const` and `exists_near_top`. Lemma 5 is `diam_le`.
- Distances are cut off at a number above the claimed bound, so that the labels are finite when the graph is not connected.
- In Theorem 3 no edges are subdivided. The proof only uses edges whose ends are at distance at most $`r`$, and the estimates still hold for these.

## Not covered

- Remark 3 on tree covers, which uses a theorem from another paper, and Remark 4 on computing the coloring in one pass.
- A definition of Assouad–Nagata dimension. Only the colorings and covers of Theorem 3 are stated.
- The earlier bounds and the history quoted in the written proof.
