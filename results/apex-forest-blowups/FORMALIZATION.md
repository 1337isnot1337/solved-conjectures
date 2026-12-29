# Lean formalization of the apex-forest theorem

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the Lean formalization with Claude Opus 5.6 in [#3869](https://github.com/1337isnot1337/solved-conjectures/pull/3869). Claude and Cinna Davis wrote the original proof.

The main file is [ApexForestBlowups.lean](../../lean/Conjectures/ApexForestBlowups.lean). All names below are in the namespace `ApexForestBlowups` unless another one is given. The proofs use no `sorry` and only the axioms `propext`, `Classical.choice` and `Quot.sound`. No published theorem is assumed.

## Results

**Theorem 1** is `apex_forest_blowups`. For every proper minor-closed class $`\mathcal G`$ there is a constant $`c\gt0`$ such that every graph with $`n`$ vertices in $`\mathcal G`$ is contained in $`H\boxtimes K_m`$ for some apex-forest $`H`$ and some $`m\le c\sqrt n`$.

**Lean excerpt**

```lean
theorem apex_forest_blowups {𝒢 : ∀ n : ℕ, SimpleGraph (Fin n) → Prop} (h𝒢 : IsProperMinorClosed 𝒢) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 𝒢 n G →
      ∃ (q : ℕ) (H : SimpleGraph (Fin q)) (m : ℕ), ApexForest H ∧ (m : ℝ) ≤ c * √n ∧
        G.IsContained (strongProduct H (⊤ : SimpleGraph (Fin m)))
```

- `exists_treePartition` is **Theorem 2**. For every proper minor-closed class there is a constant $`c\gt0`$ such that every graph $`G`$ with $`n`$ vertices in the class has a set $`X`$ of at most $`c\sqrt n`$ vertices for which $`G-X`$ has a tree-partition of width at most $`c\sqrt n`$.
- `blowupTreewidth_le_two` and `blowupTreewidth_eq_two_iff` are the **Corollary**. For every proper minor-closed class $`f(\mathcal G)\le2`$, and $`f(\mathcal G)=2`$ if and only if $`\mathcal G`$ has unbounded treewidth. The second statement is

**Lean excerpt**

```lean
theorem blowupTreewidth_eq_two_iff {𝒢 : ∀ n : ℕ, SimpleGraph (Fin n) → Prop}
    (h𝒢 : IsProperMinorClosed 𝒢) : blowupTreewidth 𝒢 = 2 ↔ ¬ HasBoundedTreewidth 𝒢
```

- `blowupTreewidth_le_one_iff` states that $`f(\mathcal G)\le1`$ if and only if $`\mathcal G`$ has bounded treewidth. The written proof cites this.
- `blowupTreewidth_noMinor_le_two` is the case of the graphs without a $`K_t`$ minor, for every $`t`$. By `blowupTreewidth_noMinor_eq_two` the value is exactly two for $`t\ge5`$.
- `lemma_one` is **Lemma 1** for the graphs without a $`K_h`$ minor, for every $`h`$. It holds with $`A_0=1`$. `hasCuts_noMinor` states that these graphs have cuts of exponent two in the sense of `BallTouchingBlowups.HasCuts`.
- `forest_blowup_lower` is the first part of **Remark 2**. For every $`k\ge1`$ there is a graph with $`n=2k^3+1`$ vertices and without a $`K_5`$ or $`K_{3,3}`$ minor such that, whenever it is contained in $`H\boxtimes K_m`$ for a forest $`H`$,

```math
n^{2/3}\le 8m .
```

- The second part of Remark 2, that fans do not suffice, is `PlanarFanBlowups.planar_fan_blowups` in [PlanarFanBlowups.lean](../../lean/Conjectures/PlanarFanBlowups.lean).
- `BallTouchingBlowups.HasCuts.exists_treePartition` is **Remark 3**. It proves Theorem 2 for every class that is closed under taking induced subgraphs, has a linear number of edges and satisfies Lemma 1.

## Published theorems that are proved here

- `excluded_grid`: for every $`g`$ there is $`w`$ such that every finite graph without a $`g\times g`$ grid minor has treewidth at most $`w`$. The value of $`w`$ is not computed.
- `Linked.exists_linkage`: Menger's theorem. If fewer than $`k`$ vertices never separate $`S`$ from $`T`$, then there are $`k`$ disjoint paths from $`S`$ to $`T`$.
- `isMinor_of_arcs` and `ncard_edgeSet_le`: Mader's theorem with a weak constant. A graph with $`n`$ vertices and without a $`K_h`$ minor has at most $`2^hn/2`$ edges.
- The tools for Lemma 1, spreading weights and padded partitions, were already proved in [PathwidthFourBlowups.lean](../../lean/Conjectures/PathwidthFourBlowups.lean) and its submodules.

## Definitions

- A class of graphs is a predicate on the graphs with vertex set $`\{0,\dots,n-1\}`$ for all $`n`$. `IsProperMinorClosed 𝒢` means that all minors of graphs in the class are in the class and that some graph is not. Minors are given by connected disjoint branch sets, `KrillMinorClass.IsMinor`.
- `ApexForest H` means that $`H`$ has a vertex for which the subgraph induced on the other vertices is acyclic. `strongProduct` is the strong product, and containment is Mathlib's `SimpleGraph.IsContained`.
- `HasSqrtBlowups 𝒢 k` means that there is a constant $`c`$ such that every graph with $`n`$ vertices in the class is contained in $`H\boxtimes K_m`$ for some $`H`$ of treewidth at most $`k`$ and some $`m\le c\sqrt n`$. `blowupTreewidth 𝒢` is the least such $`k`$, the number $`f(\mathcal G)`$. By `blowupTreewidth_le_iff` this minimum is attained for proper minor-closed classes.
- `treewidth` is the least $`k`$ for which there is a tree-decomposition with bags of at most $`k+1`$ vertices. `HasBoundedTreewidth 𝒢` means that one number bounds the treewidth of all graphs in the class.
- In Theorem 2 the tree has Mathlib's property `IsTree`, and the partition is given by the map from the vertices outside $`X`$ to the nodes. Bags may be empty.
- `grid g` is the box product of two paths with $`g`$ vertices.

## Differences from the written proof

- Lemma 1 is proved with new vertices of degree one, as in the written proof for general classes. The function on the vertices comes from the module on pathwidth four. The separate proof for planar graphs from circle packings is not formalized. Planar graphs are covered by the general case.
- Lemmas 2 to 9 are not stated in the same form here. The rounds of cuts, the degree thresholds, the tree-partition and the counting are those of [BallTouchingBlowups.lean](../../lean/Conjectures/BallTouchingBlowups.lean), used with exponent two. Its [formalization page](../ball-touching-graph-blowups/FORMALIZATION.md) lists the differences.
- The written proof cites that $`f(\mathcal G)\le1`$ exactly for bounded treewidth. Here bounded treewidth gives a star as host by repeated balanced separators. For unbounded treewidth the excluded grid theorem shows that the class contains all minors of grids. The lower bound uses a variant of the graph of Linial, Matoušek, Sheffet and Tardos.

## Not covered

- Remark 1, that the trees of the forest can be chosen with height $`O(\log\log n)`$.
- The proof of Lemma 1 from the circle packing theorem.

## Files

- [Edges.lean](../../lean/Conjectures/ApexForestBlowups/Edges.lean): the number of edges.
- [LemmaOne.lean](../../lean/Conjectures/ApexForestBlowups/LemmaOne.lean): Lemma 1.
- [Paths.lean](../../lean/Conjectures/ApexForestBlowups/Paths.lean): paths and Menger's theorem.
- [Cross.lean](../../lean/Conjectures/ApexForestBlowups/Cross.lean): disjoint paths that cross many connected sets.
- [Grid.lean](../../lean/Conjectures/ApexForestBlowups/Grid.lean): grid minors from rows and columns.
- [Web.lean](../../lean/Conjectures/ApexForestBlowups/Web.lean): grid minors from many connected sets that are linked pairwise.
- [GridTheorem.lean](../../lean/Conjectures/ApexForestBlowups/GridTheorem.lean): balanced separators and the excluded grid theorem.
- [Host.lean](../../lean/Conjectures/ApexForestBlowups/Host.lean): hosts of treewidth at most one and the lower bound.
