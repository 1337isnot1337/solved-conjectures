# Lean formalization of optimal tree-decompositions at maximum degree four

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3676) with Claude Opus 5.6.

The [Lean source](../../lean/Conjectures/OptimalTreeDecompositions.lean) proves the complete written theorem: every finite graph of maximum degree at most four has an optimal tree-decomposition in which every bag induces a subgraph of treewidth at most four, and the constant four is best possible. No published theorem is assumed. The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

All names below are in the namespace `OptimalTreeDecompositions`.

## Definitions

Mathlib has no tree-decompositions or treewidth, so the file defines them as in the written proof.

**Lean excerpt**

```lean
structure TreeDecomposition {V : Type u} (G : SimpleGraph V) where
  /-- The nodes of the tree. -/
  Node : Type
  [fintypeNode : Fintype Node]
  /-- The tree. -/
  tree : SimpleGraph Node
  isTree : tree.IsTree
  /-- The bag at a node. -/
  bag : Node → Finset V
  connected : ∀ v, (tree.induce {x | v ∈ bag x}).Connected
  edge : ∀ v w, G.Adj v w → ∃ x, v ∈ bag x ∧ w ∈ bag x
```

- `TreeDecomposition G` consists of a finite tree and a finite bag at each node. For every vertex the nodes whose bags contain it induce a nonempty connected subgraph of the tree. Every edge has both ends in a common bag. Bags may be empty.
- `TreeDecomposition.width` is the largest size of a bag minus one, as an integer, and `treewidth G` is the smallest width. The graph without vertices has treewidth $`-1`$. The definition is meant for finite graphs only: an infinite graph has no such tree-decomposition, and Lean then returns the meaningless value $`-1`$. `TreeDecomposition.Optimal` says that the width equals the treewidth. For finite graphs, `exists_optimal` shows that the minimum is attained, and `TreeDecomposition.optimal_iff` says that optimal means that no tree-decomposition has smaller width.
- `TreeDecomposition.sizeVector` is the vector of the numbers of bags of sizes $`|V|,\dots,1`$ with Mathlib's lexicographic order. `TreeDecomposition.Basic` says that this vector is minimal among all tree-decompositions of the graph.
- `TreeDecomposition.sideUnion x y` is the set $`V_{x,y}`$ of the written proof, the union of the bags in the component of $`T-xy`$ that contains $`x`$.

## Main theorems

**Lean excerpt**

```lean
theorem exists_optimal_bags_treewidth_le_four {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hd : G.maxDegree ≤ 4) :
    ∃ D : TreeDecomposition G, D.Optimal ∧
      ∀ x, treewidth (G.induce (D.bag x : Set V)) ≤ 4

theorem four_isLeast :
    IsLeast {c : ℤ | ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.maxDegree ≤ 4 → ∃ D : TreeDecomposition G, D.Optimal ∧
        ∀ x, treewidth (G.induce (D.bag x : Set V)) ≤ c} 4
```

The first theorem holds for finite vertex types in every universe. The second one says that four is the least integer $`c`$ with the property in Problem 1 of Hendrey and Wood. It quantifies over all finite vertex types in `Type`, which contains a copy of every finite graph. `four_isLeast_univ` states the same for the finite vertex types of any universe, and `treewidth_congr` shows that isomorphic finite graphs have the same treewidth.

`exists_bag_K5` gives the lower bound: every tree-decomposition of $`K_5`$, optimal or not, has a bag that contains all five vertices and has treewidth four. It follows from `TreeDecomposition.exists_bag_of_clique`, which says that every finite clique lies in a bag. `treewidth_top` shows that the complete graph on $`n`$ vertices has treewidth $`n-1`$.

## Coverage of the written proof

- **Basic tree-decompositions.** `TreeDecomposition.exists_basic` and `TreeDecomposition.Basic.optimal` show that they exist and are optimal.
- **Sides of a tree edge.** `TreeDecomposition.sideUnion_cover`, `TreeDecomposition.sideUnion_inter` and `TreeDecomposition.not_adj_across` prove the three facts stated before Lemma 1.
- **Lemma 1.** `TreeDecomposition.lemma_one_both` gives a neighbour strictly on each side of the tree edge.
- **Lemma 2.** `TreeDecomposition.lemma_two` is the displayed equality of sets.
- **The bound.** `TreeDecomposition.Basic.treewidth_bag_le_four` proves the theorem for every bag of every basic tree-decomposition.
- **Remark 1.** `TreeDecomposition.adhesion_maxDegree` shows that for maximum degree at most $`d`$ the intersection of two adjacent bags of a basic tree-decomposition induces a subgraph of maximum degree at most $`d-2`$. The subtraction is in the natural numbers, so it gives zero for $`d\lt 2`$.

One step differs from the written proof. The written proof excludes a $`K_4`$ minor in order to bound a treewidth by two. The Lean lemma `hasTD_two` instead constructs a tree-decomposition with bags of size at most three for every finite graph with at most three vertices of degree at least three. It removes a vertex with at most two neighbours, joins these neighbours, and later adds a new leaf bag. The same lemma covers the paths and cycles in the written proof.

Remark 2 and the comparison of Lemma 2 with potential maximal cliques describe other work and are not formalized. The question for maximum degree five stays open.
