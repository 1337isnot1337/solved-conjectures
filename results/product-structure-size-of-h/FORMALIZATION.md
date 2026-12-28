# Lean formalization of the lower bound for the size of H

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3763) with Claude Opus 5.6.

The Lean development proves the theorem in [the written proof](PROOF.md), the disproof of Conjecture 27 of Hendrey and Wood, and the consequences for the question that precedes the conjecture. No published theorem is assumed.

- [Main module](../../lean/Conjectures/ProductStructureSizeOfH.lean): the counting argument and the final theorems.
- [Definitions and the tree](../../lean/Conjectures/ProductStructureSizeOfH/Defs.lean): path-partitions, containment in the product, and the tree in the written proof.
- [Planar graphs](../../lean/Conjectures/ProductStructureSizeOfH/Planar.lean): the definition of planarity and the edge bound.

All names below are in the namespace `ProductStructureSizeOfH`.

## Definitions

- **Strong product.** `NearestNeighbourProducts.strongProduct` from the shared package. Two different pairs are adjacent if their entries are equal or adjacent in each coordinate.
- **Containment in the product.** `InProduct G H l c` says that $`G`$ is contained, in the sense of Mathlib's `SimpleGraph.IsContained`, in $`H\boxtimes P\boxtimes K_c`$, where $`P`$ is Mathlib's `pathGraph l` with $`l`$ vertices.
- **Path-partition-width.** `IsPathPartition G L` says that the ends of every edge are in the same set or in two consecutive sets. `ppw G` is the smallest possible maximum size of a set. The sets may be empty. This does not change the minimum, because empty sets can be left out.
- **Treewidth.** `NearestNeighbourProducts.treewidth` from the shared package, by tree-decompositions.
- **Planar graph.** Mathlib has no planar graphs. `IsPlanar G` is the usual combinatorial definition. A `RotationSystem` is a cyclic order of the directed edges at each vertex. The faces are the cycles of the permutation that goes along an edge and then turns to the next edge at the new vertex, and each isolated vertex has one more face. A graph is planar if it has a rotation system with $`|V|-|E|+|F|=2k`$, where $`k`$ is the number of components. This says that every component has genus zero.

The equivalence with drawings in the plane is a standard fact and is not formalized. As a check of the definition, `not_isPlanar_K5` proves that $`K_5`$ is not planar, `isPlanar_K4` proves that $`K_4`$ is planar, and `isPlanar_of_isTree` proves that every finite tree is planar.

## Results

- `exists_tree` is the theorem in the written proof. Let $`m\ge2`$ and $`b=4^m`$. There is a tree $`G`$ with at most $`mb`$ vertices and path-partition-width at most $`b`$. For every $`c\ge1`$, every path $`P`$ and every finite graph $`H`$ with $`G`$ contained in $`H\boxtimes P\boxtimes K_c`$ it satisfies the first bound below. If $`H`$ is planar, it satisfies the second bound. The Lean statement also says that $`G`$ is planar, has treewidth at most $`1`$ and has path-partition-width at least $`b/12`$.

```math
|V(H)|+2|E(H)|\ge\frac{mb}{36c^2}=\frac{b\log_2b}{72c^2},
\qquad
|V(H)|\ge\frac{b\log_2b}{504c^2}
```

- `not_conjecture27` is the negation of `Conjecture27`, which states the conjecture with all its conditions.
- `not_conjecture27_trees` is stronger. For every $`c\ge1`$ there are $`n,k,b`$ with $`n\le kb`$ and one tree $`G`$ with $`n`$ vertices, treewidth at most $`1`$ and path-partition-width at most $`b`$ that is not contained in $`H\boxtimes P\boxtimes K_c`$ for any path $`P`$ and any planar graph $`H`$ with at most $`b`$ vertices.
- `InProduct.ppw_le` is the trivial bound $`\mathrm{ppw}(G)\le c\,|V(H)|`$.
- `trivial_bound_not_tight` says that this bound is not tight up to a constant factor. For all $`c\ge1`$ and $`K`$ there is a tree $`G`$ such that $`|V(H)|\gt K\,\mathrm{ppw}(G)`$ for every planar $`H`$ and every path $`P`$ with $`G`$ contained in $`H\boxtimes P\boxtimes K_c`$.
- `exists_tree_of_edge_bound` gives the missing logarithmic factor for every class of graphs with bounded average degree. There are trees $`G`$ of arbitrarily large path-partition-width $`w`$ such that the bound below holds for all $`c\ge1`$, all $`D\ge0`$, all paths $`P`$ and all graphs $`H`$ with $`|E(H)|\le D|V(H)|`$ and $`G`$ contained in $`H\boxtimes P\boxtimes K_c`$. For planar $`H`$ one can take $`D=3`$.

```math
|V(H)|\ge\frac{w\log_2w}{72(1+2D)c^2}
```

- `IsPlanar.card_edges_le` is the edge bound $`|E|\le3|V|`$ for planar graphs, and `IsPlanar.card_edges_add_six_le` is Euler's bound $`|E|\le3|V|-6`$ for connected planar graphs with at least three vertices.

**Lean excerpt**

```lean
def Conjecture27 : Prop :=
  ∃ c : ℕ, 1 ≤ c ∧ ∀ n k b : ℕ, 1 ≤ n → 1 ≤ k → 1 ≤ b → n ≤ k * b →
    ∀ G : SimpleGraph (Fin n), IsPlanar G → treewidth G ≤ k → ppw G ≤ b →
      ∃ (h : ℕ) (H : SimpleGraph (Fin h)) (l : ℕ),
        IsPlanar H ∧ treewidth H ≤ 3 ∧ h ≤ b ∧ l ≤ k ∧ InProduct G H l c

theorem not_conjecture27 : ¬ Conjecture27
```

## Coverage

The theorem, the disproof of the conjecture and the statements about the question before it are proved completely. The written proof mentions proper minor-closed classes as an example of classes with bounded average degree. That these classes have bounded average degree is a known theorem, which is not formalized. The remark about universal graphs for trees is background and is not formalized.

The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
