# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3748) with Claude Opus 5.6.

The [written proof](PROOF.md) answers a question of David Wood on tree-partitions of graphs with given pathwidth. Theorem 1, Theorem 2, the answer to the open problem and the remarks that are listed below are proved in Lean 4 with Mathlib. No published theorem is assumed. The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

The main file is [TreePartitionsPathwidth.lean](../../lean/Conjectures/TreePartitionsPathwidth.lean). The namespace is `TreePartitionsPathwidth`.

## Definitions

All graphs are Mathlib simple graphs on finite vertex types. The definitions of the graph parameters are in [Defs.lean](../../lean/Conjectures/TreePartitionsPathwidth/Defs.lean).

- `IsPathDecomposition G q B` says that the finite sets `B 0`, …, `B q` cover all vertices and all edges of `G`, and that the indices of the bags containing a vertex form an interval.
- `pathwidth G` is the least natural number `k` for which there is a path-decomposition with at most `k + 1` vertices in every bag. It is `0` for the graph without vertices.
- `IsTreePartition G T f` says that `T` is a tree, and that `f` maps the ends of every edge of `G` to the same node or to adjacent nodes of `T`. The bags are the fibres of `f`, and they may be empty.
- `WidthLE f w` says that every bag has at most `w` vertices.
- `treePartitionWidth G` is the least width of a `T`-partition of `G` over all finite trees `T`. By `treePartitionWidth_le_of_isTreePartition` an infinite tree does not give a smaller width for a finite graph.
- `t` is the sequence $`t_0=1`$, $`t_1=2`$, $`t_2=4`$, $`t_3=8`$ and $`t_{s+1}=2^{t_s/2}`$ for $`s\ge3`$.

## Theorems

**Theorem 1** is `upper_bound`. Let $`k\ge0`$, $`d\ge1`$ and $`b\ge0`$. Every graph with pathwidth at most $`k`$ and maximum degree at most $`d`$ has a $`T`$-partition of width at most $`74(d+b)(k+1)`$ for some tree $`T`$ with pathwidth at most $`(1+\log_2(k+2)/t_b)(k+1)`$.

**Lean excerpt**

```lean
theorem upper_bound (G : SimpleGraph V) [DecidableRel G.Adj] (k d b : ℕ) (hd : 1 ≤ d)
    (hk : pathwidth G ≤ k) (hdeg : G.maxDegree ≤ d) :
    ∃ (q : ℕ) (T : SimpleGraph (Fin q)) (f : V → Fin q), IsTreePartition G T f ∧
      (pathwidth T : ℝ) ≤ (1 + Real.logb 2 (k + 2) / t b) * (k + 1) ∧
      WidthLE f (74 * (d + b) * (k + 1))
```

**Theorem 2** is `lower_bound`. The proof gives the constant $`c=1/96`$.

**Lean excerpt**

```lean
theorem lower_bound : ∃ c : ℝ, 0 < c ∧ ∀ k d : ℕ, 3 ≤ k → 3 ≤ d →
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), pathwidth G ≤ k ∧ G.maxDegree ≤ d ∧
      c * k * d ≤ treePartitionWidth G
```

The other results are:

- `lower_bound_exact`: for all $`k,d\ge3`$ there is a graph with pathwidth exactly $`k`$, maximum degree exactly $`d`$ and tree-partition-width at least $`kd/96`$.
- `open_problem`: the functions $`f(k,d)=74d(k+1)`$ for $`d\ge1`$, $`f(k,0)=1`$ and $`g(k)=(k+1)(1+\log_2(k+2))`$ have the property that Wood asks for. The statement $`f\in o(k^2d)`$ is proved in this form: for every $`\varepsilon\gt0`$ there is a $`K`$ with $`f(k,d)\le\varepsilon k^2d`$ for all $`k\ge K`$ and all $`d\ge1`$.
- `width_bound_optimal`: let $`f`$ and $`g`$ be any functions such that every graph with pathwidth $`k`$ and maximum degree $`d`$ has a $`T`$-partition of width at most $`f(k,d)`$ with $`\mathrm{pw}(T)\le g(k)`$. Then $`f(k,d)\ge kd/96`$ for all $`k,d\ge3`$.
- `upper_bound_wood`: let $`\ell(k)`$ be the least $`b`$ with $`t_b\ge2\log_2(k+2)`$. For $`k,d\ge1`$, every graph as in Theorem 1 has a $`T`$-partition of width at most $`74(d+\ell(k))(k+1)`$ with $`\mathrm{pw}(T)\le\frac32(k+1)`$ and $`\mathrm{pw}(T)\le2k+1`$.
- `upper_bound_wood_of_ell_le`: if also $`d\ge\ell(k)`$, then there is a $`T`$-partition of width at most $`148d(k+1)`$ with $`\mathrm{pw}(T)\le2k+1`$.
- `upper_bound_wood_logStar`: for $`k,d\ge1`$ there is a $`T`$-partition of width at most $`74(d+\log^*k+3)(k+1)`$ with $`\mathrm{pw}(T)\le2k+1`$.
- `no_lower_bound_two`: the assumption $`d\ge3`$ in Theorem 2 is necessary.
- `ell_le` and `logStar_le`: $`\log^*k-1\le\ell(k)\le\log^*k+3`$, where $`\log^*k`$ is the least number of times that $`\log_2`$ has to be applied to $`k`$ until the result is at most $`1`$.
- `treePartitionWidth_eq_one`: a graph with at least one vertex and with pathwidth at most $`1`$ has tree-partition-width $`1`$.
- `treePartitionWidth_le_two`: a graph with maximum degree at most $`2`$ has tree-partition-width at most $`2`$.

## Differences from the written proof

**Upper bound.** The proof follows Sections 1 to 3. A path-decomposition is given by one interval for each vertex, and a slab is a set of vertices with a range of positions. The cuts are chosen a little differently, and the set $`\beta`$ of a slab has at most $`(32d+2b)(k+1)`$ vertices. The bound $`(74d+4b)(k+1)`$ for the bags is the same as in Proposition 3.

**Lower bound.** The Lean proof uses a different graph, so it does not need the expanders, for which the written proof cites the literature. The new graph has $`2p`$ rows with $`p=\lfloor(k+1)/4\rfloor`$, and its columns are paths. The columns are divided into blocks of $`h=\lfloor d/2\rfloor`$ columns. In each row the blocks are divided into pairs of consecutive blocks, and each pair has a hub that is adjacent to all its vertices in this row. In every second row the pairs are shifted by one block.

- Hubs have degree at most $`2h\le d`$, and the other vertices have degree at most $`3`$. The pathwidth is at most $`4p-1\le k`$.
- Suppose that a separator splits the hubs of two consecutive rows. The hubs of these rows end at different places, so there is a block in which one of the two hubs is on each side. Then each of the $`h`$ columns of this block has a vertex of the two rows in the two bags at the separator.
- A balanced choice of the separator gives this for at least half of the $`p`$ pairs of rows. So $`ph\le4W`$ for the width $`W`$.

**Exact parameters.** The written proof adds a tree with pathwidth $`k`$ that is obtained from a binary tree. In Lean the added graph is a smallest induced subgraph with pathwidth at least $`k`$ in one of the graphs from the lower bound for $`d=3`$. It has pathwidth exactly $`k`$. Theorem 1 and the lower bound together show that the pathwidth of these graphs is unbounded.

## What is not covered

- Lemma 8 and Proposition 9 of the written proof, which give the bound $`\eta^2ad/2304`$ for the graph made from expanders, are not formalized. The theorem that they serve, Theorem 2, is proved with the other graph.
- The bounds from earlier papers that the written proof mentions for comparison are not formalized.

## Files

- [Defs.lean](../../lean/Conjectures/TreePartitionsPathwidth/Defs.lean): definitions, and path-decompositions as intervals.
- [Filling.lean](../../lean/Conjectures/TreePartitionsPathwidth/Filling.lean): rooted trees with partitions, joined along a path. This contains the use of Lemma 5.
- [Cuts.lean](../../lean/Conjectures/TreePartitionsPathwidth/Cuts.lean): the numbers `t s`, Lemma 4 and the cuts for one end.
- [Cells.lean](../../lean/Conjectures/TreePartitionsPathwidth/Cells.lean): the potential and Lemma 7.
- [Star.lean](../../lean/Conjectures/TreePartitionsPathwidth/Star.lean): the cells as smaller pieces, as in Lemma 6.
- [Fold.lean](../../lean/Conjectures/TreePartitionsPathwidth/Fold.lean): folding and Proposition 3.
- [Lower.lean](../../lean/Conjectures/TreePartitionsPathwidth/Lower.lean): the lower bound.
- [Exact.lean](../../lean/Conjectures/TreePartitionsPathwidth/Exact.lean): exact pathwidth and exact maximum degree.
- [Small.lean](../../lean/Conjectures/TreePartitionsPathwidth/Small.lean): pathwidth at most one, and maximum degree at most two.
