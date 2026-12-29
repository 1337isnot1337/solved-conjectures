# Lean formalization: fractionally tree-α-fragile graph classes

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3776) with Claude Opus 5.6.

The [Lean module](../../lean/Conjectures/TreeAlphaFragileIndependenceDegeneracy.lean) proves the theorem, the corollary, Proposition 3 and Corollary 4 of the [written proof](PROOF.md). No published theorem is assumed. All names below are in the namespace `TreeAlphaFragileIndependenceDegeneracy`.

## Tree-independence number and degeneracy

- `indepDegeneracy_le`: let $`\beta\gt\frac12`$. If a finite graph has a β-general cover whose members induce graphs of tree-independence number at most $`k`$, then its independence degeneracy is at most $`2k(k+1)/(2\beta-1)`$.
- `indepDegeneracy_le_of_fragile`: in a fractionally tree-α-fragile class with function $`f`$ every graph has independence degeneracy at most $`6k(k+1)`$, where $`k=\max(1,f(3))`$.
- `conjecture_1_4`: every fractionally tree-α-fragile graph class has bounded independence degeneracy. This is the conjecture of Dallard, Milanič, Munaro and Yang.
- `half_cover_completeBipartite`: for every $`n`$ the graph $`K_{n,n}`$ has a ½-general cover by sets that induce graphs of tree-independence number at most 1, and its independence degeneracy is $`n`$. So the theorem has no analogue for $`\beta=\frac12`$.
- `indepDegeneracy_le_treeAlpha` and `treeAlpha_completeBipartite`: the independence degeneracy is at most the tree-independence number, and both are $`n`$ for $`K_{n,n}`$ with $`n\ge1`$. `indepDegeneracy_le_of_cover_one` gives the bound $`k`$ for 1-general covers. This is the remark on $`\beta=1`$.
- `indepDegeneracy_le_of_fragile_at`: any single value $`f(r)`$ with $`r\ge3`$ gives a bound, namely $`2f(r)(f(r)+1)/(1-2/r)`$.
- `Rooted.exists_indep` and `Rooted.main_lemma`: Lemmas 1 and 2.

**Lean excerpt**

```lean
theorem conjecture_1_4 {𝒢 : ∀ V : Type u, SimpleGraph V → Prop}
    (h : FractionallyTreeAlphaFragile 𝒢) :
    ∃ D : ℕ, ∀ (V : Type u) [Finite V] (G : SimpleGraph V), 𝒢 V G → indepDegeneracy G ≤ D
```

## Map graphs

- `proposition_3`: every finite $`g`$-map graph has clique cover degeneracy at most $`8+\sqrt{8g}`$, and some finite $`g`$-map graph has clique cover degeneracy at least $`2+\lfloor\sqrt{2g}\rfloor`$.
- `isMapGraph_completeBipartite`: if $`n\ge2`$ and $`(n-2)^2\le2g`$, then $`K_{n,n}`$ is a $`g`$-map graph. The proof constructs the embedding, so Ringel's theorem is not a hypothesis.
- `IsMapGraph.corollary_4`: every $`g`$-map graph with $`n\ge1`$ vertices has a clique-based separator of at most $`97\sqrt{(g+1)n}`$ cliques.
- `IsMapGraph.exists_cliqueSeparator`: the same with 15 in place of 97.
- `IsMapGraph.cliqueCoverNum_le`: $`\theta(G)\le16\alpha(G)+g`$ for every finite $`g`$-map graph.
- `not_isMapGraph_zero_completeBipartite`: for $`n\ge9`$ the graph $`K_{n,n}`$ is not a 0-map graph.
- `IsMapGraph.induce`: induced subgraphs of $`g`$-map graphs are $`g`$-map graphs.

## Definitions

- [Defs](../../lean/Conjectures/TreeAlphaFragileIndependenceDegeneracy/Defs.lean): `treeAlpha` is the least $`k`$ such that some tree-decomposition with a finite tree has only bags of independence number at most $`k`$. `IsGeneralCover` uses finite multisets of vertex sets. `indepDegeneracy` and `cliqueCoverDegeneracy` take the largest $`d`$ such that some nonempty induced subgraph has the value $`d`$ or more on the neighborhood of each of its vertices. The independence number is Mathlib's `SimpleGraph.indepNum`.
- [Surface](../../lean/Conjectures/TreeAlphaFragileIndependenceDegeneracy/Surface.lean): `CellularEmbedding` describes an embedding in a closed surface, orientable or not, by an involution on the flags of the graph that exchanges the two flags at each corner. The faces are the classes of flags along the face boundaries. `EulerGenusAtMost A g` says that $`A`$ is isomorphic to a subgraph of a finite connected graph $`B`$ with such an embedding and

```math
\lvert V(B)\rvert-\lvert E(B)\rvert+\lvert F\rvert\ge 2-g .
```

- [MapGraph](../../lean/Conjectures/TreeAlphaFragileIndependenceDegeneracy/MapGraph.lean): `IsMapGraph g G` asks for a bipartite graph of Euler genus at most $`g`$ whose first part is the vertex set of $`G`$ and whose second part is finite, such that two distinct vertices of $`G`$ are adjacent if and only if they have a common neighbor.
- [Separator](../../lean/Conjectures/TreeAlphaFragileIndependenceDegeneracy/Separator.lean): `IsCliqueSeparator` asks for a finite family of pairwise disjoint cliques such that every component of the graph without their union has at most two thirds of all vertices.

Lean uses the flag description of a cellular embedding as its definition. The correspondence with drawings on topological surfaces lies outside this proof.

## Differences from the written proof

- The upper bound in Proposition 3 does not use the auxiliary graph $`F`$. The Lean proof takes a minimal set of vertices in the second part that still gives all adjacencies, and counts faces with weights at their corners.
- Corollary 4 does not use the cited results on layered tree-independence number or the inequality between $`\theta`$ and $`\alpha`$ in its written proof, which is proved separately. The Lean proof constructs a tree-decomposition of the embedded graph whose bags are unions of at most $`2g+3`$ paths of a breadth-first search tree, and combines it with the breadth-first layers.

## Not covered

The formalization leaves out the statements that the written note only quotes from the literature: the bound 3 for 0-map graphs, the counterexample to the converse from subcubic expanders, and the consequences for approximation algorithms.
