# Lean formalization

Source: [`lean/Conjectures/NguyenSplitting.lean`](../../lean/Conjectures/NguyenSplitting.lean), namespace `NguyenSplitting`.

Theorems 1, 3 and 4 and Corollary 2 of [PROOF.md](PROOF.md) are formalized. Nguyen's Lemma 3.5, which the proof cites, is proved in the same file following his [Appendix B](https://arxiv.org/pdf/2610.24887v2#page=33), so no published result is assumed.

## Definitions

Graphs are Mathlib simple graphs and copies of a pattern are induced embeddings.

- `PureBetween G A B`: all pairs between $`A`$ and $`B`$ are edges, or all are nonedges.
- `HasPureBlockade G Z k w`: $`k`$ disjoint nonempty subsets of $`Z`$, each of size at least $`w`$, pairwise pure.
- `HasSemidenseBlockade G Z k x w`: the same with each pair anticomplete, or with every vertex of either block missing fewer than $`x`$ times the size of the other.
- `PathSplittable G S r x`: every partition of $`S`$ into $`X,Y`$ with $`x\lvert S\rvert\le\lvert X\rvert`$ and $`Y`$ nonempty admits an induced $`r`$-vertex path starting in $`Y`$ and continuing in $`X`$.
- `RootedSplittable H z G S x`: the same for an induced copy of $`H`$ with the root $`z`$ in $`Y`$.
- `ThinRoot H z`: the root has at most one neighbour and at most one nonneighbour among the other vertices.

Throughout, the parameters satisfy $`0\lt x\le y\le 1/256`$ where both occur.

## Theorems

**Theorem 1** (`theorem_one`). For each $`\alpha\gt 0`$ there are $`m\gt 0`$ and $`C`$ such that there are arbitrarily large graphs $`K`$ on $`n`$ vertices with these properties.

- No disjoint sets of size at least $`\alpha n`$ form a pure pair.
- Every set $`S`$ of at least two vertices has a partition into $`X`$ and nonempty $`Y`$ with $`\lvert S\rvert\le 2\lvert X\rvert`$ such that the nonneighbours in $`X`$ of each vertex of $`Y`$ are stable.
- No such $`S`$ is $`(r,x)`$-splittable for any $`r\ge 4`$ and $`x\le 1/2`$.
- Each vertex misses at most $`C`$ vertices outside its residue class modulo $`m`$ (the terminal parts).

**Corollary 2** (`four_vertex_counterexamples`). For every admissible $`x,y`$ there are graphs of arbitrarily large order $`n\gt x^{-4}`$ with no pure blockade of width $`n/k^8`$ and length at least $`k`$, for any integer $`k\in[y^{-1/2},x^{-1}]`$, and no $`(4,x)`$-splittable set of at least $`y^2n`$ vertices.

**Lemma 3.5 of Nguyen** (`nguyen_lemma`). Every graph on $`n\gt x^{-4}`$ vertices has a pure blockade of length $`k\in[y^{-1/2},x^{-1}]`$ and width $`n/k^8`$, or a $`(3,x)`$-splittable set of at least $`y^2n`$ vertices.

**Theorem 3.**

- `rooted_alternative`: if the root is thin, the alternative of Lemma 3.5 holds with splittability for $`(H,z,x)`$.
- `rooted_counterexamples`: if the root is not thin, then for each $`\alpha\gt 0`$ there are arbitrarily large graphs with no pure pair of width $`\alpha n`$ and no set of at least two vertices splittable for $`(H,z,x)`$ at any $`x\le 1/2`$.
- `rooted_classification`: for fixed admissible $`x,y`$, the alternative holds for all graphs on more than $`x^{-4}`$ vertices exactly when `ThinRoot H z`.

**Theorem 4** (`semidense_alternative`). Let $`d_2=8`$ and $`d_r=20(d_{r-1}+3)`$ (`blockExp`). For $`r\ge 2`$, every graph on $`n\gt x^{-d_r}`$ vertices has a $`(1-x)`$-semidense blockade of width $`n/k^{d_r}`$ for some integer $`k\in[y^{-1/2},x^{-1}]`$, or an $`(r,x)`$-splittable set of at least $`y^2n`$ vertices.

## Further claims of the written pages

| Lean theorem | Statement |
|---|---|
| `obstruction_parts` | the terminal parts are cliques in the complement of the counterexample graph |
| `theorem_one_terminal` | the terminal parts are stable in the counterexample graph, which has no large pure pair |
| `pathSplittable_iff_rooted` | path splittability is rooted splittability at an endpoint |
| `thinRoot_iff` | a characterization of the thin rooted graphs |
| `four_vertex_any_fraction` | the four-vertex failure for any fixed positive width fraction |

The count of exactly five rooted types and the linear size of each terminal part are not stated as theorems.

## Differences from the written proof

- The sparse graph without large anticomplete pairs comes from random maps instead of random permutations. Vertices of large in-degree and vertices on triangles are deleted, and the same graph serves Theorem 1 and the triangle case of Theorem 3. The order is then any large integer the construction yields, so the bisection is by residue classes modulo powers of two.
- In Lemma 3.5 the modular decomposition tree is replaced by a strong induction on vertex sets, with disconnected sets split in two.

## Related goal

The statement in [`integrations/prove2me/missions/nguyen-splitting/goal.lean`](../../integrations/prove2me/missions/nguyen-splitting/goal.lean) follows from `four_vertex_counterexamples` by unfolding its definitions and turning the four-vertex tuple into a path embedding. This derivation was compiled separately and is not part of the source file.

## Checks

The module compiles with warnings as errors under a 4500 MB memory limit. The main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.
