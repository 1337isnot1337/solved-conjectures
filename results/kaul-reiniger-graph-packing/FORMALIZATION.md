# Lean formalization of the Kaul–Reiniger packing results

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3196) with Claude Sonnet 5.6. The entry module is [`KaulReinigerGraphPacking.lean`](../../lean/Conjectures/KaulReinigerGraphPacking.lean); its submodules are in the [KaulReinigerGraphPacking directory](https://github.com/1337isnot1337/solved-conjectures/tree/main/lean/Conjectures/KaulReinigerGraphPacking). All names below are in the namespace `KaulReinigerGraphPacking`. The theorems listed here depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Definitions

Graphs are Mathlib simple graphs on finite vertex types $`\alpha`$ (the vertices of $`H`$) and $`\beta`$ (the vertices of $`G`$), with the hypothesis that the two types have the same number of elements.

- `Packs G H`: there is a bijection $`\alpha\simeq\beta`$ taking every edge of $`H`$ to a non-edge of $`G`$.
- `topSum J k`: the largest sum of the degrees of at most $`k`$ vertices of $`J`$. This is $`S_k(J)`$.
- `IsDegenerate H d`: every nonempty vertex set has a vertex with at most $`d`$ neighbours inside it. `degeneracy H` is the least such $`d`$.
- `leafExcess H`: the sum over all vertices of $`d_H(z)-2`$, truncated at zero. This is $`\ell^*(H)`$.
- `IsCliqueUnion G b`: every degree is $`b`$ and adjacency is transitive on distinct vertices, so $`G`$ is a disjoint union of cliques of order $`b+1`$.
- `TriangleForest H`: a star with $`n-3`$ leaves together with a disjoint edge, possibly with one further edge from a star leaf to an end of that edge.
- `MatchingException`, `StarException`, `MatchingSideException`, `ForestSideException`: the exceptional families of the two classification theorems, defined in [`Forest.lean`](../../lean/Conjectures/KaulReinigerGraphPacking/Forest.lean) and [`Degree.lean`](../../lean/Conjectures/KaulReinigerGraphPacking/Degree.lean).

## Degree sums (DEGREE and FOREST notes)

Source: [`Basic.lean`](../../lean/Conjectures/KaulReinigerGraphPacking/Basic.lean), [`Forest.lean`](../../lean/Conjectures/KaulReinigerGraphPacking/Forest.lean), [`ForestClass.lean`](../../lean/Conjectures/KaulReinigerGraphPacking/ForestClass.lean) and [`Degree.lean`](../../lean/Conjectures/KaulReinigerGraphPacking/Degree.lean). Here $`b=\Delta(G)`$.

- `packs_of_topSum_lt`: the degree-sum theorem of Kaul and Reiniger. A $`d`$-degenerate $`H`$ packs with $`G`$ if $`S_b(H)+S_d(G)\lt n`$. It is proved here, not assumed.
- `degree_sum_classification`: if $`H`$ is $`d`$-degenerate and $`S_b(H)+S_d(G)\le n`$, then the graphs do not pack if and only if `MatchingSideException G H d` or `ForestSideException G H d`.
- `degree_sum_equality`: in those families $`S_b(H)+S_d(G)=n`$.
- `packs_of_topSum_le`: if $`b,d\ge2`$ and $`S_b(H)+S_d(G)\le n`$, the graphs pack.
- `forest_classification`: for a forest $`H`$ on $`n\gt0`$ vertices with $`S_b(H)+b\le n`$, the graphs do not pack if and only if `MatchingException G H` or `StarException G H`.
- `exception_topSum`: in these two families $`S_b(H)+b=n`$.

## Excess leaves (LEAF note)

Source: [`LeafPack.lean`](../../lean/Conjectures/KaulReinigerGraphPacking/LeafPack.lean) and [`LeafMain.lean`](../../lean/Conjectures/KaulReinigerGraphPacking/LeafMain.lean).

**Lean excerpt**

```lean
theorem leaf_bound_classification (G : SimpleGraph β) (H : SimpleGraph α)
    (hcard : Fintype.card α = Fintype.card β) (hH : H.IsAcyclic)
    (hodd : Odd (Fintype.card α) ∨ 2 ≤ G.maxDegree)
    (h : 3 * G.maxDegree + leafExcess H = Fintype.card α + 1) :
    ¬ Packs G H ↔
      IsCliqueUnion G 2 ∧ 6 ≤ Fintype.card α ∧ TriangleForest H
```

- `three_dvd_card`: a graph satisfying `IsCliqueUnion G 2` has order divisible by three, so the exceptions have $`G=kK_3`$ with $`k\ge2`$.
- `TriangleForest.leafExcess_add_five`: both exceptional forests on $`n\ge6`$ vertices have $`\ell^*(H)=n-5`$.
- `packs_of_leaf_bound`: if $`b\ge2`$ and $`3b+\ell^*(H)\le n`$, a forest $`H`$ packs with $`G`$.
- `exists_leaf_bound_sharp`: for every $`k\ge2`$ there is an exceptional pair on $`3k`$ vertices.

The Lean proof does not use Theorem 4 of Kaul and Reiniger or Dirac's theorem. It treats every $`b\ge2`$ under $`3b+\ell^*(H)\le n+1`$ directly, and checks that restoring deleted edges keeps the forest exceptional.

## Truncated degree sums (TRUNCATION note)

Sources: [`Truncation.lean`](../../lean/Conjectures/KaulReinigerGraphPacking/Truncation.lean), [`Criterion.lean`](../../lean/Conjectures/KaulReinigerGraphPacking/Criterion.lean) and [`Connected.lean`](../../lean/Conjectures/KaulReinigerGraphPacking/Connected.lean). Write $`d`$ for the degeneracy of $`H`$.

- `exists_testSufficient_iff`: for $`1\le r(b)\le b`$, some positive constants make the test with $`r(b)`$ terms sufficient if and only if $`r(b)/b`$ is bounded below on $`b\ge2`$. `TestSufficient` quantifies over pairs of graphs on a common vertex type in `Type`.
- `connected_counterexample` (for every $`k\ge3`$), `connected_ratios_tendsto_zero` and `not_testSufficient_log`: the connected examples and the failure of the logarithmic test for every base greater than one.
- `extends_of_short_sums`: the extension theorem, with $`S_{\lceil\log b\rceil}(H)\le n/128`$ and $`S_d(G)\le n/128`$.
- `packs_of_short_sums`, `packs_of_short_sums_sq`, `second_condition_of_degree_product`: the corollary and its two special conditions.
- `cliques_not_packs`, `degeneracyOn_bigSet_cliques`, `tendsto_o_cliques`: the disjoint-clique family and the statement that adding $`u(d\tau)=o(n)`$ to the hypotheses does not exclude it.
- `cliques_all_small`: on the same non-packing pairs, both short degree sums divided by $`n`$ tend to zero, as does $`u(d\tau)/n`$.

## Instances and sharpness

Source: [`Instances.lean`](../../lean/Conjectures/KaulReinigerGraphPacking/Instances.lean).

The following examples are the witnesses used in the proofs. The theorem statements give existence and the indicated properties.

- `exists_starException` proves that for every $`b\ge1`$ and $`k\ge2`$ there is a non-packing star exception of order $`k(b+1)`$ with equality in the forest bound. The proof takes $`G=kK_{b+1}`$. The statement does not prescribe the maximum degree of $`G`$.
- `exists_matchingException_clique` proves existence of a non-packing matching exception at order $`2b`$ for each $`b\ge1`$. The proof uses the clique alternative. For odd $`b`$, `exists_matchingException_bipartite` explicitly requires a balanced bipartite graph.
- `join_matchingSide` gives a non-packing matching-side exception of order $`2m`$ for $`1\le d\le m`$, with degeneracy $`d`$, maximum degree $`2m-d`$ on the degeneracy side and equality in the degree-sum bound. The proof joins a $`d`$-clique to $`2m-2d+1`$ independent vertices and adds $`d-1`$ isolated vertices.
- For odd $`d\le m`$, `exists_matchingSide_bipartite` gives a non-packing matching-side exception of order $`2m`$ with a $`d`$-degenerate graph. The proof uses the complete bipartite alternative. The conclusion leaves the choice of alternative open.

## Not covered

The finite checks in `check.py`, the review notes and the statements about the literature are not formalized. The results do not settle the Bollobás–Eldridge–Catlin conjecture.
