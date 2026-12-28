# Lean formalization of the disproof of Achour's saturation conjecture

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3388) with Claude Sonnet 5.6.

The target is Conjecture 1 in Achour's note ([DOI 10.5281/zenodo.21801900](https://doi.org/10.5281/zenodo.21801900)): every connected graph $`G`$ with at least two vertices and maximum degree $`\Delta`$ satisfies $`s(G)\le\lceil\Delta\, i(G)/2\rceil`$. Lean proves that this is false, and formalizes Theorems 1 to 3, the lobe lemma and the bounds on $`c_\Delta`$ from the [written proof](PROOF.md).

[Lean source](../../lean/Conjectures/AchourSaturation.lean). All names below are in the namespace `AchourSaturation`.

## Definitions

Graphs are Mathlib's `SimpleGraph` on a finite vertex type, and `maxDegree` is Mathlib's.

- `IsMaximalMatching M`: the subgraph `M` is maximal, in the subgraph order, among the subgraphs satisfying Mathlib's `IsMatching`.
- `satNum G` is $`s(G)`$, the least number of edges of a maximal matching.
- `indDomNum G` is $`i(G)`$, the least size of an independent dominating set. `isIndepDominating_iff_maximal` shows that these sets are the maximal independent sets.
- `AchourBound G` is the inequality $`s(G)\le\lceil\Delta(G)\,i(G)/2\rceil`$, with the ceiling taken in the rationals.
- `lobeGraph d` is the graph $`G_d`$ of the written proof, and `chain N d` is the row of $`N`$ linked copies.
- `cDelta Δ` is the infimum of the real constants $`c`$ for which some $`C`$ gives $`s(G)\le c\,i(G)+C`$ for all connected graphs of maximum degree $`\Delta`$ (graphs on vertex types in `Type`).

## Theorems

- `achour_conjecture_false`: it is not true that every connected graph with at least two vertices satisfies the bound.
- `theorem_one`: for every $`\Delta\ge3`$ there is a connected graph of maximum degree $`\Delta`$ on $`(\Delta+1)(2\Delta+1)`$ vertices with $`i=2\Delta+1`$, $`s=\Delta(\Delta+1)=\lceil\Delta i/2\rceil+\lfloor\Delta/2\rfloor`$, which violates the bound. `example_twenty_eight` is the case $`\Delta=3`$: 28 vertices, $`i=7`$, $`s=12`$, bound 11.
- `theorem_two`: for every $`\Delta\ge3`$ and $`N\ge1`$ there is a connected graph of maximum degree $`\Delta`$ with $`i=N(2\Delta+1)`$ and $`s\ge\lceil\Delta i/2\rceil+(N+1)/2`$.
- `theorem_three`: the bound holds for every connected graph of maximum degree 1 or 2.
- `achour_dichotomy`: for $`\Delta\ge1`$, the bound holds for all connected graphs of maximum degree $`\Delta`$ exactly when $`\Delta\le2`$.
- `isMaximalMatching_iff`: a matching is maximal exactly when every edge of the graph has a matched end.
- `lobe_lemma`: for $`d\ge3`$ and a maximal matching of $`G_d`$, a lobe has exactly one unmatched vertex if the edge $`vw`$ to it is not in the matching, and at most two if it is.
- `satNum_lobeGraph`, `indDomNum_chain`, `le_satNum_chain`: $`s(G_d)=d(d+1)`$, $`i=N(2d+1)`$ for the chain, and $`s\ge Nd(d+1)-(N-1)`$ for the chain, all for $`d\ge3`$ (the last for $`N\ge1`$).
- `exists_path_or_cycle_enum`: a connected graph of maximum degree at most two is a path or a cycle.
- `pathGraph_values`: for $`n\ge2`$, $`i(P_n)=\lceil n/3\rceil`$ and $`s(P_n)=\lceil(n-1)/3\rceil`$. `cycleGraph_values`: for $`n\ge3`$, $`i(C_n)=s(C_n)=\lceil n/3\rceil`$.
- `two_mul_satNum_le`: $`2s(G)\le(\Delta(G)+1)\,i(G)`$ for every finite graph.
- `cDelta_bounds`: for $`\Delta\ge3`$, $`\Delta/2\lt(\Delta^2+\Delta-1)/(2\Delta+1)\le c_\Delta\le(\Delta+1)/2`$.
- `two_disjoint_edges`: some graph on four vertices with $`\Delta=1`$ and $`s=i=2`$ (two disjoint edges, in the proof) violates the bound, so connectedness cannot be dropped.
- `degrees_lobeGraph`, `closedNbhd_partition`, `le_ncard_of_dominating`: the degrees in $`G_d`$, the partition by closed neighbourhoods and the lower bound for every dominating set.
- `chain_excess`: the excess of at least $`N(\Delta/2-1)+1/2`$ from the written proof of Theorem 2.
- `values_of_maxDegree_one`: $`s=i=1`$ for connected graphs of maximum degree one.
- `satNum_eq_indDomNum_lineGraph`: $`s(G)=i(L(G))`$.

**Lean excerpt**

```lean
theorem achour_conjecture_false :
    ¬ ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → 2 ≤ Fintype.card V → AchourBound G
```

## Differences from the written proof

The mathematical content is the same, with two changes of route. The path and cycle values are proved from explicit matchings and dominating sets and from edge counting, without passing through line graphs. In the proof of the chain bound, the at most $`2(N-1)`$ link endpoints are counted directly, without naming the number of links in the matching.

The program `verify.py` is not ported: the general theorems cover the values for $`G_3`$, $`G_4`$ and $`G_5`$, while its other exact values and random checks are not reproduced, and nothing above depends on them. The 176-vertex first example mentioned on the review page is not formalized. Regular graphs, the smallest possible counterexample and the exact value of $`c_\Delta`$ are not settled by the written proof or by Lean.
