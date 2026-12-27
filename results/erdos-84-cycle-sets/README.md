# How many sets of cycle lengths can a graph have?

Given a finite simple graph, record the lengths of its simple cycles, counting each length just once. Let $`f(n)`$ be the number of distinct records possible on $`n`$ vertices. We prove that for some absolute constant $`\eta\gt0`$ and all sufficiently large $`n`$,

```math
 f(n)\le 2^{\,n-\eta\sqrt n}.
```

This removes the logarithmic loss in [Nenadov's Theorem 1.1](https://arxiv.org/html/2501.09904v2#S1). It also answers the question about a sharp covering estimate in [Section 6](https://arxiv.org/html/2501.09904v2#S6). For Hamiltonian graphs with at least $`n+p`$ edges and $`p\ge(\log_2 n)^9`$, we obtain the optimal exponent up to constants in his Lemma 4.2.

**Scope.** This is partial progress on [Erdős 84](https://www.erdosproblems.com/84). For even $`n\ge4`$ take a path labelled $`1,\ldots,n`$ and connect $`1`$ to any subset of the vertices $`n/2+1,\ldots,n`$. The cycle lengths above $`n/2`$ recover the subset. A cycle using two added edges has length at most $`n/2+1`$, with equality possible only when $`n/2+1`$ itself was chosen. Thus there are at least $`2^{n/2}`$ distinct cycle sets. [Erdős and Faudree](https://doi.org/10.1016/S0012-365X(96)00044-1) asked whether $`f(n)/2^{n/2}`$ tends to infinity. That question remains open. The upper bound here applies to arbitrary graphs, including those outside the [previously analyzed families](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/botsford-cycle-spectra/README.md).

## How the count works

Most of the difficulty lies in graphs with a cycle that misses very few vertices. Think of that cycle as a rim. A small set of chords can force many different cycle lengths. Each forced length reduces the number of possible records by a factor of two, so we can afford to specify the chords if they force enough lengths.

When no such short description forces many lengths, the graph itself has a short description. At a cut through the rim we record the sums and differences of the endpoint positions of the chords crossing that cut. Cycles using three or four chords restrict the combinations of these coordinates. We use those restrictions to store the chords in short lists. Pairing disjoint intervals along the rim controls the total cost of these lists.

1. [The global proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-84-cycle-sets/SQUARE-ROOT.md) gives the counting argument, the decomposition by cuts and the treatment of vertices outside a longest cycle.
2. [The cut lemma](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-84-cycle-sets/CUT.md) proves the local encoding estimate used in the sparse case.
3. [The weighted bound](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-84-cycle-sets/WEIGHT.md) proves the optimal Hamiltonian covering estimate. It uses the disjoint intervals and does not require the short lists.
4. [Sources and review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-84-cycle-sets/SQUARE-ROOT-REVIEW.md) compare the statements and record the independent checks.

**Lean status:** none. Two other project sessions checked the written proofs in full and two more checked the cut lemma. See the [research commit](https://github.com/1337isnot1337/solved-conjectures/commit/2a42697f79f4b92ab562fd0465d8d847b3a28692) and [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/820#issuecomment-8112612767).
