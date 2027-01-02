# How many sets of cycle lengths can a graph have?

Given a finite simple graph, record the lengths of its simple cycles, counting each length just once. How many different records can graphs on $`n`$ vertices produce? Denote this number by $`f(n)`$. We prove that for all sufficiently large $`n`$,

```math
 f(n)\le 2^{\,n-n^{0.5969}}.
```

In fact $`0.5969`$ can be replaced by any fixed $`\theta\lt 1/\alpha=0.596968\ldots`$, where $`\alpha`$ is the root of $`x^3-4x+2=0`$ in $`(1,2)`$. The proof gives a power gain over the earlier saving of order $`\sqrt n`$ in the exponent. Both bounds apply to all simple graphs.

**Scope.** This is partial progress on [Erdős 84](https://www.erdosproblems.com/84). For even $`n\ge4`$ take a path labelled $`1,\ldots,n`$ and connect $`1`$ to any subset of the vertices $`n/2+1,\ldots,n`$. The cycle lengths above $`n/2`$ recover the subset. A cycle using two added edges has length at most $`n/2+1`$, with equality possible only when $`n/2+1`$ itself was chosen. Thus there are at least $`2^{n/2}`$ distinct cycle sets. [Erdős and Faudree](https://doi.org/10.1016/S0012-365X(96)00044-1) asked whether $`f(n)/2^{n/2}`$ tends to infinity. That question remains open. The upper bound here applies to arbitrary graphs, including those outside the [previously analyzed families](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/botsford-cycle-spectra/README.md).

**Finite count.** [Zachary Roth’s September archive](https://zenodo.org/records/22308104) reports $`f(11)=247`$ and supplies witnesses for all 247 sets. The two classifiers share the graph generator. The asymptotic estimate here does not use that enumeration.

## Why isolated lengths matter

Think of a long cycle as a rim. If a few additional edges already force many cycle lengths, we can describe those edges and save one bit for each length they force. The previous argument encoded the full graph when this test failed. For the stronger bound it is enough to retain a much smaller graph that detects some of the cycle lengths.

Consider a binary record with a one followed by a short run of zeros. It describes a cycle length with a gap immediately above it. In the absence of short descriptions forcing many bits, the edges off the rim touch relatively few vertices. We can discard most of these edges while keeping the isolated lengths, except for lengths admitting many independent ways to shorten a cycle. A projection theorem of Katz and Tao bounds the number of these exceptions. With the smaller graph and the exceptional lengths specified, many disjoint blocks of bits each lose at least one possible pattern.

1. [The power bound](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-84-cycle-sets/POWER.md) states the theorem, counts the exceptions and completes the proof by counting binary strings.
2. [Vertices incident with extra edges](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-84-cycle-sets/ENDPOINTS.md) uses cycles built from a few links across a cut to bound the number of such vertices.
3. [Keeping isolated lengths with few edges](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-84-cycle-sets/THINNING.md) proves the edge-deletion step and the existence of independent shortenings.
4. [Sources and review of the power bound](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-84-cycle-sets/POWER-REVIEW.md) records the inputs, comparison and independent checks.

## The earlier argument and the sharp covering estimate

The [square-root bound](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-84-cycle-sets/SQUARE-ROOT.md) and [cut lemma](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-84-cycle-sets/CUT.md) remove the logarithmic loss in [Nenadov's Theorem 1.1](https://arxiv.org/html/2501.09904v2#S1). They supply the certificate and interval arguments used in the stronger proof. The [weighted estimate](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-84-cycle-sets/WEIGHT.md) answers the question about the exponent in Lemma 4.2 posed in [Section 6](https://arxiv.org/html/2501.09904v2#S6). For Hamiltonian graphs with at least $`n+p`$ edges and $`p\ge(\log_2 n)^9`$, that covering exponent is optimal up to absolute constants. The [source comparison and written checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-84-cycle-sets/SQUARE-ROOT-REVIEW.md) give the details.

**Verification.** These are written proofs. Two other project sessions reviewed each new argument.

**Lean status:** full. The [Lean formalization](FORMALIZATION.md) proves all theorems and named lemmas of these notes, including the cited projection theorem of Katz and Tao for rational slopes.

The [earlier research record](https://github.com/1337isnot1337/solved-conjectures/commit/2a42697f79f4b92ab562fd0465d8d847b3a28692) and [new research record](https://github.com/1337isnot1337/solved-conjectures/commit/975cf36eae814e0ccd8e23d4eee3490abbdd678f) are linked from [the tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/820).
