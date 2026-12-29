# Perfect difference sets with small endpoints

Research for [issue #1422](https://github.com/1337isnot1337/solved-conjectures/issues/1422) on [Erdős #1194](https://www.erdosproblems.com/1194). For a set of positive integers in which each positive integer $`n`$ occurs as a difference in precisely one way, write $`n=a_n-b_n`$. [Erdős (1980), p. 100, equation (11)](https://users.renyi.hu/~p_erdos/1980-03.pdf#page=12) asks how fast $`a_n/n`$ must grow. The subscript specifies a difference. The larger endpoint need not be the $`n`$th member of the set.

**Earlier endpoint claim.** [Adam Henriksson, Theorem 1](https://zenodo.org/records/24988481/files/Erdos-1194-power-saving.pdf#page=1) reports $`a_n=O(n^{2.997})`$ for every positive difference in a single set. The [8 December deposit](https://zenodo.org/records/24988481) predates the project’s 11 December work. Its exponent is stronger. The draft requests further review. Here the endpoint proof is formalized, and the separate counting argument describes this particular set at every large height.

**Lower bounds across a range of differences.** [Yi Yu’s 1 December Theorem 1](https://zenodo.org/records/24717379/files/ext_erdosproblems_1194_erdos_1194_sc.pdf#page=1) gives a quantitative obstruction for every perfect difference set. For each sufficiently large $`N`$, some $`t\in[\sqrt N,N]`$ has more than $`10^{-3}t/\log(2t)`$ differences $`n\le t`$ with $`a_n\gt10^{-6}n^2/\log(2n)`$. This counts differences with large endpoints. The construction below controls the endpoint for every difference in one set.

In a [second 1 December paper](https://zenodo.org/records/24731915/files/ext_erdosproblems_1194_erdos_1194_sc_ext1.pdf#page=1), Yu’s Theorem 1 improves the endpoint threshold to $`n^2/(2\log(2n))`$ and locates the same lower count in $`t/2<n\le t`$ at some scale $`t\in[\lceil b\sqrt{N\log N}\rceil,N]`$. Here $b$ is independent of the set.

**Finite prefixes.** With least element one, optimize separately for each $`N`$. [Bitmatico’s December report](https://zenodo.org/records/25547491/files/paper.md) tabulates the minimum of $`\max_{d\le N}a_d`$ through $`N=90`$ and the minimum of $`\max_{d\le N}a_d/d`$ through $`N=65`$. The first is one plus the minimum length of a Golomb ruler measuring every distance through $`N`$. The report attributes the work to Claude agents. We did not rerun those computations. The theorem below gives one set for all differences.

**Partial theorem.** There is a single perfect difference set with

```math
a_n\ll n^{2.9999}
```

for every positive integer $`n`$. The project’s saving relative to the cubic bound is $`1/10000`$. The set has $`A(x)\asymp x^{1/2.9999}`$ elements up to $`x`$, and the largest endpoint needed for differences up to $`N`$ has order $`N^{2.9999}`$. This [answers the subsidiary R1 existence question](density.md). The optimal endpoint exponent in the original problem is still between two and $`2.9999`$. The finer [monotone growth envelopes](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1194.lean) remain open.

The result has a written proof. It has had a direct mathematical audit without independent review.

**Lean status:** partial. [`Erdos1194PerfectDifferences.lean`](../../lean/Conjectures/Erdos1194PerfectDifferences.lean) and its submodules prove the endpoint bound displayed above, with only the standard axioms and no assumed theorem. Finite counting replaces the random choices of the written proof. The [counting function](density.md) is not formalized. See the [formalization scope](FORMALIZATION.md).

[Audit and finite checks](audit.md) · [Checker](check.py)

## Proof

1. [Construction and proof](proof.md) reduces the theorem to a primary family of pairs and gives the placement of all replacements.
2. [Field tests](codes.md) protect differences from pairs of nearby levels, changing one of three tests at a time.
3. [Counting](counts.md) uses independent isomorphisms on the fields, together with bounds on exceptional projections, to discard a small fraction of labels. A separate estimate controls short differences contributed by **all future levels**. This is what allows the discarded labels to be represented without a cascade of further deletions.

The [preliminary lemma](nearby.md) illustrates the staggered tests with simpler coordinate projections. It has its own constants and is not required for the proof above.

## Source check, 11 December 2026

- The [lower-bound project](https://github.com/lechmazur/erdos_1194) forces $`a_n\gg n^2/\log n`$ infinitely often. See also the [discussion](https://www.erdosproblems.com/forum/thread/1194) for the earlier bounds and the direction of the summability condition.
- The construction of [Schulze and collaborators](https://github.com/schulzee/erdos1194-upper-bound), also [registered in Palomar](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-29-000073), gives $`O(n^3/\log n)`$ for every $`n\ge2`$. This answers [Cilleruelo and Nathanson, Problem 1](https://arxiv.org/pdf/math/0609244#page=9) on the smaller endpoint. Their question asks only for little-oh of the cubic bound. The [notes on the exponent gap](https://github.com/schulzee/erdos1194-upper-bound/blob/main/notes/exponent-gap.md) include the quadratic checkpoint result, the construction using discrete logarithms in Section 6 and the difficulties with deletion and repair in Section 8. The argument here uses signed digits and overlapping quadratic maps instead.
- The counting function of a dense set with prescribed differences and the positions of the endpoints for small differences are separate questions. See [Cilleruelo and Nathanson](https://arxiv.org/abs/math/0609244), [the 2026 paper on prescribed multiplicities](https://arxiv.org/abs/2610.27786), and the [computational work on greedy sets](https://github.com/memoatwit/erdos_1194). A cyclic perfect difference set has a different ambient group.
- Screening included the original and later papers, Semantic Scholar citation lists for the 1980 survey and the 2008 paper, arXiv, the problem, discussion and claims pages, aiXiv and Erdős Problem a Day, DataCite including repository deposits, Hexagon and Palomar, formal-conjectures and its pull requests, Mathlib, personal proof repositories, Omega, Principia, Lee Marshall, open-math-agents, Justin Sun Prize, mathdiscoveries, the OpenAI math and graph project catalogues, and both local project branches and GitHub issues and PRs. This search missed the 8 December paper cited above. OpenAlex rate limits, unavailable author links, restrictions on social and Wikipedia access and incomplete catalogue indexing limit the search. Missing hits cannot establish priority.
