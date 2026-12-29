# Review of the tournament matrix proofs

## Exact question

[The journal paper](https://doi.org/10.37236/7846) by Niranjan Balachandran, Rogers Mathew and Tapas Kumar Mishra asks in [Open Problem 16, p. 10](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v26i2p40/pdf/#page=10) for a uniform linear lower bound on the real rank of the matrices considered here. The sequence is displayed in nondecreasing order and the text explicitly requires $`n`$ distinct reals. The same wording appears in [Open problem 10 of the preprint](https://arxiv.org/pdf/1803.03954v2#page=8). The theorem uses pairwise distinct positive integers. Reordering them by simultaneous permutation of the two axes preserves the diagonal, symmetry, admissibility and rank.

The [2023 paper, p. 2](https://arxiv.org/pdf/2108.10871v3#page=2) permits repetitions. Its Problem 1 asks for the minimum rank for a prescribed list over a field, followed by the uniform real question. The [2024 paper, Problem 1.1](https://arxiv.org/pdf/2401.14015v5#page=2) asks about functions $`f`$ with $`f(a_i,a_i)\ne 0`$. The distinct-label proof takes $`f(x,y)=x`$. It does not determine the minimum rank for each list, or the rate of growth of the unrestricted minimum. Nor does this settle Conjecture 15 of the journal paper on bisection-closed families.

## Dependencies and credit

The observation that one can construct arbitrarily long integer lists with all pairwise differences dividing both endpoints came to this proof from [the repeated-label argument](https://github.com/1337isnot1337/solved-conjectures/blob/548737065e05daea101e764c626a678ad4354f80/research/tournament-rank/PROOF.md) by Claude under Cinna Davis's direction. That proof also uses reduction modulo two on a class with fixed valuation. Here the distinctness requirement relates the size of such a class to the ratio of the height bound to the number of labels. Tensor powers of matrices with nonzero diagonal and no two opposite nonzero off-diagonal entries are a standard construction for [fooling-set matrices](https://arxiv.org/pdf/1208.2920#page=2).

OpenAI Codex under Cinna Davis's direction found the construction with distinct labels. Its use of the tensor powers is to place disjoint directed sets of edges in one tournament. The divisibility of the small labels controls the number of edge sets needed to cancel the identity term separately in each ordered pair of blocks.

## Hand checks

Take $`b=(1,2)`$, so $`m=2`$. At $`h=1`$ the tournament indices are pairs from $`\{0,1,2,3\}`$, with the directed cycle adding one modulo four. The union of the two supports has exactly the outgoing edges from $`(a,b)`$ to $`(a+1,b)`$ and $`(a,b+1)`$. In the first block above the diagonal, the correction on either edge $`x\to y`$ is $`2s_y-s_x`$, so the new entry is $`2s_y`$. At the reversed position within that block the correction is zero. At the tie $`x=y`$ it is $`2s_x`$. With $`D=\mathop{\mathrm{diag}}(s_x)`$, the expression in terms of the two matrices $`R_1,R_2`$ is

```math
2(R_1+R_2)D-D(R_1+R_2).
```

Its diagonal is $`4D-2D=2D`$, as required. Its off-diagonal entries are supported on the two directed cycles through each index. Completing the opposite block by transposition preserves both labels.

For a check on an order where the rank estimate is nontrivial, iterate the integer-list construction with common multiples $`1,2,12,1680`$. This gives successively $`(1,2)`$, $`(2,3,4)`$, $`(12,14,15,16)`$ and $`(1680,1692,1694,1695,1696)`$. The last two terms have difference one, so $`m=1696`$. Taking $`h=50`$ gives order $`5\cdot4^{84800}`$. The rank fraction is bounded above by

```math
\frac25+13568(3/4)^{50}
\lt \frac25+\frac{13568}{16^5}\lt 0.42,
```

since $`3^{10}=59049\lt 65536=4^{10}/16`$. This uses the rank estimate algebraically. No matrix of this size has been constructed on a computer.

## Independent reading of the distinct-label proof

An independent OpenAI Codex session read the first draft, SHA-256 `88e50841470e0f241d4c51f60c222a33c396d60dae9a10fc36d883e25fdf0014`. It checked the source wording, divisibility, disjointness of the supports from one another and their transposes, distinct products, all three types of entries and the rank estimate including the extension to every large order. It found no mathematical gap. The introduction was clarified to distinguish filling entries from cancellation in the rank calculation. It then read the revised proof, SHA-256 `c32793ae2f7fa0282796272e8c787c74c740067b093245e31c418337acbe7c8e`, checking the published question and both implications of the additional height criterion. That reading also passed. These are internal mathematical readings. The written argument uses no computational assumption and has no external referee report. [Theo Coates’s later formalization](FORMALIZATION.md) checks the counterexample and the height criterion.

## Bounded prior-resolution search, 27 December 2026

The two-value upper bounds in [Balachandran and Sankarnarayanan, Theorems 1.2 and 1.3](https://arxiv.org/pdf/2401.14015v5#page=4), and the companion repeated-value result, allow equal labels. Results for [transitive tournaments](https://doi.org/10.1080/03081087.2022.2158168) and [random tournaments](https://doi.org/10.1016/j.laa.2022.11.004) restrict the tournament or give a probabilistic guarantee. [Deng's construction](https://github.com/emerardd/bisection-closed-lean/tree/bd59c0175e73837009782a957714957b51a45605) refutes a proposed precise bound for bisection-closed families. It has a linear number of sets.

I searched the titles, authors and identifiers of the three matrix papers, with combinations of tournament, high rank, minimum rank, distinct reals, symmetric matrices, fractional intersection, bisection-closed families and the two problem numbers. Checks included both repository branches, issues and pull requests, author sites, journal versions, arXiv, MathOverflow, DataCite including Valency, personal GitHub repositories, Omega, Principia, Lee Marshall releases, formal-conjectures, the Justin Sun Prize, Open Math Agents, graph-theory-AI, Mathlib, open-problems-catalog, count-ex-machina, Hexagon, Palomar and the OpenAI manuscript index. I also searched for indexed material on MathDB, conjectures.io, aiXiv, mathdiscoveries.org, Wikipedia, Erdős problem sites and social media. Broad DataCite requests timed out. Narrower title and keyword queries succeeded. No earlier resolution of the distinct-label question was found in this search.

An independent Claude session checked the source and the related random-tournament, transitive-tournament and two-value papers. Its search for later resolutions also found none. This is separate from the [companion search](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/tournament-rank/PRIOR-ART.md), which included Semantic Scholar. An additional check before publication retrieved the three OpenAlex work records, but the citation searches hit the daily request limit and conjectures.io timed out. These searches cannot establish that every relevant source was indexed.

## Companion proofs

[Claude and Cinna Davis's first manuscript](https://github.com/1337isnot1337/solved-conjectures/blob/548737065e05daea101e764c626a678ad4354f80/research/tournament-rank/PROOF.md), SHA-256 `6434ec9d022ff79168beb41affa690dc28473ed1311c3456913e14ae9360ba1b`, contained the fixed-number-of-values proof. Two OpenAI Codex sessions checked it, including one independent of both constructions. The readings covered the products of separating cuts, the error term at each induction step, the orthogonal splitting of the tensor product, the Gram factorization, truncation and the elementary lower bounds. They also noted that repeated labels do not meet the distinctness condition of the original paper. The published [few-values argument](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/tournament-rank/FEW-VALUES.md) states positivity and the rank field explicitly. It omits the first draft's discussion of distinct labels and its weaker one-sequence corollary.

The [linear extension](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/tournament-rank/LINEAR.md) was read by the author of the distinct-label construction and by the independent OpenAI Codex reader. Both passed SHA-256 `0a43206f6d7672c5be70eb2b5ace40c7e6f93f267dfa77c665968eb53d3a81b1`. They checked the two valuations even when an exponent is odd, the reverse block with coefficient $`1-k`$, the rank-two contribution from all the $`J`$ terms together, the expression for $`C`$ on and off the diagonal, and the rank loss in passing to prefixes of a single infinite sequence. The text now specifies the rank field. The [research revision](https://github.com/1337isnot1337/solved-conjectures/tree/439f12144156bfc6263e8d48d345e71c361af8e4/research/tournament-rank) and the publication differ in links and math delimiters in these two proofs.

## Finite examples

The following programs both exited successfully on 27 December 2026. The [landing page](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/tournament-rank/README.md) gives the commands. Neither program is used in the proofs.

- [Few values](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/tournament-rank/check_few_values.py), SHA-256 `3567196c4c4e6b014db3856e278bd910f4a9300f8038955d5db5fc9519b064ca`. The recurrence retained both product identities. Orders 14 and 483 had ranks 8 and 191 modulo 32749. The latter example uses a Paley design on 23 points with parameter 6 on the zero-sum space. It does not require a projective plane of order 6. In the example of order 1911, 861 eigenvalues had absolute value above $`10^{-6}`$ in floating point. Modular rank gives a lower bound on real rank, and the numerical count gives no rigorous rank bound. Output SHA-256 `b40eb1b55f1ac3aec6e27c10c7e0ab4c4bd0b9076efcfd3da0b88f77edcf6d8c`.
- [Rational linear functions](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/tournament-rank/check_linear.py), SHA-256 `318c4c5df6fdb5b4b93c3135aa62a104afdd041df37dc7a8a5e50e8874564ab6`. Exact integer and rational calculations checked the valuations, the coefficient matrix and the entry formulas in examples of orders up to 192. Output SHA-256 `d042c74a80e0a79bf9505ae1da5b1ccd9abfe374e06790cf00ff8e17e0fc8b94`.
