# Audit of the distinct-label construction

## Exact question

[The journal paper](https://doi.org/10.37236/7846) by Niranjan Balachandran, Rogers Mathew and Tapas Kumar Mishra asks in [Open Problem 16, p. 10](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v26i2p40/pdf/#page=10) for a uniform linear lower bound on the real rank of the matrices considered here. The sequence is displayed in nondecreasing order and the text explicitly requires $`n`$ distinct reals. The same wording appears in [Open problem 10 of the preprint](https://arxiv.org/pdf/1803.03954v2#page=8). The theorem uses pairwise distinct positive integers. Reordering them by simultaneous permutation of the two axes preserves the diagonal, symmetry, admissibility and rank.

The [2023 paper, p. 2](https://arxiv.org/pdf/2108.10871v3#page=2) permits repetitions. Its Problem 1 asks for the minimum rank for a prescribed list over a field, followed by the uniform real question. The [2024 paper, Problem 1.1](https://arxiv.org/pdf/2401.14015v5#page=2) asks about functions $`f`$ with $`f(a_i,a_i)\ne 0`$. Our example takes $`f(x,y)=x`$. It does not determine the minimum rank for each list, or the rate of growth of the unrestricted minimum. Nor does this settle Conjecture 15 of the journal paper on bisection-closed families.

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

## Independent reading

An independent OpenAI Codex session read the first draft, SHA-256 `88e50841470e0f241d4c51f60c222a33c396d60dae9a10fc36d883e25fdf0014`. It checked the source wording, divisibility, disjointness of the supports from one another and their transposes, distinct products, all three types of entries and the rank estimate including the extension to every large order. It found no mathematical gap. The introduction was clarified to distinguish filling entries from cancellation in the rank calculation. It then read the revised proof, SHA-256 `c32793ae2f7fa0282796272e8c787c74c740067b093245e31c418337acbe7c8e`, checking the published question and both implications of the additional height criterion. That reading also passed. These are internal mathematical readings. There is no external referee report, machine-checked proof or computational assumption.

## Bounded prior-resolution search, 27 December 2026

The two-value upper bounds in [Balachandran and Sankarnarayanan, Theorems 1.2 and 1.3](https://arxiv.org/pdf/2401.14015v5#page=4), and the companion repeated-value result, allow equal labels. Results for [transitive tournaments](https://doi.org/10.1080/03081087.2022.2158168) and [random tournaments](https://doi.org/10.1016/j.laa.2022.11.004) restrict the tournament or give a probabilistic guarantee. [Deng's construction](https://github.com/emerardd/bisection-closed-lean/tree/bd59c0175e73837009782a957714957b51a45605) refutes a proposed precise bound for bisection-closed families. It has a linear number of sets.

I searched the titles, authors and identifiers of the three matrix papers, with combinations of tournament, high rank, minimum rank, distinct reals, symmetric matrices, fractional intersection, bisection-closed families and the two problem numbers. Checks included both repository branches, issues and pull requests, author sites, journal versions, arXiv, MathOverflow, DataCite including Valency, personal GitHub repositories, Omega, Principia, Lee Marshall releases, formal-conjectures, the Justin Sun Prize, Open Math Agents, graph-theory-AI, Mathlib, open-problems-catalog, count-ex-machina, Hexagon, Palomar and the OpenAI manuscript index. I also searched for indexed material on MathDB, conjectures.io, aiXiv, mathdiscoveries.org, Wikipedia, Erdős problem sites and social media. Broad DataCite requests timed out. Narrower title and keyword queries succeeded. No earlier resolution of the distinct-label question was found in this search.
