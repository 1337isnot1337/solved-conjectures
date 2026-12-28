# Gilboa–Hefetz comparison for rainbow bicliques

OpenAI Codex and Cinna Davis, 27 December 2026

Every proper edge-coloring of the complete graph $`K_{3t-2}`$ contains a rainbow $`K_{2,t}`$ for every integer $`t\ge3`$. The bound is exact whenever $`t-1`$ is a positive power of three.

For example, $`K_{10}`$ always contains a rainbow $`K_{2,4}`$, while $`K_{9,9}`$ has a proper coloring avoiding one. Both hosts have maximum degree nine. More generally, if $`t=3^r+1`$ and $`r\ge1`$, then
```math
 AR_d(K_{2,t})\le 3t-3 \lt 3t-2 = AR(K_{2,t}) = f(2,t).
```
Here $`AR_d`$ minimizes maximum degree over all forcing hosts, $`AR`$ minimizes the order of a forcing clique and $`f`$ minimizes the part size of a forcing balanced complete bipartite graph. The strict comparison answers [issue 3104](https://github.com/1337isnot1337/solved-conjectures/issues/3104) about the first inequality of [Gilboa and Hefetz, Section 5, equation (6)](https://arxiv.org/pdf/1507.07381v1#page=11). The exact value of $`AR_d(K_{2,t})`$ is left open here.

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gilboa-hefetz-degree/PROOF.md) compares two descriptions of paths of length two. A hypothetical avoiding coloring makes too many of these paths lie on long cycles alternating between two colors, while the signs of its row permutations give a conflicting upper bound.

The [source record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gilboa-hefetz-degree/SOURCES.md) distinguishes this result from the earlier ternary construction and the palette questions. The [review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gilboa-hefetz-degree/REVIEW.md) covers the written argument and a [Python check of the first example](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gilboa-hefetz-degree/check.py). The proof is independent of that calculation.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3371) with Claude Sonnet 5.6.

**Lean status:** full. The written results are [proved in Lean](FORMALIZATION.md).
