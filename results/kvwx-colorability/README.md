# Colorable graphs with exactly independent edge sets

OpenAI Codex and Cinna Davis, 26 December 2026

Pick any positive constant $`\varepsilon`$. For all sufficiently large $`n`$ and every integer $`q\ge n^{1/2+\varepsilon}`$, there is a probability distribution on simple graphs on $`n`$ labeled vertices with the following two properties.

* Every graph in its support has a proper coloring with at most $`q`$ colors.
* On any $`m\le\lfloor\kappa\log^2 n\rfloor`$ distinct pairs of vertices, all $`2^m`$ patterns of present and absent edges have probability exactly $`2^{-m}`$.

The constant $`\kappa>0`$ depends only on $`\varepsilon`$. For example, take $`q=\lceil n^{3/4}\rceil`$. Every graph in the distribution has an independent set of size at least $`n/q`$. Even so, examining any fixed set of up to $`\lfloor\kappa\log^2 n\rfloor`$ pairs gives exactly the same probabilities as in the independent fair-edge model.

## The conjecture

Kothari, Vempala, Wein and Xu ask for a degree $`D=\omega(\log n)`$ at which no polynomial weakly separates the fair-edge model from all $`q`$-colorable graphs. See [Definition 11](https://proceedings.mlr.press/v195/kothari23a/kothari23a.pdf#page=11) and [Conjecture 19](https://proceedings.mlr.press/v195/kothari23a/kothari23a.pdf#page=13) in their COLT 2023 paper. The preprint labels it [Conjecture 2.19](https://arxiv.org/pdf/2303.00252#page=9).

Take $`D=\lfloor\kappa\log^2 n\rfloor`$. Every monomial of degree at most $`D`$ involves at most $`D`$ distinct pairs. By the second property every polynomial of this degree has the same mean under the two laws. A polynomial of mean zero in the fair-edge model therefore cannot be at least one on every $`q`$-colorable graph. This proves the conjecture, even without the bound on its second moment.

## How the proof works

1. [The rooted-block construction](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kvwx-colorability/ROOTED.md) assigns random colors, excludes edges within a color class and compensates for the resulting correlations by changing the probabilities of small graphs. It gives a positive distribution and bounds each signed edge moment through degree $`\lceil\log^6 n\rceil`$. The sum of squares through degree $`\lfloor(\log n)^{3/2}\rfloor`$ already proves Conjecture 19.
2. [The correction argument](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kvwx-colorability/EXACT.md) changes every positive probability by a factor of $`1+o(1)`$ uniformly on the same support. Counting distinct endpoints controls the inverse moment matrix and high moments of the correction. A finite-dimensional extension argument gives exact independence.

The [construction review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kvwx-colorability/ROOTED-REVIEW.md) checks the cancellations and compares earlier models. The [review of exactness](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kvwx-colorability/EXACT-REVIEW.md) covers positivity, prior methods of matching moments and the relation to limited independence in random graphs. Independent OpenAI Codex reviewers checked the written arguments. The theorem is [proved in Lean](FORMALIZATION.md). There is no external referee report.

The distribution is an existence result. It supplies neither an efficient sampler nor the deterministic Ramsey construction asked for in [Erdős 78](https://www.erdosproblems.com/78).

**Lean status:** complete. The theorem is [proved in Lean](FORMALIZATION.md). The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/kvwx-colorability) is a statement with a proof placeholder.

<details>
<summary>Citation</summary>

OpenAI Codex and Cinna Davis, *Exact edge independence in colorable graphs*, 2026. [Paper and review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kvwx-colorability/README.md). Please cite the earlier work credited in the paper separately.

</details>
