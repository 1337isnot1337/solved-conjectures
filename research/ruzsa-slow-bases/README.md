# Stable representation counts below the logarithm

[Research issue #1559](https://github.com/1337isnot1337/solved-conjectures/issues/1559) · **Written candidate awaiting audit.** The estimates have been assembled but have not completed mathematical review. There is no independent review or Lean formalization.

For $`A\subseteq\mathbb N`$ let $`r_A(n)`$ count ordered pairs of positive integers in $`A`$ with sum $`n`$, including the diagonal. [Ruzsa (1989), printed pp. 77–78, (2.13) and Problem 2.8](https://www.imo.universite-paris-saclay.fr/media/filer_public/9e/65/9e659f35-dad7-4d8c-9e10-ab5b06125011/groupe-de-travail-en-theorie-analytique-et-elementaire-des-nombres_1987-1988.pdf#page=76) asks whether two-sided stability is possible at a smaller order of magnitude than the logarithm. He gives the logarithm divided by its iterated logarithm as a specific scale and suggests a negative answer.

The candidate proof gives **one set** satisfying

```math
r_A(n)\asymp\frac{\log n}{(\log\log n)^{1/100}}
```

at every sufficiently large integer. The [parameter extension](rates.md) would allow **any fixed exponent strictly between zero and one half**, with the set allowed to depend on the exponent. Either result would give stability at a strictly smaller order. It would leave [the particular rate with exponent one](https://github.com/1337isnot1337/solved-conjectures/issues/1533), the [positive logarithmic limit](https://github.com/1337isnot1337/solved-conjectures/issues/1382) and the [Erdős–Turán conjecture](https://github.com/1337isnot1337/solved-conjectures/issues/379) open.

## Argument

1. [Construction](setup.md), [finite-field estimates](fields.md) and [schedule](schedule.md).
2. [Random matrix bounds and the distant past](ranks.md).
3. [Nearby pairs](near.md) and [counting all their graphs](lists.md).
4. [Intermediate gaps](middle.md) and [the probability argument and conclusion](proof.md).
5. [The range of exponents](rates.md).

## Starting point

- [Táfula](https://arxiv.org/abs/2405.01530) treats prescribed representation functions, with an asymptotic theorem above the logarithm. [MathLab](https://hexagonmath.org/pdf/2612.01081v1) treats approximation to logarithmic counts, including long intervals.
- [Astronage](https://hexagonmath.org/pdf/2612.00888v1) proves positivity and the upper bound at Ruzsa's proposed scale. That set has only $`O(\sqrt x)`$ elements through $`x`$, hence $`O(x)`$ ordered pairs with sum at most $`x`$. In particular its representation counts cannot tend to infinity.
- [Cilleruelo, Ruzsa and Vinuesa](https://arxiv.org/abs/0909.5024) use several finite-field parabolas together to approximate a constant representation function. The [earlier work on #1382](https://github.com/1337isnot1337/solved-conjectures/blob/0771d38163ffd870df62b3629d2ea43fb4f0b1dc/research/erdos-66-logarithmic-bases/rotation.md) uses a linear translation of the rows to average over integer carries.

Here the row label is a small residue. A second translation separates the exceptional targets of the finite-field families. A short list of digits determines which random variables are shared between summands. Changing the linear part of the equations one entry at a time allows unrelated scales to use independent matrices. At the longest separations a separate cyclic coordinate distinguishes individual matches.

## Initial source check

The search included the original Orsay volume, the two recent papers above, citation lists, the [aiXiv record](https://aixiv.online/problems/ruzsas-problem-2-8-on-representation-functions-of-order-log-n-log-log-n), the Erdős 28 and 66 statements and discussions, arXiv, DataCite, Palomar, Hexagon, Mathlib, formal-conjectures and related proof repositories, the other project prior-art venues, and both branch catalogues and issue histories. No construction with a comparable divergent sublogarithmic count at every large integer was found. Citation-index throttling, missing records, incomplete social indexing and some inaccessible sites limit the search.
