# Ruzsa’s two-sided stability question at the proposed sublogarithmic rate

**An affirmative answer to Problem 2.8, including Ruzsa’s specific example.** [Proof at the proposed rate](endpoint/solution.md) · [Source and checks](endpoint/review.md) · [Earlier argument](audit.md) · [Issue 1533](https://github.com/1337isnot1337/solved-conjectures/issues/1533)

For $`A\subseteq\mathbb N`$ let $`r_A(n)`$ count ordered pairs of positive integers in $`A`$ with sum $`n`$, including the diagonal. [Ruzsa (1989), printed pp. 77–78, (2.13) and Problem 2.8](https://www.imo.universite-paris-saclay.fr/media/filer_public/9e/65/9e659f35-dad7-4d8c-9e10-ab5b06125011/groupe-de-travail-en-theorie-analytique-et-elementaire-des-nombres_1987-1988.pdf#page=76) asks whether two-sided stability is possible at a smaller order of magnitude than the logarithm. He gives the logarithm divided by its iterated logarithm as a specific scale and suggests a negative answer.

**Theorem.** For every fixed $`0\lt\alpha\le1`$ there is one set $`A`$ of positive integers and positive constants $`c,C`$ such that, for every sufficiently large integer $`n`$,

```math
 c\,\frac{\log n}{(\log\log n)^\alpha}
 \le r_A(n)\le
 C\,\frac{\log n}{(\log\log n)^\alpha}.
```

The set and constants can depend on the exponent. The lower bound tends to infinity while the upper bound is $`o(\log n)`$. The case $`\alpha=1`$ gives Ruzsa’s specific scale. No limit of the normalized count is asserted here. See also [the separate argument for a positive logarithmic limit](https://github.com/1337isnot1337/solved-conjectures/tree/befdf128990016107728e431b0dc290e93ef8d85/research/erdos-66-logarithmic-bases/limit) and the [Erdős–Turán conjecture](https://github.com/1337isnot1337/solved-conjectures/issues/379) on bounded counts.

**Verification.** Written proof with direct author audit and [finite arithmetic checks](check.py), including [additional tests at exponent one](endpoint/review.md). No independent review, refereeing or Lean formalization.

## How the argument works

Independent sampling of integers poses a difficulty. When the mean number of pairs is $`g=o(\log X)`$, even an exponential tail of size $`\exp(-c g)`$ does not pay for all $`X`$ targets. Instead the construction lets many integers share one random choice. For the main part of the count, even the graphs encoding **which choices count together** can be shared among many targets. There are $`\exp(o(g))`$ such graphs, with enough room left for nonconstant edge weights.

This also creates a risk. A target might see many representations controlled by the same two choices. The field equations bound that multiplicity. Sums involving much smaller integers call for a different argument, since the sharing scheme changes with the scale.

1. The [construction](setup.md) defines a random set on each scale. The [field estimates](fields.md) count representations with the correct integer carries. The [schedule](schedule.md) changes one part of the construction at a time.
2. [Random linear maps](ranks.md) bound the number of candidates in short intervals. An independent cyclic coordinate handles the entire distant past.
3. The [graphs for nearby scales](near.md) have small weights. The [description of all nearby graphs](lists.md) is short even when the moduli change.
4. [Intermediate gaps](middle.md) give a much smaller mean. The [probability estimates](proof.md) give one infinite set, first with exponent $`1/100`$.
5. [The first parameter calculation](rates.md) reaches every fixed exponent below one half.
6. To go further, [grow auxiliary prime powers gradually](guards.md). Their combined shifts give [few pairs in short intervals](sparse.md) even across changes in the moduli. [Counting and sampling the resulting graphs](extended.md) gives the range below one.
7. The [proof for exponent one](endpoint/solution.md) controls how frequently a single edge has large weight. A [coloring](endpoint/coloring.md) distinguishes two solutions when the two parabola labels differ. A [choice of field characteristic](endpoint/small-labels.md) permits short labels, with enough of them that coincidences are rare. This verifies the [exponential moment bound](endpoint/README.md) needed to sample all the nearby graphs at Ruzsa’s proposed rate.

## Starting point

- [Táfula](https://arxiv.org/abs/2405.01530) treats prescribed representation functions, with an asymptotic theorem above the logarithm. [MathLab](https://hexagonmath.org/pdf/2612.01081v1) treats approximation to logarithmic counts, including long intervals.
- [Astronage](https://hexagonmath.org/pdf/2612.00888v1) proves positivity and the upper bound at Ruzsa's proposed scale. That set has only $`O(\sqrt x)`$ elements through $`x`$, hence $`O(x)`$ ordered pairs with sum at most $`x`$. In particular its representation counts cannot tend to infinity.
- [Cilleruelo, Ruzsa and Vinuesa](https://arxiv.org/abs/0909.5024) use several finite-field parabolas together to approximate a constant representation function. The [earlier work on #1382](https://github.com/1337isnot1337/solved-conjectures/blob/0771d38163ffd870df62b3629d2ea43fb4f0b1dc/research/erdos-66-logarithmic-bases/rotation.md) uses a linear translation of the rows to average over integer carries.
