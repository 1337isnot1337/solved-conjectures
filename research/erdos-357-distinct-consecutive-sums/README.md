# Erdős–Harzheim distinct consecutive sums

[Issue 1349](https://github.com/1337isnot1337/solved-conjectures/issues/1349) · [Problem 357](https://www.erdosproblems.com/357) · [Sources, prior work and entry check](sources.md)

Let $`f(N)`$ be the largest length of a strictly increasing list of positive integers at most $`N`$ for which the sums over all nonempty consecutive blocks are distinct. Erdős and Harzheim asked how fast $`f(N)`$ grows and whether $`f(N)=o(N)`$.

## An obstruction for runs with regular growth

The [prime-length argument](prime-windows.md) bounds the total length of disjoint long runs whose marks stay close to quadratics with a common real second derivative. It also excludes a positive-length fraction of marks within bounded error of any single real polynomial of bounded degree. The proof leaves irregular sequences open. [Finite tests](check_prime_windows.py).

The [rounded exponential construction](short-lengths.md) shows why controlling only the short lengths presents a difficulty. At a fixed positive density one can avoid all collisions between lengths through a constant times the square root of $`\log N/\log\log N`$, or even a constant times $`\log N`$ along a subsequence. [Exact examples and longer collisions](check_short.py).

## A power lower bound

The [array construction](https://github.com/1337isnot1337/solved-conjectures/blob/c4a56f7c150c7a3f3c3d67314a3d5106be860de2/research/erdos-357-distinct-consecutive-sums/power-bound.md) gives, for some absolute $`c>0`$ and all sufficiently large $`N`$,

```math
 f(N)\ge cN^{2/3}.
```

Two modular parabolas separate differences in an array of marks. Trimming the beginning and end of each row lets the gaps increase across joins. The [extension after a fixed valid beginning](https://github.com/1337isnot1337/solved-conjectures/blob/56b1967c25fb35aabf90af6da753ffc90060c184/research/erdos-357-distinct-consecutive-sums/power-prefix.md) gives an infinite sequence with $`a_n=O(n^{3/2})`$ along a subsequence. Whether $`f(N)=o(N)`$ remains open.

[Sources, internal reviews and finite checks](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-357-distinct-consecutive-sums/power-review.md)

Two restrictions explain a limitation of this proof. Under the linear approximation in the [array note](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-357-distinct-consecutive-sums/power-limit.md), testing entire columns before cutting the rows bounds the final length by $`O_C(N^{3/4})`$. For [quadratic row offsets modulo any integer above a fixed threshold](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-357-distinct-consecutive-sums/power-quadratic-limit.md), this improves to $`O_C(N^{2/3})`$. This matches the construction within that class. Neither is an upper bound for general lists.

Session 03 checked the general array restriction at SHA-256 `9a91be925fa8b028edc2f9b0b92818fce88dd7c956c20ca25c4b66b27076b93b`, including full-width joins, the two averages and the modular restriction. The same session independently checked the sharper result at SHA-256 `2e549cc7f63adc7658d94e03012f31cbc5cd40a1efeff95670531aca65c2d367`, covering both moduli ranges, both applications of the counting estimate and the comparison of the averages. These are internal written reviews.

## The earlier matching bound

The [finite proof](lower.md) gives, for some absolute positive constant $`c`$ and all sufficiently large $`N`$,

```math
f(N)\ge c\sqrt{N\log N}.
```

In particular $`f(N)/\sqrt N`$ tends to infinity. This answers the boundedness question raised by Chandler Snively in Section 8. The argument first controls near coincidences of differences at every index of a random convex sequence. It then chooses actual marks using a theorem of Delcourt and Postle. Any prescribed valid prefix can be extended, so a single infinite sequence attains $`a_n=O(n^2/\log n)`$ along a subsequence. The full density question remains open.

[Source comparison, proof audit and finite checks](lower-review.md) · [Check the configuration reduction](check_lower.py). Written proof with a self-check. There has been no independent review or Lean verification.

## An infinite sequence below quadratic growth

The [block construction](all-scales.md) and its [window estimates](windows.md) give a single infinite sequence satisfying

```math
a_n\ll\frac{n^2\log\log n}{\log n}
```

at every sufficiently large index. Within each block, randomly thinned lists control overlaps of old differences at the next stage. Across recent blocks, congruences distinguish the newest difference from all earlier differences. Any fixed valid prefix can be prescribed. This is a written proof with an [author self-check](block-review.md) and [arithmetic checks](check_blocks.py). The [publication PR](https://github.com/1337isnot1337/solved-conjectures/pull/1403) includes this result with the preceding finite and infinite results.

## One sequence with quadratic terms

The [infinite construction using cubic marks](quadratic.md) proves, with one absolute $`c>0`$, that every prescribed valid finite prefix has an extension with

```math
a_n=c n^2+O(n^{3/2}).
```

This estimate holds at all sufficiently large indices. When three old marks would collide with a new mark, the two interior endpoints may be at quite different scales. Conditioning on the later one and counting close coincidences of the earlier one controls that case. [Proof audit and scope](sequence-review.md) · [Finite check](check_quadratic.py).

## A separate 2-adic construction


The [infinite construction](infinite.md) gives, for each fixed $`\epsilon>0`$, a single sequence with all these sums distinct and

```math
a_n\sim 3 n^2(\log_2 n)^{2+\epsilon}.
```

The associated Sidon marks have strictly increasing successive gaps and grow as $`n^3(\log_2 n)^{2+\epsilon}`$. The construction permits prescribing any valid finite prefix. A random odd 2-adic multiplier is chosen once for all the marks. A collision would force the earliest mark to have a small positive residual at the band of the next endpoint. The proof bounds how many candidate marks can have such a residual at any later band.

This answers the existence question with subcubic terms if the choices are free. Erdős's text also discusses a specific greedy rule. The next estimate concerns that rule. There is no conclusion about whether every infinite sequence has density zero or a convergent reciprocal sum. For the finite problem, even the lower bounds of order $`\sqrt N`$ from earlier work are stronger than truncating this construction.

**Checks.** Written proof, self-checked. No independent review or Lean verification. Running `python3 check.py` from this directory checks 4,032 conditional bit permutations, all 4,095 nonempty selections of twelve late scales, and a finite construction with 1,023 increasing gaps. All 523,776 consecutive sums are distinct. The finite sample encounters 50,205 exclusions including 20,987 beyond the first per index and scale. The script tests the mechanism. The infinite quantifiers use the probability estimates in the proof.

## A separate estimate for the greedy rule

For the least possible choice at every step, [a count of rejection witnesses](greedy.md) gives

```math
\sum_{n\le X} a_n/n^4=O(\log\log X).
```

For every fixed positive $`\eta`$, the indices with $`a_n\ge \eta n^3`$ have logarithmic density zero. Failure of ordinary subcubic growth would require individual jumps of cubic size. No such jumps are excluded by the average alone. This is a written partial theorem without independent or Lean review.

Running `python3 check_greedy.py` here checks 2,412 rejections in the first 150 greedy steps. A separate 18-term seed followed by two least choices exercises both neighbor directions of the proof at one triple, including an adjacent-block witness. This seed is a test of the inequalities only.

## Remaining work

For finite sequences one possible route is to use residue information to constrain the difference of block lengths with less cost in the spread of the terms. Simply giving every term one residue modulo $`M`$ incurs spread at least $`(k-1)M`$ over $`k`$ terms, which competes with the gain of separating lengths modulo $`M`$. The opposite direction would need an obstruction to positive density that also works for nonperiodic, uneven gaps.
