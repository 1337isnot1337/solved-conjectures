# The asymptotic typical order of an additive basis

**Theorem.** Grekos's function for the typical order after one deletion satisfies

```math
\lim_{h\to\infty}\frac{S(h)}h=2.
```

This answers [Plagne’s Problem 6](https://gaceta.rsme.es/abrir.php?id=549#page=9) and the limit question in [Lambert, Lê and Plagne, Section 1, p. 2 after (7)](https://home.olemiss.edu/~leth/papers/additive_bases.pdf#page=2) and [Bienvenu, Girard and Lê, Section 1.4, p. 9](https://ems.press/content/serial-article-files/37164?nt=1#page=9). The broader problem of evaluating $`S(h)`$ for each $`h`$ [goes back to Grekos](https://dml.cz/bitstream/handle/10338.dmlcz/120520/ActaOstrav_06-1998-1_11.pdf#page=7) and remains open here.

## Definitions and quantitative bounds

Let $`A`$ be a set of integers bounded below. Write $`jA`$ for the sums of exactly $`j`$ terms from $`A`$, with repetitions allowed, and $`G(A)`$ for the least positive $`j`$ for which $`jA`$ contains every sufficiently large integer. Set $`G(A)=\infty`$ if there is no such $`j`$. We consider

```math
S(h)=\max_{G(A)\le h}
\ \limsup_{\substack{a\to\infty\\a\in A}}G(A\setminus\{a\}).
```

Thus one basis must produce high deletion orders infinitely often. For every integer $`h\ge 7`$ we prove

```math
2h-7\left\lceil\frac{\sqrt{7h+9}-3}{7}\right\rceil
\ \le\ S(h)\ \le\ 2h.
```

The upper bound is due to [Cassaigne and Plagne](https://doi.org/10.1090/S0002-9939-04-07344-7). The lower bound is $`2h-\sqrt{7h}+O(1)`$. Dividing through by $`h`$ gives the stated limit.

In fact the example tolerates arbitrary simultaneous deletion among the selected elements. For integers $`t\ge 1`$ and $`7t\le h\le 7t^2+6t`$ there exist $`A\subseteq\mathbb N_0`$ and an infinite $`C\subseteq A`$ such that

```math
G(A)=h,\qquad
G(A\setminus D)=2h-7t
\quad\text{for every nonempty }D\subseteq C.
```

Here $`\mathbb N_0`$ includes zero. Take $`t`$ to be the least positive integer with $`h\le 7t^2+6t`$, the ceiling in the bound. For $`t=1`$ we have assumed $`h\ge 7`$. For $`t\ge 2`$, minimality gives $`h\ge 7t^2-8t+2\ge 7t`$ since $`(7t-1)(t-2)\ge 0`$. Singletons in $`C`$ now give the required lower bound.

[An independent, concurrent digit-block proof](https://github.com/mk03133-netizen/grekos-typical-order/blob/17d1c7818838ac4a7ff45554522099d06ba88e7d/PAPER.md) gives the same limit. Its [reported formal checks](https://github.com/mk03133-netizen/grekos-typical-order/blob/17d1c7818838ac4a7ff45554522099d06ba88e7d/CHECKS.md) cover a different quantitative bound. See the [attribution and comparison](REVIEW.md#attribution-and-concurrent-work).

## Proof guide

1. The [upper bound](upper.md) follows by counting missing sums. A deletion that fails at order $`2h`$ must already lose a positive proportion of all sums at order $`h`$.
2. In the [finite covering lemma](cover.md) an interval of residues needs $`h-2t`$ copies to cover its cyclic group. Adding one extra residue reduces this to $`5t`$ terms, with the extra residue used at most $`2t`$ times.
3. The [infinite construction](construction.md) assigns a separate prime to each marked element. At its own prime the mark supplies that extra residue. To create a gap after its deletion, we allow only finitely many elements outside residue zero at that prime for a long stretch. The rest form a thin basis of order $`h-5t`$ within the allowed classes. After deletion, a critical sum needs at least $`h-2t`$ of the finite terms. With fewer than $`2h-7t`$ terms in total, counting leaves arbitrarily large gaps. The bound on repetitions in the finite lemma lets us do this at one prime while respecting all earlier primes.

The [source notes, self-review and test record](REVIEW.md) give the scope of the result. The proof is written and self-contained. It has no independent review or formal verification. [Issue 1597](https://github.com/1337isnot1337/solved-conjectures/issues/1597) tracks this question.
