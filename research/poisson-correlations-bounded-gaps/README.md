# Bounded gaps with Poissonian pair and triple correlation

**Yes.** A strictly increasing sequence of mean spacing one can have the same limiting pair and triple correlations as a Poisson process while every gap is less than four. This answers the existence question of [Aistleitner, Blomer and Radziwiłł, Section 1.6, page 48](https://ems.press/content/serial-article-files/42560#page=8).

The construction starts with cells of length two. Give each cell one point with probability $`2/3`$ or four points with probability $`1/3`$. The expected counts of ordered choices of one, two and three distinct points are exactly 2, 4 and 8. Uniform positions then give the required spatial statistics. An explicit enumeration of finite words turns this calculation into a deterministic sequence that works for all interval tests and every prefix limit.

[Read the construction and proof](PROOF.md)

## The best gap bound at high orders

Let $`G_k`$ be the infimum of the limsup of consecutive gaps over sequences with mean spacing one and Poissonian correlations of every order from two through $`k`$. We prove

```math
 \lceil k/2\rceil\le G_k\le k/2+O(\sqrt{k\log k}).
```

Thus any prescribed finite list of initial correlations permits bounded gaps. The optimal leading constant as the number of correlations grows is one half. The proof modifies count laws on overlapping intervals so that each interval stays occupied while the required moments remain unchanged.

[Finite-order proof](FINITE-ORDER.md) · [Interpolation estimate](INTERPOLATION.md)

The bound four is attained as a limsup by the explicit example. The optimal value of $`G_3`$ and the distribution of gaps in actual flat-torus spectra remain separate questions.

## Evidence

Written proof with [author checks and prior-work review](REVIEW.md) and [exact finite tests](check.py). No independent review or Lean verification. [Tracking issue #1743](https://github.com/1337isnot1337/solved-conjectures/issues/1743).
