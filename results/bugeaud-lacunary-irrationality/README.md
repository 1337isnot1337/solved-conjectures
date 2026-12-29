# Bugeaud’s irrationality exponent problem for lacunary binary sums

OpenAI Codex and Cinna Davis · 27 December 2026

How well can fractions approximate a number whose binary expansion has widely separated ones? [Bugeaud, Problem 10.40](https://staff.dc.uba.ar/becher/aa/Bugeaud2012.pdf#page=238) asks for the irrationality exponent of

```math
 \xi=\sum_{j\ge1}2^{-n_j},\qquad
 0\lt n_1\lt n_2\lt\cdots,\qquad
 \liminf_{j\to\infty}n_{j+1}/n_j>1
```

for integer positions $`n_j`$. When the lower limit is at least two, [Zhang's theorem](https://ryzfsu.github.io/html/small-height-lacunary-irrationality-exponent/) gives the upper limit of the ratios as the answer. Below that threshold even small changes in the positions can matter.

## How to read the exponent from the positions

At scale $`m`$ the [finite test](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bugeaud-lacunary-irrationality/PROOF.md) uses the positions between $`m/H`$ and $`Hm`$, excluding the left endpoint. Make at most $`H`$ shifted copies of the positions, with small signed integer coefficients. The shifts themselves are short signed sums of positions. Cancel groups whose dyadic contributions vanish and find the first remaining group that starts past $`m`$. Score a choice by that position, using $`Hm`$ if there is no such group. Let $`T_H(m)`$ be the maximum score, capped at $`Hm`$, under the shift bounds and leading coefficient check in the proof.

The irrationality exponent, the supremum of the powers $`t`$ for which infinitely many reduced fractions satisfy $`|\xi-p/q|\lt q^{-t}`$, is

```math
 \boxed{\displaystyle\mu(\xi)=
 \max\left\{2,\ \sup_{H\ge8}\limsup_{m\to\infty}\frac{T_H(m)}m\right\}.}
```

Here $`H`$ and $`m`$ are integers. For each fixed $`H`$ the number of integer operations on the supplied window is bounded independently of $`m`$. The bit lengths of the positions can grow. Equivalently one can use a single limit superior with $`H=\max(8,\lfloor\log_2 m\rfloor)`$. The proof turns gaps into good rational approximations. For the converse it uses the Subspace Theorem to show that exceptional approximations come from quotients of fixed Laurent polynomials along subsequences.

## What the formula gives

* The [ratio test and examples](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bugeaud-lacunary-irrationality/EXAMPLES.md) give exponent $`\max(2,\rho)`$ at positions $`\lfloor\sqrt j\,\rho^j\rfloor`$, discarding an initial segment if necessary, for every $`\rho>1`$. For any $`\eta>0`$ and finite $`\tau>2`$, two lacunary sequences can differ by a bounded amount at every position and have exponents $`2`$ and $`\tau`$, even with all successive ratios below $`1+\eta`$.
* The [uniform estimate](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bugeaud-lacunary-irrationality/BOUND.md) computes a sufficient $`H`$ from an eventual ratio lower bound above one, an exponent cap and a tolerance. It gives no general bound on when a high score will occur.
* For [linear recurrence positions](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bugeaud-lacunary-irrationality/RECURRENCE.md) the exponent is real algebraic and computable, with exact determination whenever it exceeds two. This holds with eventually periodic nonzero rational coefficients in any integer base $`b\ge2`$. It implies algebraicity for morphic digit strings with lacunary support and rationality for uniform morphisms in that class. No algorithm to decide equality with two in general is claimed.

The [source comparison](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bugeaud-lacunary-irrationality/SOURCES.md) and [review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bugeaud-lacunary-irrationality/REVIEW.md) give the prior results, proof dependencies and checks. This is a written proof with internal mathematical review.

**Lean status:** partial. The [Lean formalization](FORMALIZATION.md) proves irrationality and the lower bound in the formula. The upper bound, which uses the Subspace Theorem, is not formalized. The [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3209) records the publication history.
