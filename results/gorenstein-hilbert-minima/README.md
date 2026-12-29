# Pairs of Gorenstein Hilbert function entries over every field

**Related work.** The characteristic restriction in Kiwi R401 was checked against an archived copy. Its public GitHub link was unavailable at this review. See the [archived source identifiers](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/verification/catalogue-review-20261228.md#kiwi-sources).

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026 · [Issue 3260](https://github.com/1337isnot1337/solved-conjectures/issues/3260)

Which numbers can occur as the second entry $`h_2`$ of a standard graded Artinian Gorenstein Hilbert function of given codimension $`h_1`$ and socle degree $`e`$? [Migliore, Nagel and Zanello, Question 12](https://arxiv.org/pdf/math/0609414v3#page=7) ask when their lower bound is sharp.

**The answer is independent of the field.** For any $`1\le i\lt j\le\lfloor e/2\rfloor`$, fixing $`h_i=n`$ leaves exactly one interval of possible $`h_j`$. The [minimum proof, equation (1)](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gorenstein-hilbert-minima/PROOF.md) gives its lower endpoint by a finite binomial formula. The upper endpoint is Macaulay growth from degree $`i`$ to degree $`j`$. The [construction](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gorenstein-hilbert-minima/INTERVAL.md) realizes every integer in between, including over the two-element field. By symmetry this classifies all Gorenstein Hilbert functions of socle degree four or five.

## The sharpness test

Put $`D=e-1`$ and let $`L`$ be the bound of [Theorem 4](https://arxiv.org/pdf/math/0609414v3#page=3) for codimension $`r\ge2`$ and $`e\ge4`$. If $`L=r`$ it is attained. Otherwise take degree $`D`$ monomials in colex order, placing first the monomial with smaller exponent at the highest indexed variable where two exponents differ. Let $`b_l(s)`$ count the distinct degree $`l`$ divisors of the first $`s`$ monomials.

Find the least $`1\le s\le r`$ with $`s-b_2(s)\ge r-L`$. The bound is sharp exactly when such an $`s`$ exists and

```math
  1+b_1(s)+\sum_{l=0}^D b_l(s)\le r.
```

For example, take $`e=4`$ and $`r=23`$. Then $`L=19`$. The first prefix with four more cubics than quadratic divisors has size ten. Its divisor counts are $`1,3,6,10`$, so it costs $`24`$. Nine cubics have the same six quadratic divisors and cost $`23`$. Thus a drop of three is possible and four is impossible. The vectors are precisely

```math
  (1,23,h_2,23,1),\qquad 20\le h_2\le276 .
```

## What changes in small characteristic

The [earlier result R401 by Adrián Vázquez Velasco](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gorenstein-hilbert-minima/FORMALIZATION.md#scope) gives the interval in characteristic zero and characteristic greater than $`e`$. The [minimum proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gorenstein-hilbert-minima/PROOF.md) replaces differentiation along a pencil by an argument with subspaces and noncommutative rank. The [upper construction](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gorenstein-hilbert-minima/INTERVAL.md) replaces interpolation at distinct points by a finite algebra constructed with exterior powers. Neither argument needs a lower bound on field size.

Only one earlier entry is fixed. Prescribing all the other entries gives a different problem, [Zanello’s Gorenstein Interval Conjecture](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/zanello-gorenstein-interval/README.md), whose answer can be negative. The [source and review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gorenstein-hilbert-minima/AUDIT.md) gives the scope of the two proofs.

[Correia’s 9 December paper](https://zenodo.org/records/24990826/files/stanley-zanello-gorenstein-interval.pdf#page=1) considers the middle entry with a prescribed deficit and maximal earlier entries. See the [comparison for Zanello’s conjecture](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/zanello-gorenstein-interval/AUDIT.md).

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3762) with Claude Opus 5.6.

**Lean status:** full. The formula, the interval and the examples are [formalized in Lean](FORMALIZATION.md).
