# Deficient values of Hadamard gap series in the disc

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

Let $`f(z)=\sum_{k\ge1}a_kz^{n_k}`$ be analytic in the unit disc with Hadamard gaps, that is $`n_{k+1}/n_k\ge q`$ for some $`q\gt1`$. Let $`T(r,f)`$ be its Nevanlinna characteristic.

**Theorem.** If $`T(r,f)\to\infty`$ as $`r\to1`$, then the deficiency $`\delta(w,f)`$ is 0 for every finite $`w`$. More precisely, the mean value of $`\log^+\frac1{|f-w|}`$ over the circle $`|z|=r`$ is at most a constant $`B(q)`$ for all $`r`$ close to 1 and all $`w`$ at once.

So $`f`$ takes every finite value as often as its growth allows, with an error that stays bounded as $`r\to1`$.

T. Murai asked whether the deficiencies vanish. This is [Problem 5.71](https://arxiv.org/pdf/1809.07200v2#page=112) in *Research Problems in Function Theory* by Hayman and Lingham, whose 2018 edition reports no progress. Murai had proved it in 1980 for coefficients that do not tend to 0. For coefficients that tend to 0, [Tsuboi (2017)](https://doi.org/10.3836/tjm/1502179223) proved it under a condition on their decay. The answer is yes in general.

## The proof

The theorem follows from a statement about lacunary sums alone. If $`g=\sum c_ke^{in_k\theta}`$ has ratio $`q`$, then for every constant $`A`$

```math
\frac1{2\pi}\int_0^{2\pi}\log^+\frac{\|g\|_2}{|A+g(\theta)|}\,d\theta\le B(q).
```

Neither the number of terms nor the sizes of the coefficients enter the bound. The sum $`A+g`$ extends to the upper half-plane, and the proof looks at it at heights $`1/n_m`$.

* **One large value is enough.** Suppose that $`|A+g|`$ is comparable to the size $`s`$ of the remaining terms at one point of height $`1/n_m`$. Then Jensen’s inequality bounds the mean of $`\log^+(s/|A+g|)`$ near that point.
* **A dominant frequency gives such a point.** If one coefficient near $`n_m`$ is comparable to $`s`$, a Fourier integral recovers it from the values of $`A+g`$. So these values cannot all be small.
* **Otherwise go down one scale.** If the energy is spread over many frequencies, then second and fourth moments show that $`|A+g|`$ is large at a fixed proportion of the points on the next scale. Only the other points have to be treated again. The bounds from the scales then add up like a geometric series.

The scales are chosen where the energy of the tail, multiplied by the frequency, reaches a new maximum. This keeps the lower frequencies under control for arbitrary coefficients.

## Verification

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3687) with Claude Opus 5.6.

**Lean status:** full. Theorems 1 and 2 and the statement on deficient values are [proved in Lean](FORMALIZATION.md).

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/hadamard-gap-deficiency/PROOF.md) is complete and uses no computation. Both theorems are also proved in Lean. The [review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/hadamard-gap-deficiency/REVIEW.md) describes the independent readings and the search for earlier answers. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3335).
