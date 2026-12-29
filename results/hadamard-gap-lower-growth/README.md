# The lower radial growth of Hadamard gap series

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

Let $`f(z)=\sum a_kz^{n_k}`$ be analytic in the unit disc with Hadamard gaps, that is $`n_{k+1}/n_k\ge q`$ for some $`q\gt1`$, and let $`m_0(r)=\max_k|a_k|r^{n_k}`$ be the modulus of its largest term.

**Theorem.** If $`m_0(r)\to\infty`$ as $`r\to1^-`$, then

```math
\liminf_{r\to1^-}\frac{|f(re^{i\theta})|}{m_0(r)}=0\qquad\text{for almost every }\theta .
```

Gnuschke and Pommerenke asked whether the set of $`\theta`$ with a positive lower limit always has measure 0. They had proved this if $`m_0(\frac12(1+r))/m_0(r)`$ is bounded. The question is [Problem 5.67](https://arxiv.org/pdf/1809.07200v2#page=110) in *Research Problems in Function Theory* by Hayman and Lingham, whose 2018 edition reports no progress. The answer is yes, without any condition on the growth.

So on almost every radius there are points arbitrarily close to the circle where the terms of the series almost cancel, on the scale of the largest one. Exceptional radii exist. For $`\sum kz^{2^k}`$ the ratio tends to infinity on the radius $`\theta=0`$.

## The proof

Seen from a typical radius, the values $`f(re^{i\theta})/m_0(r)`$ behave like a random walk in the plane whose steps are at most about 1. If $`m_0`$ grows very fast, then $`f`$ oscillates much faster than the hyperbolic scale $`1-r`$, and the classical arguments with angular limits do not apply. The proof works on the scale on which $`f`$ really changes. It has two steps.

* **The ratio cannot tend to infinity.** A walk in the plane returns because $`\log|z|`$ is harmonic. Here $`\sqrt{1+\log^+(|f|/m_0)}`$ does not increase in the mean along a sequence of nested intervals, once the ratio is large. The intervals are chosen so that the new terms have a total variance of $`s^{3/2}`$ when the ratio is $`s`$. This is large enough to outweigh the errors from the dependence of the terms. A nonnegative supermartingale cannot tend to infinity on a set of positive measure.
* **The lower limit cannot be finite and positive.** Suppose it is close to $`\ell_0`$ on a set of positive measure. Rescale $`f`$ at a density point of this set, at levels where the ratio is almost minimal. The minimum principle shows that the limit is a single exponential. A little further out the new terms add a perturbation $`g`$ of small mean square $`\varepsilon^2`$. Since $`|1+g|`$ is almost nowhere below 1, the mean of $`|\mathop{\mathrm{Re}}g|`$ is at most about $`\varepsilon^2`$. For lacunary sums it is at least a constant times $`\varepsilon`$, which is a contradiction.

## Verification

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/hadamard-gap-lower-growth/PROOF.md) is complete and uses no computation.

**Lean status:** full. The [Lean proof](FORMALIZATION.md) covers the theorem, both lemmas and the exceptional direction in the example. It also proves that unbounded coefficients are equivalent to divergence of the largest term as the radius tends to one. The [review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/hadamard-gap-lower-growth/REVIEW.md) describes the independent readings and the search for earlier answers. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3322).
