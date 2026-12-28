# Lean formalization of the exact reciprocal approximation rate

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3709) with Claude Opus 5.6.

The Lean development proves the theorem of [PROOF.md](PROOF.md) in full, without unproved hypotheses. It also proves the answer to Problem 2 of Erdős and Reddy, the cases of order one and one half, and the two statements on Problem 10 in [REVIEW.md](REVIEW.md).

## Definitions

All names are in the namespace `ErdosReddyReciprocal`.

* `error f n` is the infimum over real polynomials $`P`$ of degree at most $`n`$ without zeros on $`[0,\infty)`$ of the supremum over $`x\ge0`$ of $`\lvert 1/f(x)-1/P(x)\rvert`$. Its value is an extended nonnegative real, so no finiteness is assumed. The function $`f`$ is defined on the complex plane and has real values on the ray.
* `complexError f n` is the same infimum over polynomials with complex coefficients.
* `IsBetaMedian ρ u` says that $`0\lt u\lt1`$ and that the integral of $`t^{\rho-1}(1-t)^{-1/2}`$ over $`[0,u]`$ is half of its integral over $`[0,1]`$. The theorem `existsUnique_isBetaMedian` proves that there is exactly one such $`u`$ for each $`\rho>0`$.
* `rate u` is $`(1-\sqrt{1-u})/(1+\sqrt{1-u})`$, and `rate_mem` proves that it lies strictly between zero and one.
* `maxModulus f r` is the supremum of $`\lvert f\rvert`$ on the circle of radius $`r`$.
* `PerfectlyRegular f ρ τ` says that $`f`$ has order $`\rho`$ and that its lower type and type are both $`\tau`$. These are upper and lower limits of the maximum modulus in the extended reals.

## The main theorem

**Lean excerpt**

```lean
theorem error_root_limit (hρ : 0 < ρ) (hτ : 0 < τ) (h0 : 0 < a 0) (ha : ∀ k, 0 ≤ a k)
    (hf : ∀ z, HasSum (fun k => (a k : ℂ) * z ^ k) (f z))
    (hg : Tendsto (fun r : ℝ => log (f r).re / r ^ ρ) atTop (𝓝 τ)) (hu : IsBetaMedian ρ u) :
    Tendsto (fun n : ℕ => error f n ^ (1 / (n : ℝ))) atTop (𝓝 (ENNReal.ofReal (rate u)))
```

Here `a : ℕ → ℝ`, `f : ℂ → ℂ`, and `hf` says that the power series converges to $`f`$ on the whole plane. The coefficients after the constant term may vanish. The theorem `complexError_root_limit` has the same hypotheses and the same limit for complex denominators. `sInf_error_root_limit` states the main theorem for the infimum taken as a real number.

## Problem 2

**Lean excerpt**

```lean
theorem erdos_reddy_problem_two (hρ : 0 < ρ) :
    ∃ δ : ℝ, 1 < δ ∧ ∀ (τ : ℝ) (a : ℕ → ℝ) (f : ℂ → ℂ), 0 < τ → (∀ k, 0 < a k) →
      (∀ z, HasSum (fun k => (a k : ℂ) * z ^ k) (f z)) → PerfectlyRegular f ρ τ →
      Tendsto (fun n : ℕ => error f n ^ (1 / (n : ℝ))) atTop (𝓝 (ENNReal.ofReal (1 / δ)))
```

The number $`\delta`$ depends only on the order. For nonnegative coefficients and $`\tau>0`$, `perfectlyRegular_iff` proves that `PerfectlyRegular f ρ τ` is equivalent to $`r^{-\rho}\log f(r)\to\tau`$. The equality of the maximum modulus with $`f(r)`$ is `maxModulus_eq`.

## Orders one and one half

The theorems `isBetaMedian_one` and `rate_three_quarters` give the median $`3/4`$ and the limit $`1/3`$ for order one. The theorem `error_exp_root_limit` is the case of the exponential function, first proved by A. Schönhage. The theorems `isBetaMedian_half` and `rate_half` give the median $`1/2`$ and the limit $`3-2\sqrt2`$ for order one half.

## Problem 10

The theorem `error_lt_of_order_lt` treats two entire functions with nonnegative Taylor coefficients and positive constant terms. If both have perfectly regular growth, with positive types, and the order of $`g`$ is larger than that of $`f`$, then `error f n < error g n` for all sufficiently large $`n`$. The types may differ.

The theorem `problem_ten_fails_without_signs` treats $`2+z+\tfrac12\sin z`$ and $`e^{z^2+z}`$. It proves that both are entire and positive on the ray, that they have orders one and two with both types equal to one, and that the second has the smaller error for all sufficiently large $`n`$. The lower bound for the first error is `le_error_oscillating`. The theorems `strictMono_oscillating` and `strictMonoOn_expSquare` prove that both functions are strictly increasing on the ray.

## Differences from the written proof

* The interpolation error and the signs of the Newton coefficients come from complete homogeneous sums and their generating function. The Lean proof uses neither the contour integral nor the mean value theorem for divided differences.
* The averaged potential is evaluated by one primitive in the mixing parameter. This gives the constant value on the support, the comparison to its right and the exponent $`A`$.
* The nodes are the quantiles at the levels $`j/d`$ for $`0\le j\le d`$. With them the lower bound for the products of differences of nodes has no error term. The uniform upper bound for the node products uses Dini's theorem in place of an estimate for the measure of short intervals.
* In the lower bound the Taylor coefficient is chosen at a point slightly to the right of $`s`$. Its index then exceeds the required one, and only the inequality $`h_{m+1}\ge y_{\max}h_m`$ is needed. Both concentration steps use the exponential Markov inequality.

## Scope

The formalization covers the rate, the statements above and the lemmas they need. It does not cover the literature comparisons in the review, the counterexample to Problem 1, or the review's remark that the coefficient of $`z^3`$ in the first function of Problem 10 is negative.

## Source files

* [Main statements](../../lean/Conjectures/ErdosReddyReciprocal.lean)
* [Homogeneous sums and interpolation](../../lean/Conjectures/ErdosReddyReciprocal/Homogeneous.lean)
* [The potential in closed form](../../lean/Conjectures/ErdosReddyReciprocal/Potential.lean)
* [The arcsine mixture](../../lean/Conjectures/ErdosReddyReciprocal/Mixture.lean)
* [Node products](../../lean/Conjectures/ErdosReddyReciprocal/Nodes.lean)
* [Scaling and large terms](../../lean/Conjectures/ErdosReddyReciprocal/Growth.lean)
* [Upper bound](../../lean/Conjectures/ErdosReddyReciprocal/Upper.lean)
* [Lower bound](../../lean/Conjectures/ErdosReddyReciprocal/Lower.lean)
* [Lemmas for Problem 10](../../lean/Conjectures/ErdosReddyReciprocal/Comparison.lean)
