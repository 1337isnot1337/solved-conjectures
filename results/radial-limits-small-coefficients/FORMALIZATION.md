# Lean formalization of the radial limit theorem

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3686) with Claude Opus 5.6.

[`RadialLimitsSmallCoefficients.lean`](../../lean/Conjectures/RadialLimitsSmallCoefficients.lean) proves Theorem 1, Corollary 2 and Corollary 3 of the [written proof](PROOF.md). They answer the question of Ortel and Schneider, Problem 5.78 of Hayman and Lingham. No published theorem is assumed as a hypothesis. The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Definitions

- The unit circle is Mathlib's `Circle`. The measure `mT` is its Haar probability measure, which is normalized Lebesgue measure. The theorem `ae_mT_iff` shows that a property holds almost everywhere for `mT` exactly when it holds at $`e^{it}`$ for Lebesgue almost every $`t\in[0,2\pi)`$.
- `IsGauge ω` says that $`\omega`$ is positive and nondecreasing on $`(0,\infty)`$ and tends to 0 at 0.
- `IsMajorant M` says that $`M`$ is positive, nondecreasing and unbounded on $`[0,1)`$.
- `Controlled ω M a f` says that $`f(z)=\sum a_nz^n`$ for $`\lvert z\rvert\lt1`$, that $`\sum\lvert a_n\rvert^2\omega(\lvert a_n\rvert)`$ converges, and that $`\lvert f(z)\rvert\le M(\lvert z\rvert)`$ for $`\lvert z\rvert\lt1`$. Zero coefficients add 0 to the sum. The theorem `Controlled.differentiableOn` shows that $`f`$ is holomorphic in the disc.

The data are functions on the circle that are measurable up to a null set (`AEMeasurable`). This includes Borel and Lebesgue measurable functions.

## Main theorems

**Lean excerpt**

```lean
theorem theorem1 {ω M : ℝ → ℝ} (hω : IsGauge ω) (hM : IsMajorant M) {g : ℕ → Circle → ℂ}
    (hg : ∀ k, AEMeasurable (g k) mT)
    (hd : ∀ᵐ ζ ∂mT, Tendsto (fun k => g (k + 1) ζ - g k ζ) atTop (𝓝 0)) :
    ∃ (a : ℕ → ℂ) (f : ℂ → ℂ) (r : ℕ → ℝ) (N : ℕ → ℕ), Controlled ω M a f ∧
      0 < r 0 ∧ StrictMono r ∧ Tendsto r atTop (𝓝 1) ∧
      (∀ᵐ ζ : Circle ∂mT, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ t ∈ Icc (r k) (r (k + 1)),
        ‖f (t * (ζ : ℂ)) - g (k + 1) ζ‖ ≤ ε) ∧
      StrictMono N ∧ ∀ᵐ ζ : Circle ∂mT,
        Tendsto (fun k => ∑ n ∈ Finset.range (N k), a n * (ζ : ℂ) ^ n - g k ζ) atTop (𝓝 0)

theorem corollary2_ereal {ω M : ℝ → ℝ} (hω : IsGauge ω) (hM : IsMajorant M) {g : Circle → EReal}
    (hg : AEMeasurable g mT) :
    ∃ (a : ℕ → ℂ) (f : ℂ → ℂ), Controlled ω M a f ∧ ∀ᵐ ζ : Circle ∂mT,
      Tendsto (fun t : ℝ => ((f (t * (ζ : ℂ))).re : EReal)) (𝓝[<] 1) (𝓝 (g ζ)) ∧
        Tendsto (fun t : ℝ => (f (t * (ζ : ℂ))).im) (𝓝[<] 1) (𝓝 0)
```

- `theorem1` is Theorem 1. The third condition is written with $`\varepsilon`$ instead of a maximum. The hypothesis $`g_0=0`$ is not needed. The last clause is an addition: a fixed sequence of partial sums of the series follows the functions $`g_k`$ almost everywhere on the circle.
- `corollary2_complex` and `corollary2_ereal` are Corollary 2, for complex values and for values in $`[-\infty,\infty]`$. The theorems `corollary2_complex_angle` and `corollary2_ereal_angle` state it for Borel functions of the angle in $`[0,2\pi)`$.
- `corollary3` is Corollary 3. The four functions take values in `EReal`, and the lower and upper radial limits are `liminf` and `limsup` in `EReal` as the radius tends to 1 from below. The inequalities between them are only needed almost everywhere.
- `ortel_schneider` combines Corollary 2 with the gauge $`1/\log(e+1/t)`$. For every measurable function with values in $`[-\infty,\infty]`$ there is a power series with these radial limits almost everywhere, whose coefficients tend to zero and lie in $`\ell^p`$ for every $`p\gt2`$.
- `coefficients_tendsto_zero` and `summable_rpow_of_logGauge` are the two consequences of condition (A) stated after Theorem 1.
- `not_square_summable` shows that condition (A) cannot be replaced by $`\sum\lvert a_n\rvert^2\lt\infty`$. If the radial limit of such a series is zero on a set of positive outer measure, the series is zero.
- `partial_sums_converge` is the first statement of Remark 2 for complex data. Some sequence of partial sums converges to $`g`$ almost everywhere on the circle. For data in $`[-\infty,\infty]`$ this follows from `prescribed_oscillation`, which adds to Corollary 3 the same lower and upper limits for a sequence of partial sums.
- `G_eq_log` is the closed logarithmic formula for $`G`$ in Section 1, valid off the segment $`[0,1]`$ with the principal logarithm. The construction does not use it.
- `coefficient_growth` is Remark 3, $`\sum_{n\le N}\lvert a_n\rvert^2\le16M(1-\frac1N)^2`$ for $`N\ge2`$.

## Differences from the written proof

The construction is the written one. Some steps are arranged differently.

- `lemma4` does not use Runge's theorem. The poles are moved from $`[0,1]`$ to $`-1`$ by geometric series, inside a closed algebra of bounded continuous functions on the half-plane without the strip ([source](../../lean/Conjectures/RadialLimitsSmallCoefficients/HalfPlane.lean)). The function $`G`$ is defined by its integral, and it is bounded by 18 off the segment.
- `lemma5` uses the frequencies $`D^j`$ for one large integer $`D`$. The mean of $`1/(1+\lvert\xi\rvert^2)`$ over the circle is bounded with the mean value property. The absolute constant is $`e^{21}`$ ([source](../../lean/Conjectures/RadialLimitsSmallCoefficients/Product.lean)).
- Corollary 3 interpolates with weights built from the integer square root instead of $`\log k`$, and Corollary 2 is deduced from it.
- `not_square_summable` is proved with Egorov's theorem and Mahler measure.

## What is not covered

- The second statement of Remark 2, that the whole sequence of partial sums cannot converge almost everywhere for every $`g`$, is not formalized. The written page derives it from Abel's theorem and Privalov's uniqueness theorem.

## Sources

- [Circle measure](../../lean/Conjectures/RadialLimitsSmallCoefficients/CircleMeasure.lean)
- [Half-plane and Lemma 4](../../lean/Conjectures/RadialLimitsSmallCoefficients/HalfPlane.lean)
- [One factor](../../lean/Conjectures/RadialLimitsSmallCoefficients/Factor.lean) and [the product, Lemma 5](../../lean/Conjectures/RadialLimitsSmallCoefficients/Product.lean)
- [One step](../../lean/Conjectures/RadialLimitsSmallCoefficients/Step.lean) and [the construction](../../lean/Conjectures/RadialLimitsSmallCoefficients/Construction.lean)
- [Oscillating sequences](../../lean/Conjectures/RadialLimitsSmallCoefficients/Oscillation.lean)
- [Power series on circles](../../lean/Conjectures/RadialLimitsSmallCoefficients/Hardy.lean)
