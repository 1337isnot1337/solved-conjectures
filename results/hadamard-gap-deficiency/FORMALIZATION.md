# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3687) with Claude Opus 5.6.

Both theorems of the [written proof](PROOF.md) are formalized without assumptions beyond their hypotheses, and so are the two statements about the characteristic in its Section 4. The answer to Murai's question is `HadamardGapDeficiency.deficiency_eq_zero`. The main file is [HadamardGapDeficiency.lean](../../lean/Conjectures/HadamardGapDeficiency.lean). No published theorem is assumed.

## Statements

Throughout, $`q\gt1`$, the exponents are a sequence $`n_0\ge1`$, $`n_{k+1}\ge q\,n_k`$ of natural numbers, and `B q` is one real number that depends only on $`q`$. Indices start at 0.

**Theorem 1**, `theorem_one`. Let $`0\lt\sum|c_k|\lt\infty`$ and $`g(\theta)=\sum_kc_ke^{in_k\theta}`$. For every complex $`A`$ the function $`A+g`$ is nonzero almost everywhere on a period, the integrand below is integrable, and

```math
\frac1{2\pi}\int_0^{2\pi}\log^+\frac{\|g\|_2}{|A+g(\theta)|}\,d\theta\le B(q),\qquad \|g\|_2^2=\sum_k|c_k|^2 .
```

Coefficients may be 0, so finite sums are included: a finite sequence of exponents can always be continued with the same ratio.

**Theorem 2**, `theorem_two`. Let $`f(z)=\sum_ka_kz^{n_k}`$ converge in the unit disc and let $`T(r,f)\to\infty`$ as $`r\to1`$. Then there is $`\rho\lt1`$ with $`m(r,\frac1{f-w})\le B(q)`$ for all $`r`$ in $`(\rho,1)`$ and all complex $`w`$. The number $`\rho`$ does not depend on $`w`$, and `B q` is the same constant as in Theorem 1.

**Lean excerpt**

```lean
theorem theorem_two (hq : 1 < q) (hf : IsGapSeries q n a f)
    (hT : Tendsto (characteristic f) (𝓝[<] 1) atTop) :
    ∃ ρ < 1, ∀ r ∈ Set.Ioo ρ 1, ∀ w : ℂ, proximity f w r ≤ B q

theorem deficiency_eq_zero (hq : 1 < q) (hf : IsGapSeries q n a f)
    (hT : Tendsto (characteristic f) (𝓝[<] 1) atTop) (w : ℂ) : deficiency w f = 0
```

**Deficiencies**, `deficiency_eq_zero`. Under the hypotheses of Theorem 2, $`\delta(w,f)=0`$ for every finite $`w`$. The stronger `tendsto_proximity_div` says that $`m(r,\frac1{f-w})/T(r,f)`$ tends to 0.

**The characteristic**, `characteristic_formula`. There is a constant $`C`$ that depends only on $`q`$ such that for every gap series of ratio $`q`$ in the disc and all $`0\lt r\lt1`$

```math
\Bigl|T(r,f)-\tfrac12\log^+\sum_k|a_k|^2r^{2n_k}\Bigr|\le C .
```

It follows that $`T(r,f)\to\infty`$ exactly if $`\sum_k|a_k|^2`$ diverges (`tendsto_characteristic_iff`). The series $`\sum_kz^{2^k}`$ is an example (`exists_example`).

**The zeros**, `zeroCounting_formula`. If $`T(r,f)\to\infty`$, then for every finite $`w`$ the difference $`N(r,\frac1{f-w})-T(r,f)`$ is bounded for all $`r`$ close to 1. Here the bound may depend on $`f`$ and $`w`$.

## Definitions

* `IsGapSeries q n a f` says that the exponents have ratio at least $`q`$ and that the series converges to `f z` at every point of the open unit disc. The values of `f` outside the disc play no role.
* $`m(r,f)`$ and $`m(r,\frac1{f-w})`$ are Mathlib's `ValueDistribution.proximity`, the circle averages of $`\log^+|f|`$ and $`\log^+|f-w|^{-1}`$. Lean gives the second integrand the value 0 at a zero of $`f-w`$. This changes it only on a null set, unless $`f`$ is constantly equal to $`w`$. The hypothesis $`T(r,f)\to\infty`$ excludes that case.
* `characteristic f r` is $`T(r,f)=m(r,f)+N(r,f)`$. Mathlib's characteristic is for functions that are meromorphic in the whole plane, so the pole term is defined here from Mathlib's divisor on the closed disc of radius $`r`$. For a gap series it is 0, as `IsGapSeries.characteristic_eq` proves.
* `zeroCounting f w r` is $`N(r,\frac1{f-w})`$, from the same divisor.
* `deficiency w f` is the lower limit of $`m(r,\frac1{f-w})/T(r,f)`$ as $`r\to1`$ from below.

## The proof in Lean

The development follows the written proof, with these changes.

* The recursion is carried out for finite sums, where it is a downward induction on the record. The supremum over all sums and the truncation at $`Q`$ are not needed. Fatou's lemma then gives Theorem 1 for infinite sums.
* The inequality $`\log|F(z)|\le\mathbb E_z\log|F|`$ is proved for each linear factor of the polynomial $`A+\sum c_kX^{n_k}`$ in $`X=e^{iz}`$.
* The low frequencies are estimated with the exponent $`\frac34`$ in place of $`\frac12`$ in (4). This replaces the two cases in (3) by one geometric sum.
* Lemma 3 uses the mean value over a long interval in place of a Schwartz function.
* The fourth moment is bounded by adding one term at a time.
* The bound for $`T(r,f)`$ has $`\log(1+C\sum|a_k|^2r^{2n_k})`$ with a constant $`C`$ that depends only on $`q`$, where the written proof has $`C=1`$.

| File | Content |
| --- | --- |
| [Poisson](../../lean/Conjectures/HadamardGapDeficiency/Poisson.lean) | Poisson kernel of the half-plane, exponential integrals, semigroup property (1) |
| [LogIneq](../../lean/Conjectures/HadamardGapDeficiency/LogIneq.lean) | The inequality for the logarithm of the modulus |
| [Moments](../../lean/Conjectures/HadamardGapDeficiency/Moments.lean) | First, second and fourth moments of lacunary sums |
| [Interval](../../lean/Conjectures/HadamardGapDeficiency/Interval.lean) | Lemmas 3 and 4 at a record of frequency 1 |
| [Scale](../../lean/Conjectures/HadamardGapDeficiency/Scale.lean) | Lemma 1 at a record of frequency 1, comparison of kernels |
| [Recursion](../../lean/Conjectures/HadamardGapDeficiency/Recursion.lean) | Records and Lemmas 1 to 4 for a finite sum |
| [Bound](../../lean/Conjectures/HadamardGapDeficiency/Bound.lean) | The recursion (6) and Theorem 1 for finite sums |
| [Limit](../../lean/Conjectures/HadamardGapDeficiency/Limit.lean) | Passage to infinite sums |
| [Period](../../lean/Conjectures/HadamardGapDeficiency/Period.lean) | Mean values over a period |

## Not covered

The remarks in Section 4 on earlier results and on series with random signs describe the literature and are not formalized. The numerical check in the review record is not part of the proof.
