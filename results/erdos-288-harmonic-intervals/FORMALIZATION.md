# Lean formalization of the harmonic-interval result

**The separation theorem is an assumption here.** The main theorem takes the note's own [separation theorem](proof.md) as the hypothesis `Erdos288HarmonicIntervals.SeparationTheorem`. This was done only as a last resort. The proof of that theorem (Sections 1–6 of the proof) uses Wronskian zero estimates, a real-algebraic height argument, Bernoulli and digamma expansions and Taylor-tail bounds. None of these is in Mathlib, and the proof was too large to formalize in this round. Everything else in the [application](README.md) is proved in Lean from the note's definitions and three named hypotheses: Sylvester's theorem, the Baker–Harman–Pintz theorem, and `SanderBound`. `SanderBound` is Sander's estimate extended to the range $`n\ge k^{3/2}`$ that the README uses; the survey states it only for $`n\gt k^2`$ (see the source check below). The status is **partial**.

[Lean source](../../lean/Conjectures/Erdos288HarmonicIntervals.lean) · [Arithmetic lemmas](../../lean/Conjectures/Erdos288HarmonicIntervals/Arith.lean) · [Main theorem](../../lean/Conjectures/Erdos288HarmonicIntervals/Main.lean) · [Corollaries](../../lean/Conjectures/Erdos288HarmonicIntervals/Corollaries.lean) · [Total one](../../lean/Conjectures/Erdos288HarmonicIntervals/TotalOne.lean) · [Separation ingredients](../../lean/Conjectures/Erdos288HarmonicIntervals/Estimates.lean)

## Hypotheses

In Lean, `recipSum a b` is $`\sum_{j=a}^{b}1/j`$ in the rationals. Pairs of intervals are encoded as quadruples `(a, b, c, d)`.

* `SylvesterTheorem` is Sylvester's theorem (1892): for $`1\le k\lt n`$ some prime $`p\gt k`$ divides one of $`n,\dots,n+k-1`$.
* `BakerHarmanPintz` is the theorem of Baker, Harman and Pintz (2001): for all large $x$ there is a prime in $`[x-x^{21/40},x]`$.
* `SanderBound` is Sander's bound (1994) in the form the [README](README.md) uses with $`\lambda=1/2`$. There are $`s,t,C\gt0`$ such that for all large $k$ and all $n$ with

```math
k^{3/2}\le n,\qquad \log n\le s\frac{(\log k)^{3/2}}{\sqrt{\log\log k}},
```

some prime $`p\ge Ck\exp\big(t(\log k)^3/(\log n)^2\big)`$ divides one of $`n,\dots,n+k-1`$.

* `SeparationTheorem` is the note's theorem. For $`6/7\lt\theta\lt1`$ and $`1-\theta\lt\sigma\lt1/7`$, for all large $b$, all $`1\le a\le b`$ and all integers $`1\le m\le(\log b)\exp(-(\log\log b)^\theta)`$, we have $`\lvert H_b-H_{a-1}-m\rvert\gt b^{-2D}`$ with $`D=\lfloor(\log\log b)^\sigma\rfloor`$ (`sepDegree σ b`).

**Source check for `SanderBound`.** The survey of [Shorey and Tijdeman](https://pub.math.leidenuniv.nl/~tijdemanr/shoretij.pdf#page=3) cited by the README states Sander's estimate for $`k^2\lt n`$ and a suitable constant in the upper range. The README applies it from $`n\ge k^{1+\lambda}=k^{3/2}`$. The hypothesis follows the README. If only the survey's range $`n\gt k^2`$ is available, starts $c$ with $`k^{1.9}\le c\le k^2`$ fall in neither case of the scale argument. The survey lists only weaker bounds in that range (Jia–Liu for $`n\lt k^{2-\varepsilon}`$, Harman at $`n=k^2`$). So `SanderBound` is stronger than Sander's theorem as the survey states it, and the results that use it (`eventually_scale`, `disjointSolutions_finite`, its corollaries and `total_one_finite`) are conditional on this extended form. This gap in the written application should be checked against Sander's paper.

The prime number theorem, which the README also uses, is not assumed. It is replaced by a Chebyshev-type lower bound proved in Lean (see below).

## Main theorem

The final statement is `Erdos288HarmonicIntervals.disjointSolutions_finite`.

**Lean excerpt**

```lean
def disjointSolutions (θ : ℝ) : Set (ℕ × ℕ × ℕ × ℕ) :=
  {x | 1 ≤ x.1 ∧ x.1 ≤ x.2.1 ∧ x.2.1 < x.2.2.1 ∧ x.2.2.1 ≤ x.2.2.2 ∧
    ∃ m : ℕ, 1 ≤ m ∧ recipSum x.1 x.2.1 + recipSum x.2.2.1 x.2.2.2 = m ∧
      (m : ℝ) ≤ Real.log x.2.1 * Real.exp (-(Real.log (Real.log x.2.1) ^ θ))}

theorem disjointSolutions_finite (hSep : SeparationTheorem) (hSyl : SylvesterTheorem)
    (hBHP : BakerHarmanPintz) (hSander : SanderBound) {θ : ℝ} (hθ1 : 6 / 7 < θ) (hθ2 : θ < 1) :
    (disjointSolutions θ).Finite
```

This is the README theorem. The README's side condition $`b\ge3`$ is dropped, which makes the statement slightly stronger: pairs with bounded $b$ are finite in any case (`bounded_b_finite`).

## Coverage of the README

* **Overlapping intervals.** `overlapping_integral_iff` (assuming `SylvesterTheorem`) says that for overlapping $`[a,b]`$ and $`[c,d]`$ the total is an integer exactly for the five ordered pairs $`([1,1],[1,1])`$, $`([2,2],[2,2])`$, $`([1,2],[1,2])`$, $`([1,2],[2,2])`$ and $`([2,2],[1,2])`$. These are the four unordered pairs supported on $`\{1,2\}`$. The proof follows Nayak's Lemma 3.1 and Theorem 3.2 as the README describes, with a $p$-adic valuation argument (`weighted_sum_not_int`).
* **Disjoint intervals.** With $`k=d-c+1`$, `upper_length_lt` gives $`k\lt b`$. `upper_dvd_lcmUpto` says every upper denominator divides $`\mathrm{lcm}(1,\dots,b)`$, and `upper_end_le_lcmUpto` follows from it. `bounded_b_finite` says that for each $N$ only finitely many disjoint pairs with $`b\le N`$ have an integral total.
* **Scale separation.** `eventually_scale` (assuming Sylvester, Baker–Harman–Pintz and Sander) says that every disjoint solution with large $b$ has $`\log d\gt(\log b)^{4/3}`$. It puts together `upper_short` (the upper block has length at most $`d^{21/40}`$), `lower_start_le`, `b_le_length_log`, `log_upper_end_large` and the asymptotic lemmas in [Asymp](../../lean/Conjectures/Erdos288HarmonicIntervals/Asymp.lean).
* **Final step.** `upper_sum_tiny` gives $`\sum_{j=c}^{d}1/j\lt b^{-2D}`$ when $`D\le\log\log b`$ and $`2B\log\log b+B+\log2\le B^{4/3}\lt\log d`$, where $`B=\log b`$. `eventually_no_solution` then contradicts `SeparationTheorem`.
* **Examples and consequences.** `disjointSolutions_finite_seven_eighths` is the case $`\theta=7/8`$. `power_le_range` says the bound eventually exceeds $`M(\log b)^\kappa`$ for $`\kappa\lt1`$, $`M\gt0`$. `power_range_finite` is the resulting finiteness for totals $`1\le m\le M(\log b)^\kappa`$. `fixed_total_finite` covers each fixed total $`m\ge1`$.
* **Total one without the separation theorem.** `total_one_finite` proves finiteness for the total $`m=1`$ from Sylvester, Baker–Harman–Pintz and Sander alone. In place of `SeparationTheorem` it uses the repository's Lean-verified bound `HarmonicOvershoots.eventually_forall_lt_abs`, from [HarmonicOvershoots](../../lean/Conjectures/HarmonicOvershoots.lean).

## Deviations from the written argument

* The README uses the prime number theorem twice. `eventually_bertrandPrimes_lower` in [PrimeCount](../../lean/Conjectures/Erdos288HarmonicIntervals/PrimeCount.lean) proves instead, by Erdős' central binomial method, that eventually $`n\le4\,\pi_{(n,2n]}\log(2n)`$, where $`\pi_{(n,2n]}`$ counts the primes in $`(n,2n]`$.
* The README's $`d/c\to1`$ is replaced by Baker–Harman–Pintz: the upper block has length at most $`d^{21/40}`$, so its reciprocal sum is at most $`1/19`$ eventually.
* The README's $`a\le(e^{-1}+o(1))b`$ is replaced by $`a\le\lfloor b/2\rfloor+1`$, and $`k\log d\ge(1/2+o(1))b`$ by $`b\le17k\log d`$. These weaker constants are enough for the scale argument.

## Ingredients of the separation proof

[Estimates](../../lean/Conjectures/Erdos288HarmonicIntervals/Estimates.lean) formalizes self-contained parts of the proof of the separation theorem. They are not combined into that theorem.

* `small_solution` is elementary estimate 1 (small solutions) with the explicit bound $`\lvert t_j\rvert\le\exp\big((h+\log 2N)/\eta\big)`$. It is derived from Mathlib's Siegel lemma `Int.Matrix.exists_ne_zero_int_vec_norm_le`. The rank variant ("the same statement holds using the rank as r") is not formalized.
* `excess_supermodular` is the inequality $`f(U+V)+f(U\cap V)\ge f(U)+f(V)`$ of Section 3, for any $`\rho\ge0`$ and linear maps $`C_\lambda`$ over any field. `maximizer_unique` is the uniqueness step.
* `exists_unique_ratio_maximizer` says that for injective $`C_\lambda`$ the maximal ratio is attained and there is exactly one maximizing tuple of largest total dimension.
* `ratio_max_bounds` and `shift_ratio_lower` give the bounds $`(D+1)s/r\le\rho\le D+1`$ and $`D/30\le(D+1)s/r`$ of Section 4, with $`s=\binom{D+2}{2}`$ and $`r=(2D+1)(4D+1)`$.

## Not formalized

* The separation theorem itself: estimates 2 (Wronskians) and 3 (Taylor tails), Section 2 (no small polynomial relation), the integer-basis height bound in Section 3, the expansions in Section 4 and Sections 5 and 6.
* Sylvester's theorem, the Baker–Harman–Pintz theorem and the Sander-type bound `SanderBound`. No public Lean proof of any of them was found. Mathlib has Bertrand's postulate but not Sylvester's theorem.
* The finite identities checked by [check.py](check.py).

## Checks

`lake build Conjectures.Erdos288HarmonicIntervals` succeeds with the pinned toolchain. The theorems listed above depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry` and no custom axiom.
