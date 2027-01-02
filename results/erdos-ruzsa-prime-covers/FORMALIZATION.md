# Lean formalization: Erdős–Ruzsa prime covers

**Status: partial.** The main theorem (1) of the [lower sieve proof](missing-primes.md) and the headline statement of the [landing page](README.md) are verified in Lean. Both depend on two cited published theorems, which enter as explicit named hypotheses. Sparse-gaps estimates (2), (3), (4) and (5) are also verified. The general form of estimate (1) of the [consequences note](sparse-gaps.md), which allows primes up to $`N`$, is not formalized. The Jacobsthal bounds (6) and (7) and the closing remark are not formalized either.

* Root module: [ErdosRuzsaPrimeCovers.lean](../../lean/Conjectures/ErdosRuzsaPrimeCovers.lean)
* Submodules: [ErdosRuzsaPrimeCovers/](../../lean/Conjectures/ErdosRuzsaPrimeCovers/)
* Build target: `lake build Conjectures.ErdosRuzsaPrimeCovers`

The build completes with no errors or warnings in these files. The declarations `main_theorem`, `bounded_cost`, `estimate_two`, `cover_cost` and `Momit_ge` depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`. The files contain no `sorry`, `admit`, custom axioms, `native_decide` or `implemented_by`.

## Setting

An interval of $`N`$ consecutive integers is `Ioc a (a + N)` with `a : ℤ`. The selected primes are the primes in a `Finset ℕ` $`P`$. Elements of $`P`$ that are not prime are ignored, and only the primes up to the cutoff matter, so a finite set loses no generality. The classes are an arbitrary `r : ℕ → ℤ`. All definitions are in [Defs.lean](../../lean/Conjectures/ErdosRuzsaPrimeCovers/Defs.lean).

* `survivors N a P r z` is $`S(z)`$: the number of $`n`$ in the interval with $`n\not\equiv r(p) \pmod p`$ for every prime $`p\in P`$ with $`p\le z`$.
* `Vsel P y` is the product of $`1-1/q`$ over primes $`q\le y`$ in $`P`$. For $`y=\sqrt N`$ it is $`V`$.
* `Momit P y` is the sum of $`(\log q)/q`$ over primes $`q\le y`$ not in $`P`$. For $`y=\sqrt N`$ it is $`M`$.

## Cited theorems (explicit hypotheses)

**Lean excerpt**

```lean
def MertensProductTheorem : Prop :=
  ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |(∏ p ∈ primesLe x, (1 - 1 / (p : ℝ))) * Real.exp eulerMascheroniConstant *
        Real.log x - 1| ≤ C / Real.log x

def IwaniecLinearSieveCubeRoot : Prop :=
  ∃ C y₀ : ℝ, ∀ x y : ℕ, y₀ ≤ y →
    (y : ℝ) * Vb ((y : ℝ) ^ (1 / 3 : ℝ)) *
        (2 * Real.exp eulerMascheroniConstant * Real.log 2 / 3 - C / Real.log y) ≤
      (roughCount x y ((y : ℝ) ^ (1 / 3 : ℝ)) : ℝ) ∧
    (roughCount x y ((y : ℝ) ^ (1 / 3 : ℝ)) : ℝ) ≤
      (y : ℝ) * Vb ((y : ℝ) ^ (1 / 3 : ℝ)) *
        (2 * Real.exp eulerMascheroniConstant / 3 + C / Real.log y)
```

* `MertensProductTheorem` is Mertens' product theorem with relative error $`O(1/\log x)`$.
* `IwaniecLinearSieveCubeRoot` is the linear sieve at $`z=y^{1/3}`$ for the integers in $`(x,x+y]`$, as the written proof uses it in (3). Here `roughCount x y z` counts the integers with no prime factor below $`z`$, `Vb z` is the product over all primes below $`z`$, and the factors are $`f(3)=2e^\gamma\log 2/3`$ and $`F(3)=2e^\gamma/3`$. The relative error is $`O(1/\log y)`$, the rate the written proof and its audit require. This matches Iwaniec's Theorem 1, (1.1) and (1.2) on p. 1, with $`k=1`$ and $`s=3`$, applied to the integers in $`(x,x+y]`$. Iwaniec normalizes $`f`$ and $`F`$ differently. His main factors are $`1+F(3)/3=2e^\gamma/3`$ and $`1-f(3)/3=2e^\gamma\log 2/3`$, with $`F(3)=2e^\gamma-3`$ and $`f(3)=3-2e^\gamma\log 2`$. For fixed $`s`$ and $`k`$ his error term is $`O(1/\log y)`$, and his condition on $`s`$ holds for all large $`y`$.

Neither theorem is in Mathlib, and neither is proved here.

## Main statements

### Theorem (1)

**Lean excerpt**

```lean
theorem main_theorem (hM : MertensProductTheorem) (hI : IwaniecLinearSieveCubeRoot) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (N : ℕ) (a : ℤ) (P : Finset ℕ) (r : ℕ → ℤ),
      (N * Vsel P (Real.sqrt N) / Real.log N) * (c * Momit P (Real.sqrt N) - C) ≤
        survivors N a P r (Real.sqrt N)
```

This is in [Main.lean](../../lean/Conjectures/ErdosRuzsaPrimeCovers/Main.lean). The written theorem is for large $`N`$. `main_large` proves it beyond an absolute threshold $`N_0`$. `main_theorem` then extends it to every $`N`$ by enlarging $`C`$: below $`N_0`$ the right side is at most zero.

### The landing-page statement (sparse-gaps (4))

**Lean excerpt**

```lean
theorem bounded_cost (hM : MertensProductTheorem) (hI : IwaniecLinearSieveCubeRoot) :
    ∃ c0 c1 C0 : ℝ, 0 < c0 ∧ 0 < c1 ∧ ∀ K : ℝ, 0 ≤ K →
      ∀ (N : ℕ) (a : ℤ) (P : Finset ℕ) (r : ℕ → ℤ), (∀ p ∈ P, p.Prime) →
        ∑ p ∈ P, 1 / (p : ℝ) ≤ K → C0 ≤ Real.log N * Real.exp (-K) →
          c1 * N * Real.exp (-2 * K) ≤
            survivors N a P r ((N : ℝ) ^ (1 / 2 + c0 * Real.exp (-K)))
```

This is in [Corollary.lean](../../lean/Conjectures/ErdosRuzsaPrimeCovers/Corollary.lean). It is the bound $`S(N^{1/2+c_0e^{-K}})\ge c_1Ne^{-2K}`$ whenever $`Le^{-K}\ge C_0`$. For each fixed $`K`$ this holds for all sufficiently large $`N`$, which is the README's "positive proportion" claim. `bounded_cost_eventually` states it in that form, with a threshold $`N_K`$ for each $`K`$.

### Sparse-gaps (2), (3) and (5)

* `estimate_two` is (2): for $`\sqrt N\le z\le N^{3/5}`$ and $`N\ge N_2`$, $`S(z)\ge (NV/L)\,(cM-C(1+\log(z/\sqrt N)))`$.
* `Momit_ge` is (3) with the explicit constant $`1/(2e^2)`$: if the selected primes have reciprocal sum at most $`K`$, then $`M\ge Le^{-K}/(2e^2)-C`$.
* `cover_cost` is (5): if the selected primes at most $`z`$ cover the interval, then their reciprocal sum is at least $`\log\log N-\log(1+\log(z/\sqrt N))-C_5`$. The source adds an example with $`z=\sqrt N(\log N)^A`$, which is a direct substitution and is not separately stated.

## Correspondence with the lower sieve proof

| Source step | Lean | File |
| --- | --- | --- |
| (2) the expectation identity | `survivors_eq_Acnt`, `Vsel_mul_Pim`, `Bm` | Main, Telescope |
| (3) the cube-root bounds | `cube_bounds` (from the two hypotheses, by averaging over the extra classes) | Average, Cube |
| (4) the loss at a missing prime | `D_missing`, `Bm_missing` | PerPrime, Telescope |
| (5) the Selberg bound with uniform remainder | `selberg_bound`, `form_eq` | SelbergNorm, SelbergForm |
| (6) the sum of the absolute Selberg weights | `sum_abs_lam_le` | SelbergNorm |
| (7) the gain from omitted primes | `crossing`, `window_prob` | Crossing, WindowMain |
| (8) the sieve at all earlier primes | `log_le_Gsum_all` | Harmonic |
| (9) the probability derivative | replaced by a discrete step, see below | Prob, Crossing |
| (10) the uniform loss bound | `loss_uniform` | Loss |
| Section 4, summation | `Momit_split`, `aux_sum`, `main_large` | Assemble, Main |

## Deviations in the proof route

* (9) is a derivative formula for a continuous change of the probabilities. The formalization instead halves the probability of one omitted prime at a time, using the exact identity `Prob_update`, then sets them all to zero using monotonicity, `Prob_anti`. Each halving gains at least the amount from `window_prob`. This proves the statement (7) with an explicit constant.
* (8) is used only as the lower bound $`H_{\rm all}\ge V_p\log Y`$, which is the only direction the argument needs. The matching upper bound $`V_p(\log Y+O(1))`$ is not formalized. The trivial bound $`H_Q\le1`$ (`HQ_le_one`) replaces it where needed.
* Mertens' estimate for $`\sum 1/p`$ over $`(y,z]`$, used in sparse-gaps (2) and (3), is derived from `MertensProductTheorem` in [Recip.lean](../../lean/Conjectures/ErdosRuzsaPrimeCovers/Recip.lean).
* The progression bound behind sparse-gaps (1) is proved only for $`\sqrt N\lt p\le N^{3/5}`$ (`classSurv_bound` in [Progression.lean](../../lean/Conjectures/ErdosRuzsaPrimeCovers/Progression.lean)). This is the range that (2), (4) and (5) use.

## Not formalized

* Sparse-gaps (1) in its general form, with the weight $`W(p)`$ and primes up to $`N`$.
* The Jacobsthal bounds (6) and (7), the landing page's statement about Jacobsthal's function, and the closing remark about sequences with $`j(P)\ge r^{2-o(1)}`$. These also need Iwaniec's Jacobsthal bound (Theorem 2 of the 1971 paper), which is not stated here.
* The finite checks in [check_missing.py](check_missing.py). They are numerical cross-checks, not steps of the proof.

## Reused Lean

Three results from the repository's existing Erdős 1188 formalization are reused. Mertens' first theorem in the form `Erdos1188CoveringSystems.Sm_le` and `Sm_ge` feeds the partial summation in [Basic.lean](../../lean/Conjectures/ErdosRuzsaPrimeCovers/Basic.lean) and the window estimates. The Chebyshev bound `Erdos1188CoveringSystems.log_primorial_le` is used in the Selberg weight estimate. No other Lean formalization of these results was found in the repository, in Mathlib or in public sources.
