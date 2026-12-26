import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Definitions.Def_Prove2MeQStirlingNormality


/-! # The Sagan–Swanson conjecture on `q`-Stirling numbers

Sagan and Swanson, *q-Stirling numbers in type B*, European J. Combin. 118 (2024), 103899,
Conjecture 7.8: if `n, k → ∞` and `k / n → α` with `0 < α < 1`, then the coefficient distributions
of the four polynomials `S[n,k]`, `c[n,k]`, `S_B[n,k]` and `c_B[n,k]` are asymptotically normal.
The coefficient distribution of a polynomial `P` with nonnegative coefficients gives `j` the
probability `P.coeff j / P.eval 1`. It is centred by its own mean and divided by its own standard
deviation.

Main results (see `results/sagan-swanson-normality/PROOF.md`):

* `sagan_swanson_conjecture_7_8`: the conjecture for the four families `qStirlingSecond`,
  `qStirlingFirst`, `qStirlingSecondB` and `qStirlingFirstB`, defined by their recurrences;
* `four_normal_limits`: the same limits for the symmetric function expressions, in the exact form of
  the Prove2Me mission statement;
* `common_theorem_elementary` and `common_theorem_complete`: the common theorem of the written proof
  for `e_m` and `h_m` of the `q`-integers `[b], [d + b], …, [d (L - 1) + b]`;
* `qStirlingFirst_eq_elementary` and its three companions, and `stirling_eq_recurrence`: the four
  recurrences give these symmetric functions when `k ≤ n`;
* `elementary_eq_esymm` and `homogeneous_eq_hsymm`: the symmetric functions used here are Mathlib's
  `MvPolynomial.esymm` and `MvPolynomial.hsymm`.

The proof follows the written one: a saddle parameter `l`, Fourier inversion on `[-π, π]`, a
second-order expansion near the origin, Gaussian decay on the rest of the period, and dominated
convergence. It differs in two places.

* The written proof takes limits of the mean and the covariances by Riemann sums. Here the integral
  is compared, for each `n`, with the Gaussian integral that has the same quadratic coefficients
  (`saddle_point_limit`), so only lower and upper bounds for these coefficients are needed.
* The written proof first shows a limit with an auxiliary centring and then replaces it by the
  actual mean and variance through uniform integrability. Here the integral is evaluated at
  `q = e^h` with `h` real. This gives the limit of the moment generating functions, and
  `tendsto_cdf_of_tendsto_mgf` deduces the limit of all moments and of the distribution functions
  standardised by the actual mean and variance.
-/


namespace SaganSwansonNormality

open Filter Topology

/-! ### Definitions

`mass`, `mean`, `variance`, `standardizedCDF`, `elementary`, `homogeneous` and `stirling` are the
definitions of the repository's Prove2Me mission on this conjecture. The four recurrences define the
polynomials of the conjecture itself. -/

/-- The `q`-integer `[a] = 1 + q + ⋯ + q ^ (a - 1)`. -/
noncomputable def qInteger (a : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range a, Polynomial.X ^ j

/-- The probability of `j` under the coefficient distribution of `P`. -/
noncomputable def mass (P : Polynomial ℝ) (j : ℕ) : ℝ :=
  P.coeff j / P.eval 1

/-- The mean of the coefficient distribution of `P`. -/
noncomputable def mean (P : Polynomial ℝ) : ℝ :=
  ∑ j ∈ P.support, (j : ℝ) * mass P j

/-- The variance of the coefficient distribution of `P`. -/
noncomputable def variance (P : Polynomial ℝ) : ℝ :=
  ∑ j ∈ P.support, ((j : ℝ) - mean P)^2 * mass P j

/-- The distribution function of the coefficient distribution of `P`, centred by its own mean and
scaled by its own standard deviation. -/
noncomputable def standardizedCDF (P : Polynomial ℝ) (x : ℝ) : ℝ := by
  classical
  exact ∑ j ∈ P.support.filter (fun j : ℕ => ((j : ℝ)-mean P)/Real.sqrt (variance P) ≤ x),
    mass P j

/-- Type A, first kind: `c[n,k] = c[n-1,k-1] + [n-1] c[n-1,k]`. -/
noncomputable def qStirlingFirst : ℕ → ℕ → Polynomial ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => qInteger n * qStirlingFirst n 0
  | n + 1, k + 1 => qStirlingFirst n k + qInteger n * qStirlingFirst n (k + 1)

/-- Type A, second kind: `S[n,k] = S[n-1,k-1] + [k] S[n-1,k]`. -/
noncomputable def qStirlingSecond : ℕ → ℕ → Polynomial ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => qInteger 0 * qStirlingSecond n 0
  | n + 1, k + 1 => qStirlingSecond n k + qInteger (k + 1) * qStirlingSecond n (k + 1)

/-- Type B, first kind: `c_B[n,k] = c_B[n-1,k-1] + [2n-1] c_B[n-1,k]`. -/
noncomputable def qStirlingFirstB : ℕ → ℕ → Polynomial ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => qInteger (2 * (n + 1) - 1) * qStirlingFirstB n 0
  | n + 1, k + 1 =>
      qStirlingFirstB n k + qInteger (2 * (n + 1) - 1) * qStirlingFirstB n (k + 1)

/-- Type B, second kind: `S_B[n,k] = S_B[n-1,k-1] + [2k+1] S_B[n-1,k]`. -/
noncomputable def qStirlingSecondB : ℕ → ℕ → Polynomial ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => qInteger (2 * 0 + 1) * qStirlingSecondB n 0
  | n + 1, k + 1 =>
      qStirlingSecondB n k + qInteger (2 * (k + 1) + 1) * qStirlingSecondB n (k + 1)

/-- The elementary symmetric functions of the Prove2Me statement. -/
noncomputable def elementary (L m : ℕ) (v : Fin L → Polynomial ℝ) : Polynomial ℝ :=
  ∑ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin L)), ∏ i ∈ S, v i

/-- The complete homogeneous symmetric functions of the Prove2Me statement. -/
noncomputable def homogeneous (L m : ℕ) (v : Fin L → Polynomial ℝ) : Polynomial ℝ :=
  ∑ a ∈ (Finset.univ : Finset (Fin L → Fin (m+1))).filter (fun a =>
    (∑ i, (a i).val) = m), ∏ i, (v i) ^ (a i).val

/-- The four polynomials of the Prove2Me statement: `0` is type A first kind, `1` is type B first
kind, `2` is type A second kind and `3` is type B second kind. -/
noncomputable def stirling (family : Fin 4) (n k : ℕ) : Polynomial ℝ :=
  match family with
  | 0 => elementary (n-1) (n-k) (fun i => qInteger (i.val+1))
  | 1 => elementary n (n-k) (fun i => qInteger (2*i.val+1))
  | 2 => homogeneous k (n-k) (fun i => qInteger (i.val+1))
  | 3 => homogeneous (k+1) (n-k) (fun i => qInteger (2*i.val+1))

/-! ### From moment generating functions to the normal limit -/

/-- If power series with uniformly bounded coefficients tend to zero on `(0, 1)`, then every
coefficient tends to zero. -/
theorem coeff_tendsto_zero {u : ℕ → ℕ → ℝ} {C : ℝ}
    (hC : ∀ᶠ n in atTop, ∀ k, |u n k| ≤ C)
    (h : ∀ t : ℝ, 0 < t → t < 1 → Tendsto (fun n => ∑' k, u n k * t ^ k) atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun n => u n k) atTop (𝓝 0) := by
  have hC0 : 0 ≤ C := by
    obtain ⟨n, hn⟩ := hC.exists
    exact (abs_nonneg _).trans (hn 0)
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨t, ht0, ht1, htC⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 2 ∧ 2 * C * t ≤ ε / 2 := by
    refine ⟨min (1 / 2) (ε / (4 * (C + 1))), by positivity, min_le_left _ _, ?_⟩
    calc 2 * C * min (1 / 2) (ε / (4 * (C + 1))) ≤ 2 * C * (ε / (4 * (C + 1))) := by
          gcongr; exact min_le_right _ _
      _ = ε / 2 * (C / (C + 1)) := by field_simp; ring
      _ ≤ ε / 2 * 1 := by
          gcongr
          exact (div_le_one (by positivity)).2 (by linarith)
      _ = ε / 2 := mul_one _
  have hlim : Tendsto (fun n => ∑' j, u n j * t ^ j - ∑ j ∈ Finset.range k, u n j * t ^ j)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ∑ j ∈ Finset.range k, u n j * t ^ j) atTop
        (𝓝 (∑ j ∈ Finset.range k, 0 * t ^ j)) :=
      tendsto_finsetSum _ fun j hj => (ih j (Finset.mem_range.1 hj)).mul_const _
    simpa using (h t ht0 (by linarith)).sub h1
  have hev := (Metric.tendsto_nhds.1 hlim) (ε / 2 * t ^ k) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hev.and hC)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := hN n (le_of_lt hn)
  have hgeo : Summable fun j : ℕ => C * t ^ j :=
    (summable_geometric_of_lt_one ht0.le (by linarith)).mul_left C
  have hs : Summable fun j => u n j * t ^ j := by
    refine Summable.of_norm_bounded hgeo fun j => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ht0.le j)]
    exact mul_le_mul_of_nonneg_right (h2 j) (pow_nonneg ht0.le j)
  have htail : |∑' j, u n (j + (k + 1)) * t ^ (j + (k + 1))| ≤ 2 * C * t * t ^ k := by
    have hg : HasSum (fun j : ℕ => C * t ^ (k + 1) * t ^ j) (C * t ^ (k + 1) * (1 - t)⁻¹) :=
      (hasSum_geometric_of_lt_one ht0.le (by linarith)).mul_left _
    have := tsum_of_norm_bounded (f := fun j => u n (j + (k + 1)) * t ^ (j + (k + 1))) hg
      fun j => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ht0.le _)]
        calc |u n (j + (k + 1))| * t ^ (j + (k + 1)) ≤ C * t ^ (j + (k + 1)) :=
              mul_le_mul_of_nonneg_right (h2 _) (pow_nonneg ht0.le _)
          _ = C * t ^ (k + 1) * t ^ j := by ring
    rw [Real.norm_eq_abs] at this
    refine this.trans ?_
    have hinv : (1 - t)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    calc C * t ^ (k + 1) * (1 - t)⁻¹ ≤ C * t ^ (k + 1) * 2 := by gcongr
      _ = 2 * C * t * t ^ k := by ring
  have hsplit := hs.sum_add_tsum_nat_add (k + 1)
  rw [Finset.sum_range_succ] at hsplit
  rw [Real.dist_eq, sub_zero] at h1 ⊢
  have hkey : u n k * t ^ k = (∑' j, u n j * t ^ j - ∑ j ∈ Finset.range k, u n j * t ^ j)
      - ∑' j, u n (j + (k + 1)) * t ^ (j + (k + 1)) := by
    rw [← hsplit]; ring
  have hlt : |u n k| * t ^ k < ε * t ^ k := by
    calc |u n k| * t ^ k = |u n k * t ^ k| := by
          rw [abs_mul, abs_of_nonneg (pow_nonneg ht0.le k)]
      _ ≤ _ := by rw [hkey]; exact abs_sub _ _
      _ < ε / 2 * t ^ k + 2 * C * t * t ^ k := add_lt_add_of_lt_of_le h1 htail
      _ ≤ ε / 2 * t ^ k + ε / 2 * t ^ k := by gcongr
      _ = ε * t ^ k := by ring
  exact lt_of_mul_lt_mul_right hlt (pow_nonneg ht0.le k)

/-- Coefficients of `exp (z ^ 2 / 2)`. -/
noncomputable def gaussCoeff (k : ℕ) : ℝ :=
  if Even k then (1 / 2) ^ (k / 2) / (k / 2).factorial else 0

theorem gaussCoeff_two_mul (i : ℕ) : gaussCoeff (2 * i) = (1 / 2) ^ i / i.factorial := by
  rw [gaussCoeff, if_pos (even_two_mul i), Nat.mul_div_cancel_left i two_pos]

theorem gaussCoeff_odd (i : ℕ) : gaussCoeff (2 * i + 1) = 0 := by
  rw [gaussCoeff, if_neg (Nat.not_even_iff_odd.2 (odd_two_mul_add_one i))]

theorem hasSum_gaussCoeff (z : ℂ) :
    HasSum (fun k => (gaussCoeff k : ℂ) * z ^ k) (Complex.exp (z ^ 2 / 2)) := by
  have h1 : HasSum (fun i : ℕ => (gaussCoeff (2 * i) : ℂ) * z ^ (2 * i))
      (Complex.exp (z ^ 2 / 2)) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (z ^ 2 / 2)
    rw [← Complex.exp_eq_exp_ℂ] at h
    refine h.congr_fun fun i => ?_
    rw [gaussCoeff_two_mul]
    push_cast
    rw [pow_mul, div_pow, div_pow, one_pow]
    ring
  have h2 : HasSum (fun i : ℕ => (gaussCoeff (2 * i + 1) : ℂ) * z ^ (2 * i + 1)) 0 := by
    simp only [gaussCoeff_odd, Complex.ofReal_zero, zero_mul]
    exact hasSum_zero
  have h3 := HasSum.even_add_odd (f := fun k => (gaussCoeff k : ℂ) * z ^ k) h1 h2
  rwa [add_zero] at h3

/-- Dominated convergence for power series whose coefficients decay faster than every geometric
sequence, uniformly in the index. -/
theorem series_tendsto {u : ℕ → ℕ → ℝ} {γ : ℕ → ℝ}
    (hb : ∀ ρ : ℝ, 0 < ρ → ∃ C, ∀ᶠ n in atTop, ∀ k, |u n k| * ρ ^ k ≤ C)
    (hu : ∀ k, Tendsto (fun n => u n k) atTop (𝓝 (γ k))) {z : ℕ → ℂ} {z₀ : ℂ}
    (hz : Tendsto z atTop (𝓝 z₀)) :
    Tendsto (fun n => ∑' k, (u n k : ℂ) * z n ^ k) atTop (𝓝 (∑' k, (γ k : ℂ) * z₀ ^ k)) := by
  obtain ⟨C, hC⟩ := hb (2 * (‖z₀‖ + 1)) (by positivity)
  refine tendsto_tsum_of_dominated_convergence (bound := fun k => C * (1 / 2) ^ k)
    (summable_geometric_two.mul_left C) (fun k => ?_) ?_
  · exact ((Complex.continuous_ofReal.tendsto _).comp (hu k)).mul (hz.pow k)
  · have hz' : ∀ᶠ n in atTop, ‖z n‖ < ‖z₀‖ + 1 :=
      (hz.norm).eventually_lt_const (by linarith)
    filter_upwards [hC, hz'] with n hn hzn k
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    calc |u n k| * ‖z n‖ ^ k ≤ |u n k| * (‖z₀‖ + 1) ^ k := by gcongr
      _ = |u n k| * (2 * (‖z₀‖ + 1)) ^ k * (1 / 2) ^ k := by
          rw [mul_assoc, ← mul_pow]; congr 2; ring
      _ ≤ C * (1 / 2) ^ k := by gcongr; exact hn k

/-- The `k`-th moment, divided by `k!`, of finitely many weighted points. -/
noncomputable def moment (s : Finset ℕ) (w y : ℕ → ℝ) (k : ℕ) : ℝ :=
  (∑ j ∈ s, w j * y j ^ k) / k.factorial

theorem hasSum_moment (s : Finset ℕ) (w y : ℕ → ℝ) (z : ℂ) :
    HasSum (fun k => (moment s w y k : ℂ) * z ^ k)
      (∑ j ∈ s, (w j : ℂ) * Complex.exp (z * y j)) := by
  have h : ∀ j ∈ s, HasSum (fun k : ℕ => (w j : ℂ) * ((z * y j) ^ k / k.factorial))
      ((w j : ℂ) * Complex.exp (z * y j)) := fun j _ => by
    have h := NormedSpace.expSeries_div_hasSum_exp (z * y j)
    rw [← Complex.exp_eq_exp_ℂ] at h
    exact h.mul_left _
  refine (hasSum_sum h).congr_fun fun k => ?_
  simp only [moment]
  push_cast
  rw [div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow]
  ring

theorem moment_bound {s : Finset ℕ} {w y : ℕ → ℝ} (hw : ∀ j ∈ s, 0 ≤ w j) {ρ : ℝ} (hρ : 0 < ρ)
    (k : ℕ) : |moment s w y k| * ρ ^ k ≤
      ∑ j ∈ s, w j * Real.exp (ρ * y j) + ∑ j ∈ s, w j * Real.exp (-ρ * y j) := by
  have hk : (0 : ℝ) < k.factorial := by positivity
  rw [moment, abs_div, abs_of_pos hk, ← Finset.sum_add_distrib, div_mul_eq_mul_div,
    div_le_iff₀ hk]
  calc |∑ j ∈ s, w j * y j ^ k| * ρ ^ k ≤ (∑ j ∈ s, |w j * y j ^ k|) * ρ ^ k := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ s, |w j * y j ^ k| * ρ ^ k := Finset.sum_mul _ _ _
    _ ≤ ∑ j ∈ s, (w j * Real.exp (ρ * y j) + w j * Real.exp (-ρ * y j)) * k.factorial := by
        refine Finset.sum_le_sum fun j hj => ?_
        have h0 := hw j hj
        have h1 : (ρ * |y j|) ^ k / k.factorial ≤ Real.exp (ρ * |y j|) :=
          Real.pow_div_factorial_le_exp _ (by positivity) k
        have h2 : Real.exp (ρ * |y j|) ≤ Real.exp (ρ * y j) + Real.exp (-ρ * y j) := by
          rcases abs_cases (y j) with ⟨h, _⟩ | ⟨h, _⟩
          · rw [h]; exact le_add_of_nonneg_right (Real.exp_pos _).le
          · rw [h, mul_neg, ← neg_mul]; exact le_add_of_nonneg_left (Real.exp_pos _).le
        rw [div_le_iff₀ hk] at h1
        calc |w j * y j ^ k| * ρ ^ k = w j * (ρ * |y j|) ^ k := by
              rw [abs_mul, abs_of_nonneg h0, abs_pow, mul_pow]; ring
          _ ≤ w j * ((Real.exp (ρ * y j) + Real.exp (-ρ * y j)) * k.factorial) := by
              gcongr
              exact h1.trans (mul_le_mul_of_nonneg_right h2 hk.le)
          _ = _ := by ring
    _ = _ := (Finset.sum_mul _ _ _).symm

section Finite

variable {s : ℕ → Finset ℕ} {w y : ℕ → ℕ → ℝ}

theorem abs_gaussCoeff_le_one (k : ℕ) : |gaussCoeff k| ≤ 1 := by
  rcases Nat.even_or_odd' k with ⟨i, rfl | rfl⟩
  · rw [gaussCoeff_two_mul, abs_of_nonneg (by positivity)]
    refine div_le_one_of_le₀ ?_ (by positivity)
    calc ((1 : ℝ) / 2) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      _ ≤ i.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero i)
  · rw [gaussCoeff_odd]; simp

/-- The moment sequence of the family is bounded against every geometric sequence. -/
theorem moment_bounded (hw : ∀ n, ∀ j ∈ s n, 0 ≤ w n j)
    (h : ∀ t : ℝ, Tendsto (fun n => ∑ j ∈ s n, w n j * Real.exp (t * y n j)) atTop
      (𝓝 (Real.exp (t ^ 2 / 2)))) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ C, ∀ᶠ n in atTop, ∀ k, |moment (s n) (w n) (y n) k| * ρ ^ k ≤ C := by
  refine ⟨Real.exp (ρ ^ 2 / 2) + Real.exp ((-ρ) ^ 2 / 2) + 1, ?_⟩
  filter_upwards [((h ρ).add (h (-ρ))).eventually_le_const (lt_add_one _)] with n hn k
  exact (moment_bound (hw n) hρ k).trans hn

/-- All normalised moments converge to those of the standard normal law. -/
theorem moment_tendsto (hw : ∀ n, ∀ j ∈ s n, 0 ≤ w n j)
    (h : ∀ t : ℝ, Tendsto (fun n => ∑ j ∈ s n, w n j * Real.exp (t * y n j)) atTop
      (𝓝 (Real.exp (t ^ 2 / 2)))) (k : ℕ) :
    Tendsto (fun n => moment (s n) (w n) (y n) k) atTop (𝓝 (gaussCoeff k)) := by
  obtain ⟨C, hC⟩ := moment_bounded hw h 1 one_pos
  have hzero : Tendsto (fun n => moment (s n) (w n) (y n) k - gaussCoeff k) atTop (𝓝 0) := by
    refine coeff_tendsto_zero (u := fun n k => moment (s n) (w n) (y n) k - gaussCoeff k)
      (C := C + 1) ?_ (fun t _ _ => ?_) k
    · filter_upwards [hC] with n hn k
      have h1 := hn k
      rw [one_pow, mul_one] at h1
      exact (abs_sub _ _).trans (add_le_add h1 (abs_gaussCoeff_le_one k))
    · have hsum : ∀ n, ∑' k, (moment (s n) (w n) (y n) k - gaussCoeff k) * t ^ k =
          ∑ j ∈ s n, w n j * Real.exp (t * y n j) - Real.exp (t ^ 2 / 2) := fun n => by
        have h1 := hasSum_moment (s n) (w n) (y n) (t : ℂ)
        have h2 := hasSum_gaussCoeff (t : ℂ)
        have h3 := h1.sub h2
        have h4 : HasSum (fun k => (moment (s n) (w n) (y n) k - gaussCoeff k) * t ^ k)
            (∑ j ∈ s n, w n j * Real.exp (t * y n j) - Real.exp (t ^ 2 / 2)) := by
          rw [← Complex.hasSum_ofReal]
          push_cast
          refine h3.congr_fun fun k => ?_
          ring
        exact h4.tsum_eq
      simp only [hsum]
      have h5 := (h t).sub_const (Real.exp (t ^ 2 / 2))
      rwa [sub_self] at h5
  simpa using hzero.add_const (gaussCoeff k)

/-- Convergence of the exponential sums at convergent complex arguments. -/
theorem cexp_sum_tendsto (hw : ∀ n, ∀ j ∈ s n, 0 ≤ w n j)
    (h : ∀ t : ℝ, Tendsto (fun n => ∑ j ∈ s n, w n j * Real.exp (t * y n j)) atTop
      (𝓝 (Real.exp (t ^ 2 / 2)))) {z : ℕ → ℂ} {z₀ : ℂ} (hz : Tendsto z atTop (𝓝 z₀)) :
    Tendsto (fun n => ∑ j ∈ s n, (w n j : ℂ) * Complex.exp (z n * y n j)) atTop
      (𝓝 (Complex.exp (z₀ ^ 2 / 2))) := by
  have := series_tendsto (moment_bounded hw h) (moment_tendsto hw h) hz
  rw [(hasSum_gaussCoeff z₀).tsum_eq] at this
  refine this.congr fun n => ?_
  exact (hasSum_moment (s n) (w n) (y n) (z n)).tsum_eq

end Finite

open MeasureTheory in
/-- The law of finitely many weighted points on the line. -/
noncomputable def pointLaw (s : Finset ℕ) (w y : ℕ → ℝ) : Measure ℝ :=
  ∑ j ∈ s, ENNReal.ofReal (w j) • Measure.dirac (y j)

open MeasureTheory in
theorem pointLaw_isProbabilityMeasure {s : Finset ℕ} {w : ℕ → ℝ} (y : ℕ → ℝ)
    (hw : ∀ j ∈ s, 0 ≤ w j) (h1 : ∑ j ∈ s, w j = 1) :
    IsProbabilityMeasure (pointLaw s w y) := by
  constructor
  rw [pointLaw, Measure.finsetSum_apply]
  simp [← ENNReal.ofReal_sum_of_nonneg hw, h1]

open MeasureTheory in
theorem pointLaw_charFun {s : Finset ℕ} {w : ℕ → ℝ} (y : ℕ → ℝ) (hw : ∀ j ∈ s, 0 ≤ w j) (t : ℝ) :
    charFun (pointLaw s w y) t = ∑ j ∈ s, (w j : ℂ) * Complex.exp (t * y j * Complex.I) := by
  rw [charFun_apply_real, pointLaw, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw j hj), Complex.real_smul]
  · intro j _
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    exact integrable_dirac (by simp)

theorem pointLaw_Iic {s : Finset ℕ} {w : ℕ → ℝ} (y : ℕ → ℝ) (hw : ∀ j ∈ s, 0 ≤ w j) (x : ℝ) :
    (pointLaw s w y (Set.Iic x)).toReal = ∑ j ∈ s with y j ≤ x, w j := by
  rw [pointLaw, MeasureTheory.Measure.finsetSum_apply, ENNReal.toReal_sum, Finset.sum_filter]
  · refine Finset.sum_congr rfl fun j hj => ?_
    by_cases h : y j ≤ x <;>
      simp [MeasureTheory.Measure.dirac_apply' _ measurableSet_Iic, Set.indicator, h, hw j hj]
  · intro j _
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (MeasureTheory.measure_ne_top _ _)

/-- If the moment generating functions of finitely supported probability laws tend to
`exp (t ^ 2 / 2)` at every real `t`, then the distribution functions, standardised by the actual
mean and the actual standard deviation, tend to the standard normal distribution function. -/
theorem tendsto_cdf_of_tendsto_mgf {s : ℕ → Finset ℕ} {w y : ℕ → ℕ → ℝ}
    (hw : ∀ n, ∀ j ∈ s n, 0 ≤ w n j) (hw1 : ∀ n, ∑ j ∈ s n, w n j = 1)
    (h : ∀ t : ℝ, Tendsto (fun n => ∑ j ∈ s n, w n j * Real.exp (t * y n j)) atTop
      (𝓝 (Real.exp (t ^ 2 / 2)))) {m v : ℕ → ℝ} (hm : ∀ n, m n = ∑ j ∈ s n, w n j * y n j)
    (hv : ∀ n, v n = ∑ j ∈ s n, w n j * (y n j - m n) ^ 2) (x : ℝ) :
    Tendsto (fun n => ∑ j ∈ s n with (y n j - m n) / √(v n) ≤ x, w n j) atTop
      (𝓝 (ProbabilityTheory.gaussianReal 0 1 (Set.Iic x)).toReal) := by
  have hm0 : Tendsto m atTop (𝓝 0) := by
    have h1 := moment_tendsto hw h 1
    rw [show gaussCoeff 1 = 0 from gaussCoeff_odd 0] at h1
    refine h1.congr fun n => ?_
    simp [moment, hm]
  have hv1 : Tendsto v atTop (𝓝 1) := by
    have h2 := (moment_tendsto hw h 2).const_mul 2
    have h3 : 2 * gaussCoeff 2 = 1 := by
      have := gaussCoeff_two_mul 1
      norm_num at this
      rw [this]; norm_num
    rw [h3] at h2
    have h4 := h2.sub (hm0.pow 2)
    rw [zero_pow two_ne_zero, sub_zero] at h4
    refine h4.congr fun n => ?_
    have h5 : ∑ j ∈ s n, w n j * (y n j - m n) ^ 2 =
        ∑ j ∈ s n, w n j * y n j ^ 2 - 2 * m n * ∑ j ∈ s n, w n j * y n j
          + m n ^ 2 * ∑ j ∈ s n, w n j := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hv, h5, hw1, ← hm]
    simp only [moment, Nat.factorial_two, Nat.cast_ofNat]
    ring
  have hsqrt : Tendsto (fun n => √(v n)) atTop (𝓝 1) := by
    simpa using hv1.sqrt
  have hP : ∀ n, MeasureTheory.IsProbabilityMeasure
      (pointLaw (s n) (w n) fun j => (y n j - m n) / √(v n)) := fun n =>
    pointLaw_isProbabilityMeasure _ (hw n) (hw1 n)
  let μ : ℕ → MeasureTheory.ProbabilityMeasure ℝ := fun n =>
    ⟨pointLaw (s n) (w n) fun j => (y n j - m n) / √(v n), hP n⟩
  let γ : MeasureTheory.ProbabilityMeasure ℝ := ⟨ProbabilityTheory.gaussianReal 0 1, inferInstance⟩
  have hweak : Tendsto μ atTop (𝓝 γ) := by
    refine MeasureTheory.ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
    change Tendsto (fun n => MeasureTheory.charFun
      (pointLaw (s n) (w n) fun j => (y n j - m n) / √(v n)) t) atTop
      (𝓝 (MeasureTheory.charFun (ProbabilityTheory.gaussianReal 0 1) t))
    rw [ProbabilityTheory.charFun_gaussianReal]
    have ht : Tendsto (fun n => t / √(v n)) atTop (𝓝 t) := by
      have h1 : Tendsto (fun n => t / √(v n)) atTop (𝓝 (t / 1)) :=
        tendsto_const_nhds.div hsqrt one_ne_zero
      rwa [div_one] at h1
    have hz : Tendsto (fun n => ((t / √(v n) : ℝ) : ℂ) * Complex.I) atTop
        (𝓝 ((t : ℂ) * Complex.I)) :=
      ((Complex.continuous_ofReal.tendsto _).comp ht).mul_const _
    have hfac : Tendsto (fun n => Complex.exp (-(((t / √(v n) * m n : ℝ) : ℂ) * Complex.I))) atTop
        (𝓝 1) := by
      have h1 : Tendsto (fun n => t / √(v n) * m n) atTop (𝓝 (t * 0)) := ht.mul hm0
      have h2 : Tendsto (fun n => Complex.exp (-(((t / √(v n) * m n : ℝ) : ℂ) * Complex.I))) atTop
          (𝓝 (Complex.exp (-(((t * 0 : ℝ) : ℂ) * Complex.I)))) :=
        (Complex.continuous_exp.tendsto _).comp
          (((Complex.continuous_ofReal.tendsto _).comp h1).mul_const Complex.I).neg
      simpa only [mul_zero, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero] using h2
    have hmain := hfac.mul (cexp_sum_tendsto hw h hz)
    have hlim : (1 : ℂ) * Complex.exp (((t : ℂ) * Complex.I) ^ 2 / 2) =
        Complex.exp (t * (0 : ℝ) * Complex.I - (1 : NNReal) * t ^ 2 / 2) := by
      rw [one_mul, mul_pow, Complex.I_sq]
      congr 1
      push_cast
      ring
    rw [hlim] at hmain
    refine hmain.congr fun n => ?_
    rw [pointLaw_charFun _ (hw n), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hfr : (γ : MeasureTheory.Measure ℝ) (frontier (Set.Iic x)) = 0 := by
    have := ProbabilityTheory.nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    rw [frontier_Iic]
    exact MeasureTheory.measure_singleton (μ := ProbabilityTheory.gaussianReal 0 1) x
  have hset := MeasureTheory.ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    hweak hfr
  have hreal := (ENNReal.tendsto_toReal (MeasureTheory.measure_ne_top _ _)).comp hset
  refine hreal.congr fun n => ?_
  exact pointLaw_Iic _ (hw n) x

theorem sum_mass {P : Polynomial ℝ} (hP : 0 < P.eval 1) : ∑ j ∈ P.support, mass P j = 1 := by
  have h : P.eval 1 = ∑ j ∈ P.support, P.coeff j := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum]
    simp
  simp only [mass]
  rw [← Finset.sum_div, ← h, div_self hP.ne']

theorem sum_mass_mul_exp (P : Polynomial ℝ) (a b t : ℝ) :
    ∑ j ∈ P.support, mass P j * Real.exp (t * (((j : ℝ) - a) / b)) =
      Real.exp (-(t / b * a)) * (P.eval (Real.exp (t / b)) / P.eval 1) := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : Real.exp (t * (((j : ℝ) - a) / b)) =
      Real.exp (-(t / b * a)) * Real.exp (t / b) ^ j := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  rw [h, mass]
  ring

/-- Transfer theorem for coefficient distributions: a normal limit for the moment generating
functions with some centring `a` and some scaling `b` gives the normal limit after standardising
by the actual mean and standard deviation. -/
theorem tendsto_standardizedCDF {P : ℕ → Polynomial ℝ} {a b : ℕ → ℝ}
    (hP : ∀ᶠ n in atTop, ∀ j, 0 ≤ (P n).coeff j) (hP1 : ∀ᶠ n in atTop, 0 < (P n).eval 1)
    (hb : ∀ᶠ n in atTop, 0 < b n)
    (h : ∀ t : ℝ, Tendsto (fun n => Real.exp (-(t / b n * a n)) *
      ((P n).eval (Real.exp (t / b n)) / (P n).eval 1)) atTop (𝓝 (Real.exp (t ^ 2 / 2))))
    (x : ℝ) :
    Tendsto (fun n => standardizedCDF (P n) x) atTop
      (𝓝 (ProbabilityTheory.gaussianReal 0 1 (Set.Iic x)).toReal) := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hP.and (hP1.and hb))
  rw [← tendsto_add_atTop_iff_nat n₀]
  have hc : ∀ n, ∀ j, 0 ≤ (P (n + n₀)).coeff j := fun n => (hn₀ _ (Nat.le_add_left _ _)).1
  have h1 : ∀ n, 0 < (P (n + n₀)).eval 1 := fun n => (hn₀ _ (Nat.le_add_left _ _)).2.1
  have hb' : ∀ n, 0 < b (n + n₀) := fun n => (hn₀ _ (Nat.le_add_left _ _)).2.2
  have hm : ∀ n, (mean (P (n + n₀)) - a (n + n₀)) / b (n + n₀) =
      ∑ j ∈ (P (n + n₀)).support, mass (P (n + n₀)) j * (((j : ℝ) - a (n + n₀)) / b (n + n₀)) :=
    fun n => by
      have h2 : ∑ j ∈ (P (n + n₀)).support,
          mass (P (n + n₀)) j * (((j : ℝ) - a (n + n₀)) / b (n + n₀)) =
          (∑ j ∈ (P (n + n₀)).support, (j : ℝ) * mass (P (n + n₀)) j -
            a (n + n₀) * ∑ j ∈ (P (n + n₀)).support, mass (P (n + n₀)) j) / b (n + n₀) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h2, sum_mass (h1 n), mul_one, mean]
  have hv : ∀ n, variance (P (n + n₀)) / b (n + n₀) ^ 2 =
      ∑ j ∈ (P (n + n₀)).support, mass (P (n + n₀)) j * (((j : ℝ) - a (n + n₀)) / b (n + n₀) -
        (mean (P (n + n₀)) - a (n + n₀)) / b (n + n₀)) ^ 2 := fun n => by
    rw [variance, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hmain := tendsto_cdf_of_tendsto_mgf
    (s := fun n => (P (n + n₀)).support) (w := fun n j => mass (P (n + n₀)) j)
    (y := fun n j => ((j : ℝ) - a (n + n₀)) / b (n + n₀))
    (fun n j _ => div_nonneg (hc n j) (h1 n).le) (fun n => sum_mass (h1 n))
    (fun t => by
      refine ((h t).comp (tendsto_add_atTop_nat n₀)).congr fun n => ?_
      exact (sum_mass_mul_exp _ _ _ _).symm) hm hv x
  refine hmain.congr fun n => ?_
  rw [standardizedCDF]
  refine Finset.sum_congr (Finset.filter_congr fun j _ => ?_) fun _ _ => rfl
  rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (hb' n).le, ← sub_div, sub_sub_sub_cancel_right,
    div_div_div_cancel_right₀ (hb' n).ne']

/-! ### The saddle-point integral -/

theorem scale_bounds {N σ V c₁ : ℝ} (hN : 0 < N) (hc₁ : 0 < c₁) (hσ : 0 < σ)
    (h1 : c₁ * N ≤ σ ^ 2) (h2 : c₁ * N ^ 3 ≤ V) :
    σ⁻¹ ≤ (√(c₁ * N))⁻¹ ∧ N / √V ≤ (√(c₁ * N))⁻¹ := by
  have h0 : 0 < c₁ * N := by positivity
  have hV : 0 < V := lt_of_lt_of_le (by positivity) h2
  constructor
  · exact inv_anti₀ (Real.sqrt_pos.2 h0) (Real.sqrt_le_iff.2 ⟨hσ.le, h1⟩)
  · rw [div_le_iff₀ (Real.sqrt_pos.2 hV), inv_mul_eq_div, le_div_iff₀ (Real.sqrt_pos.2 h0)]
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt h0.le]
    calc N ^ 2 * (c₁ * N) = c₁ * N ^ 3 := by ring
      _ ≤ V := h2

theorem integral_gaussian_shift (β δ : ℝ) :
    ∫ s : ℝ, Complex.exp (-(1 / 2 : ℂ) * (s : ℂ) ^ 2 + (β * Complex.I) * s + δ) =
      ((√(2 * Real.pi) * Real.exp (δ - β ^ 2 / 2) : ℝ) : ℂ) := by
  rw [integral_cexp_quadratic (by norm_num)]
  have h1 : ((Real.pi : ℂ) / -(-(1 / 2 : ℂ))) ^ (1 / 2 : ℂ) = ((√(2 * Real.pi) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    congr 1
    · push_cast; ring
    · push_cast; ring
  rw [h1]
  push_cast
  congr 2
  rw [mul_pow, Complex.I_sq]
  ring

/-- Dominated convergence for the Fourier integral at a saddle point. The function `G n u h` is
arbitrary; in the application it is a product of `L n` factors, and `N n` is a fixed multiple of
`L n`. Near the origin it is the exponential of a quadratic polynomial up to a cubic error, and on
the rest of the period it is dominated by a Gaussian. The integral is compared with the explicit
Gaussian that has the same quadratic coefficients, so no limits of these coefficients are needed. -/
theorem saddle_point_limit {G : ℕ → ℝ → ℝ → ℂ} {N m μ σ c d V : ℕ → ℝ} {r C c₀ c₁ C₂ : ℝ}
    (hr : 0 < r) (hC : 0 ≤ C) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hC₂ : 0 ≤ C₂)
    (hN : Tendsto N atTop atTop)
    (hmeas : ∀ n h, Measurable fun u => G n u h)
    (hσ : ∀ᶠ n in atTop, 0 < σ n ∧ c₁ * N n ≤ σ n ^ 2)
    (hV : ∀ᶠ n in atTop, V n = d n - (c n / σ n) ^ 2 ∧ c₁ * N n ^ 3 ≤ V n)
    (hd : ∀ᶠ n in atTop, d n ≤ C₂ * N n ^ 3)
    (hexp : ∀ᶠ n in atTop, ∀ u h : ℝ, |u| + |h| * N n ≤ r → ∃ E : ℂ,
      ‖E‖ ≤ C * N n * (|u| + |h| * N n) ^ 3 ∧
      G n u h = Complex.exp ((u * m n : ℝ) * Complex.I + (h * μ n : ℝ) - (u ^ 2 * σ n ^ 2 / 2 : ℝ)
        + (u * h * c n : ℝ) * Complex.I + (h ^ 2 * d n / 2 : ℝ) + E))
    (hdec : ∀ᶠ n in atTop, ∀ u h : ℝ, |u| ≤ Real.pi → |h| * N n ≤ r →
      ‖G n u h‖ ≤ ‖G n 0 h‖ * Real.exp (-(c₀ * σ n ^ 2 * u ^ 2)))
    (t : ℝ) :
    Tendsto (fun n => (σ n : ℂ) * ∫ u in (-Real.pi)..Real.pi,
      Complex.exp (-((u * m n : ℝ) * Complex.I + (t / √(V n) * μ n : ℝ))) * G n u (t / √(V n)))
      atTop (𝓝 ((√(2 * Real.pi) * Real.exp (t ^ 2 / 2) : ℝ) : ℂ)) := by
  set ε : ℕ → ℝ := fun n => (√(c₁ * N n))⁻¹ with hεdef
  have hε : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (hN.const_mul_atTop hc₁))
  set h : ℕ → ℝ := fun n => t / √(V n) with hhdef
  set f : ℕ → ℝ → ℂ := fun n => (Set.Ioc (-Real.pi * σ n) (Real.pi * σ n)).indicator fun s =>
    Complex.exp (-((s / σ n * m n : ℝ) * Complex.I + (h n * μ n : ℝ))) * G n (s / σ n) (h n)
    with hfdef
  set g : ℕ → ℝ → ℂ := fun n s => Complex.exp (-(1 / 2 : ℂ) * (s : ℂ) ^ 2 +
    ((h n * (c n / σ n) : ℝ) * Complex.I) * s + (h n ^ 2 * d n / 2 : ℝ)) with hgdef
  set K : ℝ := Real.exp (t ^ 2 * (C₂ / c₁) / 2) with hKdef
  -- The basic estimates, valid for all large `n`.
  have hbasic : ∀ᶠ n in atTop, 0 < N n ∧ 0 < σ n ∧ 0 < V n ∧ (σ n)⁻¹ ≤ ε n ∧
      |h n| * N n ≤ |t| * ε n ∧ N n * ε n ^ 2 = c₁⁻¹ ∧ h n ^ 2 * d n / 2 ≤ t ^ 2 * (C₂ / c₁) / 2 ∧
      h n ^ 2 * V n = t ^ 2 := by
    filter_upwards [hN.eventually_gt_atTop 0, hσ, hV, hd] with n hn0 hn1 hn2 hn3
    have hV0 : 0 < V n := lt_of_lt_of_le (by positivity) hn2.2
    obtain ⟨h1, h2⟩ := scale_bounds hn0 hc₁ hn1.1 hn1.2 hn2.2
    refine ⟨hn0, hn1.1, hV0, h1, ?_, ?_, ?_, ?_⟩
    · calc |h n| * N n = |t| * (N n / √(V n)) := by
            simp only [hhdef, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]; ring
        _ ≤ |t| * ε n := by gcongr
    · simp only [hεdef]
      rw [inv_pow, Real.sq_sqrt (by positivity)]
      field_simp
    · have h3 : d n / V n ≤ C₂ / c₁ := by
        rw [div_le_div_iff₀ hV0 hc₁]
        calc d n * c₁ ≤ C₂ * N n ^ 3 * c₁ := by gcongr
          _ = C₂ * (c₁ * N n ^ 3) := by ring
          _ ≤ C₂ * V n := by gcongr; exact hn2.2
      calc h n ^ 2 * d n / 2 = t ^ 2 * (d n / V n) / 2 := by
            simp only [hhdef, div_pow, Real.sq_sqrt hV0.le]; ring
        _ ≤ t ^ 2 * (C₂ / c₁) / 2 := by gcongr
    · simp only [hhdef, div_pow, Real.sq_sqrt hV0.le]
      exact div_mul_cancel₀ _ hV0.ne'
  -- The cubic error is small on bounded sets.
  have herr : ∀ S : ℝ, 0 ≤ S → ∀ᶠ n in atTop, ∀ u : ℝ, |u| ≤ S * ε n →
      |u| + |h n| * N n ≤ r ∧
      C * N n * (|u| + |h n| * N n) ^ 3 ≤ C * (S + |t|) ^ 3 * c₁⁻¹ * ε n := by
    intro S hS
    have h1 : Tendsto (fun n => (S + |t|) * ε n) atTop (𝓝 0) := by
      have := hε.const_mul (S + |t|)
      rwa [mul_zero] at this
    filter_upwards [hbasic, h1.eventually_le_const hr] with n hn hn1 u hu
    obtain ⟨hn0, _, _, _, hh, hNε, _, _⟩ := hn
    have hsum : |u| + |h n| * N n ≤ (S + |t|) * ε n := by
      rw [add_mul]; exact add_le_add hu hh
    refine ⟨hsum.trans hn1, ?_⟩
    calc C * N n * (|u| + |h n| * N n) ^ 3 ≤ C * N n * ((S + |t|) * ε n) ^ 3 := by gcongr
      _ = C * (S + |t|) ^ 3 * (N n * ε n ^ 2) * ε n := by ring
      _ = _ := by rw [hNε]
  -- Domination of `f`.
  have hfdom : ∀ᶠ n in atTop, ∀ s : ℝ, ‖f n s‖ ≤ K * Real.exp 1 * Real.exp (-c₀ * s ^ 2) := by
    have hsmall : Tendsto (fun n => C * (0 + |t|) ^ 3 * c₁⁻¹ * ε n) atTop (𝓝 0) := by
      have := hε.const_mul (C * (0 + |t|) ^ 3 * c₁⁻¹)
      rwa [mul_zero] at this
    filter_upwards [hbasic, herr 0 le_rfl, hexp, hdec, hsmall.eventually_le_const one_pos]
      with n hn hn1 hn2 hn3 hn4 s
    obtain ⟨hn0, hσ0, _, _, _, _, hhd, _⟩ := hn
    have hpos : 0 ≤ K * Real.exp 1 * Real.exp (-c₀ * s ^ 2) := by positivity
    simp only [hfdef]
    by_cases hs : s ∈ Set.Ioc (-Real.pi * σ n) (Real.pi * σ n)
    swap
    · rw [Set.indicator_of_notMem hs, norm_zero]; exact hpos
    rw [Set.indicator_of_mem hs]
    obtain ⟨hr1, hE1⟩ := hn1 0 (by simp)
    obtain ⟨E, hE, hG⟩ := hn2 0 (h n) hr1
    have hu : |s / σ n| ≤ Real.pi := by
      rw [abs_div, abs_of_pos hσ0, div_le_iff₀ hσ0, abs_le]
      exact ⟨by linarith [hs.1], hs.2⟩
    have hhr : |h n| * N n ≤ r := by simpa using hr1
    have hG0 : ‖G n 0 (h n)‖ ≤ Real.exp (h n * μ n) * (K * Real.exp 1) := by
      rw [hG, Complex.norm_exp, hKdef, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h1 : E.re ≤ 1 := (Complex.re_le_norm E).trans (hE.trans (hE1.trans hn4))
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, zero_pow two_ne_zero,
        zero_div, add_zero]
      linarith
    have h2 := hn3 (s / σ n) (h n) hu hhr
    have h3 : c₀ * σ n ^ 2 * (s / σ n) ^ 2 = c₀ * s ^ 2 := by
      field_simp
    rw [h3] at h2
    rw [norm_mul, Complex.norm_exp]
    have h4 : (-(((s / σ n * m n : ℝ) : ℂ) * Complex.I + ((h n * μ n : ℝ) : ℂ))).re =
        -(h n * μ n) := by
      simp only [Complex.neg_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, zero_add]
    rw [h4]
    calc Real.exp (-(h n * μ n)) * ‖G n (s / σ n) (h n)‖
        ≤ Real.exp (-(h n * μ n)) *
          (Real.exp (h n * μ n) * (K * Real.exp 1) * Real.exp (-(c₀ * s ^ 2))) := by
          gcongr
          exact h2.trans (by gcongr)
      _ = (Real.exp (-(h n * μ n)) * Real.exp (h n * μ n)) *
          (K * Real.exp 1 * Real.exp (-(c₀ * s ^ 2))) := by ring
      _ = K * Real.exp 1 * Real.exp (-c₀ * s ^ 2) := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, neg_mul]
  -- Size of `g`.
  have hgnorm : ∀ᶠ n in atTop, ∀ s : ℝ, ‖g n s‖ ≤ K * Real.exp (-(1 / 2) * s ^ 2) := by
    filter_upwards [hbasic] with n hn s
    obtain ⟨_, _, _, _, _, _, hhd, _⟩ := hn
    simp only [hgdef]
    rw [Complex.norm_exp, hKdef, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : (-(1 / 2 : ℂ) * (s : ℂ) ^ 2 + ((h n * (c n / σ n) : ℝ) * Complex.I) * s +
        (h n ^ 2 * d n / 2 : ℝ)).re = -(1 / 2) * s ^ 2 + h n ^ 2 * d n / 2 := by
      have h2 : (-(1 / 2 : ℂ) * (s : ℂ) ^ 2) = ((-(1 / 2) * s ^ 2 : ℝ) : ℂ) := by push_cast; ring
      have h3 : ((h n * (c n / σ n) : ℝ) * Complex.I) * (s : ℂ) =
          ((h n * (c n / σ n) * s : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h2, h3, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
        add_zero, Complex.ofReal_re, Complex.ofReal_re]
    rw [h1]
    linarith
  -- Pointwise comparison of `f` and `g`.
  have hpoint : ∀ s : ℝ, Tendsto (fun n => f n s - g n s) atTop (𝓝 0) := by
    intro s
    have hb0 : Tendsto (fun n => C * (|s| + |t|) ^ 3 * c₁⁻¹ * ε n) atTop (𝓝 0) := by
      have := hε.const_mul (C * (|s| + |t|) ^ 3 * c₁⁻¹)
      rwa [mul_zero] at this
    have hb1 : Tendsto (fun n => K * Real.exp (-(1 / 2) * s ^ 2) *
        (2 * (C * (|s| + |t|) ^ 3 * c₁⁻¹ * ε n))) atTop (𝓝 0) := by
      have := (hb0.const_mul 2).const_mul (K * Real.exp (-(1 / 2) * s ^ 2))
      rwa [mul_zero, mul_zero] at this
    have hb2 : Tendsto (fun n => |s| * ε n) atTop (𝓝 0) := by
      have := hε.const_mul |s|
      rwa [mul_zero] at this
    refine squeeze_zero_norm' ?_ hb1
    filter_upwards [hbasic, herr |s| (abs_nonneg s), hexp, hgnorm,
      hb0.eventually_le_const one_pos, hb2.eventually_lt_const Real.pi_pos]
      with n hn hn1 hn2 hn3 hn4 hn5
    obtain ⟨hn0, hσ0, _, hσε, _, _, _, _⟩ := hn
    have hu : |s / σ n| ≤ |s| * ε n := by
      rw [abs_div, abs_of_pos hσ0, div_eq_mul_inv]
      gcongr
    have hs : s ∈ Set.Ioc (-Real.pi * σ n) (Real.pi * σ n) := by
      have h1 : |s / σ n| < Real.pi := hu.trans_lt hn5
      rw [abs_div, abs_of_pos hσ0, div_lt_iff₀ hσ0, abs_lt] at h1
      exact ⟨by linarith [h1.1], h1.2.le⟩
    obtain ⟨hr1, hE1⟩ := hn1 _ hu
    obtain ⟨E, hE, hG⟩ := hn2 _ _ hr1
    have hE2 : ‖E‖ ≤ C * (|s| + |t|) ^ 3 * c₁⁻¹ * ε n := hE.trans hE1
    have hfg : f n s = g n s * Complex.exp E := by
      simp only [hfdef, hgdef]
      rw [Set.indicator_of_mem hs, hG, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hσc : (σ n : ℂ) ≠ 0 := by exact_mod_cast hσ0.ne'
      push_cast
      field_simp
      ring
    rw [hfg, ← mul_sub_one, norm_mul]
    have h6 := Complex.norm_exp_sub_one_le (hE2.trans hn4)
    exact mul_le_mul (hn3 s) (h6.trans (by gcongr)) (norm_nonneg _) (by positivity)
  have hfmeas : ∀ n, Measurable (f n) := fun n => by
    refine Measurable.indicator ?_ measurableSet_Ioc
    refine Measurable.mul ?_ ((hmeas n (h n)).comp (measurable_id.div_const _))
    fun_prop
  have hgmeas : ∀ n, Measurable (g n) := fun n => by
    simp only [hgdef]; fun_prop
  have hint1 : MeasureTheory.Integrable fun s : ℝ => K * Real.exp 1 * Real.exp (-c₀ * s ^ 2) :=
    (integrable_exp_neg_mul_sq hc₀).const_mul _
  have hint2 : MeasureTheory.Integrable fun s : ℝ => K * Real.exp (-(1 / 2) * s ^ 2) :=
    (integrable_exp_neg_mul_sq (by norm_num)).const_mul _
  have hdiff : Tendsto (fun n => ∫ s, (f n s - g n s)) atTop (𝓝 0) := by
    have := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (μ := MeasureTheory.volume) (F := fun n s => f n s - g n s) (f := fun _ => (0 : ℂ))
      (fun s : ℝ => K * Real.exp 1 * Real.exp (-c₀ * s ^ 2) + K * Real.exp (-(1 / 2) * s ^ 2))
      (l := atTop)
      (.of_forall fun n => ((hfmeas n).sub (hgmeas n)).aestronglyMeasurable)
      (by
        filter_upwards [hfdom, hgnorm] with n h1 h2
        exact .of_forall fun s => (norm_sub_le _ _).trans (add_le_add (h1 s) (h2 s)))
      (hint1.add hint2) (.of_forall hpoint)
    simpa using this
  have hsum := hdiff.add_const ((√(2 * Real.pi) * Real.exp (t ^ 2 / 2) : ℝ) : ℂ)
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [hbasic, hfdom, hgnorm, hV] with n hn hn1 hn2 hn3
  obtain ⟨_, hσ0, _, _, _, _, _, hhV⟩ := hn
  have hf : MeasureTheory.Integrable (f n) :=
    hint1.mono' (hfmeas n).aestronglyMeasurable (.of_forall hn1)
  have hg : MeasureTheory.Integrable (g n) :=
    hint2.mono' (hgmeas n).aestronglyMeasurable (.of_forall hn2)
  have hgint : ∫ s, g n s = ((√(2 * Real.pi) * Real.exp (t ^ 2 / 2) : ℝ) : ℂ) := by
    simp only [hgdef]
    rw [integral_gaussian_shift]
    congr 3
    rw [← hhV, hn3.1]
    ring
  rw [MeasureTheory.integral_sub hf hg, hgint, sub_add_cancel]
  simp only [hfdef]
  rw [MeasureTheory.integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (by nlinarith [Real.pi_pos])]
  have hcomp := intervalIntegral.integral_comp_div (a := -Real.pi * σ n) (b := Real.pi * σ n)
    (fun u : ℝ => Complex.exp (-((u * m n : ℝ) * Complex.I + (h n * μ n : ℝ))) * G n u (h n))
    hσ0.ne'
  rw [hcomp, mul_div_cancel_right₀ _ hσ0.ne', mul_div_cancel_right₀ _ hσ0.ne', Complex.real_smul]

/-! ### The factor of a single index -/

/-- One factor of the generating function, normalised at `u = h = 0`. The inner quotient is the
average of `exp (i u + h l)` over `l < a`. -/
noncomputable def markFactor (κ : ℝ) (a : ℕ) (u h : ℝ) : ℂ :=
  1 + κ * ((∑ l ∈ Finset.range a, Complex.exp (u * Complex.I + h * l)) / a - 1)

theorem sum_range_cast (a : ℕ) : ∑ l ∈ Finset.range a, (l : ℂ) = a * (a - 1) / 2 := by
  induction a with
  | zero => simp
  | succ a ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem sum_range_cast_sq (a : ℕ) :
    ∑ l ∈ Finset.range a, (l : ℂ) ^ 2 = a * (a - 1) * (2 * a - 1) / 6 := by
  induction a with
  | zero => simp
  | succ a ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem sum_quadratic (a : ℕ) (x h : ℂ) :
    ∑ l ∈ Finset.range a, (1 + (x + h * l) + (x + h * l) ^ 2 / 2) =
      a * (1 + (x + h * (a - 1) / 2) + (x + h * (a - 1) / 2) ^ 2 / 2
        + h ^ 2 * (a ^ 2 - 1) / 24) := by
  have h1 : ∀ l : ℕ, 1 + (x + h * l) + (x + h * l) ^ 2 / 2 =
      (1 + x + x ^ 2 / 2) + (h + x * h) * l + h ^ 2 / 2 * (l : ℂ) ^ 2 := fun l => by ring
  simp only [h1]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_range_cast, sum_range_cast_sq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

theorem norm_exp_sub_quadratic_le {q : ℂ} (hq : ‖q‖ ≤ 1) :
    ‖Complex.exp q - (1 + q + q ^ 2 / 2)‖ ≤ ‖q‖ ^ 3 := by
  have h := Complex.exp_bound hq (n := 3) (by norm_num)
  have h1 : ∑ m ∈ Finset.range 3, q ^ m / (m.factorial : ℂ) = 1 + q + q ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [h1] at h
  refine h.trans ?_
  have h2 : ((Nat.succ 3 : ℕ) : ℝ) * ((Nat.factorial 3 : ℕ) * (3 : ℕ) : ℝ)⁻¹ ≤ 1 := by
    norm_num [Nat.factorial]
  calc ‖q‖ ^ 3 * (((Nat.succ 3 : ℕ) : ℝ) * ((Nat.factorial 3 : ℕ) * (3 : ℕ) : ℝ)⁻¹)
      ≤ ‖q‖ ^ 3 * 1 := by gcongr
    _ = ‖q‖ ^ 3 := mul_one _

/-- The average of the exponentials up to third order. -/
theorem average_expansion {a : ℕ} (ha : 1 ≤ a) {u h : ℝ} (hy : |u| + |h| * a ≤ 1) :
    ‖(∑ l ∈ Finset.range a, Complex.exp (u * Complex.I + h * l)) / a -
      (1 + (u * Complex.I + h * (a - 1) / 2) + (u * Complex.I + h * (a - 1) / 2) ^ 2 / 2
        + h ^ 2 * (a ^ 2 - 1) / 24)‖ ≤ (|u| + |h| * a) ^ 3 := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
  have h1 : (∑ l ∈ Finset.range a, Complex.exp (u * Complex.I + h * l)) / a -
      (1 + (u * Complex.I + h * (a - 1) / 2) + (u * Complex.I + h * (a - 1) / 2) ^ 2 / 2
        + h ^ 2 * (a ^ 2 - 1) / 24) =
      (∑ l ∈ Finset.range a, (Complex.exp (u * Complex.I + h * l) -
        (1 + (u * Complex.I + h * l) + (u * Complex.I + h * l) ^ 2 / 2))) / a := by
    rw [Finset.sum_sub_distrib, sum_quadratic, sub_div, mul_div_cancel_left₀ _ hac]
  rw [h1, norm_div, Complex.norm_natCast, div_le_iff₀ ha0]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ l ∈ Finset.range a, ‖Complex.exp (u * Complex.I + h * l) -
        (1 + (u * Complex.I + h * l) + (u * Complex.I + h * l) ^ 2 / 2)‖
      ≤ ∑ _l ∈ Finset.range a, (|u| + |h| * a) ^ 3 := by
        refine Finset.sum_le_sum fun l hl => ?_
        have hl' : (l : ℝ) ≤ a := by exact_mod_cast (Finset.mem_range.1 hl).le
        have hq : ‖(u : ℂ) * Complex.I + h * l‖ ≤ |u| + |h| * a := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
            Complex.norm_natCast, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
          gcongr
        exact (norm_exp_sub_quadratic_le (hq.trans hy)).trans (by gcongr)
    _ = (|u| + |h| * a) ^ 3 * a := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]

/-- Second-order expansion of the logarithm of one factor, uniform for `|κ| ≤ R`. -/
theorem markFactor_expansion {R κ : ℝ} (hκ : |κ| ≤ R) {a : ℕ} (ha : 1 ≤ a) {u h : ℝ}
    (hy : |u| + |h| * a ≤ 1 / (6 * (R + 1))) :
    ∃ E : ℂ, ‖E‖ ≤ (R + 2 * R ^ 2 + 4 * R ^ 3) * (|u| + |h| * a) ^ 3 ∧
      markFactor κ a u h = Complex.exp (κ * (u * Complex.I + h * (a - 1) / 2)
        + κ * (1 - κ) * (u * Complex.I + h * (a - 1) / 2) ^ 2 / 2
        + κ * h ^ 2 * (a ^ 2 - 1) / 24 + E) := by
  have hR : 0 ≤ R := (abs_nonneg κ).trans hκ
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  set y : ℝ := |u| + |h| * a with hydef
  have hy0 : 0 ≤ y := by positivity
  have hyR : y * (6 * (R + 1)) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at hy
  have hRy : R * y ≤ 1 / 6 := by nlinarith
  have hy6 : y ≤ 1 / 6 := by nlinarith
  set θ : ℂ := u * Complex.I + h * (a - 1) / 2 with hθdef
  set p : ℂ := (h : ℂ) ^ 2 * (a ^ 2 - 1) / 24 with hpdef
  set z : ℂ := (∑ l ∈ Finset.range a, Complex.exp (u * Complex.I + h * l)) / a - 1 with hzdef
  set e : ℂ := z - (θ + θ ^ 2 / 2 + p) with hedef
  have he : ‖e‖ ≤ y ^ 3 := by
    have := average_expansion ha (hy6.trans (by norm_num))
    refine le_trans (le_of_eq ?_) this
    congr 1
    simp only [hedef, hzdef, hθdef, hpdef]
    ring
  have hθ : ‖θ‖ ≤ y := by
    have h1 : θ = u * Complex.I + ((h * ((a - 1) / 2) : ℝ) : ℂ) := by
      simp only [hθdef]; push_cast; ring
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real, mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (a - 1) / 2 by linarith)]
    simp only [hydef]
    gcongr
    linarith
  have hp : ‖p‖ ≤ y ^ 2 / 24 := by
    have h1 : p = ((h ^ 2 * ((a : ℝ) ^ 2 - 1) / 24 : ℝ) : ℂ) := by
      simp only [hpdef]; push_cast; ring
    have h2 : (0 : ℝ) ≤ (a : ℝ) ^ 2 - 1 := by nlinarith
    rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h3 : h ^ 2 * (a : ℝ) ^ 2 ≤ y ^ 2 := by
      rw [← sq_abs h, ← mul_pow]
      gcongr
      simp only [hydef]
      linarith [abs_nonneg u]
    nlinarith [sq_nonneg h]
  have hD : ‖z - θ‖ ≤ y ^ 2 := by
    have h1 : z - θ = θ ^ 2 / 2 + p + e := by simp only [hedef]; ring
    rw [h1]
    calc ‖θ ^ 2 / 2 + p + e‖ ≤ ‖θ ^ 2 / 2‖ + ‖p‖ + ‖e‖ := norm_add₃_le
      _ ≤ y ^ 2 / 2 + y ^ 2 / 24 + y ^ 3 := by
          gcongr
          rw [norm_div, norm_pow, Complex.norm_two]
          gcongr
      _ ≤ y ^ 2 := by nlinarith [sq_nonneg y]
  have hz : ‖z‖ ≤ 2 * y := by
    calc ‖z‖ = ‖(z - θ) + θ‖ := by rw [sub_add_cancel]
      _ ≤ y ^ 2 + y := (norm_add_le _ _).trans (add_le_add hD hθ)
      _ ≤ 2 * y := by nlinarith
  have hsq : ‖z ^ 2 - θ ^ 2‖ ≤ 3 * y ^ 3 := by
    have h1 : z ^ 2 - θ ^ 2 = (z - θ) * (z + θ) := by ring
    rw [h1, norm_mul]
    calc ‖z - θ‖ * ‖z + θ‖ ≤ y ^ 2 * (2 * y + y) := by
          gcongr
          exact (norm_add_le _ _).trans (add_le_add hz hθ)
      _ = 3 * y ^ 3 := by ring
  have hw : ‖(κ : ℂ) * z‖ ≤ 2 * (R * y) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |κ| * ‖z‖ ≤ R * (2 * y) := by gcongr
      _ = 2 * (R * y) := by ring
  have hw1 : ‖(κ : ℂ) * z‖ ≤ 1 / 3 := by linarith
  have hlog := Complex.norm_log_sub_logTaylor_le 2 (lt_of_le_of_lt hw1 (by norm_num))
  have hT : Complex.logTaylor (2 + 1) ((κ : ℂ) * z) = κ * z - (κ * z) ^ 2 / 2 := by
    simp [Complex.logTaylor_succ, Complex.logTaylor_zero]
    ring
  rw [hT] at hlog
  set e₂ : ℂ := Complex.log (1 + κ * z) - (κ * z - (κ * z) ^ 2 / 2) with he₂def
  have he₂ : ‖e₂‖ ≤ 4 * R ^ 3 * y ^ 3 := by
    refine hlog.trans ?_
    have h1 : (1 - ‖(κ : ℂ) * z‖)⁻¹ ≤ 3 / 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    calc ‖(κ : ℂ) * z‖ ^ (2 + 1) * (1 - ‖(κ : ℂ) * z‖)⁻¹ / ((2 : ℕ) + 1)
        ≤ (2 * (R * y)) ^ (2 + 1) * (3 / 2) / ((2 : ℕ) + 1) := by
          have h2 : 0 ≤ (1 - ‖(κ : ℂ) * z‖)⁻¹ := inv_nonneg.2 (by linarith)
          gcongr
      _ = 4 * R ^ 3 * y ^ 3 := by norm_num; ring
  have hne : 1 + (κ : ℂ) * z ≠ 0 := by
    intro h0
    have h1 : (κ : ℂ) * z = -1 := by linear_combination h0
    rw [h1, norm_neg, norm_one] at hw1
    norm_num at hw1
  refine ⟨κ * e - κ ^ 2 * (z ^ 2 - θ ^ 2) / 2 + e₂, ?_, ?_⟩
  · have h1 : ‖(κ : ℂ) * e‖ ≤ R * y ^ 3 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; gcongr
    have h2 : ‖(κ : ℂ) ^ 2 * (z ^ 2 - θ ^ 2) / 2‖ ≤ 2 * R ^ 2 * y ^ 3 := by
      rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_two]
      calc |κ| ^ 2 * ‖z ^ 2 - θ ^ 2‖ / 2 ≤ R ^ 2 * (3 * y ^ 3) / 2 := by gcongr
        _ ≤ 2 * R ^ 2 * y ^ 3 := by nlinarith [mul_nonneg (sq_nonneg R) (pow_nonneg hy0 3)]
    calc ‖(κ : ℂ) * e - κ ^ 2 * (z ^ 2 - θ ^ 2) / 2 + e₂‖
        ≤ ‖(κ : ℂ) * e‖ + ‖(κ : ℂ) ^ 2 * (z ^ 2 - θ ^ 2) / 2‖ + ‖e₂‖ :=
          (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ ≤ R * y ^ 3 + 2 * R ^ 2 * y ^ 3 + 4 * R ^ 3 * y ^ 3 := by gcongr
      _ = _ := by ring
  · have h1 : markFactor κ a u h = Complex.exp (Complex.log (1 + κ * z)) := by
      rw [Complex.exp_log hne, markFactor]
    rw [h1]
    congr 1
    have h2 : Complex.log (1 + κ * z) = e₂ + (κ * z - (κ * z) ^ 2 / 2) := by
      simp only [he₂def]; ring
    have h3 : z = e + (θ + θ ^ 2 / 2 + p) := by simp only [hedef]; ring
    rw [h2, mul_pow]
    have h4 : (κ : ℂ) * z = κ * e + κ * (θ + θ ^ 2 / 2 + p) := by rw [← mul_add, ← h3]
    rw [h4]
    simp only [hpdef]
    ring

/-- The average of `exp (h l)` over `l < a`. -/
noncomputable def avgExp (a : ℕ) (h : ℝ) : ℝ := (∑ l ∈ Finset.range a, Real.exp (h * l)) / a

theorem markFactor_eq (κ : ℝ) (a : ℕ) (u h : ℝ) :
    markFactor κ a u h = 1 + κ * (avgExp a h * Complex.exp (u * Complex.I) - 1) := by
  have h1 : (∑ l ∈ Finset.range a, Complex.exp (u * Complex.I + h * l)) / a =
      avgExp a h * Complex.exp (u * Complex.I) := by
    rw [avgExp]
    push_cast
    rw [div_mul_eq_mul_div, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by rw [add_comm, Complex.exp_add]
  rw [markFactor, h1]

theorem abs_avgExp_sub_one_le {a : ℕ} (ha : 1 ≤ a) {h : ℝ} (hy : |h| * a ≤ 1) :
    |avgExp a h - 1| ≤ 2 * (|h| * a) := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have h1 : avgExp a h - 1 = (∑ l ∈ Finset.range a, (Real.exp (h * l) - 1)) / a := by
    rw [avgExp, Finset.sum_sub_distrib, sub_div]
    simp [ha0.ne']
  rw [h1, abs_div, Nat.abs_cast, div_le_iff₀ ha0]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ l ∈ Finset.range a, |Real.exp (h * l) - 1|
      ≤ ∑ _l ∈ Finset.range a, 2 * (|h| * a) := by
        refine Finset.sum_le_sum fun l hl => ?_
        have hl' : (l : ℝ) ≤ a := by exact_mod_cast (Finset.mem_range.1 hl).le
        have hq : |h * l| ≤ |h| * a := by
          rw [abs_mul, Nat.abs_cast]; gcongr
        exact (Real.abs_exp_sub_one_le (hq.trans hy)).trans (by gcongr)
    _ = 2 * (|h| * a) * a := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]

theorem norm_sq_markFactor (κ : ℝ) (a : ℕ) (u h : ℝ) :
    ‖markFactor κ a u h‖ ^ 2 = (1 - κ + κ * avgExp a h) ^ 2 -
      2 * (κ * (1 - κ)) * avgExp a h * (1 - Real.cos u) := by
  have h1 : markFactor κ a u h = ((1 - κ + κ * avgExp a h * Real.cos u : ℝ) : ℂ) +
      ((κ * avgExp a h * Real.sin u : ℝ) : ℂ) * Complex.I := by
    rw [markFactor_eq, Complex.exp_mul_I]
    push_cast
    ring
  rw [h1, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  linear_combination κ ^ 2 * avgExp a h ^ 2 * Real.sin_sq_add_cos_sq u

theorem norm_markFactor_zero (κ : ℝ) (a : ℕ) (h : ℝ) :
    ‖markFactor κ a 0 h‖ = |1 - κ + κ * avgExp a h| := by
  have h1 : markFactor κ a 0 h = ((1 - κ + κ * avgExp a h : ℝ) : ℂ) := by
    rw [markFactor_eq]; push_cast; rw [zero_mul, Complex.exp_zero]; ring
  rw [h1, Complex.norm_real, Real.norm_eq_abs]

theorem one_sub_cos_ge {u : ℝ} (hu : |u| ≤ Real.pi) : u ^ 2 / 8 ≤ 1 - Real.cos u := by
  have h1 := Real.cos_le_one_sub_mul_cos_sq hu
  have h2 : (1 : ℝ) / 8 ≤ 2 / Real.pi ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [Real.pi_le_four, Real.pi_pos]
  nlinarith [sq_nonneg u, mul_le_mul_of_nonneg_right h2 (sq_nonneg u)]

/-- Gaussian decay of one factor in the elementary case, where `κ` is a probability. -/
theorem markFactor_decay_elementary {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1) {a : ℕ} (ha : 1 ≤ a)
    {u h : ℝ} (hy : |h| * a ≤ 1 / 4) (hu : |u| ≤ Real.pi) :
    ‖markFactor κ a u h‖ ≤
      ‖markFactor κ a 0 h‖ * Real.exp (-(1 / 64 * (κ * (1 - κ)) * u ^ 2)) := by
  have hρ := abs_le.1 ((abs_avgExp_sub_one_le ha (hy.trans (by norm_num))).trans
    (show 2 * (|h| * a) ≤ 1 / 2 by linarith))
  have hcos := one_sub_cos_ge hu
  set ρ := avgExp a h with hρdef
  have hv : 0 ≤ κ * (1 - κ) := mul_nonneg h0 (by linarith)
  have hA1 : 1 / 2 ≤ 1 - κ + κ * ρ := by nlinarith
  have hA2 : 1 - κ + κ * ρ ≤ 3 / 2 := by nlinarith
  rw [norm_markFactor_zero, ← hρdef, abs_of_nonneg (by linarith)]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_sq_markFactor, ← hρdef, mul_pow, ← Real.exp_nat_mul]
  set A := 1 - κ + κ * ρ with hA
  set v := κ * (1 - κ) with hvdef
  have h2 : 1 - v * u ^ 2 / 32 ≤ Real.exp ((2 : ℕ) * -(1 / 64 * v * u ^ 2)) := by
    refine le_trans (le_of_eq ?_) (Real.add_one_le_exp _)
    push_cast; ring
  have h3 : A ^ 2 ≤ 9 / 4 := by nlinarith
  have h4 : v * (1 / 2 * (u ^ 2 / 8)) ≤ v * (ρ * (1 - Real.cos u)) := by
    refine mul_le_mul_of_nonneg_left ?_ hv
    exact mul_le_mul (by linarith [hρ.1]) hcos (by positivity) (by linarith [hρ.1])
  have h5 : A ^ 2 * (v * u ^ 2) ≤ 9 / 4 * (v * u ^ 2) := by gcongr
  calc A ^ 2 - 2 * v * ρ * (1 - Real.cos u) ≤ A ^ 2 * (1 - v * u ^ 2 / 32) := by nlinarith
    _ ≤ A ^ 2 * Real.exp ((2 : ℕ) * -(1 / 64 * v * u ^ 2)) := by gcongr

theorem sq_mul_exp_le {A B y K : ℝ} (hK : 0 < K) (hB : 0 ≤ B) (hy : y ≤ 16 * B / K)
    (hKB : 16 * (A ^ 2 + B) ≤ K) : A ^ 2 * Real.exp y ≤ A ^ 2 + B := by
  have h1 : y * (A ^ 2 + B) ≤ B := by
    calc y * (A ^ 2 + B) ≤ 16 * B / K * (A ^ 2 + B) := by gcongr
      _ = B * (16 * (A ^ 2 + B) / K) := by ring
      _ ≤ B * 1 := mul_le_mul_of_nonneg_left ((div_le_one hK).2 hKB) hB
      _ = B := mul_one B
  have h2 : A ^ 2 ≤ (A ^ 2 + B) * (1 - y) := by
    have h3 : (A ^ 2 + B) * (1 - y) = A ^ 2 + B - y * (A ^ 2 + B) := by ring
    linarith
  have h4 : (A ^ 2 + B) * (1 - y) ≤ (A ^ 2 + B) * Real.exp (-y) :=
    mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-y)]) (by positivity)
  calc A ^ 2 * Real.exp y ≤ (A ^ 2 + B) * Real.exp (-y) * Real.exp y :=
        mul_le_mul_of_nonneg_right (h2.trans h4) (Real.exp_pos y).le
    _ = A ^ 2 + B := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- Gaussian decay of one factor in the complete homogeneous case, where `ν` is the mean of a
geometric count. -/
theorem markFactor_decay_complete {R ν : ℝ} (h0 : 0 ≤ ν) (h1 : ν ≤ R) {a : ℕ} (ha : 1 ≤ a)
    {u h : ℝ} (hy : |h| * a ≤ 1 / (4 * (R + 1))) (hu : |u| ≤ Real.pi) :
    ‖markFactor (-ν) a u h‖⁻¹ ≤ ‖markFactor (-ν) a 0 h‖⁻¹ *
      Real.exp (-(1 / (36 + 96 * (R * (1 + R))) * (ν * (1 + ν)) * u ^ 2)) := by
  have hR : 0 ≤ R := h0.trans h1
  have hy' : |h| * a * (4 * (R + 1)) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at hy
  have hha : 0 ≤ |h| * a := by positivity
  have hyR : R * (2 * (|h| * a)) ≤ 1 / 2 := by nlinarith
  have hy4 : 2 * (|h| * a) ≤ 1 / 2 := by nlinarith
  have hρ0 := abs_avgExp_sub_one_le ha (show |h| * a ≤ 1 by linarith)
  have hρ := abs_le.1 (hρ0.trans hy4)
  have hcos := one_sub_cos_ge hu
  have hcos2 : 1 - Real.cos u ≤ 2 := by linarith [Real.neg_one_le_cos u]
  have hsq := norm_sq_markFactor (-ν) a u h
  rw [norm_markFactor_zero]
  generalize avgExp a h = ρ at *
  have hνρ : |ν * (ρ - 1)| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg h0]
    exact (mul_le_mul h1 hρ0 (abs_nonneg _) hR).trans hyR
  have hνρ' := abs_le.1 hνρ
  have hA1 : 1 / 2 ≤ 1 - -ν + -ν * ρ := by linarith [hνρ'.2]
  have hA2 : 1 - -ν + -ν * ρ ≤ 3 / 2 := by linarith [hνρ'.1]
  rw [abs_of_nonneg (by linarith)]
  generalize 1 - -ν + -ν * ρ = A at *
  have hv : 0 ≤ ν * (1 + ν) := by positivity
  have hvR : ν * (1 + ν) ≤ R * (1 + R) := by gcongr
  have hKpos : 0 < 36 + 96 * (R * (1 + R)) := by positivity
  have hsq' : ‖markFactor (-ν) a u h‖ ^ 2 =
      A ^ 2 + 2 * (ν * (1 + ν) * (ρ * (1 - Real.cos u))) := by rw [hsq]; ring
  generalize ν * (1 + ν) = v at *
  have hB1 : v * (1 / 2 * (u ^ 2 / 8)) ≤ v * (ρ * (1 - Real.cos u)) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul (by linarith [hρ.1]) hcos (by positivity) (by linarith [hρ.1])) hv
  have hB2 : v * (ρ * (1 - Real.cos u)) ≤ R * (1 + R) * (3 / 2 * 2) :=
    mul_le_mul hvR (mul_le_mul (by linarith [hρ.2]) hcos2
      (by linarith [Real.cos_le_one u]) (by norm_num))
      (mul_nonneg (by linarith [hρ.1]) (by linarith [Real.cos_le_one u])) (by positivity)
  have hB0 : 0 ≤ v * (ρ * (1 - Real.cos u)) := le_trans (by positivity) hB1
  have hA3 : A ^ 2 ≤ 9 / 4 := by nlinarith
  generalize v * (ρ * (1 - Real.cos u)) = B at *
  have hkey : A ^ 2 * Real.exp (2 * (1 / (36 + 96 * (R * (1 + R))) * v * u ^ 2)) ≤
      A ^ 2 + 2 * B := by
    refine sq_mul_exp_le hKpos (by linarith) ?_ (by linarith)
    rw [le_div_iff₀ hKpos]
    calc 2 * (1 / (36 + 96 * (R * (1 + R))) * v * u ^ 2) * (36 + 96 * (R * (1 + R))) =
        32 * (v * (1 / 2 * (u ^ 2 / 8))) := by field_simp; ring
      _ ≤ 16 * (2 * B) := by linarith
  have hfin : A * Real.exp (1 / (36 + 96 * (R * (1 + R))) * v * u ^ 2) ≤
      ‖markFactor (-ν) a u h‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [hsq', mul_pow, ← Real.exp_nat_mul]
    exact_mod_cast hkey
  rw [Real.exp_neg, ← mul_inv]
  exact inv_anti₀ (by positivity) hfin

/-! ### Covariances of the counts and the marks -/

/-- The centre of the exponent, `∑ ν_j (a_j - 1) / 2`. -/
noncomputable def markMean (L : ℕ) (a : ℕ → ℕ) (ν : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range L, ν j * (((a j : ℝ) - 1) / 2)

/-- The covariance of count and exponent, `∑ v_j (a_j - 1) / 2`. -/
noncomputable def markCov (L : ℕ) (a : ℕ → ℕ) (v : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range L, v j * (((a j : ℝ) - 1) / 2)

/-- The variance of the exponent, `∑ (v_j (a_j - 1) ^ 2 / 4 + ν_j (a_j ^ 2 - 1) / 12)`. -/
noncomputable def markVar (L : ℕ) (a : ℕ → ℕ) (ν v : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range L, (v j * (((a j : ℝ) - 1) / 2) ^ 2 + ν j * (((a j : ℝ) ^ 2 - 1) / 12))

/-- If the weights `ν_j` lie in `[0, R]` and have total `M`, and if `a_j ≥ j + 1`, then
`M ^ 3 / (8 R ^ 2) ≤ ∑ ν_j a_j ^ 2`. The reason is that mass at least `M / 2` lies on the indices
with `j + 1 ≥ M / (2 R)`. -/
theorem sum_weight_sq_lower {L : ℕ} {a : ℕ → ℕ} {ν : ℕ → ℝ} {R M : ℝ}
    (hν0 : ∀ j < L, 0 ≤ ν j) (hνR : ∀ j < L, ν j ≤ R) (ha : ∀ j, j + 1 ≤ a j) (hR : 0 < R)
    (hM0 : 0 ≤ M) (hM : ∑ j ∈ Finset.range L, ν j = M) :
    M ^ 3 / (8 * R ^ 2) ≤ ∑ j ∈ Finset.range L, ν j * (a j : ℝ) ^ 2 := by
  set J : ℝ := M / (2 * R) with hJ
  have hJ0 : 0 ≤ J := by positivity
  have h1 : ∀ j ∈ Finset.range L, J ^ 2 * ν j - J ^ 2 * R * (if (j : ℝ) + 1 < J then 1 else 0) ≤
      ν j * (a j : ℝ) ^ 2 := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    have h0 := hν0 j hj'
    by_cases h : (j : ℝ) + 1 < J
    · rw [if_pos h, mul_one]
      calc J ^ 2 * ν j - J ^ 2 * R = J ^ 2 * (ν j - R) := by ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith [hνR j hj'])
        _ ≤ ν j * (a j : ℝ) ^ 2 := by positivity
    · rw [if_neg h, mul_zero, sub_zero, mul_comm]
      have h2 : J ≤ a j := (not_lt.1 h).trans (by exact_mod_cast ha j)
      gcongr
  have h2 : ∑ j ∈ Finset.range L, (if (j : ℝ) + 1 < J then (1 : ℝ) else 0) ≤ J := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h3 : ((Finset.range L).filter fun j : ℕ => (j : ℝ) + 1 < J) ⊆ Finset.range ⌊J⌋₊ := by
      intro j hj
      have h4 := (Finset.mem_filter.1 hj).2
      rw [Finset.mem_range, Nat.lt_iff_add_one_le, Nat.le_floor_iff hJ0]
      exact_mod_cast h4.le
    have h5 := Finset.card_le_card h3
    rw [Finset.card_range] at h5
    exact (Nat.cast_le.2 h5).trans (Nat.floor_le hJ0)
  calc M ^ 3 / (8 * R ^ 2) = J ^ 2 * M - J ^ 2 * R * J := by
        rw [hJ]; field_simp; ring
    _ ≤ J ^ 2 * M - J ^ 2 * R * ∑ j ∈ Finset.range L, (if (j : ℝ) + 1 < J then (1 : ℝ) else 0) := by
        gcongr
    _ = ∑ j ∈ Finset.range L,
          (J ^ 2 * ν j - J ^ 2 * R * (if (j : ℝ) + 1 < J then 1 else 0)) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hM]
    _ ≤ _ := Finset.sum_le_sum h1

/-- The conditional variance `markVar - (markCov / √(∑ v_j)) ^ 2` is at least
`(M ^ 3 / (8 R ^ 2) - M) / 12`. This is a lower bound for the part that comes from the marks; the
remaining part is nonnegative by the Cauchy–Schwarz inequality. -/
theorem condVar_lower {L : ℕ} {a : ℕ → ℕ} {ν v : ℕ → ℝ} {R M : ℝ}
    (hν0 : ∀ j < L, 0 ≤ ν j) (hνR : ∀ j < L, ν j ≤ R) (hv : ∀ j < L, 0 ≤ v j)
    (ha : ∀ j, j + 1 ≤ a j) (hR : 0 < R) (hM0 : 0 ≤ M)
    (hM : ∑ j ∈ Finset.range L, ν j = M) (hσ : 0 < ∑ j ∈ Finset.range L, v j) :
    (M ^ 3 / (8 * R ^ 2) - M) / 12 ≤
      markVar L a ν v - (markCov L a v / √(∑ j ∈ Finset.range L, v j)) ^ 2 := by
  have h1 : (markCov L a v) ^ 2 ≤ (∑ j ∈ Finset.range L, v j) *
      ∑ j ∈ Finset.range L, v j * (((a j : ℝ) - 1) / 2) ^ 2 := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j hj => hv j (Finset.mem_range.1 hj))
      (fun j hj => mul_nonneg (hv j (Finset.mem_range.1 hj)) (sq_nonneg _))
      fun j _ => le_of_eq (by ring)
  have h2 : (markCov L a v / √(∑ j ∈ Finset.range L, v j)) ^ 2 ≤
      ∑ j ∈ Finset.range L, v j * (((a j : ℝ) - 1) / 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hσ.le, div_le_iff₀ hσ, mul_comm]
    exact h1
  have h3 : ∑ j ∈ Finset.range L, ν j * (((a j : ℝ) ^ 2 - 1) / 12) =
      (∑ j ∈ Finset.range L, ν j * (a j : ℝ) ^ 2 - M) / 12 := by
    rw [← hM, ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h4 := sum_weight_sq_lower hν0 hνR ha hR hM0 hM
  rw [markVar, Finset.sum_add_distrib, h3]
  linarith

theorem markVar_le {L : ℕ} {a : ℕ → ℕ} {ν v : ℕ → ℝ} {R R' N : ℝ} (hR : 0 ≤ R) (hR' : 0 ≤ R')
    (hνR : ∀ j < L, ν j ≤ R) (hvR : ∀ j < L, v j ≤ R') (ha : ∀ j, j + 1 ≤ a j)
    (haN : ∀ j < L, (a j : ℝ) ≤ N) (hL : (L : ℝ) ≤ N) :
    markVar L a ν v ≤ (R' + R) * N ^ 3 := by
  have h1 : ∀ j ∈ Finset.range L, v j * (((a j : ℝ) - 1) / 2) ^ 2 +
      ν j * (((a j : ℝ) ^ 2 - 1) / 12) ≤ (R' + R) * N ^ 2 := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    have ha1 : (1 : ℝ) ≤ a j := by exact_mod_cast le_trans (Nat.le_add_left 1 j) (ha j)
    have haN' := haN j hj'
    have h2 : (((a j : ℝ) - 1) / 2) ^ 2 ≤ N ^ 2 := by
      refine pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h3 : ((a j : ℝ) ^ 2 - 1) / 12 ≤ N ^ 2 := by
      have := pow_le_pow_left₀ (by linarith) haN' 2
      nlinarith [sq_nonneg (a j : ℝ)]
    have h4 : 0 ≤ ((a j : ℝ) ^ 2 - 1) / 12 := by
      have : (1 : ℝ) ≤ (a j : ℝ) ^ 2 := one_le_pow₀ ha1
      linarith
    calc _ ≤ R' * N ^ 2 + R * N ^ 2 :=
          add_le_add (mul_le_mul (hvR j hj') h2 (sq_nonneg _) hR')
            (mul_le_mul (hνR j hj') h3 h4 hR)
      _ = _ := by ring
  calc markVar L a ν v ≤ ∑ _j ∈ Finset.range L, (R' + R) * N ^ 2 := Finset.sum_le_sum h1
    _ = L * ((R' + R) * N ^ 2) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ N * ((R' + R) * N ^ 2) := by gcongr
    _ = (R' + R) * N ^ 3 := by ring

/-! ### Products of factors -/

/-- The quadratic exponent of the joint law of count and exponent. -/
noncomputable def quadForm (L : ℕ) (a : ℕ → ℕ) (ν v : ℕ → ℝ) (u h : ℝ) : ℂ :=
  ((u * ∑ j ∈ Finset.range L, ν j : ℝ) : ℂ) * Complex.I + ((h * markMean L a ν : ℝ) : ℂ)
    - ((u ^ 2 * (∑ j ∈ Finset.range L, v j) / 2 : ℝ) : ℂ)
    + ((u * h * markCov L a v : ℝ) : ℂ) * Complex.I + ((h ^ 2 * markVar L a ν v / 2 : ℝ) : ℂ)

theorem quadForm_neg (L : ℕ) (a : ℕ → ℕ) (ν v : ℕ → ℝ) (u h : ℝ) :
    quadForm L a (fun j => -ν j) (fun j => -v j) u h = -quadForm L a ν v u h := by
  have h1 : markVar L a (fun j => -ν j) (fun j => -v j) = -markVar L a ν v := by
    rw [markVar, markVar, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [quadForm, h1, markMean, markCov, neg_mul, Finset.sum_neg_distrib]
  push_cast
  ring

theorem sum_factor_exponents (L : ℕ) (a : ℕ → ℕ) (κ : ℕ → ℝ) (u h : ℝ) :
    ∑ j ∈ Finset.range L, ((κ j : ℂ) * (u * Complex.I + h * (a j - 1) / 2)
        + κ j * (1 - κ j) * (u * Complex.I + h * (a j - 1) / 2) ^ 2 / 2
        + κ j * h ^ 2 * (a j ^ 2 - 1) / 24) =
      quadForm L a κ (fun j => κ j * (1 - κ j)) u h := by
  simp only [quadForm, markMean, markCov, markVar]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_div, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  linear_combination ((κ j : ℂ) * (1 - κ j) * u ^ 2 / 2) * Complex.I_sq

theorem prod_markFactor_expansion {R N : ℝ} {L : ℕ} {a : ℕ → ℕ} {κ : ℕ → ℝ} (hR : 0 ≤ R)
    (hκ : ∀ j < L, |κ j| ≤ R) (ha : ∀ j, j + 1 ≤ a j) (haN : ∀ j < L, (a j : ℝ) ≤ N) {u h : ℝ}
    (hy : |u| + |h| * N ≤ 1 / (6 * (R + 1))) :
    ∃ E : ℂ, ‖E‖ ≤ (R + 2 * R ^ 2 + 4 * R ^ 3) * L * (|u| + |h| * N) ^ 3 ∧
      ∏ j ∈ Finset.range L, markFactor (κ j) (a j) u h =
        Complex.exp (quadForm L a κ (fun j => κ j * (1 - κ j)) u h + E) := by
  have h1 : ∀ j ∈ Finset.range L, ∃ E : ℂ,
      ‖E‖ ≤ (R + 2 * R ^ 2 + 4 * R ^ 3) * (|u| + |h| * N) ^ 3 ∧
      markFactor (κ j) (a j) u h = Complex.exp (κ j * (u * Complex.I + h * (a j - 1) / 2)
        + κ j * (1 - κ j) * (u * Complex.I + h * (a j - 1) / 2) ^ 2 / 2
        + κ j * h ^ 2 * (a j ^ 2 - 1) / 24 + E) := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    have h2 : |u| + |h| * a j ≤ |u| + |h| * N := by gcongr; exact haN j hj'
    obtain ⟨E, hE, hE'⟩ := markFactor_expansion (hκ j hj')
      (le_trans (Nat.le_add_left 1 j) (ha j)) (h2.trans hy)
    exact ⟨E, hE.trans (by gcongr), hE'⟩
  choose! E hE hE' using h1
  refine ⟨∑ j ∈ Finset.range L, E j, ?_, ?_⟩
  · calc ‖∑ j ∈ Finset.range L, E j‖ ≤ ∑ j ∈ Finset.range L, ‖E j‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range L, (R + 2 * R ^ 2 + 4 * R ^ 3) * (|u| + |h| * N) ^ 3 :=
          Finset.sum_le_sum hE
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  · rw [Finset.prod_congr rfl hE', ← Complex.exp_sum, Finset.sum_add_distrib,
      sum_factor_exponents]

/-! ### The common limit theorem -/

/-- Common part of the elementary and the complete homogeneous case. The hypotheses describe the
normalised generating function `G n u h` of the index `n`: its quadratic exponent near the origin,
its decay on the period, and the Fourier formula for the polynomial `Q n`. -/
theorem normal_limit_core {Q : ℕ → Polynomial ℝ} {L m : ℕ → ℕ} {a : ℕ → ℕ} {ν v : ℕ → ℕ → ℝ}
    {G : ℕ → ℝ → ℝ → ℂ} {A R R' η c₃ C r c₀ : ℝ} (hA : 1 ≤ A) (hR : 0 < R) (hR' : 0 ≤ R')
    (hη : 0 < η) (hc₃ : 0 < c₃) (hC : 0 ≤ C) (hr : 0 < r) (hc₀ : 0 < c₀)
    (hL : Tendsto L atTop atTop)
    (ha : ∀ j, j + 1 ≤ a j) (haL : ∀ l j : ℕ, j < l → (a j : ℝ) ≤ A * l)
    (hQ0 : ∀ᶠ n in atTop, ∀ j, 0 ≤ (Q n).coeff j) (hQ1 : ∀ᶠ n in atTop, 0 < (Q n).eval 1)
    (hν : ∀ᶠ n in atTop, ∀ j < L n, 0 ≤ ν n j ∧ ν n j ≤ R ∧ c₃ * ν n j ≤ v n j ∧ v n j ≤ R')
    (hνm : ∀ᶠ n in atTop, ∑ j ∈ Finset.range (L n), ν n j = m n)
    (hm : ∀ᶠ n in atTop, η * L n ≤ m n)
    (hGmeas : ∀ n h, Measurable fun u => G n u h)
    (hGexp : ∀ᶠ n in atTop, ∀ u h : ℝ, |u| + |h| * (A * L n) ≤ r → ∃ E : ℂ,
      ‖E‖ ≤ C * L n * (|u| + |h| * (A * L n)) ^ 3 ∧
      G n u h = Complex.exp (quadForm (L n) a (ν n) (v n) u h + E))
    (hGdec : ∀ᶠ n in atTop, ∀ u h : ℝ, |u| ≤ Real.pi → |h| * (A * L n) ≤ r →
      ‖G n u h‖ ≤ ‖G n 0 h‖ * Real.exp (-(c₀ * (∑ j ∈ Finset.range (L n), v n j) * u ^ 2)))
    (hGint : ∀ᶠ n in atTop, ∃ B : ℂ, ∀ h : ℝ, |h| * (A * L n) ≤ r →
      (((Q n).eval (Real.exp h) : ℝ) : ℂ) =
        B * ∫ u in (-Real.pi)..Real.pi, Complex.exp (-((u * m n : ℝ) * Complex.I)) * G n u h)
    (x : ℝ) :
    Tendsto (fun n => standardizedCDF (Q n) x) atTop
      (𝓝 (ProbabilityTheory.gaussianReal 0 1 (Set.Iic x)).toReal) := by
  have hA0 : 0 < A := by linarith
  have hLr : Tendsto (fun n => (L n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hL
  set N : ℕ → ℝ := fun n => A * L n with hNdef
  have hN : Tendsto N atTop atTop := hLr.const_mul_atTop hA0
  set S : ℕ → ℝ := fun n => ∑ j ∈ Finset.range (L n), v n j with hSdef
  set σ : ℕ → ℝ := fun n => √(S n) with hσdef
  set V : ℕ → ℝ := fun n => markVar (L n) a (ν n) (v n) - (markCov (L n) a (v n) / σ n) ^ 2
    with hVdef
  set c₁ : ℝ := min (c₃ * η / A) ((η / A) ^ 3 / (192 * R ^ 2)) with hc₁def
  have hc₁ : 0 < c₁ := by positivity
  have hS : ∀ᶠ n in atTop, 0 < S n ∧ c₁ * N n ≤ S n := by
    filter_upwards [hν, hνm, hm, hLr.eventually_gt_atTop 0] with n h1 h2 h3 h4
    have h5 : c₃ * η / A * N n ≤ S n := by
      calc c₃ * η / A * N n = c₃ * (η * L n) := by simp only [hNdef]; field_simp
        _ ≤ c₃ * m n := by gcongr
        _ = ∑ j ∈ Finset.range (L n), c₃ * ν n j := by rw [← h2, Finset.mul_sum]
        _ ≤ S n := Finset.sum_le_sum fun j hj => (h1 j (Finset.mem_range.1 hj)).2.2.1
    have h6 : 0 < N n := by simp only [hNdef]; positivity
    have h7 : c₁ * N n ≤ c₃ * η / A * N n := by gcongr; exact min_le_left _ _
    exact ⟨lt_of_lt_of_le (by positivity) h5, h7.trans h5⟩
  have hσ : ∀ᶠ n in atTop, 0 < σ n ∧ c₁ * N n ≤ σ n ^ 2 := by
    filter_upwards [hS] with n hn
    refine ⟨Real.sqrt_pos.2 hn.1, ?_⟩
    simp only [hσdef]
    rw [Real.sq_sqrt hn.1.le]
    exact hn.2
  have hV : ∀ᶠ n in atTop, c₁ * N n ^ 3 ≤ V n := by
    filter_upwards [hν, hνm, hm, hS, hLr.eventually_ge_atTop (4 * R / η)] with n h1 h2 h3 h4 h5
    have h6 : 4 * R ≤ m n := by
      rw [div_le_iff₀ hη] at h5
      linarith
    have hm0 : (0 : ℝ) < m n := by linarith
    have h7 := condVar_lower (fun j hj => (h1 j hj).1) (fun j hj => (h1 j hj).2.1)
      (fun j hj => le_trans (mul_nonneg hc₃.le (h1 j hj).1) (h1 j hj).2.2.1) ha hR hm0.le h2 h4.1
    refine le_trans ?_ h7
    have h8 : (η / A) * N n ≤ m n := by
      calc (η / A) * N n = η * L n := by simp only [hNdef]; field_simp
        _ ≤ m n := h3
    have hN0 : 0 ≤ N n := by simp only [hNdef]; positivity
    have h9 : (m n : ℝ) ≤ (m n : ℝ) ^ 3 / (16 * R ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul h6 h6 (by positivity) hm0.le]
    calc c₁ * N n ^ 3 ≤ (η / A) ^ 3 / (192 * R ^ 2) * N n ^ 3 := by
          gcongr; exact min_le_right _ _
      _ = ((η / A) * N n) ^ 3 / (192 * R ^ 2) := by ring
      _ ≤ (m n : ℝ) ^ 3 / (192 * R ^ 2) := by gcongr
      _ = ((m n : ℝ) ^ 3 / (8 * R ^ 2) - (m n : ℝ) ^ 3 / (16 * R ^ 2)) / 12 := by
          field_simp; ring
      _ ≤ ((m n : ℝ) ^ 3 / (8 * R ^ 2) - m n) / 12 := by gcongr
  have hd : ∀ᶠ n in atTop, markVar (L n) a (ν n) (v n) ≤ (R' + R) * N n ^ 3 := by
    filter_upwards [hν] with n h1
    refine markVar_le hR.le hR' (fun j hj => (h1 j hj).2.1) (fun j hj => (h1 j hj).2.2.2) ha
      (fun j hj => haL _ j hj) ?_
    simp only [hNdef]
    nlinarith [Nat.cast_nonneg (α := ℝ) (L n)]
  have hsaddle := saddle_point_limit (G := G) (N := N) (m := fun n => (m n : ℝ))
    (μ := fun n => markMean (L n) a (ν n)) (σ := σ) (c := fun n => markCov (L n) a (v n))
    (d := fun n => markVar (L n) a (ν n) (v n)) (V := V) (C := C) hr hC hc₀ hc₁
    (show 0 ≤ R' + R by linarith) hN hGmeas hσ (hV.mono fun n hn => ⟨rfl, hn⟩) hd
    (by
      filter_upwards [hGexp, hνm, hS] with n h1 h2 h3 u h hy
      obtain ⟨E, hE, hG⟩ := h1 u h hy
      refine ⟨E, hE.trans ?_, ?_⟩
      · have h4 : (L n : ℝ) ≤ N n := by
          simp only [hNdef]; nlinarith [Nat.cast_nonneg (α := ℝ) (L n)]
        have h5 : 0 ≤ |u| + |h| * (A * L n) := by positivity
        gcongr
      · rw [hG, quadForm, h2]
        simp only [hσdef]
        rw [Real.sq_sqrt h3.1.le])
    (by
      filter_upwards [hGdec, hS] with n h1 h2 u h hu hh
      simp only [hσdef]
      rw [Real.sq_sqrt h2.1.le]
      exact h1 u h hu hh)
  refine tendsto_standardizedCDF (a := fun n => markMean (L n) a (ν n)) (b := fun n => √(V n))
    hQ0 hQ1 ?_ (fun t => ?_) x
  · filter_upwards [hV, hN.eventually_gt_atTop 0] with n h1 h2
    exact Real.sqrt_pos.2 (lt_of_lt_of_le (by positivity) h1)
  have hsmall : ∀ᶠ n in atTop, |t / √(V n)| * (A * L n) ≤ r := by
    have h1 : Tendsto (fun n => |t| * (√(c₁ * N n))⁻¹) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp (hN.const_mul_atTop hc₁))).const_mul |t|
      rwa [mul_zero] at this
    filter_upwards [hσ, hV, hN.eventually_gt_atTop 0, h1.eventually_le_const hr] with n h2 h3 h4 h5
    have h6 := (scale_bounds h4 hc₁ h2.1 h2.2 h3).2
    calc |t / √(V n)| * (A * L n) = |t| * (N n / √(V n)) := by
          simp only [hNdef]
          rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]; ring
      _ ≤ |t| * (√(c₁ * N n))⁻¹ := by gcongr
      _ ≤ r := h5
  have hpi : ((√(2 * Real.pi) * Real.exp ((0 : ℝ) ^ 2 / 2) : ℝ) : ℂ) ≠ 0 := by
    have : 0 < √(2 * Real.pi) * Real.exp ((0 : ℝ) ^ 2 / 2) := by positivity
    exact_mod_cast this.ne'
  have hratio := (hsaddle t).div (hsaddle 0) hpi
  have hlim : ((√(2 * Real.pi) * Real.exp (t ^ 2 / 2) : ℝ) : ℂ) /
      ((√(2 * Real.pi) * Real.exp ((0 : ℝ) ^ 2 / 2) : ℝ) : ℂ) =
      ((Real.exp (t ^ 2 / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div]
    congr 1
    rw [mul_div_mul_left _ _ (by positivity)]
    simp
  rw [hlim] at hratio
  have hre := (Complex.continuous_re.tendsto _).comp hratio
  rw [Complex.ofReal_re] at hre
  refine hre.congr' ?_
  filter_upwards [hsmall, hGint, hσ, hQ1] with n h1 h2 h3 h4
  obtain ⟨B, hB⟩ := h2
  have h5 := hB _ h1
  have h6 := hB 0 (by simpa using hr.le)
  rw [Real.exp_zero] at h6
  have h7 : (((Q n).eval 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h4.ne'
  have hsplit : ∀ h : ℝ, (∫ u in (-Real.pi)..Real.pi, Complex.exp (-((u * m n : ℝ) * Complex.I +
      (h * markMean (L n) a (ν n) : ℝ))) * G n u h) =
      Complex.exp (-(h * markMean (L n) a (ν n) : ℝ)) *
        ∫ u in (-Real.pi)..Real.pi, Complex.exp (-((u * m n : ℝ) * Complex.I)) * G n u h := by
    intro h
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [neg_add, Complex.exp_add]
    ring
  have hσc : (σ n : ℂ) ≠ 0 := by exact_mod_cast h3.1.ne'
  have hBne : B ≠ 0 := by
    rintro rfl
    rw [zero_mul] at h6
    exact h7 h6
  have hval : (σ n : ℂ) * (∫ u in (-Real.pi)..Real.pi, Complex.exp (-((u * m n : ℝ) * Complex.I +
      (t / √(V n) * markMean (L n) a (ν n) : ℝ))) * G n u (t / √(V n))) /
      ((σ n : ℂ) * ∫ u in (-Real.pi)..Real.pi, Complex.exp (-((u * m n : ℝ) * Complex.I +
      (0 / √(V n) * markMean (L n) a (ν n) : ℝ))) * G n u (0 / √(V n))) =
      ((Real.exp (-(t / √(V n) * markMean (L n) a (ν n))) *
        ((Q n).eval (Real.exp (t / √(V n))) / (Q n).eval 1) : ℝ) : ℂ) := by
    conv_rhs => rw [Complex.ofReal_mul, Complex.ofReal_div, h5, h6, Complex.ofReal_exp,
      Complex.ofReal_neg, mul_div_mul_left _ _ hBne]
    rw [zero_div, hsplit, hsplit, zero_mul, Complex.ofReal_zero, neg_zero, Complex.exp_zero,
      one_mul, mul_div_mul_left _ _ hσc, mul_div_assoc]
  have hfin := congrArg Complex.re hval
  rw [Complex.ofReal_re] at hfin
  exact hfin

/-! ### Symmetric functions by recursion on the number of variables -/

section Symmetric

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- The elementary symmetric function `e_m (x 0, …, x (L - 1))`, by its recursion on `L`. -/
def esym (x : ℕ → R) : ℕ → ℕ → R
  | _, 0 => 1
  | 0, _ + 1 => 0
  | L + 1, m + 1 => esym x L (m + 1) + x L * esym x L m

/-- The complete homogeneous symmetric function `h_m (x 0, …, x (L - 1))`, by its recursion. -/
def hsym (x : ℕ → R) : ℕ → ℕ → R
  | _, 0 => 1
  | 0, _ + 1 => 0
  | L + 1, m + 1 => hsym x L (m + 1) + x L * hsym x (L + 1) m
termination_by L m => (L, m)

@[simp] theorem esym_zero_right (x : ℕ → R) (L : ℕ) : esym x L 0 = 1 := by cases L <;> rw [esym]
@[simp] theorem esym_zero_succ (x : ℕ → R) (m : ℕ) : esym x 0 (m + 1) = 0 := by rw [esym]
theorem esym_succ_succ (x : ℕ → R) (L m : ℕ) :
    esym x (L + 1) (m + 1) = esym x L (m + 1) + x L * esym x L m := by rw [esym]
@[simp] theorem hsym_zero_right (x : ℕ → R) (L : ℕ) : hsym x L 0 = 1 := by cases L <;> rw [hsym]
@[simp] theorem hsym_zero_succ (x : ℕ → R) (m : ℕ) : hsym x 0 (m + 1) = 0 := by rw [hsym]
theorem hsym_succ_succ (x : ℕ → R) (L m : ℕ) :
    hsym x (L + 1) (m + 1) = hsym x L (m + 1) + x L * hsym x (L + 1) m := by rw [hsym]

theorem map_esym (f : R →+* S) (x : ℕ → R) (L m : ℕ) :
    f (esym x L m) = esym (fun j => f (x j)) L m := by
  induction L generalizing m with
  | zero => cases m <;> simp
  | succ L ih => cases m with
    | zero => simp
    | succ m => rw [esym_succ_succ, esym_succ_succ, map_add, map_mul, ih, ih]

theorem map_hsym (f : R →+* S) (x : ℕ → R) (L m : ℕ) :
    f (hsym x L m) = hsym (fun j => f (x j)) L m := by
  induction L generalizing m with
  | zero => cases m <;> simp
  | succ L ih => induction m with
    | zero => simp
    | succ m ihm => rw [hsym_succ_succ, hsym_succ_succ, map_add, map_mul, ih, ihm]

theorem esym_smul (c : R) (x : ℕ → R) (L m : ℕ) :
    esym (fun j => c * x j) L m = c ^ m * esym x L m := by
  induction L generalizing m with
  | zero => cases m <;> simp
  | succ L ih => cases m with
    | zero => simp
    | succ m => rw [esym_succ_succ, esym_succ_succ, ih, ih]; ring

theorem hsym_smul (c : R) (x : ℕ → R) (L m : ℕ) :
    hsym (fun j => c * x j) L m = c ^ m * hsym x L m := by
  induction L generalizing m with
  | zero => cases m <;> simp
  | succ L ih => induction m with
    | zero => simp
    | succ m ihm => rw [hsym_succ_succ, hsym_succ_succ, ih, ihm]; ring

end Symmetric

theorem esym_nonneg {x : ℕ → ℝ} (hx : ∀ j, 0 ≤ x j) (L m : ℕ) : 0 ≤ esym x L m := by
  induction L generalizing m with
  | zero => cases m <;> simp
  | succ L ih => cases m with
    | zero => simp
    | succ m => rw [esym_succ_succ]; exact add_nonneg (ih _) (mul_nonneg (hx L) (ih m))

theorem hsym_nonneg {x : ℕ → ℝ} (hx : ∀ j, 0 ≤ x j) (L m : ℕ) : 0 ≤ hsym x L m := by
  induction L generalizing m with
  | zero => cases m <;> simp
  | succ L ih => induction m with
    | zero => simp
    | succ m ihm => rw [hsym_succ_succ]; exact add_nonneg (ih _) (mul_nonneg (hx L) ihm)

theorem esym_pos {x : ℕ → ℝ} (hx : ∀ j, 0 < x j) {L m : ℕ} (hm : m ≤ L) : 0 < esym x L m := by
  induction L generalizing m with
  | zero => rw [Nat.le_zero.1 hm]; simp
  | succ L ih => cases m with
    | zero => simp
    | succ m =>
      rw [esym_succ_succ]
      exact add_pos_of_nonneg_of_pos (esym_nonneg (fun j => (hx j).le) _ _)
        (mul_pos (hx L) (ih (Nat.succ_le_succ_iff.1 hm)))

theorem hsym_pos {x : ℕ → ℝ} (hx : ∀ j, 0 < x j) {L : ℕ} (hL : 0 < L) (m : ℕ) :
    0 < hsym x L m := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  induction m with
  | zero => simp
  | succ m ihm =>
    rw [hsym_succ_succ]
    exact add_pos_of_nonneg_of_pos (hsym_nonneg (fun j => (hx j).le) _ _) (mul_pos (hx L) ihm)

theorem coeff_mul_nonneg {P Q : Polynomial ℝ} (hP : ∀ j, 0 ≤ P.coeff j)
    (hQ : ∀ j, 0 ≤ Q.coeff j) (j : ℕ) : 0 ≤ (P * Q).coeff j := by
  rw [Polynomial.coeff_mul]
  exact Finset.sum_nonneg fun p _ => mul_nonneg (hP _) (hQ _)

theorem esym_coeff_nonneg {x : ℕ → Polynomial ℝ} (hx : ∀ i j, 0 ≤ (x i).coeff j) (L m j : ℕ) :
    0 ≤ (esym x L m).coeff j := by
  have h1 : 0 ≤ (1 : Polynomial ℝ).coeff j := by
    rw [Polynomial.coeff_one]; split_ifs <;> norm_num
  induction L generalizing m j with
  | zero => cases m <;> simp [h1]
  | succ L ih => cases m with
    | zero => simpa using h1
    | succ m =>
      rw [esym_succ_succ, Polynomial.coeff_add]
      exact add_nonneg (ih _ _ h1) (coeff_mul_nonneg (hx L) (fun i => ih m i (by
        rw [Polynomial.coeff_one]; split_ifs <;> norm_num)) j)

theorem hsym_coeff_nonneg {x : ℕ → Polynomial ℝ} (hx : ∀ i j, 0 ≤ (x i).coeff j) (L m j : ℕ) :
    0 ≤ (hsym x L m).coeff j := by
  have h1 : ∀ j, 0 ≤ (1 : Polynomial ℝ).coeff j := fun j => by
    rw [Polynomial.coeff_one]; split_ifs <;> norm_num
  induction L generalizing m j with
  | zero => cases m <;> simp [h1]
  | succ L ih => induction m generalizing j with
    | zero => simpa using h1 j
    | succ m ihm =>
      rw [hsym_succ_succ, Polynomial.coeff_add]
      exact add_nonneg (ih _ _) (coeff_mul_nonneg (hx L) ihm j)

/-! ### Fourier coefficients of the generating functions -/

/-- The integral of `f` against the character of frequency `-m`. -/
noncomputable def fourierInt (f : ℝ → ℂ) (m : ℤ) : ℂ :=
  ∫ u in (-Real.pi)..Real.pi, Complex.exp (-((u * m : ℝ) * Complex.I)) * f u

theorem fourierInt_one (m : ℤ) :
    fourierInt (fun _ => 1) m = if m = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  simp only [fourierInt, mul_one]
  split_ifs with h
  · subst h
    simp only [Int.cast_zero, mul_zero, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero]
    rw [intervalIntegral.integral_const, sub_neg_eq_add, ← two_mul, Complex.real_smul, mul_one]
  · have hc : -((m : ℂ) * Complex.I) ≠ 0 :=
      neg_ne_zero.2 (mul_ne_zero (by exact_mod_cast h) Complex.I_ne_zero)
    have h1 : ∀ u : ℝ, Complex.exp (-((u * m : ℝ) * Complex.I)) =
        Complex.exp (-((m : ℂ) * Complex.I) * u) := fun u => by
      congr 1; push_cast; ring
    simp only [h1]
    rw [integral_exp_mul_complex hc, div_eq_zero_iff]
    left
    rw [sub_eq_zero, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨-m, by push_cast; ring⟩

theorem fourierInt_exp_mul (f : ℝ → ℂ) (m : ℤ) :
    fourierInt (fun u => Complex.exp (u * Complex.I) * f u) m = fourierInt f (m - 1) := by
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem fourierInt_add_const_mul {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (c : ℂ)
    (m : ℤ) : fourierInt (fun u => f u + c * g u) m = fourierInt f m + c * fourierInt g m := by
  simp only [fourierInt]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
  · exact intervalIntegral.integral_congr fun u _ => by ring
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- Fourier coefficients of `∏ (1 + z_j e^{iu})`. -/
theorem fourierInt_prod (z : ℕ → ℂ) (L : ℕ) :
    (∀ m : ℕ, fourierInt (fun u => ∏ j ∈ Finset.range L, (1 + z j * Complex.exp (u * Complex.I)))
      m = (2 * Real.pi : ℝ) * esym z L m) ∧
    ∀ m : ℤ, m < 0 → fourierInt
      (fun u => ∏ j ∈ Finset.range L, (1 + z j * Complex.exp (u * Complex.I))) m = 0 := by
  induction L with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, fourierInt_one]
    refine ⟨fun m => ?_, fun m hm => if_neg hm.ne⟩
    cases m with
    | zero => simp
    | succ m => rw [esym_zero_succ, mul_zero, if_neg (by positivity)]
  | succ L ih =>
    have hc : Continuous fun u : ℝ =>
        ∏ j ∈ Finset.range L, (1 + z j * Complex.exp (u * Complex.I)) := by fun_prop
    have hstep : ∀ m : ℤ, fourierInt
        (fun u => ∏ j ∈ Finset.range (L + 1), (1 + z j * Complex.exp (u * Complex.I))) m =
        fourierInt (fun u => ∏ j ∈ Finset.range L, (1 + z j * Complex.exp (u * Complex.I))) m +
        z L * fourierInt (fun u => ∏ j ∈ Finset.range L, (1 + z j * Complex.exp (u * Complex.I)))
          (m - 1) := by
      intro m
      rw [← fourierInt_exp_mul, ← fourierInt_add_const_mul hc (by fun_prop)]
      congr 1
      funext u
      rw [Finset.prod_range_succ]
      ring
    refine ⟨fun m => ?_, fun m hm => ?_⟩
    · rw [hstep, ih.1]
      cases m with
      | zero => rw [ih.2 _ (by norm_num)]; simp
      | succ m =>
        rw [show (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) by push_cast; ring, ih.1, esym_succ_succ]
        ring
    · rw [hstep, ih.2 m hm, ih.2 _ (by linarith)]; ring

theorem norm_fourierInt_le {f : ℝ → ℂ} {C : ℝ} (hf : ∀ u, ‖f u‖ ≤ C) (m : ℤ) :
    ‖fourierInt f m‖ ≤ C * (2 * Real.pi) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -Real.pi) (b := Real.pi)
    (f := fun u : ℝ => Complex.exp (-((u * m : ℝ) * Complex.I)) * f u) (C := C) fun u _ => by
      rw [norm_mul, ← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact hf u
  rwa [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)] at h

theorem one_sub_mul_exp_ne_zero {z : ℂ} (hz : ‖z‖ < 1) (u : ℝ) :
    1 - z * Complex.exp (u * Complex.I) ≠ 0 := by
  intro h0
  have h1 : ‖z * Complex.exp (u * Complex.I)‖ = 1 := by rw [← sub_eq_zero.1 h0, norm_one]
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one] at h1
  exact hz.ne h1

theorem continuous_prod_inv {z : ℕ → ℂ} {L : ℕ} (hz : ∀ j < L, ‖z j‖ < 1) :
    Continuous fun u : ℝ => ∏ j ∈ Finset.range L, (1 - z j * Complex.exp (u * Complex.I))⁻¹ :=
  continuous_finsetProd _ fun j hj =>
    Continuous.inv₀ (by fun_prop) (one_sub_mul_exp_ne_zero (hz j (Finset.mem_range.1 hj)))

theorem norm_prod_inv_le {z : ℕ → ℂ} {L : ℕ} (hz : ∀ j < L, ‖z j‖ < 1) (u : ℝ) :
    ‖∏ j ∈ Finset.range L, (1 - z j * Complex.exp (u * Complex.I))⁻¹‖ ≤
      ∏ j ∈ Finset.range L, (1 - ‖z j‖)⁻¹ := by
  rw [norm_prod]
  refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j hj => ?_
  rw [norm_inv]
  refine inv_anti₀ (sub_pos.2 (hz j (Finset.mem_range.1 hj))) ?_
  have h3 := norm_sub_norm_le (1 : ℂ) (z j * Complex.exp (u * Complex.I))
  rwa [norm_one, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one] at h3

/-- Fourier coefficients of `∏ (1 - z_j e^{iu})⁻¹` for `|z_j| < 1`. -/
theorem fourierInt_prod_inv {z : ℕ → ℂ} {L : ℕ} (hz : ∀ j < L, ‖z j‖ < 1) :
    (∀ m : ℕ, fourierInt
      (fun u => ∏ j ∈ Finset.range L, (1 - z j * Complex.exp (u * Complex.I))⁻¹) m =
        (2 * Real.pi : ℝ) * hsym z L m) ∧
    ∀ m : ℤ, m < 0 → fourierInt
      (fun u => ∏ j ∈ Finset.range L, (1 - z j * Complex.exp (u * Complex.I))⁻¹) m = 0 := by
  induction L with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, fourierInt_one]
    refine ⟨fun m => ?_, fun m hm => if_neg hm.ne⟩
    cases m with
    | zero => simp
    | succ m => rw [hsym_zero_succ, mul_zero, if_neg (by positivity)]
  | succ L ih =>
    have hz' : ∀ j < L, ‖z j‖ < 1 := fun j hj => hz j (Nat.lt_succ_of_lt hj)
    have hzL := hz L (Nat.lt_succ_self L)
    replace ih := ih hz'
    set F : ℝ → ℂ := fun u =>
      ∏ j ∈ Finset.range (L + 1), (1 - z j * Complex.exp (u * Complex.I))⁻¹ with hF
    have hstep : ∀ m : ℤ, fourierInt F m = fourierInt
        (fun u => ∏ j ∈ Finset.range L, (1 - z j * Complex.exp (u * Complex.I))⁻¹) m +
        z L * fourierInt F (m - 1) := by
      intro m
      have hcF : Continuous F := continuous_prod_inv hz
      rw [← fourierInt_exp_mul, ← fourierInt_add_const_mul (continuous_prod_inv hz') (by fun_prop)]
      congr 1
      funext u
      simp only [hF]
      rw [Finset.prod_range_succ]
      have h4 := one_sub_mul_exp_ne_zero hzL u
      generalize ∏ j ∈ Finset.range L, (1 - z j * Complex.exp (u * Complex.I))⁻¹ = P
      field_simp
      ring
    -- A coefficient of negative frequency equals `z_L ^ p` times a bounded quantity for every `p`.
    have hneg : ∀ m : ℤ, m < 0 → fourierInt F m = 0 := by
      intro m hm
      have hiter : ∀ p : ℕ, fourierInt F m = z L ^ p * fourierInt F (m - p) := by
        intro p
        induction p with
        | zero => simp
        | succ p ihp =>
          rw [ihp, hstep (m - p), ih.2 _ (by linarith [Int.natCast_nonneg p]), zero_add, pow_succ,
            show m - ((p + 1 : ℕ) : ℤ) = m - p - 1 by push_cast; ring]
          ring
      have hlim : Tendsto (fun p : ℕ => ‖z L‖ ^ p *
          ((∏ j ∈ Finset.range (L + 1), (1 - ‖z j‖)⁻¹) * (2 * Real.pi))) atTop (𝓝 0) := by
        have := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (z L)) hzL).mul_const
          ((∏ j ∈ Finset.range (L + 1), (1 - ‖z j‖)⁻¹) * (2 * Real.pi))
        rwa [zero_mul] at this
      have hle : ‖fourierInt F m‖ ≤ 0 := ge_of_tendsto' hlim fun p => by
        rw [hiter p, norm_mul, norm_pow]
        gcongr
        exact norm_fourierInt_le (norm_prod_inv_le hz) _
      exact norm_le_zero_iff.1 hle
    refine ⟨fun m => ?_, hneg⟩
    induction m with
    | zero => rw [hstep, ih.1, hneg _ (by norm_num)]; simp
    | succ m ihm =>
      rw [hstep, ih.1, show (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) by push_cast; ring, ihm,
        hsym_succ_succ]
      ring

/-! ### The saddle parameter -/

theorem sum_inv_le_log {t : ℝ} (ht : 0 ≤ t) (L : ℕ) :
    ∑ j ∈ Finset.range L, t / (1 + t * (j + 1)) ≤ Real.log (1 + t * L) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ]
    have hx : 0 < 1 + t * L := by positivity
    have hy : 0 < 1 + t * ((L + 1 : ℕ) : ℝ) := by positivity
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hy hx)
    rw [Real.log_div hy.ne' hx.ne', inv_div] at h1
    have h2 : t / (1 + t * (L + 1)) = 1 - (1 + t * L) / (1 + t * ((L + 1 : ℕ) : ℝ)) := by
      push_cast at hy ⊢
      field_simp
      ring
    linarith

theorem log_le_sum_inv {A d : ℝ} (hA : 0 < A) (hd : 0 ≤ d) (I : ℕ) :
    Real.log ((A + d * I) / A) ≤ ∑ i ∈ Finset.range I, d / (A + d * i) := by
  induction I with
  | zero => simp [hA.ne']
  | succ I ih =>
    rw [Finset.sum_range_succ]
    have hx : 0 < A + d * I := by positivity
    have hy : 0 < A + d * ((I + 1 : ℕ) : ℝ) := by positivity
    have h1 := Real.log_le_sub_one_of_pos (div_pos hy hx)
    rw [Real.log_div hy.ne' hx.ne'] at h1
    have h2 : (A + d * ((I + 1 : ℕ) : ℝ)) / (A + d * I) - 1 = d / (A + d * I) := by
      push_cast
      field_simp
      ring
    rw [Real.log_div hx.ne' hA.ne'] at ih
    rw [Real.log_div hy.ne' hA.ne']
    linarith

theorem exists_log_le_mul {η : ℝ} (hη : 0 < η) : ∃ W : ℝ, 0 < W ∧ Real.log (1 + W) ≤ η * W := by
  have h1 : Tendsto (fun W : ℝ => Real.log W / W) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  obtain ⟨W, hW1, hW2⟩ := ((h1.eventually_le_const (half_pos hη)).and
    (eventually_ge_atTop (2 : ℝ))).exists
  refine ⟨W - 1, by linarith, ?_⟩
  rw [add_sub_cancel]
  rw [div_le_iff₀ (by linarith)] at hW1
  nlinarith

/-- Existence of the saddle parameter in the elementary case, with a bound of order `1 / L`. -/
theorem exists_saddle_elementary {η : ℝ} (hη : 0 < η) : ∃ W : ℝ, 0 < W ∧
    ∀ (a : ℕ → ℕ) (_ : ∀ j, j + 1 ≤ a j) (L m : ℕ), 0 < m → (m : ℝ) ≤ (1 - η) * L →
      ∃ l : ℝ, 0 < l ∧ l * L ≤ W ∧
        ∑ j ∈ Finset.range L, l * a j / (1 + l * a j) = m := by
  obtain ⟨W, hW0, hW⟩ := exists_log_le_mul hη
  refine ⟨W, hW0, fun a ha L m hm0 hm => ?_⟩
  have hL : 0 < L := by
    rcases Nat.eq_zero_or_pos L with rfl | h
    · have : (0 : ℝ) < m := by exact_mod_cast hm0
      rw [Nat.cast_zero, mul_zero] at hm
      linarith
    · exact h
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  set f : ℝ → ℝ := fun l => ∑ j ∈ Finset.range L, l * a j / (1 + l * a j) with hf
  have hW1 : 0 ≤ W / L := by positivity
  have hcont : ContinuousOn f (Set.Icc 0 (W / L)) := by
    refine continuousOn_finsetSum _ fun j _ => ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro l hl
    have := hl.1
    positivity
  have h0 : f 0 = 0 := by simp [hf]
  have h1 : (m : ℝ) ≤ f (W / L) := by
    have h2 : ∀ j ∈ Finset.range L, 1 - L / W * (W / L / (1 + W / L * (j + 1))) ≤
        W / L * a j / (1 + W / L * a j) := by
      intro j _
      have h3 : (j : ℝ) + 1 ≤ a j := by exact_mod_cast ha j
      have h4 : 0 < 1 + W / L * a j := by positivity
      have h5 : W / L * a j / (1 + W / L * a j) = 1 - 1 / (1 + W / L * a j) := by
        field_simp; ring
      have h6 : L / W * (W / L / (1 + W / L * (j + 1))) = 1 / (1 + W / L * (j + 1)) := by
        field_simp
      rw [h5, h6]
      gcongr
    calc (m : ℝ) ≤ L - η * L := by linarith
      _ ≤ L - L / W * Real.log (1 + W / L * L) := by
          rw [div_mul_cancel₀ _ hLr.ne']
          have : L / W * Real.log (1 + W) ≤ L / W * (η * W) := by gcongr
          have h7 : L / W * (η * W) = η * L := by field_simp
          linarith
      _ ≤ L - L / W * ∑ j ∈ Finset.range L, W / L / (1 + W / L * (j + 1)) := by
          gcongr
          exact sum_inv_le_log hW1 L
      _ = ∑ j ∈ Finset.range L, (1 - L / W * (W / L / (1 + W / L * (j + 1)))) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; simp
      _ ≤ f (W / L) := Finset.sum_le_sum h2
  obtain ⟨l, hl, hlm⟩ := intermediate_value_Icc hW1 hcont
    ⟨by rw [h0]; positivity, h1⟩
  refine ⟨l, ?_, ?_, hlm⟩
  · refine lt_of_le_of_ne hl.1 fun h => ?_
    rw [← h, h0] at hlm
    have : (m : ℝ) ≠ 0 := by exact_mod_cast hm0.ne'
    exact this hlm.symm
  · have := hl.2
    rwa [le_div_iff₀ hLr] at this

/-- Existence of the saddle parameter in the complete homogeneous case, uniformly away from the
singularity. The proof uses the logarithmic divergence of the expected count. -/
theorem exists_saddle_complete {d b : ℕ} (hd : 1 ≤ d) (hb : 1 ≤ b) (K : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ L m : ℕ, 0 < L → 0 < m → (m : ℝ) ≤ K * L →
      ∃ l : ℝ, 0 < l ∧ (∀ j < L, l * (d * j + b : ℕ) ≤ 1 - δ) ∧
        ∑ j ∈ Finset.range L, l * (d * j + b : ℕ) / (1 - l * (d * j + b : ℕ)) = m := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  set δ : ℝ := min (1 / 2) (d / (2 * (d + b) * Real.exp (4 * d * K))) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ2 : δ ≤ 1 / 2 := min_le_left _ _
  have hδK : 4 * d * K ≤ Real.log (1 + d / (2 * (d + b) * δ)) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h1 : δ * (2 * (d + b) * Real.exp (4 * d * K)) ≤ d := by
      have := min_le_right (1 / 2 : ℝ) (d / (2 * (d + b) * Real.exp (4 * d * K)))
      rwa [← hδ, le_div_iff₀ (by positivity)] at this
    have h2 : Real.exp (4 * d * K) ≤ d / (2 * (d + b) * δ) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  refine ⟨δ, hδ0, by linarith, fun L m hL hm0 hm => ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  -- the largest of the integers `d * j + b`
  set M : ℝ := d * (L - 1) + b with hM
  have hML : (L : ℝ) ≤ M := by rw [hM]; nlinarith
  have hM0 : 0 < M := by linarith
  have hMu : M ≤ (d + b) * L := by rw [hM]; nlinarith
  have haM : ∀ j < L, ((d * j + b : ℕ) : ℝ) ≤ M := fun j hj => by
    have : (j : ℝ) + 1 ≤ L := by exact_mod_cast hj
    rw [hM]; push_cast; nlinarith
  have ha0 : ∀ j : ℕ, (0 : ℝ) < ((d * j + b : ℕ) : ℝ) := fun j => by push_cast; positivity
  set f : ℝ → ℝ := fun l =>
    ∑ j ∈ Finset.range L, l * (d * j + b : ℕ) / (1 - l * (d * j + b : ℕ)) with hf
  have hW1 : 0 ≤ (1 - δ) / M := div_nonneg (by linarith) hM0.le
  have hle : ∀ l ∈ Set.Icc 0 ((1 - δ) / M), ∀ j < L, l * ((d * j + b : ℕ) : ℝ) ≤ 1 - δ := by
    intro l hl j hj
    calc l * ((d * j + b : ℕ) : ℝ) ≤ (1 - δ) / M * M :=
          mul_le_mul hl.2 (haM j hj) (ha0 j).le hW1
      _ = 1 - δ := div_mul_cancel₀ _ hM0.ne'
  have hcont : ContinuousOn f (Set.Icc 0 ((1 - δ) / M)) := by
    refine continuousOn_finsetSum _ fun j hj => ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro l hl
    have := hle l hl j (Finset.mem_range.1 hj)
    exact ne_of_gt (by linarith)
  have h0 : f 0 = 0 := by simp [hf]
  have h1 : (m : ℝ) ≤ f ((1 - δ) / M) := by
    -- the terms with large index, counted from the top
    have hterm : ∀ i ∈ Finset.range ((L + 1) / 2), M / (4 * d) * (d / (δ * M + d * i)) ≤
        (1 - δ) / M * ((d * (L - 1 - i) + b : ℕ) : ℝ) /
          (1 - (1 - δ) / M * ((d * (L - 1 - i) + b : ℕ) : ℝ)) := by
      intro i hi
      have hi' : 2 * i + 1 ≤ L := by have := Finset.mem_range.1 hi; omega
      have hiL : (2 : ℝ) * i + 1 ≤ L := by exact_mod_cast hi'
      have hcast : ((d * (L - 1 - i) + b : ℕ) : ℝ) = M - d * i := by
        have h2 : ((L - 1 - i : ℕ) : ℝ) = L - 1 - i := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
        push_cast [h2]
        rw [hM]; ring
      rw [hcast]
      have h3 : M / 2 ≤ M - d * i := by rw [hM]; nlinarith
      have h4 : (1 - δ) / M * (M - d * i) / (1 - (1 - δ) / M * (M - d * i)) =
          (1 - δ) * (M - d * i) / (M - (1 - δ) * (M - d * i)) := by
        have h5 : 1 - (1 - δ) / M * (M - d * i) = (M - (1 - δ) * (M - d * i)) / M := by
          field_simp
        rw [h5, div_mul_eq_mul_div, div_div_div_cancel_right₀ hM0.ne']
      have h5 : 0 < M - (1 - δ) * (M - d * i) := by nlinarith [Nat.cast_nonneg (α := ℝ) i]
      have h6 : M / (4 * d) * (d / (δ * M + d * i)) = M / 4 / (δ * M + d * i) := by
        field_simp
      rw [h4, h6]
      have h7 : 0 < δ * M + d * i := by positivity
      refine div_le_div₀ (mul_nonneg (by linarith) (by linarith)) ?_ h5 ?_
      · nlinarith
      · nlinarith [mul_nonneg hδ0.le (mul_nonneg hd0.le (Nat.cast_nonneg (α := ℝ) i))]
    have hI : (L : ℝ) / 2 ≤ (((L + 1) / 2 : ℕ) : ℝ) := by
      rw [div_le_iff₀ two_pos]
      have : L ≤ (L + 1) / 2 * 2 := by omega
      exact_mod_cast this
    calc (m : ℝ) ≤ K * L := hm
      _ = L / (4 * d) * (4 * d * K) := by field_simp
      _ ≤ L / (4 * d) * Real.log (1 + d / (2 * (d + b) * δ)) := by gcongr
      _ ≤ M / (4 * d) * Real.log ((δ * M + d * (((L + 1) / 2 : ℕ) : ℝ)) / (δ * M)) := by
          have h2 : 0 ≤ Real.log (1 + d / (2 * (d + b) * δ)) := by
            refine Real.log_nonneg ?_
            have : 0 ≤ d / (2 * (d + b) * δ) := by positivity
            linarith
          have h3 : 1 + d / (2 * (d + b) * δ) ≤
              (δ * M + d * (((L + 1) / 2 : ℕ) : ℝ)) / (δ * M) := by
            rw [add_div, div_self (by positivity)]
            gcongr 1 + ?_
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            calc (d : ℝ) * (δ * M) ≤ d * (δ * ((d + b) * L)) := by gcongr
              _ = d * (L / 2) * (2 * (d + b) * δ) := by ring
              _ ≤ d * (((L + 1) / 2 : ℕ) : ℝ) * (2 * (d + b) * δ) := by gcongr
          gcongr
      _ ≤ M / (4 * d) * ∑ i ∈ Finset.range ((L + 1) / 2), d / (δ * M + d * i) := by
          gcongr
          exact log_le_sum_inv (by positivity) hd0.le _
      _ = ∑ i ∈ Finset.range ((L + 1) / 2), M / (4 * d) * (d / (δ * M + d * i)) :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ i ∈ Finset.range ((L + 1) / 2), (1 - δ) / M * ((d * (L - 1 - i) + b : ℕ) : ℝ) /
          (1 - (1 - δ) / M * ((d * (L - 1 - i) + b : ℕ) : ℝ)) := Finset.sum_le_sum hterm
      _ ≤ ∑ i ∈ Finset.range L, (1 - δ) / M * ((d * (L - 1 - i) + b : ℕ) : ℝ) /
          (1 - (1 - δ) / M * ((d * (L - 1 - i) + b : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_subset_range.2 (by omega)) fun i hi _ => ?_
          have h2 := hle _ ⟨hW1, le_rfl⟩ (L - 1 - i) (by omega)
          exact div_nonneg (mul_nonneg hW1 (ha0 _).le) (by linarith)
      _ = f ((1 - δ) / M) := by
          simp only [hf]
          exact Finset.sum_range_reflect (fun j => (1 - δ) / M * ((d * j + b : ℕ) : ℝ) /
            (1 - (1 - δ) / M * ((d * j + b : ℕ) : ℝ))) L
  obtain ⟨l, hl, hlm⟩ := intermediate_value_Icc hW1 hcont ⟨by rw [h0]; positivity, h1⟩
  refine ⟨l, ?_, hle l hl, hlm⟩
  refine lt_of_le_of_ne hl.1 fun h => ?_
  rw [← h, h0] at hlm
  have : (m : ℝ) ≠ 0 := by exact_mod_cast hm0.ne'
  exact this hlm.symm

/-! ### The two common theorems -/

theorem eval_qInteger_exp {a : ℕ} (ha : 1 ≤ a) (h : ℝ) :
    (qInteger a).eval (Real.exp h) = a * avgExp a h := by
  have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.1 ha
  rw [qInteger, Polynomial.eval_finsetSum, avgExp, mul_div_cancel₀ _ ha0]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Polynomial.eval_pow, Polynomial.eval_X, ← Real.exp_nat_mul, mul_comm]

theorem qInteger_coeff_nonneg (a j : ℕ) : 0 ≤ (qInteger a).coeff j := by
  rw [qInteger, Polynomial.finsetSum_coeff]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Polynomial.coeff_X_pow]
  split_ifs <;> norm_num

theorem eval_one_qInteger (a : ℕ) : (qInteger a).eval 1 = a := by
  simp [qInteger, Polynomial.eval_finsetSum]

theorem measurable_markFactor (κ : ℝ) (a : ℕ) (h : ℝ) : Measurable fun u => markFactor κ a u h := by
  simp only [markFactor]
  fun_prop

theorem elementary_factor {l : ℝ} (hl : 0 ≤ l) {a : ℕ} (ha : 1 ≤ a) (u h : ℝ) :
    1 + ((l * (qInteger a).eval (Real.exp h) : ℝ) : ℂ) * Complex.exp (u * Complex.I) =
      ((1 + l * a : ℝ) : ℂ) * markFactor (l * a / (1 + l * a)) a u h := by
  have h1 : ((1 + l * a : ℝ) : ℂ) ≠ 0 := by
    have : 0 < 1 + l * a := by positivity
    exact_mod_cast this.ne'
  rw [markFactor_eq, eval_qInteger_exp ha]
  push_cast at h1 ⊢
  field_simp
  ring

theorem complete_factor {l : ℝ} {a : ℕ} (hl : l * a < 1) (ha : 1 ≤ a) (u h : ℝ) :
    1 - ((l * (qInteger a).eval (Real.exp h) : ℝ) : ℂ) * Complex.exp (u * Complex.I) =
      ((1 - l * a : ℝ) : ℂ) * markFactor (-(l * a / (1 - l * a))) a u h := by
  have h1 : ((1 - l * a : ℝ) : ℂ) ≠ 0 := by
    have : 0 < 1 - l * a := by linarith
    exact_mod_cast this.ne'
  rw [markFactor_eq, eval_qInteger_exp ha]
  push_cast at h1 ⊢
  field_simp
  ring

theorem esym_eval_scaled (c h : ℝ) (y : ℕ → Polynomial ℝ) (L m : ℕ) :
    esym (fun j => ((c * (y j).eval (Real.exp h) : ℝ) : ℂ)) L m =
      (c : ℂ) ^ m * (((esym y L m).eval (Real.exp h) : ℝ) : ℂ) := by
  have h1 : (esym y L m).eval (Real.exp h) = esym (fun j => (y j).eval (Real.exp h)) L m :=
    map_esym (Polynomial.evalRingHom (Real.exp h)) y L m
  have h2 : ((esym (fun j => c * (y j).eval (Real.exp h)) L m : ℝ) : ℂ) =
      esym (fun j => ((c * (y j).eval (Real.exp h) : ℝ) : ℂ)) L m :=
    map_esym Complex.ofRealHom _ L m
  rw [← h2, esym_smul, h1, Complex.ofReal_mul, Complex.ofReal_pow]

theorem hsym_eval_scaled (c h : ℝ) (y : ℕ → Polynomial ℝ) (L m : ℕ) :
    hsym (fun j => ((c * (y j).eval (Real.exp h) : ℝ) : ℂ)) L m =
      (c : ℂ) ^ m * (((hsym y L m).eval (Real.exp h) : ℝ) : ℂ) := by
  have h1 : (hsym y L m).eval (Real.exp h) = hsym (fun j => (y j).eval (Real.exp h)) L m :=
    map_hsym (Polynomial.evalRingHom (Real.exp h)) y L m
  have h2 : ((hsym (fun j => c * (y j).eval (Real.exp h)) L m : ℝ) : ℂ) =
      hsym (fun j => ((c * (y j).eval (Real.exp h) : ℝ) : ℂ)) L m :=
    map_hsym Complex.ofRealHom _ L m
  rw [← h2, hsym_smul, h1, Complex.ofReal_mul, Complex.ofReal_pow]

theorem two_pi_ne_zero_complex : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
  have : 0 < 2 * Real.pi := by positivity
  exact_mod_cast this.ne'

/-- Fourier formula for `e_m` of `q`-integers at `q = exp h`. -/
theorem esym_fourier {l : ℝ} (hl : 0 < l) {a : ℕ → ℕ} (ha : ∀ j, j + 1 ≤ a j) (L m : ℕ) (h : ℝ) :
    (((esym (fun j => qInteger (a j)) L m).eval (Real.exp h) : ℝ) : ℂ) =
      (∏ j ∈ Finset.range L, ((1 + l * a j : ℝ) : ℂ)) / ((l : ℂ) ^ m * (2 * Real.pi : ℝ)) *
        ∫ u in (-Real.pi)..Real.pi, Complex.exp (-((u * m : ℝ) * Complex.I)) *
          ∏ j ∈ Finset.range L, markFactor (l * a j / (1 + l * a j)) (a j) u h := by
  have h1 := (fourierInt_prod
    (fun j => ((l * (qInteger (a j)).eval (Real.exp h) : ℝ) : ℂ)) L).1 m
  have h2 : ∀ u : ℝ, ∏ j ∈ Finset.range L,
      (1 + ((l * (qInteger (a j)).eval (Real.exp h) : ℝ) : ℂ) * Complex.exp (u * Complex.I)) =
      (∏ j ∈ Finset.range L, ((1 + l * a j : ℝ) : ℂ)) *
        ∏ j ∈ Finset.range L, markFactor (l * a j / (1 + l * a j)) (a j) u h := fun u => by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ =>
      elementary_factor hl.le (le_trans (Nat.le_add_left 1 j) (ha j)) u h
  have h4 : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  simp only [fourierInt, h2, esym_eval_scaled, Int.cast_natCast] at h1
  rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero (pow_ne_zero _ h4) two_pi_ne_zero_complex),
    ← intervalIntegral.integral_const_mul, mul_comm, mul_assoc, mul_left_comm, ← h1]
  exact intervalIntegral.integral_congr fun u _ => by ring

/-- Fourier formula for `h_m` of `q`-integers at `q = exp h`. -/
theorem hsym_fourier {l : ℝ} (hl : 0 < l) {a : ℕ → ℕ} (ha : ∀ j, j + 1 ≤ a j) {L : ℕ} (m : ℕ)
    {h : ℝ} (hla : ∀ j < L, l * a j < 1)
    (hlh : ∀ j < L, l * (qInteger (a j)).eval (Real.exp h) < 1) :
    (((hsym (fun j => qInteger (a j)) L m).eval (Real.exp h) : ℝ) : ℂ) =
      (∏ j ∈ Finset.range L, ((1 - l * a j : ℝ) : ℂ))⁻¹ / ((l : ℂ) ^ m * (2 * Real.pi : ℝ)) *
        ∫ u in (-Real.pi)..Real.pi, Complex.exp (-((u * m : ℝ) * Complex.I)) *
          (∏ j ∈ Finset.range L, markFactor (-(l * a j / (1 - l * a j))) (a j) u h)⁻¹ := by
  have hpos : ∀ j, 0 ≤ (qInteger (a j)).eval (Real.exp h) := fun j => by
    rw [qInteger, Polynomial.eval_finsetSum]
    exact Finset.sum_nonneg fun i _ => by
      rw [Polynomial.eval_pow, Polynomial.eval_X]; positivity
  have h1 := (fourierInt_prod_inv
    (z := fun j => ((l * (qInteger (a j)).eval (Real.exp h) : ℝ) : ℂ)) (L := L) fun j hj => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hl.le (hpos j))]
      exact hlh j hj).1 m
  have h2 : ∀ u : ℝ, ∏ j ∈ Finset.range L,
      (1 - ((l * (qInteger (a j)).eval (Real.exp h) : ℝ) : ℂ) * Complex.exp (u * Complex.I))⁻¹ =
      (∏ j ∈ Finset.range L, ((1 - l * a j : ℝ) : ℂ))⁻¹ *
        (∏ j ∈ Finset.range L, markFactor (-(l * a j / (1 - l * a j))) (a j) u h)⁻¹ := fun u => by
    rw [← mul_inv, ← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun j hj => by
      rw [complete_factor (hla j (Finset.mem_range.1 hj))
        (le_trans (Nat.le_add_left 1 j) (ha j)) u h]
  have h4 : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  simp only [fourierInt, h2, hsym_eval_scaled, Int.cast_natCast] at h1
  rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero (pow_ne_zero _ h4) two_pi_ne_zero_complex),
    ← intervalIntegral.integral_const_mul, mul_comm, mul_assoc, mul_left_comm, ← h1]
  exact intervalIntegral.integral_congr fun u _ => by ring

theorem step_le {d b : ℕ} (hd : 1 ≤ d) (hb : 1 ≤ b) (j : ℕ) : j + 1 ≤ d * j + b :=
  Nat.add_le_add (Nat.le_mul_of_pos_left j hd) hb

theorem le_step {d b : ℕ} (l j : ℕ) (hj : j < l) :
    ((d * j + b : ℕ) : ℝ) ≤ ((d + b : ℕ) : ℝ) * l := by
  have h1 : d * j + b ≤ (d + b) * l := by
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left d hj.le)
      (Nat.le_mul_of_pos_right b (lt_of_le_of_lt (Nat.zero_le j) hj))
  exact_mod_cast h1

/-- Asymptotic normality for `e_m ([b], [d + b], …, [d (L - 1) + b])` when `m / L` tends to a
number strictly between `0` and `1`. -/
theorem esym_normal_limit {d b : ℕ} (hd : 1 ≤ d) (hb : 1 ≤ b) {L m : ℕ → ℕ}
    (hL : Tendsto L atTop atTop) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hm : Tendsto (fun n => (m n : ℝ) / L n) atTop (𝓝 τ)) (x : ℝ) :
    Tendsto (fun n => standardizedCDF (esym (fun j => qInteger (d * j + b)) (L n) (m n)) x) atTop
      (𝓝 (ProbabilityTheory.gaussianReal 0 1 (Set.Iic x)).toReal) := by
  set η : ℝ := min (τ / 2) ((1 - τ) / 2) with hηdef
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  have hη1 : η < τ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hη2 : τ < 1 - η := by linarith [min_le_right (τ / 2) ((1 - τ) / 2)]
  have hbounds : ∀ᶠ n in atTop, 0 < L n ∧ η * L n ≤ m n ∧ (m n : ℝ) ≤ (1 - η) * L n := by
    filter_upwards [hL.eventually_gt_atTop 0, hm.eventually_const_lt hη1,
      hm.eventually_lt_const hη2] with n h1 h2 h3
    have h4 : (0 : ℝ) < L n := by exact_mod_cast h1
    rw [lt_div_iff₀ h4] at h2
    rw [div_lt_iff₀ h4] at h3
    exact ⟨h1, h2.le, h3.le⟩
  obtain ⟨W, hW0, hW⟩ := exists_saddle_elementary hη
  have ha := step_le hd hb
  have hex : ∀ᶠ n in atTop, ∃ l : ℝ, 0 < l ∧ l * L n ≤ W ∧
      ∑ j ∈ Finset.range (L n), l * (d * j + b : ℕ) / (1 + l * (d * j + b : ℕ)) = m n := by
    filter_upwards [hbounds] with n hn
    refine hW _ ha (L n) (m n) ?_ hn.2.2
    have h1 : (0 : ℝ) < L n := by exact_mod_cast hn.1
    have h2 : (0 : ℝ) < m n := lt_of_lt_of_le (by positivity) hn.2.1
    exact_mod_cast h2
  obtain ⟨l, hl⟩ := hex.choice
  set A : ℝ := ((d + b : ℕ) : ℝ) with hA
  have hA1 : 1 ≤ A := by rw [hA]; exact_mod_cast le_trans hd (Nat.le_add_right d b)
  set ν : ℕ → ℕ → ℝ := fun n j => l n * (d * j + b : ℕ) / (1 + l n * (d * j + b : ℕ)) with hνdef
  have hνb : ∀ᶠ n in atTop, ∀ j < L n, 0 ≤ ν n j ∧ ν n j ≤ 1 ∧
      1 / (1 + W * A) * ν n j ≤ ν n j * (1 - ν n j) ∧ ν n j * (1 - ν n j) ≤ 1 := by
    filter_upwards [hl] with n hn j hj
    have h0 : 0 ≤ l n * ((d * j + b : ℕ) : ℝ) := mul_nonneg hn.1.le (Nat.cast_nonneg _)
    have h1 : 0 ≤ ν n j := div_nonneg h0 (by linarith)
    have h2 : 1 - ν n j = 1 / (1 + l n * ((d * j + b : ℕ) : ℝ)) := by
      simp only [hνdef]
      rw [eq_div_iff (by linarith), sub_mul, div_mul_cancel₀ _ (by linarith)]
      ring
    have h3 : l n * ((d * j + b : ℕ) : ℝ) ≤ W * A := by
      calc l n * ((d * j + b : ℕ) : ℝ) ≤ l n * (A * L n) := by
            gcongr
            · exact hn.1.le
            · exact le_step _ j hj
        _ = l n * L n * A := by ring
        _ ≤ W * A := by gcongr; exact hn.2.1
    have h4 : 0 ≤ 1 - ν n j := by rw [h2]; positivity
    refine ⟨h1, by linarith, ?_, by nlinarith⟩
    rw [mul_comm]
    gcongr
    rw [h2]
    gcongr
  refine normal_limit_core (a := fun j => d * j + b) (ν := ν) (v := fun n j => ν n j * (1 - ν n j))
    (G := fun n u h => ∏ j ∈ Finset.range (L n), markFactor (ν n j) (d * j + b) u h)
    (A := A) (R := 1) (R' := 1) (η := η) (c₃ := 1 / (1 + W * A)) (C := 1 + 2 * 1 ^ 2 + 4 * 1 ^ 3)
    (r := 1 / (6 * (1 + 1))) (c₀ := 1 / 64) hA1 one_pos zero_le_one hη (by positivity)
    (by norm_num) (by norm_num) (by norm_num) hL ha (fun l j hj => le_step l j hj)
    (.of_forall fun n => esym_coeff_nonneg (fun _ => qInteger_coeff_nonneg _) _ _) ?_ hνb
    (hl.mono fun n hn => hn.2.2) (hbounds.mono fun n hn => hn.2.1)
    (fun n h => Finset.measurable_prod _ fun j _ => measurable_markFactor _ _ _) ?_ ?_ ?_ x
  · filter_upwards [hbounds] with n hn
    rw [← Polynomial.coe_evalRingHom, map_esym]
    refine esym_pos (fun j => ?_) ?_
    · rw [Polynomial.coe_evalRingHom, eval_one_qInteger]
      exact_mod_cast lt_of_lt_of_le (Nat.succ_pos j) (ha j)
    · have h1 : (m n : ℝ) ≤ L n := by
        refine hn.2.2.trans ?_
        nlinarith [Nat.cast_nonneg (α := ℝ) (L n)]
      exact_mod_cast h1
  · filter_upwards [hνb] with n hn u h hy
    exact prod_markFactor_expansion zero_le_one
      (fun j hj => by rw [abs_of_nonneg (hn j hj).1]; exact (hn j hj).2.1) ha
      (fun j hj => le_step _ j hj) hy
  · filter_upwards [hνb] with n hn u h hu hh
    rw [norm_prod, norm_prod]
    calc ∏ j ∈ Finset.range (L n), ‖markFactor (ν n j) (d * j + b) u h‖
        ≤ ∏ j ∈ Finset.range (L n), (‖markFactor (ν n j) (d * j + b) 0 h‖ *
            Real.exp (-(1 / 64 * (ν n j * (1 - ν n j)) * u ^ 2))) := by
          refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j hj => ?_
          have hj' := Finset.mem_range.1 hj
          refine markFactor_decay_elementary (hn j hj').1 (hn j hj').2.1
            (le_trans (Nat.le_add_left 1 j) (ha j)) ?_ hu
          calc |h| * ((d * j + b : ℕ) : ℝ) ≤ |h| * (A * L n) := by
                gcongr; exact le_step _ j hj'
            _ ≤ 1 / 4 := hh.trans (by norm_num)
      _ = _ := by
          rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_mul,
            ← Finset.mul_sum]
  · filter_upwards [hl] with n hn
    exact ⟨_, fun h _ => esym_fourier hn.1 ha (L n) (m n) h⟩

/-- Asymptotic normality for `h_m ([b], [d + b], …, [d (L - 1) + b])` when `m / L` tends to a
positive number. -/
theorem hsym_normal_limit {d b : ℕ} (hd : 1 ≤ d) (hb : 1 ≤ b) {L m : ℕ → ℕ}
    (hL : Tendsto L atTop atTop) {τ : ℝ} (hτ0 : 0 < τ)
    (hm : Tendsto (fun n => (m n : ℝ) / L n) atTop (𝓝 τ)) (x : ℝ) :
    Tendsto (fun n => standardizedCDF (hsym (fun j => qInteger (d * j + b)) (L n) (m n)) x) atTop
      (𝓝 (ProbabilityTheory.gaussianReal 0 1 (Set.Iic x)).toReal) := by
  have hbounds : ∀ᶠ n in atTop, 0 < L n ∧ τ / 2 * L n ≤ m n ∧ (m n : ℝ) ≤ (τ + 1) * L n := by
    filter_upwards [hL.eventually_gt_atTop 0, hm.eventually_const_lt (half_lt_self hτ0),
      hm.eventually_lt_const (lt_add_one τ)] with n h1 h2 h3
    have h4 : (0 : ℝ) < L n := by exact_mod_cast h1
    rw [lt_div_iff₀ h4] at h2
    rw [div_lt_iff₀ h4] at h3
    exact ⟨h1, h2.le, h3.le⟩
  obtain ⟨δ, hδ0, hδ1, hδ⟩ := exists_saddle_complete hd hb (τ + 1)
  have ha := step_le hd hb
  have ha1 : ∀ j, 1 ≤ d * j + b := fun j => le_trans (Nat.le_add_left 1 j) (ha j)
  have hex : ∀ᶠ n in atTop, ∃ l : ℝ, 0 < l ∧ (∀ j < L n, l * (d * j + b : ℕ) ≤ 1 - δ) ∧
      ∑ j ∈ Finset.range (L n), l * (d * j + b : ℕ) / (1 - l * (d * j + b : ℕ)) = m n := by
    filter_upwards [hbounds] with n hn
    refine hδ (L n) (m n) hn.1 ?_ hn.2.2
    have h1 : (0 : ℝ) < L n := by exact_mod_cast hn.1
    have h2 : (0 : ℝ) < m n := lt_of_lt_of_le (by positivity) hn.2.1
    exact_mod_cast h2
  obtain ⟨l, hl⟩ := hex.choice
  set A : ℝ := ((d + b : ℕ) : ℝ) with hA
  have hA1 : 1 ≤ A := by rw [hA]; exact_mod_cast le_trans hd (Nat.le_add_right d b)
  set R : ℝ := 1 / δ with hRdef
  have hR0 : 0 < R := by positivity
  set ν : ℕ → ℕ → ℝ := fun n j => l n * (d * j + b : ℕ) / (1 - l n * (d * j + b : ℕ)) with hνdef
  have hνb : ∀ᶠ n in atTop, ∀ j < L n, 0 ≤ ν n j ∧ ν n j ≤ R ∧
      1 * ν n j ≤ ν n j * (1 + ν n j) ∧ ν n j * (1 + ν n j) ≤ R * (1 + R) := by
    filter_upwards [hl] with n hn j hj
    have h0 : 0 ≤ l n * ((d * j + b : ℕ) : ℝ) := mul_nonneg hn.1.le (Nat.cast_nonneg _)
    have h2 := hn.2.1 j hj
    have h1 : 0 ≤ ν n j := div_nonneg h0 (by linarith)
    have h3 : ν n j ≤ R := by
      simp only [hνdef, hRdef]
      exact div_le_div₀ zero_le_one (by linarith) hδ0 (by linarith)
    refine ⟨h1, h3, by nlinarith, by gcongr⟩
  set r : ℝ := min (1 / (6 * (R + 1))) (δ / 2) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 / (6 * (R + 1)) := min_le_left _ _
  have hr2 : r ≤ δ / 2 := min_le_right _ _
  refine normal_limit_core (a := fun j => d * j + b) (ν := ν) (v := fun n j => ν n j * (1 + ν n j))
    (G := fun n u h => (∏ j ∈ Finset.range (L n), markFactor (-ν n j) (d * j + b) u h)⁻¹)
    (A := A) (R := R) (R' := R * (1 + R)) (η := τ / 2) (c₃ := 1)
    (C := R + 2 * R ^ 2 + 4 * R ^ 3) (r := r) (c₀ := 1 / (36 + 96 * (R * (1 + R)))) hA1 hR0
    (by positivity) (by positivity) one_pos (by positivity) hr0 (by positivity) hL ha
    (fun l j hj => le_step l j hj)
    (.of_forall fun n => hsym_coeff_nonneg (fun _ => qInteger_coeff_nonneg _) _ _) ?_ hνb
    (hl.mono fun n hn => hn.2.2) (hbounds.mono fun n hn => hn.2.1)
    (fun n h => (Finset.measurable_prod _ fun j _ => measurable_markFactor _ _ _).inv) ?_ ?_ ?_ x
  · filter_upwards [hbounds] with n hn
    rw [← Polynomial.coe_evalRingHom, map_hsym]
    refine hsym_pos (fun j => ?_) hn.1 _
    rw [Polynomial.coe_evalRingHom, eval_one_qInteger]
    exact_mod_cast lt_of_lt_of_le (Nat.succ_pos j) (ha j)
  · filter_upwards [hνb] with n hn u h hy
    obtain ⟨E, hE, hP⟩ := prod_markFactor_expansion (κ := fun j => -ν n j) hR0.le
      (fun j hj => by rw [abs_neg, abs_of_nonneg (hn j hj).1]; exact (hn j hj).2.1) ha
      (fun j hj => le_step _ j hj) (hy.trans hr1)
    refine ⟨-E, by rwa [norm_neg], ?_⟩
    have h1 : (fun j => -ν n j * (1 - -ν n j)) = fun j => -(ν n j * (1 + ν n j)) := by
      funext j; ring
    rw [hP, h1, quadForm_neg, ← Complex.exp_neg]
    congr 1
    ring
  · filter_upwards [hνb] with n hn u h hu hh
    rw [norm_inv, norm_inv, norm_prod, norm_prod, ← Finset.prod_inv_distrib,
      ← Finset.prod_inv_distrib]
    calc ∏ j ∈ Finset.range (L n), ‖markFactor (-ν n j) (d * j + b) u h‖⁻¹
        ≤ ∏ j ∈ Finset.range (L n), (‖markFactor (-ν n j) (d * j + b) 0 h‖⁻¹ *
            Real.exp (-(1 / (36 + 96 * (R * (1 + R))) * (ν n j * (1 + ν n j)) * u ^ 2))) := by
          refine Finset.prod_le_prod (fun _ _ => inv_nonneg.2 (norm_nonneg _)) fun j hj => ?_
          have hj' := Finset.mem_range.1 hj
          refine markFactor_decay_complete (hn j hj').1 (hn j hj').2.1 (ha1 j) ?_ hu
          calc |h| * ((d * j + b : ℕ) : ℝ) ≤ |h| * (A * L n) := by
                gcongr; exact le_step _ j hj'
            _ ≤ 1 / (6 * (R + 1)) := hh.trans hr1
            _ ≤ 1 / (4 * (R + 1)) := by gcongr; norm_num
      _ = _ := by
          rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_mul,
            ← Finset.mul_sum]
  · filter_upwards [hl] with n hn
    refine ⟨_, fun h hh => hsym_fourier hn.1 ha (m n) (fun j hj => ?_) fun j hj => ?_⟩
    · exact lt_of_le_of_lt (hn.2.1 j hj) (by linarith)
    · have h1 : |h| * ((d * j + b : ℕ) : ℝ) ≤ δ / 2 := by
        calc |h| * ((d * j + b : ℕ) : ℝ) ≤ |h| * (A * L n) := by
              gcongr; exact le_step _ j hj
          _ ≤ δ / 2 := hh.trans hr2
      have h2 := (abs_le.1 (abs_avgExp_sub_one_le (ha1 j) (h1.trans (by linarith)))).2
      have h3 : avgExp (d * j + b) h ≤ 1 + δ := by linarith
      have h4 := hn.2.1 j hj
      rw [eval_qInteger_exp (ha1 j), ← mul_assoc]
      calc l n * ((d * j + b : ℕ) : ℝ) * avgExp (d * j + b) h ≤ (1 - δ) * (1 + δ) := by
            refine mul_le_mul h4 h3 ?_ (by linarith)
            exact div_nonneg (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (Nat.cast_nonneg _)
        _ < 1 := by nlinarith

/-! ### Expressions by symmetric polynomials -/

section Recurrences

variable {R : Type*} [CommSemiring R]

theorem esym_eq_zero (x : ℕ → R) {L m : ℕ} (h : L < m) : esym x L m = 0 := by
  induction L generalizing m with
  | zero => cases m with
    | zero => exact absurd h (lt_irrefl _)
    | succ m => simp
  | succ L ih => cases m with
    | zero => exact absurd h (Nat.not_lt_zero _)
    | succ m =>
      have h' : L < m := Nat.succ_lt_succ_iff.1 h
      rw [esym_succ_succ, ih h', ih (h'.trans (Nat.lt_succ_self m)), mul_zero, add_zero]

/-- A first variable equal to zero can be dropped. -/
theorem esym_drop_zero {x : ℕ → R} (hx : x 0 = 0) (L m : ℕ) :
    esym x (L + 1) m = esym (fun j => x (j + 1)) L m := by
  induction L generalizing m with
  | zero => cases m <;> simp [esym_succ_succ, hx]
  | succ L ih => cases m with
    | zero => simp
    | succ m => rw [esym_succ_succ, ih, ih, esym_succ_succ]

theorem hsym_drop_zero {x : ℕ → R} (hx : x 0 = 0) (L m : ℕ) :
    hsym x (L + 1) m = hsym (fun j => x (j + 1)) L m := by
  induction L generalizing m with
  | zero => cases m <;> simp [hsym_succ_succ, hx]
  | succ L ih => induction m with
    | zero => simp
    | succ m ihm => rw [hsym_succ_succ, ih, ihm, hsym_succ_succ]

theorem recurrence_vanish {T : ℕ → ℕ → R} {c : ℕ → ℕ → R} (h0 : ∀ k, T 0 (k + 1) = 0)
    (hs : ∀ n k, T (n + 1) (k + 1) = T n k + c n k * T n (k + 1)) {n k : ℕ} (h : n < k) :
    T n k = 0 := by
  induction n generalizing k with
  | zero =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    exact h0 k
  | succ n ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt h)
    have h' : n < k := Nat.succ_lt_succ_iff.1 h
    rw [Nat.succ_eq_add_one, hs, ih h', ih (h'.trans (Nat.lt_succ_self k)), mul_zero, add_zero]

/-- A recurrence with row-dependent weights gives elementary symmetric functions. -/
theorem recurrence_eq_esym {T : ℕ → ℕ → R} {w : ℕ → R} (h00 : T 0 0 = 1)
    (h0 : ∀ k, T 0 (k + 1) = 0) (hs0 : ∀ n, T (n + 1) 0 = w n * T n 0)
    (hs : ∀ n k, T (n + 1) (k + 1) = T n k + w n * T n (k + 1)) (m k : ℕ) :
    T (m + k) k = esym w (m + k) m := by
  induction h : m + k generalizing m k with
  | zero =>
    obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.1 h
    simp [h00]
  | succ n ih =>
    cases k with
    | zero =>
      obtain rfl : m = n + 1 := by omega
      rw [hs0, ih n 0 (by omega), esym_succ_succ, esym_eq_zero w (Nat.lt_succ_self n), zero_add]
    | succ k =>
      cases m with
      | zero =>
        obtain rfl : k = n := by omega
        rw [hs, ih 0 k (by omega), recurrence_vanish h0 hs (Nat.lt_succ_self k)]
        simp
      | succ m =>
        rw [hs, ih (m + 1) k (by omega), ih m (k + 1) (by omega), esym_succ_succ]

/-- A recurrence with column-dependent weights gives complete homogeneous functions. -/
theorem recurrence_eq_hsym {T : ℕ → ℕ → R} {w : ℕ → R} (h00 : T 0 0 = 1)
    (h0 : ∀ k, T 0 (k + 1) = 0) (hs0 : ∀ n, T (n + 1) 0 = w 0 * T n 0)
    (hs : ∀ n k, T (n + 1) (k + 1) = T n k + w (k + 1) * T n (k + 1)) (m k : ℕ) :
    T (m + k) k = hsym w (k + 1) m := by
  induction h : m + k generalizing m k with
  | zero =>
    obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.1 h
    simp [h00]
  | succ n ih =>
    cases k with
    | zero =>
      obtain rfl : m = n + 1 := by omega
      rw [hs0, ih n 0 (by omega), hsym_succ_succ w 0 n, hsym_zero_succ, zero_add (w 0 * _)]
    | succ k =>
      cases m with
      | zero =>
        obtain rfl : k = n := by omega
        rw [hs, ih 0 k (by omega),
          recurrence_vanish (c := fun _ k => w (k + 1)) h0 hs (Nat.lt_succ_self k)]
        simp
      | succ m =>
        rw [hs, ih (m + 1) k (by omega), ih m (k + 1) (by omega), hsym_succ_succ w (k + 1) m]

theorem esym_eq_multiset (x : ℕ → R) (L m : ℕ) :
    esym x L m = ((Multiset.range L).map x).esymm m := by
  induction L generalizing m with
  | zero => cases m <;> simp [Multiset.esymm, Multiset.powersetCard_zero_right]
  | succ L ih => cases m with
    | zero => simp [Multiset.esymm]
    | succ m =>
      rw [esym_succ_succ, ih, ih, Multiset.range_succ, Multiset.map_cons]
      simp [Multiset.esymm, Multiset.powersetCard_cons, Multiset.sum_map_mul_left]

theorem hsym_eq_sum_antidiagonal (x : ℕ → R) (L m : ℕ) :
    hsym x (L + 1) m = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, hsym x L p.1 * x L ^ p.2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [hsym_succ_succ, ih, Finset.Nat.sum_antidiagonal_succ', pow_zero, mul_one, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun p _ => by ring

end Recurrences

theorem elementary_eq_esymm (L m : ℕ) (v : Fin L → Polynomial ℝ) :
    elementary L m v = MvPolynomial.aeval v (MvPolynomial.esymm (Fin L) ℝ m) := by
  simp [elementary, MvPolynomial.esymm, map_sum, map_prod]

theorem elementary_eq_esym (x : ℕ → Polynomial ℝ) (L m : ℕ) :
    elementary L m (fun i => x i) = esym x L m := by
  have h : (Finset.univ : Finset (Fin L)).val.map (fun i : Fin L => x i) =
      (Multiset.range L).map x := by
    have h1 := congrArg Finset.val (Fin.map_valEmbedding_univ (n := L))
    rw [Nat.Iio_eq_range, Finset.map_val, Finset.range_val] at h1
    rw [← h1, Multiset.map_map]
    rfl
  rw [elementary_eq_esymm, MvPolynomial.aeval_esymm_eq_multiset_esymm, esym_eq_multiset, h]

theorem homogeneous_eq_hsymm (L m : ℕ) (v : Fin L → Polynomial ℝ) :
    homogeneous L m v = MvPolynomial.aeval v (MvPolynomial.hsymm (Fin L) ℝ m) := by
  rw [homogeneous, MvPolynomial.hsymm, map_sum]
  symm
  refine Finset.sum_bij' (fun s _ i => ⟨(s : Multiset (Fin L)).count i, ?_⟩)
    (fun a ha => (Sym.equivNatSumOfFintype (Fin L) m).symm
      ⟨fun i => (a i).val, (Finset.mem_filter.1 ha).2⟩) ?_ ?_ ?_ ?_ ?_
  · exact Nat.lt_succ_of_le ((Multiset.count_le_card i _).trans_eq s.2)
  · intro s _
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Sym.equivNatSumOfFintype (Fin L) m s).2⟩
  · intro a _
    exact Finset.mem_univ _
  · intro s _
    exact (Equiv.symm_apply_eq _).2 (Subtype.ext rfl)
  · intro a ha
    have h := congrArg Subtype.val ((Sym.equivNatSumOfFintype (Fin L) m).apply_symm_apply
      ⟨fun i => (a i).val, (Finset.mem_filter.1 ha).2⟩)
    exact funext fun i => Fin.ext (congrFun h i)
  · intro s _
    rw [map_multiset_prod, Multiset.map_map, Finset.prod_multiset_map_count]
    refine (Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_).trans ?_
    · rw [Multiset.count_eq_zero_of_notMem fun h => hi (Multiset.mem_toFinset.2 h), pow_zero]
    · exact Finset.prod_congr rfl fun i _ => by simp

/-- Coefficients of a product of truncated geometric series. -/
theorem coeff_prod_geom (x : ℕ → Polynomial ℝ) (M L j : ℕ) (hj : j ≤ M) :
    (∏ i ∈ Finset.range L, ∑ a ∈ Finset.range (M + 1),
      (Polynomial.C (x i) * Polynomial.X) ^ a : Polynomial (Polynomial ℝ)).coeff j =
      hsym x L j := by
  induction L generalizing j with
  | zero => cases j <;> simp [Polynomial.coeff_one]
  | succ L ih =>
    rw [Finset.prod_range_succ, Polynomial.coeff_mul, hsym_eq_sum_antidiagonal]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    rw [ih p.1 (by omega), Polynomial.finsetSum_coeff]
    congr 1
    simp only [mul_pow, ← Polynomial.C_pow, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (by omega))]

theorem homogeneous_eq_hsym (x : ℕ → Polynomial ℝ) (L m : ℕ) :
    homogeneous L m (fun i => x i) = hsym x L m := by
  rw [← coeff_prod_geom x m L m le_rfl, Finset.prod_range]
  simp only [Finset.sum_range]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Polynomial.finsetSum_coeff, homogeneous,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : ∏ i, (Polynomial.C (x (i : Fin L)) * Polynomial.X) ^ (a i).val =
      Polynomial.C (∏ i : Fin L, x i ^ (a i).val) * Polynomial.X ^ ∑ i, (a i).val := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, map_prod, map_pow]
  rw [h, Polynomial.coeff_C_mul_X_pow]
  simp only [eq_comm]

/-! ### The common theorem of the written proof -/

theorem tendsto_ratio {s L m : ℕ → ℕ} (hs : Tendsto s atTop atTop) {κ ρ : ℝ} (hκ : 0 < κ)
    (hL : Tendsto (fun n => (L n : ℝ) / s n) atTop (𝓝 κ))
    (hm : Tendsto (fun n => (m n : ℝ) / s n) atTop (𝓝 ρ)) :
    Tendsto L atTop atTop ∧ Tendsto (fun n => (m n : ℝ) / L n) atTop (𝓝 (ρ / κ)) := by
  have hs0 : ∀ᶠ n in atTop, (s n : ℝ) ≠ 0 := by
    filter_upwards [hs.eventually_gt_atTop 0] with n hn
    exact_mod_cast hn.ne'
  constructor
  · refine (tendsto_natCast_atTop_iff (R := ℝ)).1 ?_
    refine (hL.pos_mul_atTop hκ (tendsto_natCast_atTop_atTop.comp hs)).congr' ?_
    filter_upwards [hs0] with n hn
    exact div_mul_cancel₀ _ hn
  · refine (hm.div hL hκ.ne').congr' ?_
    filter_upwards [hs0] with n hn
    exact div_div_div_cancel_right₀ hn _ _

theorem eventually_le_of_ratio {N K : ℕ → ℕ} (hN : Tendsto N atTop atTop) {α : ℝ} (hα1 : α < 1)
    (hr : Tendsto (fun j => (K j : ℝ) / N j) atTop (𝓝 α)) : ∀ᶠ j in atTop, K j ≤ N j := by
  filter_upwards [hN.eventually_gt_atTop 0, hr.eventually_lt_const hα1] with j h1 h2
  have h3 : (0 : ℝ) < N j := by exact_mod_cast h1
  rw [div_lt_one h3] at h2
  exact_mod_cast h2.le

/-- The common theorem of the written proof, elementary case. The variables are
`[b], [d + b], …, [d (L - 1) + b]`, which are the `[a_j]` of the written proof with
`a_j = d j + β` for `1 ≤ j ≤ L` and `b = d + β`. The scale `s n` is `n` there. -/
theorem common_theorem_elementary {d b : ℕ} (hd : 1 ≤ d) (hb : 1 ≤ b) {s L m : ℕ → ℕ}
    (hs : Tendsto s atTop atTop) {κ ρ : ℝ} (hρ : 0 < ρ) (hρκ : ρ < κ)
    (hL : Tendsto (fun n => (L n : ℝ) / s n) atTop (𝓝 κ))
    (hm : Tendsto (fun n => (m n : ℝ) / s n) atTop (𝓝 ρ)) :
    (∀ᶠ n in atTop, elementary (L n) (m n) (fun i => qInteger (d * i.val + b)) ≠ 0) ∧
    ∀ x : ℝ, Tendsto (fun n => standardizedCDF
      (elementary (L n) (m n) fun i => qInteger (d * i.val + b)) x) atTop
      (𝓝 (ProbabilityTheory.gaussianReal 0 1 (Set.Iic x)).toReal) := by
  have hκ : 0 < κ := hρ.trans hρκ
  obtain ⟨hL', hm'⟩ := tendsto_ratio hs hκ hL hm
  have hτ1 : ρ / κ < 1 := (div_lt_one hκ).2 hρκ
  have he : ∀ n, elementary (L n) (m n) (fun i => qInteger (d * i.val + b)) =
      esym (fun j => qInteger (d * j + b)) (L n) (m n) := fun n =>
    elementary_eq_esym (fun j => qInteger (d * j + b)) (L n) (m n)
  simp only [he]
  refine ⟨?_, fun x => esym_normal_limit hd hb hL' (div_pos hρ hκ) hτ1 hm' x⟩
  filter_upwards [hL'.eventually_gt_atTop 0, hm'.eventually_lt_const hτ1] with n h1 h2 h3
  have h4 : (0 : ℝ) < L n := by exact_mod_cast h1
  rw [div_lt_one h4] at h2
  have h5 := esym_pos (x := fun j => (qInteger (d * j + b)).eval 1) (L := L n) (m := m n)
    (fun j => by
      rw [eval_one_qInteger]
      exact_mod_cast lt_of_lt_of_le (Nat.succ_pos j) (step_le hd hb j)) (by exact_mod_cast h2.le)
  have h6 := map_esym (Polynomial.evalRingHom 1) (fun j => qInteger (d * j + b)) (L n) (m n)
  rw [h3, map_zero] at h6
  exact h5.ne h6

/-- The common theorem of the written proof, complete homogeneous case. -/
theorem common_theorem_complete {d b : ℕ} (hd : 1 ≤ d) (hb : 1 ≤ b) {s L m : ℕ → ℕ}
    (hs : Tendsto s atTop atTop) {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    (hL : Tendsto (fun n => (L n : ℝ) / s n) atTop (𝓝 κ))
    (hm : Tendsto (fun n => (m n : ℝ) / s n) atTop (𝓝 ρ)) :
    (∀ᶠ n in atTop, homogeneous (L n) (m n) (fun i => qInteger (d * i.val + b)) ≠ 0) ∧
    ∀ x : ℝ, Tendsto (fun n => standardizedCDF
      (homogeneous (L n) (m n) fun i => qInteger (d * i.val + b)) x) atTop
      (𝓝 (ProbabilityTheory.gaussianReal 0 1 (Set.Iic x)).toReal) := by
  obtain ⟨hL', hm'⟩ := tendsto_ratio hs hκ hL hm
  have he : ∀ n, homogeneous (L n) (m n) (fun i => qInteger (d * i.val + b)) =
      hsym (fun j => qInteger (d * j + b)) (L n) (m n) := fun n =>
    homogeneous_eq_hsym (fun j => qInteger (d * j + b)) (L n) (m n)
  simp only [he]
  refine ⟨?_, fun x => hsym_normal_limit hd hb hL' (div_pos hρ hκ) hm' x⟩
  filter_upwards [hL'.eventually_gt_atTop 0] with n h1 h3
  have h5 := hsym_pos (x := fun j => (qInteger (d * j + b)).eval 1)
    (fun j => by
      rw [eval_one_qInteger]
      exact_mod_cast lt_of_lt_of_le (Nat.succ_pos j) (step_le hd hb j)) h1 (m n)
  have h6 := map_hsym (Polynomial.evalRingHom 1) (fun j => qInteger (d * j + b)) (L n) (m n)
  rw [h3, map_zero] at h6
  exact h5.ne h6

/-! ### Symmetric function expressions of the four families -/

theorem qStirlingFirst_eq_elementary {n k : ℕ} (h : k ≤ n) :
    qStirlingFirst n k = elementary (n - 1) (n - k) (fun i => qInteger (i.val + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [Nat.add_sub_cancel, elementary_eq_esym (fun j => qInteger (j + 1)),
    recurrence_eq_esym (T := qStirlingFirst) (w := qInteger) rfl (fun _ => rfl) (fun _ => rfl)
      (fun _ _ => rfl)]
  cases hn : m + k with
  | zero =>
    obtain ⟨rfl, -⟩ := Nat.add_eq_zero_iff.1 hn
    simp
  | succ n => rw [Nat.add_sub_cancel, esym_drop_zero (by simp [qInteger])]

theorem qStirlingFirstB_eq_elementary {n k : ℕ} (h : k ≤ n) :
    qStirlingFirstB n k = elementary n (n - k) (fun i => qInteger (2 * i.val + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [Nat.add_sub_cancel, elementary_eq_esym (fun j => qInteger (2 * j + 1))]
  exact recurrence_eq_esym (T := qStirlingFirstB) (w := fun j => qInteger (2 * j + 1)) rfl
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) m k

theorem qStirlingSecond_eq_homogeneous {n k : ℕ} (h : k ≤ n) :
    qStirlingSecond n k = homogeneous k (n - k) (fun i => qInteger (i.val + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [Nat.add_sub_cancel, homogeneous_eq_hsym (fun j => qInteger (j + 1)),
    ← hsym_drop_zero (x := qInteger) (by simp [qInteger])]
  exact recurrence_eq_hsym (T := qStirlingSecond) (w := qInteger) rfl (fun _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) m k

theorem qStirlingSecondB_eq_homogeneous {n k : ℕ} (h : k ≤ n) :
    qStirlingSecondB n k =
      homogeneous (k + 1) (n - k) (fun i => qInteger (2 * i.val + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [Nat.add_sub_cancel, homogeneous_eq_hsym (fun j => qInteger (2 * j + 1))]
  exact recurrence_eq_hsym (T := qStirlingSecondB) (w := fun j => qInteger (2 * j + 1)) rfl
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) m k

/-- For `k ≤ n` the four symmetric function expressions equal the polynomials defined by the
recurrences. -/
theorem stirling_eq_recurrence {n k : ℕ} (h : k ≤ n) :
    stirling 0 n k = qStirlingFirst n k ∧ stirling 1 n k = qStirlingFirstB n k ∧
      stirling 2 n k = qStirlingSecond n k ∧ stirling 3 n k = qStirlingSecondB n k :=
  ⟨(qStirlingFirst_eq_elementary h).symm, (qStirlingFirstB_eq_elementary h).symm,
    (qStirlingSecond_eq_homogeneous h).symm, (qStirlingSecondB_eq_homogeneous h).symm⟩

/-! ### Main theorems -/

/-- If `N j → ∞` and `K j / N j → α` with `0 < α < 1`, then all four families have the standard
normal limit, by the common theorem with `m = N j - K j` and scale `N j`. -/
theorem stirling_normal_limit {N K : ℕ → ℕ} (hN : Tendsto N atTop atTop) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hr : Tendsto (fun j => (K j : ℝ) / N j) atTop (𝓝 α)) (family : Fin 4) (x : ℝ) :
    Tendsto (fun j => standardizedCDF (stirling family (N j) (K j)) x) atTop
      (𝓝 (ProbabilityTheory.gaussianReal 0 1 (Set.Iic x)).toReal) := by
  have hN0 : ∀ᶠ j in atTop, (N j : ℝ) ≠ 0 := by
    filter_upwards [hN.eventually_gt_atTop 0] with j hj
    exact_mod_cast hj.ne'
  have hinv : Tendsto (fun j => 1 / (N j : ℝ)) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
  have h1 : Tendsto (fun j => (N j : ℝ) / N j) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (hN0.mono fun j hj => (div_self hj).symm)
  have hm : Tendsto (fun j => ((N j - K j : ℕ) : ℝ) / N j) atTop (𝓝 (1 - α)) := by
    refine (h1.sub hr).congr' ?_
    filter_upwards [eventually_le_of_ratio hN hα1 hr] with j hj
    rw [Nat.cast_sub hj, sub_div]
  have hN1 : Tendsto (fun j => ((N j - 1 : ℕ) : ℝ) / N j) atTop (𝓝 1) := by
    have h2 := h1.sub hinv
    rw [sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [hN.eventually_ge_atTop 1] with j hj
    rw [Nat.cast_sub hj, Nat.cast_one, sub_div]
  have hK1 : Tendsto (fun j => ((K j + 1 : ℕ) : ℝ) / N j) atTop (𝓝 α) := by
    have h2 := hr.add hinv
    rw [add_zero] at h2
    refine h2.congr fun j => ?_
    rw [Nat.cast_add, Nat.cast_one, add_div]
  have hρ : 0 < 1 - α := by linarith
  have hρ1 : 1 - α < 1 := by linarith
  match family with
  | 0 =>
    have h := (common_theorem_elementary le_rfl le_rfl hN hρ hρ1 hN1 hm).2 x
    simp only [one_mul] at h
    exact h
  | 1 => exact (common_theorem_elementary one_le_two le_rfl hN hρ hρ1 h1 hm).2 x
  | 2 =>
    have h := (common_theorem_complete le_rfl le_rfl hN hα0 hρ hr hm).2 x
    simp only [one_mul] at h
    exact h
  | 3 => exact (common_theorem_complete one_le_two le_rfl hN hα0 hρ hK1 hm).2 x

/-- **Sagan–Swanson Conjecture 7.8.** Let `N j → ∞`, `K j → ∞` and `K j / N j → α` with
`0 < α < 1`. Then the coefficient distribution of each of the four polynomials `S[N j, K j]`,
`c[N j, K j]`, `S_B[N j, K j]` and `c_B[N j, K j]`, centred by its own mean and divided by its own
standard deviation, converges to the standard normal law: the distribution functions converge at
every real `x`. The polynomials are the ones defined by the four recurrences.

The hypothesis `_hK` belongs to the conjecture but follows from the others. No hypothesis
`K j ≤ N j` is needed, since it holds for all large `j`. -/
theorem sagan_swanson_conjecture_7_8 (N K : ℕ → ℕ)
    (hN : Tendsto N atTop atTop) (_hK : Tendsto K atTop atTop)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (hr : Tendsto (fun j => (K j : ℝ) / (N j : ℝ)) atTop (𝓝 α)) (x : ℝ) :
    Tendsto (fun j => standardizedCDF (qStirlingSecond (N j) (K j)) x) atTop
      (𝓝 (ProbabilityTheory.gaussianReal 0 1 (Set.Iic x)).toReal) ∧
    Tendsto (fun j => standardizedCDF (qStirlingFirst (N j) (K j)) x) atTop
      (𝓝 (ProbabilityTheory.gaussianReal 0 1 (Set.Iic x)).toReal) ∧
    Tendsto (fun j => standardizedCDF (qStirlingSecondB (N j) (K j)) x) atTop
      (𝓝 (ProbabilityTheory.gaussianReal 0 1 (Set.Iic x)).toReal) ∧
    Tendsto (fun j => standardizedCDF (qStirlingFirstB (N j) (K j)) x) atTop
      (𝓝 (ProbabilityTheory.gaussianReal 0 1 (Set.Iic x)).toReal) := by
  have hle := eventually_le_of_ratio hN hα1 hr
  have h := fun family => stirling_normal_limit hN hα0 hα1 hr family x
  refine ⟨(h 2).congr' ?_, (h 0).congr' ?_, (h 3).congr' ?_, (h 1).congr' ?_⟩ <;>
    filter_upwards [hle] with j hj
  · rw [(stirling_eq_recurrence hj).2.2.1]
  · rw [(stirling_eq_recurrence hj).1]
  · rw [(stirling_eq_recurrence hj).2.2.2]
  · rw [(stirling_eq_recurrence hj).2.1]

set_option linter.unusedVariables false in
/-- The Prove2Me mission statement, word for word. The hypotheses `hle` and `hK` are kept from that
statement; the proof does not need them. -/
theorem four_normal_limits (N K : ℕ → ℕ) (hle : ∀ j, K j ≤ N j)
    (hN : Filter.Tendsto N Filter.atTop Filter.atTop)
    (hK : Filter.Tendsto K Filter.atTop Filter.atTop)
    (α : ℝ) (ha : 0 < α) (ha' : α < 1)
    (hr : Filter.Tendsto (fun j => (K j : ℝ)/(N j : ℝ)) Filter.atTop (nhds α))
    (family : Fin 4) (x : ℝ) :
    Filter.Tendsto (fun j => standardizedCDF (stirling family (N j) (K j)) x)
      Filter.atTop (nhds ((ProbabilityTheory.gaussianReal 0 1 (Set.Iic x)).toReal)) :=
  stirling_normal_limit hN ha ha' hr family x

end SaganSwansonNormality

theorem solution (N K : ℕ → ℕ) (hle : ∀ j, K j ≤ N j)
    (hN : Filter.Tendsto N Filter.atTop Filter.atTop)
    (hK : Filter.Tendsto K Filter.atTop Filter.atTop)
    (α : ℝ) (ha : 0 < α) (ha' : α < 1)
    (hr : Filter.Tendsto (fun j => (K j : ℝ)/(N j : ℝ)) Filter.atTop (nhds α))
    (family : Fin 4) (x : ℝ) :
    Filter.Tendsto (fun j => Prove2MeQStirlingNormality.standardizedCDF
        (Prove2MeQStirlingNormality.stirling family (N j) (K j)) x)
      Filter.atTop (nhds ((ProbabilityTheory.gaussianReal 0 1 (Set.Iic x)).toReal)) :=
  SaganSwansonNormality.four_normal_limits N K hle hN hK α ha ha' hr family x
