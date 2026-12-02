import Conjectures.NemethSeberryShuPermanentExpansion
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

/-!
# Centered Gamma inverse-moment and Taylor bounds for Németh–Seberry–Shu

Formalizes the Gamma-variable steps from Section 2 of the written quadratic
refinement (`docs/nss/quadratic-refinement.md`), credited to Cinna Davis and
GPT-6.2 Astra:

1. Exact inverse moments under the normalized `Gamma(n + 1, 1)` density
   `w_n(t) = exp(-t) * t^n / n!` on `(0, ∞)` for `Z = n / t`:
   - `∫_{t > 0} w_n(t) dt = 1`
   - `∫_{t > 0} w_n(t) * (n / t) dt = 1` (`1 ≤ n`), hence `∫_{t > 0} w_n(t) * (n / t - 1) dt = 0`
   - `∫_{t > 0} w_n(t) * (n / t - 1)^2 dt = 1 / (n - 1)` (`2 ≤ n`)
2. Exponential Cramér tail bounds outside the window `n / t ∈ [3/4, 5/4]`
   (equivalently `t ∈ [4n/5, 4n/3]`):
   - Lower tail `0 < t ≤ 4n/5` is at most `(4/5) * (124/125)^n`
   - Upper tail `t ≥ 4n/3` is at most `(4/3) * (24/25)^n`
   - Combined window-complement probability is at most `(32/15) * (124/125)^n`
3. Centered second-order Taylor reduction: any profile `R(n / t)` uniformly
   approximated on `[3/4, 5/4]` by `Δ₁ + Δ₁' * (s - 1)` up to `ε_I + M * (s - 1)^2`
   and having tail integral at most `ε_tail` outside `[3/4, 5/4]` has
   `Gamma(n + 1, 1)` expectation within `O(1 / n)` of `Δ₁`, exploiting exact
   cancellation of the centered linear term `Δ₁' * (Z - 1)`.
-/

open MeasureTheory Set

namespace NemethSeberryShu

noncomputable section

/-- The normalized `Gamma(n + 1, 1)` probability density `exp(-t) * t^n / n!` on `(0, ∞)`. -/
def gammaDensity (n : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-t) * t ^ n / (n.factorial : ℝ)

/-- The central window `{t > 0 | n / t ∈ [3/4, 5/4]}` used in Section 2 of the
quadratic refinement. -/
def gammaCentralWindow (n : ℕ) : Set ℝ :=
  {t : ℝ | 0 < t ∧ (n : ℝ) / t ∈ Icc (3 / 4 : ℝ) (5 / 4)}

/-- The complement `{t > 0 | n / t ∉ [3/4, 5/4]}` inside `(0, ∞)`. -/
def gammaTailRegion (n : ℕ) : Set ℝ :=
  {t : ℝ | 0 < t ∧ (n : ℝ) / t ∉ Icc (3 / 4 : ℝ) (5 / 4)}

/-- Exponential upper bound `(32/15) * (124/125)^n` on the `Gamma(n + 1, 1)` mass
of `gammaTailRegion n`. -/
def gammaTailBound (n : ℕ) : ℝ :=
  (32 / 15 : ℝ) * (124 / 125 : ℝ) ^ n

private theorem gamma_monomial_integral (k : ℕ) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ k) = (k.factorial : ℝ) := by
  have h := Real.Gamma_eq_integral (show 0 < (k : ℝ) + 1 by positivity)
  simpa only [Real.Gamma_nat_eq_factorial, add_sub_cancel_right, Real.rpow_natCast] using h.symm

private theorem integrableOn_gamma_monomial (k : ℕ) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ k) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent (show 0 < (k : ℝ) + 1 by positivity)
  simpa only [add_sub_cancel_right, Real.rpow_natCast] using h

private theorem integrableOn_scaled_gamma_monomial (k : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => Real.exp (-(b * t)) * t ^ k) (Ioi 0) := by
  let f : ℝ → ℝ := (Ioi (0 : ℝ)).indicator (fun u => Real.exp (-u) * u ^ k)
  have hf : Integrable f :=
    (integrable_indicator_iff measurableSet_Ioi).mpr (integrableOn_gamma_monomial k)
  have hcomp : Integrable (fun t : ℝ => f (b * t)) := hf.comp_mul_left' hb.ne'
  have hscaled : Integrable (fun t : ℝ => (b ^ k)⁻¹ * f (b * t)) := hcomp.const_mul (b ^ k)⁻¹
  have heq : (fun t : ℝ => (b ^ k)⁻¹ * f (b * t)) =
      (Ioi (0 : ℝ)).indicator (fun t => Real.exp (-(b * t)) * t ^ k) := by
    ext t
    by_cases ht : 0 < t
    · have hbt : 0 < b * t := mul_pos hb ht
      have hbk : b ^ k ≠ 0 := pow_ne_zero k hb.ne'
      simp only [f, indicator_of_mem (mem_Ioi.mpr ht), indicator_of_mem (mem_Ioi.mpr hbt),
        mul_pow]
      field_simp
    · have hbt : ¬ 0 < b * t := fun h => ht (pos_of_mul_pos_right h hb.le)
      simp [f, mem_Ioi, ht, hbt]
  rw [heq] at hscaled
  exact (integrable_indicator_iff measurableSet_Ioi).mp hscaled

private theorem scaled_gamma_monomial_integral (k : ℕ) {b : ℝ} (hb : 0 < b) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-(b * t)) * t ^ k) =
      b⁻¹ ^ (k + 1) * (k.factorial : ℝ) := by
  have hcomp := integral_comp_mul_left_Ioi (fun u : ℝ => Real.exp (-u) * u ^ k) 0 hb
  rw [mul_zero, smul_eq_mul, gamma_monomial_integral] at hcomp
  have hrew : (fun t : ℝ => Real.exp (-(b * t)) * (b * t) ^ k) =
      fun t : ℝ => b ^ k * (Real.exp (-(b * t)) * t ^ k) := by
    ext t
    rw [mul_pow]
    ring
  rw [hrew, integral_const_mul] at hcomp
  have hbk : b ^ k ≠ 0 := pow_ne_zero k hb.ne'
  apply mul_left_cancel₀ hbk
  rw [hcomp]
  have hb0 : b ≠ 0 := hb.ne'
  rw [inv_pow]
  field_simp
  ring

theorem gammaDensity_nonneg (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ gammaDensity n t := by
  unfold gammaDensity
  positivity

theorem integrableOn_gammaDensity (n : ℕ) :
    IntegrableOn (gammaDensity n) (Ioi 0) := by
  unfold gammaDensity
  exact (integrableOn_gamma_monomial n).div_const _

/-- The `Gamma(n + 1, 1)` density integrates to `1` on `(0, ∞)`. -/
theorem gammaDensity_integral (n : ℕ) :
    (∫ t in Ioi (0 : ℝ), gammaDensity n t) = 1 := by
  unfold gammaDensity
  rw [integral_div, gamma_monomial_integral]
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  exact div_self hfac

theorem integrableOn_gammaDensity_mul_inv {n : ℕ} (hn : 1 ≤ n) :
    IntegrableOn (fun t : ℝ => gammaDensity n t * ((n : ℝ) / t)) (Ioi 0) := by
  have hcongr : EqOn (fun t : ℝ => gammaDensity n t * ((n : ℝ) / t))
      (fun t : ℝ => ((n : ℝ) / (n.factorial : ℝ)) * (Real.exp (-t) * t ^ (n - 1))) (Ioi 0) := by
    intro t ht
    have ht0 : t ≠ 0 := (mem_Ioi.mp ht).ne'
    have hpow : t ^ n = t ^ (n - 1) * t := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
    dsimp only [gammaDensity]
    rw [hpow]
    field_simp
  have hbase : IntegrableOn
      (fun t : ℝ => ((n : ℝ) / (n.factorial : ℝ)) * (Real.exp (-t) * t ^ (n - 1))) (Ioi 0) :=
    (integrableOn_gamma_monomial (n - 1)).const_mul _
  exact IntegrableOn.congr_fun hbase hcongr.symm measurableSet_Ioi

theorem integrableOn_gammaDensity_centered {n : ℕ} (hn : 1 ≤ n) :
    IntegrableOn (fun t : ℝ => gammaDensity n t * ((n : ℝ) / t - 1)) (Ioi 0) := by
  have hsub : (fun t : ℝ => gammaDensity n t * ((n : ℝ) / t - 1)) =
      fun t : ℝ => gammaDensity n t * ((n : ℝ) / t) - gammaDensity n t := by
    ext t
    ring
  rw [hsub]
  exact (integrableOn_gammaDensity_mul_inv hn).sub (integrableOn_gammaDensity n)

/-- Exact first inverse moment `E[n / T] = 1` for `T ~ Gamma(n + 1, 1)` (`1 ≤ n`). -/
theorem gamma_inverse_first_moment {n : ℕ} (hn : 1 ≤ n) :
    (∫ t in Ioi (0 : ℝ), gammaDensity n t * ((n : ℝ) / t)) = 1 := by
  have hcongr : EqOn (fun t : ℝ => gammaDensity n t * ((n : ℝ) / t))
      (fun t : ℝ => ((n : ℝ) / (n.factorial : ℝ)) * (Real.exp (-t) * t ^ (n - 1))) (Ioi 0) := by
    intro t ht
    have ht0 : t ≠ 0 := (mem_Ioi.mp ht).ne'
    have hpow : t ^ n = t ^ (n - 1) * t := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
    dsimp only [gammaDensity]
    rw [hpow]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    gamma_monomial_integral]
  have hfac : n.factorial = n * (n - 1).factorial := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    simp [Nat.factorial_succ]
  have hpred : ((n - 1).factorial : ℝ) ≠ 0 := by positivity
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [hfac, Nat.cast_mul]
  field_simp

/-- Exact centering identity `E[n / T - 1] = 0` for `T ~ Gamma(n + 1, 1)` (`1 ≤ n`). -/
theorem gamma_inverse_centered_first_moment {n : ℕ} (hn : 1 ≤ n) :
    (∫ t in Ioi (0 : ℝ), gammaDensity n t * ((n : ℝ) / t - 1)) = 0 := by
  have hsub : (fun t : ℝ => gammaDensity n t * ((n : ℝ) / t - 1)) =
      fun t : ℝ => gammaDensity n t * ((n : ℝ) / t) - gammaDensity n t := by
    ext t
    ring
  rw [hsub, integral_sub (integrableOn_gammaDensity_mul_inv hn) (integrableOn_gammaDensity n),
    gamma_inverse_first_moment hn, gammaDensity_integral n, sub_self]

theorem integrableOn_gammaDensity_mul_inv_sq {n : ℕ} (hn : 2 ≤ n) :
    IntegrableOn (fun t : ℝ => gammaDensity n t * ((n : ℝ) / t) ^ 2) (Ioi 0) := by
  have hcongr : EqOn (fun t : ℝ => gammaDensity n t * ((n : ℝ) / t) ^ 2)
      (fun t : ℝ => ((n : ℝ) ^ 2 / (n.factorial : ℝ)) * (Real.exp (-t) * t ^ (n - 2)))
      (Ioi 0) := by
    intro t ht
    have ht0 : t ≠ 0 := (mem_Ioi.mp ht).ne'
    have hpow : t ^ n = t ^ (n - 2) * t ^ 2 := by
      rw [← pow_add, Nat.sub_add_cancel hn]
    dsimp only [gammaDensity]
    rw [hpow, div_pow]
    field_simp
  have hbase : IntegrableOn
      (fun t : ℝ => ((n : ℝ) ^ 2 / (n.factorial : ℝ)) * (Real.exp (-t) * t ^ (n - 2)))
      (Ioi 0) :=
    (integrableOn_gamma_monomial (n - 2)).const_mul _
  exact IntegrableOn.congr_fun hbase hcongr.symm measurableSet_Ioi

theorem integrableOn_gammaDensity_centered_sq {n : ℕ} (hn : 2 ≤ n) :
    IntegrableOn (fun t : ℝ => gammaDensity n t * ((n : ℝ) / t - 1) ^ 2) (Ioi 0) := by
  have hexpand : (fun t : ℝ => gammaDensity n t * ((n : ℝ) / t - 1) ^ 2) =
      fun t : ℝ => gammaDensity n t * ((n : ℝ) / t) ^ 2 -
        2 * (gammaDensity n t * ((n : ℝ) / t)) + gammaDensity n t := by
    ext t
    ring
  rw [hexpand]
  exact ((integrableOn_gammaDensity_mul_inv_sq hn).sub
    ((integrableOn_gammaDensity_mul_inv (by omega)).const_mul 2)).add
    (integrableOn_gammaDensity n)

/-- Exact second centered inverse moment `E[(n / T - 1)^2] = 1 / (n - 1)` for `2 ≤ n`. -/
theorem gamma_inverse_variance {n : ℕ} (hn : 2 ≤ n) :
    (∫ t in Ioi (0 : ℝ), gammaDensity n t * ((n : ℝ) / t - 1) ^ 2) =
      1 / ((n : ℝ) - 1) := by
  have hsq : (∫ t in Ioi (0 : ℝ), gammaDensity n t * ((n : ℝ) / t) ^ 2) =
      (n : ℝ) / ((n : ℝ) - 1) := by
    have hcongr : EqOn (fun t : ℝ => gammaDensity n t * ((n : ℝ) / t) ^ 2)
        (fun t : ℝ => ((n : ℝ) ^ 2 / (n.factorial : ℝ)) * (Real.exp (-t) * t ^ (n - 2)))
        (Ioi 0) := by
      intro t ht
      have ht0 : t ≠ 0 := (mem_Ioi.mp ht).ne'
      have hpow : t ^ n = t ^ (n - 2) * t ^ 2 := by
        rw [← pow_add, Nat.sub_add_cancel hn]
      dsimp only [gammaDensity]
      rw [hpow, div_pow]
      field_simp
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      gamma_monomial_integral]
    have hfac1 : n.factorial = n * (n - 1).factorial := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
      simp [Nat.factorial_succ]
    have hfac2 : (n - 1).factorial = (n - 1) * (n - 2).factorial := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show n - 1 ≠ 0 by omega)
      rw [show n - 2 = m by omega, hm, Nat.factorial_succ]
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
    have hpred2 : ((n - 2).factorial : ℝ) ≠ 0 := by positivity
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [hfac1, hfac2, Nat.cast_mul, Nat.cast_mul, hcast]
    field_simp
  let f2 (t : ℝ) : ℝ := gammaDensity n t * ((n : ℝ) / t) ^ 2
  let f1 (t : ℝ) : ℝ := 2 * (gammaDensity n t * ((n : ℝ) / t))
  let f0 (t : ℝ) : ℝ := gammaDensity n t
  have hi2 : IntegrableOn f2 (Ioi 0) := integrableOn_gammaDensity_mul_inv_sq hn
  have hi1 : IntegrableOn f1 (Ioi 0) :=
    (integrableOn_gammaDensity_mul_inv (show 1 ≤ n by omega)).const_mul 2
  have hi0 : IntegrableOn f0 (Ioi 0) := integrableOn_gammaDensity n
  have hi21 : IntegrableOn (fun t => f2 t - f1 t) (Ioi 0) := hi2.sub hi1
  have hexpand : (fun t : ℝ => gammaDensity n t * ((n : ℝ) / t - 1) ^ 2) =
      fun t : ℝ => (f2 t - f1 t) + f0 t := by
    ext t
    dsimp [f2, f1, f0]
    ring
  rw [hexpand, integral_add hi21 hi0, integral_sub hi2 hi1]
  dsimp only [f2, f1, f0]
  rw [integral_const_mul, hsq, gamma_inverse_first_moment (by omega), gammaDensity_integral n]
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  field_simp
  ring

private theorem exp_fifth_le : Real.exp (1 / 5 : ℝ) ≤ 31 / 25 := by
  have hpow : Real.exp (1 / 5 : ℝ) ^ 5 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hlt : Real.exp (1 / 5 : ℝ) ^ 5 < (31 / 25 : ℝ) ^ 5 := by
    rw [hpow]
    exact Real.exp_one_lt_d9.trans (by norm_num)
  by_contra! h
  have hge : (31 / 25 : ℝ) ^ 5 ≤ Real.exp (1 / 5 : ℝ) ^ 5 :=
    pow_le_pow_left₀ (by norm_num) h.le 5
  linarith

private theorem exp_neg_third_le : Real.exp (-(1 / 3 : ℝ)) ≤ 18 / 25 := by
  have hthird : (25 / 18 : ℝ) ≤ Real.exp (1 / 3 : ℝ) := by
    have hpow : Real.exp (1 / 3 : ℝ) ^ 3 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hlt : (25 / 18 : ℝ) ^ 3 < Real.exp (1 / 3 : ℝ) ^ 3 := by
      rw [hpow]
      exact lt_trans (by norm_num) Real.exp_one_gt_d9
    by_contra! h
    have hle : Real.exp (1 / 3 : ℝ) ^ 3 ≤ (25 / 18 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (Real.exp_nonneg _) h.le 3
    linarith
  rw [Real.exp_neg]
  exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).2 (by norm_num; exact hthird)

/-- Exponential Cramér bound on the lower Gamma tail `{0 < t ≤ 4n/5}` (corresponding to
`n / t ≥ 5/4`). -/
theorem gamma_lower_tail_le (n : ℕ) :
    (∫ t in Ioc (0 : ℝ) (4 * (n : ℝ) / 5), gammaDensity n t) ≤
      (4 / 5 : ℝ) * (124 / 125 : ℝ) ^ n := by
  let S := Ioc (0 : ℝ) (4 * (n : ℝ) / 5)
  have hsub : S ⊆ Ioi (0 : ℝ) := Ioc_subset_Ioi_self
  let majorant (t : ℝ) : ℝ :=
    Real.exp ((n : ℝ) / 5) / (n.factorial : ℝ) * (Real.exp (-(5 / 4 * t)) * t ^ n)
  have hmajor_int : IntegrableOn majorant (Ioi 0) :=
    (integrableOn_scaled_gamma_monomial n (by norm_num : (0 : ℝ) < 5 / 4)).const_mul _
  have hpwise : ∀ t ∈ S, gammaDensity n t ≤ majorant t := by
    intro t ht
    obtain ⟨ht0, htu⟩ := mem_Ioc.mp ht
    have hexp : Real.exp (-t) ≤ Real.exp ((n : ℝ) / 5 - 5 / 4 * t) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_sub] at hexp
    have htn : 0 ≤ t ^ n / (n.factorial : ℝ) := by positivity
    have hm := mul_le_mul_of_nonneg_right hexp htn
    unfold gammaDensity majorant
    calc
      Real.exp (-t) * t ^ n / (n.factorial : ℝ)
        = Real.exp (-t) * (t ^ n / (n.factorial : ℝ)) := by ring
      _ ≤ (Real.exp ((n : ℝ) / 5) / Real.exp (5 / 4 * t)) * (t ^ n / (n.factorial : ℝ)) := hm
      _ = Real.exp ((n : ℝ) / 5) / (n.factorial : ℝ) * (Real.exp (-(5 / 4 * t)) * t ^ n) := by
        rw [Real.exp_neg]
        ring
  have h1 : (∫ t in S, gammaDensity n t) ≤ ∫ t in S, majorant t :=
    setIntegral_mono_on ((integrableOn_gammaDensity n).mono_set hsub)
      (hmajor_int.mono_set hsub) measurableSet_Ioc hpwise
  have h2 : (∫ t in S, majorant t) ≤ ∫ t in Ioi (0 : ℝ), majorant t := by
    refine setIntegral_mono_set hmajor_int ?_ hsub.eventuallyLE
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
    dsimp [majorant]
    positivity
  have heval : (∫ t in Ioi (0 : ℝ), majorant t) =
      (4 / 5 : ℝ) * ((4 / 5 : ℝ) * Real.exp (1 / 5 : ℝ)) ^ n := by
    dsimp [majorant]
    rw [integral_const_mul, scaled_gamma_monomial_integral n (by norm_num : (0 : ℝ) < 5 / 4)]
    have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
    have hexp_pow : Real.exp ((n : ℝ) / 5) = Real.exp (1 / 5 : ℝ) ^ n := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hexp_pow, mul_pow, show ((5 / 4 : ℝ)⁻¹) = 4 / 5 by norm_num, pow_succ]
    field_simp
  have hbase : (4 / 5 : ℝ) * Real.exp (1 / 5 : ℝ) ≤ 124 / 125 := by
    linarith [exp_fifth_le]
  have hpow : ((4 / 5 : ℝ) * Real.exp (1 / 5 : ℝ)) ^ n ≤ (124 / 125 : ℝ) ^ n :=
    pow_le_pow_left₀ (by positivity) hbase n
  calc
    (∫ t in S, gammaDensity n t) ≤ ∫ t in Ioi (0 : ℝ), majorant t := h1.trans h2
    _ = (4 / 5 : ℝ) * ((4 / 5 : ℝ) * Real.exp (1 / 5 : ℝ)) ^ n := heval
    _ ≤ (4 / 5 : ℝ) * (124 / 125 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_left hpow (by norm_num)

/-- Exponential Cramér bound on the upper Gamma tail `{t > 0 ∧ t ≥ 4n/3}` (corresponding to
`n / t ≤ 3/4`). -/
theorem gamma_upper_tail_le (n : ℕ) :
    (∫ t in Ioi (0 : ℝ) ∩ Ici (4 * (n : ℝ) / 3), gammaDensity n t) ≤
      (4 / 3 : ℝ) * (24 / 25 : ℝ) ^ n := by
  let S := Ioi (0 : ℝ) ∩ Ici (4 * (n : ℝ) / 3)
  have hsub : S ⊆ Ioi (0 : ℝ) := inter_subset_left
  let majorant (t : ℝ) : ℝ :=
    Real.exp (-(n : ℝ) / 3) / (n.factorial : ℝ) * (Real.exp (-(3 / 4 * t)) * t ^ n)
  have hmajor_int : IntegrableOn majorant (Ioi 0) :=
    (integrableOn_scaled_gamma_monomial n (by norm_num : (0 : ℝ) < 3 / 4)).const_mul _
  have hmeasS : MeasurableSet S := measurableSet_Ioi.inter measurableSet_Ici
  have hpwise : ∀ t ∈ S, gammaDensity n t ≤ majorant t := by
    intro t ht
    obtain ⟨ht0, htl⟩ := ht
    rw [mem_Ici] at htl
    have hexp : Real.exp (-t) ≤ Real.exp (-(n : ℝ) / 3 - 3 / 4 * t) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_sub] at hexp
    have htn : 0 ≤ t ^ n / (n.factorial : ℝ) := by
      have : 0 ≤ t := (mem_Ioi.mp ht0).le
      positivity
    have hm := mul_le_mul_of_nonneg_right hexp htn
    unfold gammaDensity majorant
    calc
      Real.exp (-t) * t ^ n / (n.factorial : ℝ)
        = Real.exp (-t) * (t ^ n / (n.factorial : ℝ)) := by ring
      _ ≤ (Real.exp (-(n : ℝ) / 3) / Real.exp (3 / 4 * t)) * (t ^ n / (n.factorial : ℝ)) := hm
      _ = Real.exp (-(n : ℝ) / 3) / (n.factorial : ℝ) * (Real.exp (-(3 / 4 * t)) * t ^ n) := by
        rw [Real.exp_neg]
        ring
  have h1 : (∫ t in S, gammaDensity n t) ≤ ∫ t in S, majorant t :=
    setIntegral_mono_on ((integrableOn_gammaDensity n).mono_set hsub)
      (hmajor_int.mono_set hsub) hmeasS hpwise
  have h2 : (∫ t in S, majorant t) ≤ ∫ t in Ioi (0 : ℝ), majorant t := by
    refine setIntegral_mono_set hmajor_int ?_ hsub.eventuallyLE
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
    dsimp [majorant]
    positivity
  have heval : (∫ t in Ioi (0 : ℝ), majorant t) =
      (4 / 3 : ℝ) * ((4 / 3 : ℝ) * Real.exp (-(1 / 3 : ℝ))) ^ n := by
    dsimp [majorant]
    rw [integral_const_mul, scaled_gamma_monomial_integral n (by norm_num : (0 : ℝ) < 3 / 4)]
    have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
    have hexp_pow : Real.exp (-(n : ℝ) / 3) = Real.exp (-(1 / 3 : ℝ)) ^ n := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hexp_pow, mul_pow, show ((3 / 4 : ℝ)⁻¹) = 4 / 3 by norm_num, pow_succ]
    field_simp
  have hbase : (4 / 3 : ℝ) * Real.exp (-(1 / 3 : ℝ)) ≤ 24 / 25 := by
    linarith [exp_neg_third_le]
  have hpow : ((4 / 3 : ℝ) * Real.exp (-(1 / 3 : ℝ))) ^ n ≤ (24 / 25 : ℝ) ^ n :=
    pow_le_pow_left₀ (by positivity) hbase n
  calc
    (∫ t in S, gammaDensity n t) ≤ ∫ t in Ioi (0 : ℝ), majorant t := h1.trans h2
    _ = (4 / 3 : ℝ) * ((4 / 3 : ℝ) * Real.exp (-(1 / 3 : ℝ))) ^ n := heval
    _ ≤ (4 / 3 : ℝ) * (24 / 25 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_left hpow (by norm_num)

theorem measurableSet_gammaCentralWindow (n : ℕ) :
    MeasurableSet (gammaCentralWindow n) := by
  have hpre : gammaCentralWindow n =
      Ioi (0 : ℝ) ∩ (fun t : ℝ => (n : ℝ) / t) ⁻¹' Icc (3 / 4 : ℝ) (5 / 4) := rfl
  rw [hpre]
  exact measurableSet_Ioi.inter ((measurable_const.div measurable_id) measurableSet_Icc)

theorem measurableSet_gammaTailRegion (n : ℕ) :
    MeasurableSet (gammaTailRegion n) := by
  have heq : gammaTailRegion n = Ioi (0 : ℝ) \ gammaCentralWindow n := by
    ext t
    simp only [gammaTailRegion, gammaCentralWindow, mem_sdiff, mem_Ioi, mem_ofPred_eq]
    constructor
    · rintro ⟨ht, hnot⟩
      exact ⟨ht, fun h => hnot h.2⟩
    · rintro ⟨ht, hnot⟩
      exact ⟨ht, fun h => hnot ⟨ht, h⟩⟩
  rw [heq]
  exact measurableSet_Ioi.diff (measurableSet_gammaCentralWindow n)

theorem gammaCentralWindow_subset_Ioi (n : ℕ) :
    gammaCentralWindow n ⊆ Ioi (0 : ℝ) := fun _ ht => ht.1

theorem gammaTailRegion_subset_Ioi (n : ℕ) :
    gammaTailRegion n ⊆ Ioi (0 : ℝ) := fun _ ht => ht.1

theorem gammaCentralWindow_disjoint_tail (n : ℕ) :
    Disjoint (gammaCentralWindow n) (gammaTailRegion n) :=
  disjoint_left.mpr fun _ hw ht => ht.2 hw.2

theorem gammaCentralWindow_union_tail (n : ℕ) :
    gammaCentralWindow n ∪ gammaTailRegion n = Ioi (0 : ℝ) := by
  ext t
  simp only [mem_union, gammaCentralWindow, gammaTailRegion, mem_ofPred_eq, mem_Ioi]
  by_cases h : (n : ℝ) / t ∈ Icc (3 / 4 : ℝ) (5 / 4) <;> tauto

/-- Exponential bound on `P(n / T ∉ [3/4, 5/4])` for `T ~ Gamma(n + 1, 1)`. -/
theorem gamma_tail_probability_le (n : ℕ) :
    (∫ t in gammaTailRegion n, gammaDensity n t) ≤ gammaTailBound n := by
  let L := Ioc (0 : ℝ) (4 * (n : ℝ) / 5)
  let U := Ioi (0 : ℝ) ∩ Ici (4 * (n : ℝ) / 3)
  have hcov : gammaTailRegion n ⊆ L ∪ U := by
    intro t ht
    obtain ⟨ht0, hnot⟩ := ht
    by_cases hle : t ≤ 4 * (n : ℝ) / 5
    · exact Or.inl ⟨ht0, hle⟩
    · have hgt : 4 * (n : ℝ) / 5 < t := lt_of_not_ge hle
      refine Or.inr ⟨ht0, mem_Ici.mpr ?_⟩
      by_contra! hlt
      apply hnot
      refine ⟨(le_div_iff₀ ht0).2 (by linarith), (div_le_iff₀ ht0).2 (by linarith)⟩
  have hdisj : Disjoint L U := by
    refine disjoint_left.mpr fun t hL hU => ?_
    obtain ⟨_, htu⟩ := mem_Ioc.mp hL
    have htl : 4 * (n : ℝ) / 3 ≤ t := mem_Ici.mp hU.2
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hmeasU : MeasurableSet U := measurableSet_Ioi.inter measurableSet_Ici
  have hLU_sub : L ∪ U ⊆ Ioi (0 : ℝ) := union_subset Ioc_subset_Ioi_self inter_subset_left
  have h1 : (∫ t in gammaTailRegion n, gammaDensity n t) ≤ ∫ t in L ∪ U, gammaDensity n t := by
    refine setIntegral_mono_set ((integrableOn_gammaDensity n).mono_set hLU_sub) ?_
      hcov.eventuallyLE
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.union hmeasU)] with t ht
    exact gammaDensity_nonneg n (mem_Ioi.mp (hLU_sub ht)).le
  have h2 : (∫ t in L ∪ U, gammaDensity n t) =
      (∫ t in L, gammaDensity n t) + (∫ t in U, gammaDensity n t) :=
    setIntegral_union hdisj hmeasU
      ((integrableOn_gammaDensity n).mono_set Ioc_subset_Ioi_self)
      ((integrableOn_gammaDensity n).mono_set inter_subset_left)
  have hpow : (24 / 25 : ℝ) ^ n ≤ (124 / 125 : ℝ) ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have hL := gamma_lower_tail_le n
  have hU := gamma_upper_tail_le n
  unfold gammaTailBound
  linarith [mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 4 / 3)]

/-- Cauchy–Schwarz / AM–GM bound on the omitted centered first moment over `gammaTailRegion n`. -/
theorem gamma_tail_centered_first_moment_le {n : ℕ} (hn : 2 ≤ n) :
    |∫ t in gammaTailRegion n, gammaDensity n t * ((n : ℝ) / t - 1)| ≤
      Real.sqrt (gammaTailBound n / ((n : ℝ) - 1)) := by
  have hn1 : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hB : 0 < gammaTailBound n := by
    unfold gammaTailBound
    positivity
  let V : ℝ := 1 / ((n : ℝ) - 1)
  have hV : 0 < V := div_pos zero_lt_one hn1
  let c : ℝ := Real.sqrt (gammaTailBound n / V)
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos hB hV)
  have hsub := gammaTailRegion_subset_Ioi n
  have hmeas := measurableSet_gammaTailRegion n
  have hint_abs : IntegrableOn (fun t : ℝ => |gammaDensity n t * ((n : ℝ) / t - 1)|)
      (gammaTailRegion n) :=
    ((integrableOn_gammaDensity_centered (by omega)).mono_set hsub).norm
  have hnorm : |∫ t in gammaTailRegion n, gammaDensity n t * ((n : ℝ) / t - 1)| ≤
      ∫ t in gammaTailRegion n, |gammaDensity n t * ((n : ℝ) / t - 1)| := by
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun t : ℝ => gammaDensity n t * ((n : ℝ) / t - 1))
  let rhs (t : ℝ) : ℝ :=
    (2 * c)⁻¹ * (gammaTailRegion n).indicator (gammaDensity n) t +
      (c / 2) * (gammaDensity n t * ((n : ℝ) / t - 1) ^ 2)
  have hrhs_int : IntegrableOn rhs (Ioi 0) := by
    have hind : IntegrableOn ((gammaTailRegion n).indicator (gammaDensity n)) (Ioi 0) := by
      have hT : IntegrableOn (gammaDensity n) (gammaTailRegion n) :=
        (integrableOn_gammaDensity n).mono_set hsub
      rw [← integrable_indicator_iff hmeas] at hT
      exact hT.integrableOn
    exact (hind.const_mul (2 * c)⁻¹).add ((integrableOn_gammaDensity_centered_sq hn).const_mul _)
  have hlhs_ind : (∫ t in gammaTailRegion n, |gammaDensity n t * ((n : ℝ) / t - 1)|) =
      ∫ t in Ioi (0 : ℝ),
        (gammaTailRegion n).indicator (fun t => |gammaDensity n t * ((n : ℝ) / t - 1)|) t := by
    rw [setIntegral_indicator hmeas, inter_eq_right.mpr hsub]
  have hpwise : ∀ t ∈ Ioi (0 : ℝ),
      (gammaTailRegion n).indicator (fun t => |gammaDensity n t * ((n : ℝ) / t - 1)|) t ≤
        rhs t := by
    intro t ht
    have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
    have hw : 0 ≤ gammaDensity n t := gammaDensity_nonneg n ht0
    by_cases hmem : t ∈ gammaTailRegion n
    · simp only [indicator_of_mem hmem, rhs, abs_mul, abs_of_nonneg hw]
      have hsq : 0 ≤ (1 - c * |(n : ℝ) / t - 1|) ^ 2 := sq_nonneg _
      have hamgm : |(n : ℝ) / t - 1| ≤ (2 * c)⁻¹ + (c / 2) * ((n : ℝ) / t - 1) ^ 2 := by
        have hmul : (2 * c) * |(n : ℝ) / t - 1| ≤
            (2 * c) * ((2 * c)⁻¹ + (c / 2) * ((n : ℝ) / t - 1) ^ 2) := by
          have hc0 : c ≠ 0 := hc.ne'
          have hrew : (2 * c) * ((2 * c)⁻¹ + (c / 2) * ((n : ℝ) / t - 1) ^ 2) =
              1 + c ^ 2 * ((n : ℝ) / t - 1) ^ 2 := by
            field_simp
          rw [hrew]
          have hsq' : (1 - c * |(n : ℝ) / t - 1|) ^ 2 =
              1 - 2 * c * |(n : ℝ) / t - 1| + c ^ 2 * ((n : ℝ) / t - 1) ^ 2 := by
            have habs : |(n : ℝ) / t - 1| ^ 2 = ((n : ℝ) / t - 1) ^ 2 := sq_abs _
            calc
              (1 - c * |(n : ℝ) / t - 1|) ^ 2
                = 1 - 2 * c * |(n : ℝ) / t - 1| + c ^ 2 * |(n : ℝ) / t - 1| ^ 2 := by ring
              _ = 1 - 2 * c * |(n : ℝ) / t - 1| + c ^ 2 * ((n : ℝ) / t - 1) ^ 2 := by rw [habs]
          linarith
        exact le_of_mul_le_mul_left hmul (by positivity)
      have hm := mul_le_mul_of_nonneg_left hamgm hw
      linarith
    · simp only [indicator_of_notMem hmem, rhs]
      positivity
  have hint_lhs : IntegrableOn
      ((gammaTailRegion n).indicator fun t => |gammaDensity n t * ((n : ℝ) / t - 1)|)
      (Ioi 0) := by
    rw [← integrable_indicator_iff hmeas] at hint_abs
    exact hint_abs.integrableOn
  have hmono := setIntegral_mono_on hint_lhs hrhs_int measurableSet_Ioi hpwise
  have heval_rhs : (∫ t in Ioi (0 : ℝ), rhs t) ≤ Real.sqrt (gammaTailBound n * V) := by
    have hind : IntegrableOn ((gammaTailRegion n).indicator (gammaDensity n)) (Ioi 0) := by
      have hT : IntegrableOn (gammaDensity n) (gammaTailRegion n) :=
        (integrableOn_gammaDensity n).mono_set hsub
      rw [← integrable_indicator_iff hmeas] at hT
      exact hT.integrableOn
    dsimp [rhs]
    rw [integral_add (hind.const_mul _) ((integrableOn_gammaDensity_centered_sq hn).const_mul _),
      integral_const_mul, integral_const_mul, setIntegral_indicator hmeas,
      inter_eq_right.mpr hsub, gamma_inverse_variance hn]
    have htail := gamma_tail_probability_le n
    have hle1 : (2 * c)⁻¹ * ∫ t in gammaTailRegion n, gammaDensity n t ≤
        (2 * c)⁻¹ * gammaTailBound n :=
      mul_le_mul_of_nonneg_left htail (by positivity)
    have hcsq : c ^ 2 = gammaTailBound n / V := Real.sq_sqrt (div_pos hB hV).le
    have hB_eq : gammaTailBound n = c ^ 2 * V := (div_eq_iff hV.ne').mp hcsq.symm
    have hBV : Real.sqrt (gammaTailBound n * V) = c * V := by
      rw [hB_eq, show c ^ 2 * V * V = (c * V) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have hid : (2 * c)⁻¹ * gammaTailBound n + (c / 2) * V = Real.sqrt (gammaTailBound n * V) := by
      rw [hBV, hB_eq]
      have hc0 : c ≠ 0 := hc.ne'
      field_simp
      ring
    change (2 * c)⁻¹ * (∫ t in gammaTailRegion n, gammaDensity n t) +
      c / 2 * (1 / ((n : ℝ) - 1)) ≤ _
    linarith
  have hgoal : Real.sqrt (gammaTailBound n * V) =
      Real.sqrt (gammaTailBound n / ((n : ℝ) - 1)) := by
    dsimp [V]
    ring_nf
  rw [← hgoal]
  exact hnorm.trans ((hlhs_ind.trans_le hmono).trans heval_rhs)

/-- Centered second-order Taylor error theorem for `Gamma(n + 1, 1)` expectations
(Section 2 of `docs/nss/quadratic-refinement.md`): exact cancellation of
`∫_{t > 0} w_n(t) * (n / t - 1) dt = 0` eliminates the `O(n^{-1/2})` linear
fluctuation term, leaving only the uniform approximation error `ε_I`, the
quadratic remainder `M / (n - 1)`, and the exponentially small tail terms. -/
theorem gamma_centered_taylor_error {n : ℕ} (hn : 2 ≤ n) (R : ℝ → ℝ)
    (Δ₁ Δ₁' M ε_I ε_tail : ℝ) (hM : 0 ≤ M) (hε_I : 0 ≤ ε_I)
    (hint : IntegrableOn (fun t : ℝ => gammaDensity n t * R ((n : ℝ) / t)) (Ioi 0))
    (hwindow : ∀ s ∈ Icc (3 / 4 : ℝ) (5 / 4),
      |R s - (Δ₁ + Δ₁' * (s - 1))| ≤ ε_I + M * (s - 1) ^ 2)
    (htail : (∫ t in gammaTailRegion n, |gammaDensity n t * R ((n : ℝ) / t)|) ≤ ε_tail) :
    |(∫ t in Ioi (0 : ℝ), gammaDensity n t * R ((n : ℝ) / t)) - Δ₁| ≤
      ε_I + M / ((n : ℝ) - 1) + ε_tail + |Δ₁| * gammaTailBound n +
        |Δ₁'| * Real.sqrt (gammaTailBound n / ((n : ℝ) - 1)) := by
  let fR (t : ℝ) : ℝ := gammaDensity n t * R ((n : ℝ) / t)
  let f0 (t : ℝ) : ℝ := Δ₁ * gammaDensity n t
  let f1 (t : ℝ) : ℝ := Δ₁' * (gammaDensity n t * ((n : ℝ) / t - 1))
  let f (t : ℝ) : ℝ :=
    gammaDensity n t * (R ((n : ℝ) / t) - (Δ₁ + Δ₁' * ((n : ℝ) / t - 1)))
  have hf_expand : f = fun t => (fR t - f0 t) - f1 t := by
    ext t
    dsimp [f, fR, f0, f1]
    ring
  have hi_const : IntegrableOn f0 (Ioi 0) := (integrableOn_gammaDensity n).const_mul Δ₁
  have hi_lin : IntegrableOn f1 (Ioi 0) :=
    (integrableOn_gammaDensity_centered (by omega)).const_mul Δ₁'
  have hi_sub : IntegrableOn (fun t => fR t - f0 t) (Ioi 0) := hint.sub hi_const
  have hf_int : IntegrableOn f (Ioi 0) := by
    rw [hf_expand]
    exact hi_sub.sub hi_lin
  have htotal : (∫ t in Ioi (0 : ℝ), gammaDensity n t * R ((n : ℝ) / t)) - Δ₁ =
      ∫ t in Ioi (0 : ℝ), f t := by
    rw [hf_expand, integral_sub hi_sub hi_lin, integral_sub hint hi_const]
    dsimp only [fR, f0, f1]
    rw [integral_const_mul, integral_const_mul, gammaDensity_integral n,
      gamma_inverse_centered_first_moment (by omega)]
    ring
  rw [htotal, ← gammaCentralWindow_union_tail n,
    setIntegral_union (gammaCentralWindow_disjoint_tail n) (measurableSet_gammaTailRegion n)
      (hf_int.mono_set (gammaCentralWindow_subset_Ioi n))
      (hf_int.mono_set (gammaTailRegion_subset_Ioi n))]
  have hW_bound : |∫ t in gammaCentralWindow n, f t| ≤ ε_I + M / ((n : ℝ) - 1) := by
    have hnorm : |∫ t in gammaCentralWindow n, f t| ≤ ∫ t in gammaCentralWindow n, |f t| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f
    let maj (t : ℝ) : ℝ :=
      ε_I * gammaDensity n t + M * (gammaDensity n t * ((n : ℝ) / t - 1) ^ 2)
    have hmaj_int : IntegrableOn maj (Ioi 0) :=
      ((integrableOn_gammaDensity n).const_mul ε_I).add
        ((integrableOn_gammaDensity_centered_sq hn).const_mul M)
    have hpwise : ∀ t ∈ gammaCentralWindow n, |f t| ≤ maj t := by
      intro t ht
      have hw : 0 ≤ gammaDensity n t := gammaDensity_nonneg n ht.1.le
      dsimp [f, maj]
      rw [abs_mul, abs_of_nonneg hw]
      have hb := mul_le_mul_of_nonneg_left (hwindow _ ht.2) hw
      linarith
    have h1 := setIntegral_mono_on
      ((hf_int.mono_set (gammaCentralWindow_subset_Ioi n)).norm)
      (hmaj_int.mono_set (gammaCentralWindow_subset_Ioi n))
      (measurableSet_gammaCentralWindow n) hpwise
    have h2 : (∫ t in gammaCentralWindow n, maj t) ≤ ∫ t in Ioi (0 : ℝ), maj t := by
      refine setIntegral_mono_set hmaj_int ?_ (gammaCentralWindow_subset_Ioi n).eventuallyLE
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hw : 0 ≤ gammaDensity n t := gammaDensity_nonneg n (mem_Ioi.mp ht).le
      dsimp [maj]
      positivity
    have heval : (∫ t in Ioi (0 : ℝ), maj t) = ε_I + M / ((n : ℝ) - 1) := by
      dsimp [maj]
      rw [integral_add ((integrableOn_gammaDensity n).const_mul ε_I)
        ((integrableOn_gammaDensity_centered_sq hn).const_mul M),
        integral_const_mul, integral_const_mul, gammaDensity_integral n,
        gamma_inverse_variance hn]
      ring
    exact hnorm.trans ((h1.trans h2).trans_eq heval)
  have hT_bound : |∫ t in gammaTailRegion n, f t| ≤
      ε_tail + |Δ₁| * gammaTailBound n +
        |Δ₁'| * Real.sqrt (gammaTailBound n / ((n : ℝ) - 1)) := by
    have hsub := gammaTailRegion_subset_Ioi n
    have hi_sub_T : IntegrableOn (fun t => fR t - f0 t) (gammaTailRegion n) :=
      hi_sub.mono_set hsub
    rw [hf_expand, integral_sub hi_sub_T (hi_lin.mono_set hsub),
      integral_sub (hint.mono_set hsub) (hi_const.mono_set hsub)]
    dsimp only [fR, f0, f1]
    rw [integral_const_mul, integral_const_mul]
    have hR : |∫ t in gammaTailRegion n, gammaDensity n t * R ((n : ℝ) / t)| ≤ ε_tail := by
      refine (?_ : _ ≤ ∫ t in gammaTailRegion n, |gammaDensity n t * R ((n : ℝ) / t)|).trans htail
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun t : ℝ => gammaDensity n t * R ((n : ℝ) / t))
    have h0_nonneg : 0 ≤ ∫ t in gammaTailRegion n, gammaDensity n t := by
      refine setIntegral_nonneg (measurableSet_gammaTailRegion n) fun t ht => ?_
      exact gammaDensity_nonneg n ht.1.le
    have h0 : |Δ₁ * ∫ t in gammaTailRegion n, gammaDensity n t| ≤
        |Δ₁| * gammaTailBound n := by
      rw [abs_mul, abs_of_nonneg h0_nonneg]
      exact mul_le_mul_of_nonneg_left (gamma_tail_probability_le n) (abs_nonneg Δ₁)
    have h1 : |Δ₁' * ∫ t in gammaTailRegion n, gammaDensity n t * ((n : ℝ) / t - 1)| ≤
        |Δ₁'| * Real.sqrt (gammaTailBound n / ((n : ℝ) - 1)) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (gamma_tail_centered_first_moment_le hn) (abs_nonneg Δ₁')
    have htri1 := abs_sub ((∫ t in gammaTailRegion n, gammaDensity n t * R ((n : ℝ) / t)) -
      Δ₁ * ∫ t in gammaTailRegion n, gammaDensity n t)
      (Δ₁' * ∫ t in gammaTailRegion n, gammaDensity n t * ((n : ℝ) / t - 1))
    have htri2 := abs_sub (∫ t in gammaTailRegion n, gammaDensity n t * R ((n : ℝ) / t))
      (Δ₁ * ∫ t in gammaTailRegion n, gammaDensity n t)
    linarith
  have htri := abs_add_le (∫ t in gammaCentralWindow n, f t) (∫ t in gammaTailRegion n, f t)
  linarith

/-- Every `permanentExpansion B` is automatically integrable against `gammaDensity`
on `(0, ∞)` because each partial-permutation monomial `t^n * (n / t)^|s|` simplifies
to a non-negative integer power `t^(n - |s|)`. -/
theorem integrableOn_gammaDensity_permanentExpansion {ι : Type*} [DecidableEq ι] [Fintype ι]
    (B : Matrix ι ι ℝ) :
    let n := Fintype.card ι
    IntegrableOn (fun t : ℝ => gammaDensity n t * permanentExpansion B ((n : ℝ) / t)) (Ioi 0) := by
  intro n
  unfold permanentExpansion
  have hsum : EqOn (fun t : ℝ => gammaDensity n t *
      ∑ s : Finset ι, ((n : ℝ) / t) ^ s.card *
        ((∑ σ : Equiv.Perm ι, ∏ i ∈ s, B (σ i) i) / ((n - s.card).factorial : ℝ)))
      (fun t : ℝ => ∑ s : Finset ι,
        ((n : ℝ) ^ s.card * ((∑ σ : Equiv.Perm ι, ∏ i ∈ s, B (σ i) i) /
          ((n - s.card).factorial : ℝ)) / (n.factorial : ℝ)) *
          (Real.exp (-t) * t ^ (n - s.card))) (Ioi 0) := by
    intro t ht
    have ht0 : t ≠ 0 := (mem_Ioi.mp ht).ne'
    dsimp only [gammaDensity]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    have hcard : s.card ≤ n := Finset.card_le_univ s
    have hpow : t ^ n * ((n : ℝ) / t) ^ s.card = t ^ (n - s.card) * (n : ℝ) ^ s.card := by
      have hxpow : t ^ n = t ^ (n - s.card) * t ^ s.card := by
        rw [← pow_add, Nat.sub_add_cancel hcard]
      rw [hxpow, div_pow]
      field_simp
    have hrew : Real.exp (-t) * t ^ n / (n.factorial : ℝ) *
        (((n : ℝ) / t) ^ s.card * ((∑ σ : Equiv.Perm ι, ∏ i ∈ s, B (σ i) i) /
          ((n - s.card).factorial : ℝ))) =
        Real.exp (-t) * (t ^ n * ((n : ℝ) / t) ^ s.card) *
          ((∑ σ : Equiv.Perm ι, ∏ i ∈ s, B (σ i) i) / ((n - s.card).factorial : ℝ)) /
          (n.factorial : ℝ) := by ring
    rw [hrew, hpow]
    ring
  have hbase : IntegrableOn
      (fun t : ℝ => ∑ s : Finset ι,
        ((n : ℝ) ^ s.card * ((∑ σ : Equiv.Perm ι, ∏ i ∈ s, B (σ i) i) /
          ((n - s.card).factorial : ℝ)) / (n.factorial : ℝ)) *
          (Real.exp (-t) * t ^ (n - s.card))) (Ioi 0) :=
    integrable_finsetSum Finset.univ fun s _ =>
      (integrableOn_gamma_monomial (n - s.card)).const_mul _
  exact IntegrableOn.congr_fun hbase hsum.symm measurableSet_Ioi

/-- Direct combination of `normalized_permanent_eq_gamma_integral` and
`gamma_centered_taylor_error` for the actual `Matrix.permanent` of `B + J / n`
(`docs/nss/quadratic-refinement.md`, §2). -/
theorem normalized_permanent_centered_taylor_error {ι : Type*} [DecidableEq ι] [Fintype ι]
    (B : Matrix ι ι ℝ) (hn : 2 ≤ Fintype.card ι)
    (Δ₁ Δ₁' M ε_I ε_tail : ℝ) (hM : 0 ≤ M) (hε_I : 0 ≤ ε_I)
    (hwindow : ∀ s ∈ Icc (3 / 4 : ℝ) (5 / 4),
      |permanentExpansion B s - (Δ₁ + Δ₁' * (s - 1))| ≤ ε_I + M * (s - 1) ^ 2)
    (htail : (∫ t in gammaTailRegion (Fintype.card ι),
      |gammaDensity (Fintype.card ι) t *
        permanentExpansion B ((Fintype.card ι : ℝ) / t)|) ≤ ε_tail) :
    let n := Fintype.card ι
    |(n : ℝ) ^ n * (B + Matrix.of (fun _ _ => (n : ℝ)⁻¹)).permanent / (n.factorial : ℝ) - Δ₁| ≤
      ε_I + M / ((n : ℝ) - 1) + ε_tail + |Δ₁| * gammaTailBound n +
        |Δ₁'| * Real.sqrt (gammaTailBound n / ((n : ℝ) - 1)) := by
  intro n
  have hrep := normalized_permanent_eq_gamma_integral B (show 0 < Fintype.card ι by omega)
  change |(n : ℝ) ^ n * (B + Matrix.of (fun _ _ => (n : ℝ)⁻¹)).permanent / (n.factorial : ℝ) - Δ₁| ≤ _
  have hint_eq : (∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ n * permanentExpansion B ((n : ℝ) / t)) /
      (n.factorial : ℝ) =
      ∫ t in Ioi (0 : ℝ), gammaDensity n t * permanentExpansion B ((n : ℝ) / t) := by
    rw [← integral_div]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    dsimp only [gammaDensity]
    ring
  rw [hrep, hint_eq]
  exact gamma_centered_taylor_error hn (permanentExpansion B) Δ₁ Δ₁' M ε_I ε_tail hM hε_I
    (integrableOn_gammaDensity_permanentExpansion B) hwindow htail

end

end NemethSeberryShu
