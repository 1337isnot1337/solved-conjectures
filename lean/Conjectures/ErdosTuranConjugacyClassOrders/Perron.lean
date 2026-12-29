import Conjectures.ErdosTuranConjugacyClassOrders.ZetaRegion
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.NumberTheory.LSeries.Linearity

/-!
# A smoothed Perron formula

For `σ > 1` and `X > 0`,
`∑ a(n) (1 - n / X)^+ = (1 / 2π) ∫ L(a, σ + iy) X^(σ + iy) / ((σ + iy) (σ + iy + 1)) dy`.
-/

open Filter Topology MeasureTheory Set
open scoped ArithmeticFunction.vonMangoldt

namespace ErdosTuranConjugacyClassOrders

/-- The kernel `(1 - t)^+` on the positive half line. -/
noncomputable def rieszK (t : ℝ) : ℝ := (Ioc (0 : ℝ) 1).indicator (fun t => 1 - t) t

/-- The Mellin transform of the kernel. -/
noncomputable def rieszM (s : ℂ) : ℂ := 1 / (s * (s + 1))

lemma rieszK_hasMellin {s : ℂ} (hs : 0 < s.re) :
    HasMellin (fun t => (rieszK t : ℂ)) s (rieszM s) := by
  have h1 := hasMellin_one_Ioc hs
  have h2 := hasMellin_cpow_Ioc 1 (s := s) (by simp; linarith)
  have h3 := hasMellin_sub h1.1 h2.1
  rw [h1.2, h2.2] at h3
  have h0 : s ≠ 0 := by rintro rfl; simp at hs
  have h4 : s + 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  have e1 : 1 / s - 1 / (s + 1) = rieszM s := by unfold rieszM; field_simp; ring
  rw [e1] at h3
  have e2 : (fun t : ℝ => (rieszK t : ℂ)) = fun t => (Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) t -
      (Ioc (0 : ℝ) 1).indicator (fun t => (t : ℂ) ^ (1 : ℂ)) t := by
    funext t
    by_cases ht : t ∈ Ioc (0 : ℝ) 1 <;> simp [rieszK, ht]
  rw [e2]
  exact h3

lemma rieszK_eq {t : ℝ} (ht : 0 < t) : rieszK t = max 0 (1 - t) := by
  by_cases h : t ≤ 1
  · rw [rieszK, indicator_of_mem (show t ∈ Ioc (0 : ℝ) 1 from ⟨ht, h⟩), max_eq_right (by linarith)]
  · rw [rieszK, indicator_of_notMem fun h' => h h'.2, max_eq_left (by linarith)]

lemma norm_rieszM_le {s : ℂ} (hs : 1 / 2 ≤ s.re) : ‖rieszM s‖ ≤ 8 * (1 + |s.im|) ^ (-2 : ℝ) := by
  have h0 := abs_nonneg s.im
  have h1 : (1 + |s.im|) ^ 2 ≤ 8 * ‖s‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith [sq_nonneg (|s.im| - 1), abs_mul_abs_self s.im]
  have h2 : ‖s‖ ≤ ‖s + 1‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp
    nlinarith
  have h3 : 0 < ‖s‖ := norm_pos_iff.2 (by rintro rfl; norm_num at hs)
  have h4 : 0 < ‖s + 1‖ := h3.trans_le h2
  rw [rieszM, norm_div, norm_one, norm_mul, Real.rpow_neg (by linarith), Real.rpow_two,
    ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma cont_rieszM {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    Continuous fun y : ℝ => rieszM (σ + y * Complex.I) := by
  unfold rieszM
  refine continuous_const.div (by fun_prop) fun y => mul_ne_zero ?_ ?_ <;>
  · intro h
    have := congrArg Complex.re h
    simp at this
    linarith

lemma int_weight {r : ℝ} (hr : 1 < r) : Integrable fun y : ℝ => (1 + |y|) ^ (-r) := by
  have := integrable_one_add_norm (E := ℝ) (μ := volume) (r := r) (by simpa using hr)
  simpa using this

lemma int_rieszM {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    Integrable fun y : ℝ => rieszM (σ + y * Complex.I) := by
  refine ((int_weight (r := 2) (by norm_num)).const_mul 8).mono'
    (cont_rieszM hσ).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  simpa using norm_rieszM_le (s := σ + y * Complex.I) (by simpa using hσ)

lemma perron_kernel {σ : ℝ} (hσ : 1 / 2 ≤ σ) {t : ℝ} (ht : 0 < t) :
    ∫ y : ℝ, (t : ℂ) ^ (-(σ + y * Complex.I)) * rieszM (σ + y * Complex.I) =
      2 * Real.pi * rieszK t := by
  have hm : ∀ y : ℝ, mellin (fun t => (rieszK t : ℂ)) (σ + y * Complex.I) =
      rieszM (σ + y * Complex.I) := fun y => (rieszK_hasMellin (by simp; linarith)).2
  have hc : ContinuousAt (fun t => (rieszK t : ℂ)) t := by
    have h1 : ContinuousAt (fun t : ℝ => ((max 0 (1 - t) : ℝ) : ℂ)) t := by fun_prop
    refine h1.congr ?_
    filter_upwards [lt_mem_nhds ht] with u hu
    rw [rieszK_eq hu]
  have h := mellinInv_mellin_eq σ (fun t => (rieszK t : ℂ)) ht
    (rieszK_hasMellin (by simp; linarith)).1 (by
      unfold Complex.VerticalIntegrable
      simp_rw [hm]
      exact int_rieszM hσ) hc
  simp only [mellinInv, hm, smul_eq_mul, Complex.real_smul] at h
  rw [← h]
  generalize (∫ y : ℝ, (t : ℂ) ^ (-(σ + y * Complex.I)) * rieszM (σ + y * Complex.I)) = J
  push_cast
  have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp

/-- The smoothed Perron formula. -/
lemma perron_sum {a : ℕ → ℂ} {σ : ℝ} (hσ : 1 / 2 ≤ σ) (ha : LSeriesSummable a σ) {X : ℝ}
    (hX : 0 < X) :
    ∫ y : ℝ, LSeries a (σ + y * Complex.I) * (X : ℂ) ^ (σ + y * Complex.I) *
      rieszM (σ + y * Complex.I) = 2 * Real.pi * ∑' n : ℕ, a n * rieszK (n / X) := by
  let F : ℕ → ℝ → ℂ := fun n y => LSeries.term a (σ + y * Complex.I) n *
    (X : ℂ) ^ (σ + y * Complex.I) * rieszM (σ + y * Complex.I)
  have hXc : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hX.ne'
  have hnorm : ∀ n y, ‖F n y‖ = ‖LSeries.term a σ n‖ * X ^ σ * ‖rieszM (σ + y * Complex.I)‖ := by
    intro n y
    simp only [F, norm_mul, LSeries.norm_term_eq, Complex.norm_cpow_eq_rpow_re_of_pos hX]
    simp
  have hF : ∀ n (y : ℝ), F n y = a n *
      ((((n / X : ℝ) : ℂ) ^ (-(σ + y * Complex.I)) * rieszM (σ + y * Complex.I)) *
        if n = 0 then 0 else 1) := by
    intro n y
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F]
    have hn' : (0 : ℝ) < n := by positivity
    have e : ((n / X : ℝ) : ℂ) ^ (-(σ + y * Complex.I)) =
        (X : ℂ) ^ (σ + y * Complex.I) / (n : ℂ) ^ (σ + y * Complex.I) := by
      rw [Complex.cpow_neg, Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hn'.le hX.le, inv_div]
      norm_cast
    simp only [F, LSeries.term, hn, ite_false, e]
    ring
  have hint : ∀ n, Integrable (F n) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · have : F 0 = fun _ => 0 := by funext y; simp [F]
      rw [this]; exact integrable_zero _ _ _
    refine ((int_rieszM hσ).norm.const_mul (‖LSeries.term a σ n‖ * X ^ σ)).mono' ?_
      (Eventually.of_forall fun y => (hnorm n y).le)
    refine Continuous.aestronglyMeasurable ?_
    have hn' : ((n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
    simp only [F, LSeries.term, hn, ite_false]
    refine ((continuous_const.div ?_ fun y => ?_).mul ?_).mul (cont_rieszM hσ)
    · exact Continuous.const_cpow (by fun_prop) (Or.inl hn')
    · exact (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (fun h => by
        have := congrArg Complex.re h
        simp at this
        linarith)).2 hn'
    · exact Continuous.const_cpow (by fun_prop) (Or.inl hXc)
  have hsum : Summable fun n => ∫ y, ‖F n y‖ := by
    simp_rw [hnorm, integral_const_mul]
    exact (ha.norm.mul_right _).mul_right _
  have h := hasSum_integral_of_summable_integral_norm hint hsum
  have h1 : ∀ y : ℝ, ∑' n, F n y = LSeries a (σ + y * Complex.I) * (X : ℂ) ^ (σ + y * Complex.I) *
      rieszM (σ + y * Complex.I) := fun y => by
    simp only [F, tsum_mul_right]; rfl
  simp_rw [h1] at h
  rw [← h.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp_rw [hF, integral_const_mul, integral_mul_const]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [rieszK]
  rw [perron_kernel hσ (div_pos (by positivity) hX), ite_eq_right hn]
  ring

/-- The integrand in the formula for `Λ - 1`. -/
noncomputable def perronG (X : ℝ) (s : ℂ) : ℂ := zetaH s * (X : ℂ) ^ s * rieszM s

/-- The formula for the coefficients `Λ(n) - 1`. -/
lemma perron_zetaH {σ : ℝ} (hσ : 1 < σ) {X : ℝ} (hX : 0 < X) :
    ∫ y : ℝ, perronG X (σ + y * Complex.I) =
      2 * Real.pi * ((∑' n : ℕ, (Λ n - 1) * rieszK (n / X) : ℝ) : ℂ) := by
  have h1 : ∀ s : ℂ, 1 < s.re → LSeriesSummable (fun n => (Λ n : ℂ)) s :=
    fun s hs => ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have h2 : ∀ s : ℂ, 1 < s.re → LSeriesSummable 1 s := fun s hs => LSeriesSummable_one_iff.2 hs
  have h3 := perron_sum (a := (fun n => (Λ n : ℂ)) - 1) (by linarith)
    ((h1 σ (by simpa using hσ)).sub (h2 σ (by simpa using hσ))) hX
  have h4 : ∀ y : ℝ, LSeries ((fun n => (Λ n : ℂ)) - 1) (σ + y * Complex.I) =
      zetaH (σ + y * Complex.I) := fun y => by
    have hs : 1 < (σ + y * Complex.I : ℂ).re := by simpa using hσ
    rw [LSeries_sub (h1 _ hs) (h2 _ hs), LSeries_one_eq_riemannZeta hs, zetaH_eq hs]
  simp_rw [h4] at h3
  unfold perronG
  rw [h3, Complex.ofReal_tsum]
  congr 2
  funext n
  simp

end ErdosTuranConjugacyClassOrders
