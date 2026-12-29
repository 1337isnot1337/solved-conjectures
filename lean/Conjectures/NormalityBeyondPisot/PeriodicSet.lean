import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fourier coefficients of eventually periodic indicators

A zero-one function on a period whose Fourier coefficients of nonzero frequency vanish is almost
everywhere constant. A translation multiplies the coefficients by a character.
-/

open MeasureTheory Filter Topology Set Complex
open scoped Real

namespace NormalityBeyondPisot

/-- The Fourier coefficient `∫_0^L e^{-2πinu/L} k(u) du`. -/
noncomputable def coeff (L : ℝ) (n : ℤ) (k : ℝ → ℂ) : ℂ :=
  ∫ u in (0 : ℝ)..L, exp (-(2 * π * I * n * u / L)) * k u

lemma norm_wave (L : ℝ) (n : ℤ) (u : ℝ) : ‖exp (-(2 * π * I * n * u / L))‖ = 1 := by
  have : (-(2 * π * I * n * u / L) : ℂ) = ((-(2 * π * n * u / L) : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, norm_exp_ofReal_mul_I]

lemma coeff_zero (L : ℝ) (k : ℝ → ℂ) : coeff L 0 k = ∫ u in (0 : ℝ)..L, k u := by simp [coeff]

lemma norm_coeff_le {L : ℝ} (hL : 0 < L) (n : ℤ) {k : ℝ → ℂ} (hk : ∀ u, ‖k u‖ ≤ 1) : ‖coeff L n k‖ ≤ L := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun u _ => ?_).trans_eq ?_
  · rw [norm_mul, norm_wave, one_mul]; exact hk u
  · rw [one_mul, sub_zero, abs_of_pos hL]

/-- A zero-one function with vanishing coefficients is constant. -/
theorem zero_or_one_of_coeff {L : ℝ} (hL : 0 < L) {k : ℝ → ℂ} (hkm : Measurable k) (hk : ∀ u, k u = 0 ∨ k u = 1)
    (h : ∀ n : ℤ, n ≠ 0 → coeff L n k = 0) : coeff L 0 k = 0 ∨ coeff L 0 k = L := by
  have hb : ∀ u, ‖k u‖ ≤ 1 := fun u => by rcases hk u with h | h <;> simp [h]
  have hLp : MemLp k 2 (volume.restrict (Ioc 0 L)) :=
    MemLp.of_bound hkm.aestronglyMeasurable 1 (Eventually.of_forall hb)
  have hs := hasSum_sq_fourierCoeffOn hL hLp
  have hc : ∀ n : ℤ, fourierCoeffOn hL k n = (L : ℂ)⁻¹ * coeff L n k := fun n => by
    rw [fourierCoeffOn_eq_integral, coeff, sub_zero, one_div, real_smul, ofReal_inv]
    congr 1
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [smul_eq_mul]
    rw [fourier_coe_apply]
    congr 2; push_cast; ring
  have h1 : HasSum (fun n : ℤ => ‖fourierCoeffOn hL k n‖ ^ 2) (‖fourierCoeffOn hL k 0‖ ^ 2) :=
    hasSum_single 0 fun n hn => by rw [hc, h n hn, mul_zero, norm_zero]; norm_num
  have h2 := h1.unique hs
  set A : ℝ := ∫ u in (0 : ℝ)..L, ‖k u‖ ^ 2 with hA
  have hkA : coeff L 0 k = A := by
    rw [coeff_zero, hA, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rcases hk u with h | h <;> simp [h]
  rw [hc, hkA, sub_zero, norm_mul, norm_inv, norm_real, norm_real, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, sq_abs, inv_pow, sq_abs] at h2
  rw [hkA]
  have h3 : A * (A - L) = 0 := by field_simp at h2; linear_combination h2
  rcases mul_eq_zero.1 h3 with h4 | h4
  · left; rw [h4, ofReal_zero]
  · right; rw [sub_eq_zero.1 h4]

/-- Translating a function that is periodic on the half line. -/
theorem coeff_translate {L : ℝ} (hL : 0 < L) (n : ℤ) {k : ℝ → ℂ} (hper : ∀ u, 0 ≤ u → k (u + L) = k u)
    {R : ℝ} (hR : 0 ≤ R) :
    coeff L n (fun u => k (u + R)) = exp (2 * π * I * n * R / L) * coeff L n k := by
  have hL' : (L : ℂ) ≠ 0 := ofReal_ne_zero.2 hL.ne'
  -- the periodic extension
  set P : ℝ → ℂ := fun u => exp (-(2 * π * I * n * u / L)) * k (Int.fract (u / L) * L) with hP
  have hnat : ∀ (j : ℕ) (u : ℝ), 0 ≤ u → k (u + j * L) = k u := by
    intro j
    induction j with
    | zero => intro u _; simp
    | succ j ih =>
      intro u hu
      have e : u + ((j + 1 : ℕ) : ℝ) * L = (u + j * L) + L := by push_cast; ring
      rw [e, hper _ (by positivity), ih u hu]
  have hk : ∀ u, 0 ≤ u → k (Int.fract (u / L) * L) = k u := fun u hu => by
    have h1 := hnat ⌊u / L⌋₊ (Int.fract (u / L) * L) (mul_nonneg (Int.fract_nonneg _) hL.le)
    have h2 : Int.fract (u / L) * L + (⌊u / L⌋₊ : ℝ) * L = u := by
      rw [natCast_floor_eq_intCast_floor (div_nonneg hu hL.le), ← add_mul, Int.fract_add_floor,
        div_mul_cancel₀ _ hL.ne']
    rw [← h1, h2]
  have hPper : Function.Periodic P L := fun u => by
    simp only [hP]
    have h1 : (u + L) / L = u / L + 1 := by field_simp
    have h2 : (-(2 * π * I * n * ((u + L : ℝ) : ℂ) / L) : ℂ) = -(2 * π * I * n * u / L) + ((-n : ℤ) : ℂ) * (2 * π * I) := by
      push_cast; field_simp; ring
    rw [h1, Int.fract_add_one, h2, exp_periodic.int_mul (-n)]
  have h1 : coeff L n k = ∫ u in (0 : ℝ)..0 + L, P u := by
    rw [zero_add]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hL.le] at hu
    simp only [hP, hk u hu.1]
  have h2 : coeff L n (fun u => k (u + R)) = exp (2 * π * I * n * R / L) * ∫ u in R..R + L, P u := by
    have h3 := intervalIntegral.integral_comp_add_right (a := 0) (b := L) P R
    rw [zero_add, add_comm L R] at h3
    rw [← h3, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hL.le] at hu
    simp only [hP, hk (u + R) (add_nonneg hu.1 hR)]
    rw [← mul_assoc, ← exp_add]
    congr 2; push_cast; ring
  rw [h2, h1, hPper.intervalIntegral_add_eq R 0]

/-- The coefficients depend measurably on a parameter. -/
lemma measurable_coeff {A : Type*} [MeasurableSpace A] {L : ℝ} (hL : 0 < L) (n : ℤ) {k : A × ℝ → ℂ}
    (hk : Measurable k) : Measurable fun a => coeff L n fun u => k (a, u) := by
  have e : (fun a => coeff L n fun u => k (a, u))
      = fun a => ∫ u, exp (-(2 * π * I * n * u / L)) * k (a, u) ∂(volume.restrict (Ioc 0 L)) := by
    ext1 a; rw [coeff, intervalIntegral.integral_of_le hL.le]
  rw [e]
  have h1 : Measurable fun r : A × ℝ => exp (-(2 * π * I * n * r.2 / L)) := by fun_prop
  exact (h1.mul hk).stronglyMeasurable.integral_prod_right'.measurable

end NormalityBeyondPisot
