import Conjectures.FerayWordTruncatedSpectrum

/-! Finite estimates for all characters removed before applying the
restricted reciprocal-dimension estimate. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}

private theorem fixedExcess_bound (hn : 1 ≤ n) (g : S n) : |fixedExcess g| ≤ n := by
  have he : cycleProfile g 1 ≤ n := by
    unfold cycleProfile
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    exact (Finset.card_filter_le _ _).trans (by simp)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have he' : (cycleProfile g 1 : ℝ) ≤ n := by exact_mod_cast he
  rw [fixedExcess, abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (cycleProfile g 1)]

theorem firstMatch_moment (hn : 5 ≤ n) {i : IrredChar (S n)} (hi : firstMatch i) :
    ‖characterMoment typicalResidual i‖ ≤ 4 / (n : ℝ)^2 := by
  obtain ⟨b, hb⟩ := hi
  have h₀ : characterMoment residualAtom i = 0 := by
    unfold characterMoment
    simp_rw [hb, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    cases b
    · simp [residualAtom_fixedExcess (by omega : 3 ≤ n)]
    · simp [residualAtom_signed_fixedExcess hn]
  have hi' (π : S n) : ‖i.val π‖ ≤ n := by
    rw [hb, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have he : |if b then signReal π else (1 : ℝ)| = 1 := by split <;> simp [abs_signReal]
    rw [he, one_mul]
    exact fixedExcess_bound (by omega) π
  have hs : characterMoment typicalResidual i +
      characterMoment (partialAverage (exceptional n)) i = 0 := by
    rw [← h₀]
    simp only [characterMoment, residual_split, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
  rw [eq_neg_of_add_eq_zero_left hs, norm_neg]
  let r : S n → ℝ := partialAverage (exceptional n)
  calc
    _ ≤ ∑ π, ‖(r π : ℂ) * i.val π‖ := norm_sum_le _ _
    _ ≤ ∑ π, |r π| * (n : ℝ) := by
      refine Finset.sum_le_sum fun π _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hi' π) (abs_nonneg _)
    _ = (∑ π, |r π|) * n := (Finset.sum_mul _ _ _).symm
    _ ≤ 4 / (n : ℝ)^3 * n := mul_le_mul_of_nonneg_right
      (exceptional_norm (by omega)) (Nat.cast_nonneg _)
    _ = _ := by
      have h : (n : ℝ) ≠ 0 := by positivity
      field_simp

theorem linear_moment_zero (hn : 2 ≤ n) {i : IrredChar (S n)} (hi : ¬ firstMatch i)
    (hd : ¬ 1 < Module.finrank ℂ i.rep) : characterMoment typicalResidual i = 0 := by
  rw [typicalResidual_moment hn i hi]
  simp [centeredProduct_moment_zero _ i hd]

theorem moment_norm_le_average (hn : 2 ≤ n) {i : IrredChar (S n)} (hi : ¬ firstMatch i)
    (hd : 1 < Module.finrank ℂ i.rep) :
    ‖characterMoment typicalResidual i‖ ≤
      (∑ c ∈ typical n, ‖i.val (c^2)‖ * ‖i.val c‖ / (Module.finrank ℂ i.rep : ℝ)) /
        (Fintype.card (S n) : ℝ) := by
  rw [typicalResidual_moment hn i hi, norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact (norm_sum_le _ _).trans_eq
    (Finset.sum_congr rfl fun c _ => centeredProduct_moment_norm c i hd)

theorem quadratic_moment_le (hn : 6 ≤ n) {i : IrredChar (S n)} (hi : ¬ firstMatch i)
    (hd : 1 < Module.finrank ℂ i.rep) (hq : quadraticMatch i) :
    ‖characterMoment typicalResidual i‖ ≤ (4 * 20^4 : ℝ) / (n : ℝ)^2 := by
  apply (moment_norm_le_average (by omega) hi hd).trans
  rw [← Finset.sum_div, div_right_comm]
  have h : (∑ c ∈ typical n, ‖i.val (c^2)‖ * ‖i.val c‖) /
      (Fintype.card (S n) : ℝ) ≤ (20 : ℝ)^4 :=
    (div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (by intros; positivity)) (by positivity)).trans (quadraticMatch_mean hq)
  calc
    _ ≤ (20 : ℝ)^4 / ((n : ℝ)^2 / 4) :=
      div_le_div₀ (by positivity) h (by positivity) (quadraticMatch_dim hn hq)
    _ = _ := by ring

end
end FerayConjugatePowerWord.Mixture
