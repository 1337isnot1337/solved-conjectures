import Conjectures.FerayWordHigherModes

/-! Sum the distinct low modes and the remaining dimension weights, then
put back the exceptional representatives. All bounds in this module are
finite and refer to the original word distribution. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}

private theorem bound_by_modes (hn : 6 ≤ n) (i : IrredChar (S n)) :
    ‖characterMoment typicalResidual i‖ ≤
      (if firstMatch i then 4 / (n : ℝ)^2 else 0) +
      (if quadraticMatch i then 4 * 20^4 / (n : ℝ)^2 else 0) +
      (if higherMode i then ‖characterMoment typicalResidual i‖ else 0) := by
  have ha : 0 ≤ (if firstMatch i then 4 / (n : ℝ)^2 else 0) := by split <;> positivity
  have hb : 0 ≤ (if quadraticMatch i then 4 * 20^4 / (n : ℝ)^2 else 0) := by
    split <;> positivity
  have hc : 0 ≤ (if higherMode i then ‖characterMoment typicalResidual i‖
      else 0) := by split <;> positivity
  by_cases hf : firstMatch i
  · apply le_add_of_le_of_nonneg _ hc
    apply le_add_of_le_of_nonneg _ hb
    rw [ite_eq_left hf]
    exact firstMatch_moment (by omega) hf
  by_cases hd : 1 < Module.finrank ℂ i.rep
  · by_cases hq : quadraticMatch i
    · apply le_add_of_le_of_nonneg _ hc
      apply le_add_of_nonneg_of_le ha
      rw [ite_eq_left hq]
      exact quadratic_moment_le hn hf hd hq
    · have hi : higherMode i := ⟨hd, hf, hq⟩
      apply le_add_of_nonneg_of_le (add_nonneg ha hb)
      rw [ite_eq_left hi]
  · exact (show ‖characterMoment typicalResidual i‖ = 0 by
      rw [linear_moment_zero (by omega) hf hd, norm_zero]).le.trans (add_nonneg (add_nonneg ha hb) hc)

theorem typical_norm_by_higher_sum (hn : 6 ≤ n) :
    (∑ z : S n, |typicalResidual z|) ≤ (8 + 16 * 20^4) / (n : ℝ)^2 +
      ∑ i ∈ Finset.univ.filter (fun i : IrredChar (S n) => higherMode i),
        ‖characterMoment typicalResidual i‖ := by
  apply (typicalResidual_norm_le n).trans
  apply (Finset.sum_le_sum (fun i _ => bound_by_modes hn i)).trans
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter,
    ← Finset.sum_filter, ← Finset.sum_filter]
  apply add_le_add _ le_rfl
  rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have ha : ((Finset.univ.filter (fun i : IrredChar (S n) => firstMatch i)).card : ℝ) ≤ 2 :=
    by exact_mod_cast firstMatch_count n
  have hb : ((Finset.univ.filter (fun i : IrredChar (S n) => quadraticMatch i)).card : ℝ) ≤ 4 :=
    by exact_mod_cast quadraticMatch_count n
  exact (add_le_add (mul_le_mul_of_nonneg_right ha (by positivity))
    (mul_le_mul_of_nonneg_right hb (by positivity))).trans_eq (by ring)

theorem typical_norm_bound (hn : 6 ≤ n) (h : sixthBound n) :
    (∑ z : S n, |typicalResidual z|) ≤ (8 + 16 * 20^4) / (n : ℝ)^2 + higherWeight n := by
  apply (typical_norm_by_higher_sum hn).trans
  apply add_le_add le_rfl
  exact Finset.sum_le_sum fun _ hi => higher_moment_le (by omega) h (Finset.mem_filter.mp hi).2

/-- The last summand is the reciprocal dimension sum at the fixed exponent
two thirds, restricted by the explicit exceptional character functions. -/
theorem residualNorm_bound (hn : 6 ≤ n) (h : sixthBound n) :
    residualNorm n ≤ (12 + 16 * 20^4) / (n : ℝ)^2 + higherWeight n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have he : 4 / (n : ℝ)^3 ≤ 4 / (n : ℝ)^2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ hn' (by decide))
  exact (residualNorm_split (by omega)).trans
    ((add_le_add (typical_norm_bound hn h) he).trans_eq (by ring))

theorem residualNorm_bound_of_weight (hn : 6 ≤ n) (h : sixthBound n) (B : ℝ)
    (hz : higherWeight n ≤ B / (n : ℝ)^2) :
    residualNorm n ≤ (12 + 16 * 20^4 + B) / (n : ℝ)^2 := by
  rw [add_div]
  exact (residualNorm_bound hn h).trans (add_le_add le_rfl hz)

end
end FerayConjugatePowerWord.Mixture
