import Conjectures.FerayWordRankedCycles
import Conjectures.FerayWordSignedMoments
import Conjectures.FerayWordDerangementTerm

/-! Leading term in the variation of Féray's word. Only the uniform
quadratic bound on the remaining mass is a hypothesis in the final transfer. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}

/-- The remaining signed measure, in mass rather than density coordinates. -/
def residualAtom (π : S n) : ℝ :=
  wordMass n π - 1 / (Fintype.card (S n) : ℝ) - standardAtom π

def residualNorm (n : ℕ) : ℝ := ∑ π : S n, |residualAtom π|

theorem sum_residualAtom (hn : 1 ≤ n) : (∑ π : S n, residualAtom π) = 0 := by
  unfold residualAtom standardAtom
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sum_wordMass,
    ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_div, sum_fixedExcess hn]
  simp [Fintype.card_ne_zero]

theorem residualAtom_fixedExcess (hn : 3 ≤ n) :
    (∑ π : S n, residualAtom π * fixedExcess π) = 0 := by
  have he : (∑ π : S n, standardAtom π * fixedExcess π) = 1 / ((n : ℝ)-1) := by
    simp only [standardAtom, div_mul_eq_mul_div, ← sq]
    rw [← Finset.sum_div, ← Finset.sum_div, sum_fixedExcess_sq (by omega),
      div_self (by positivity)]
  simp only [residualAtom, sub_mul, Finset.sum_sub_distrib]
  rw [wordMass_fixedExcess hn, he, ← Finset.mul_sum, sum_fixedExcess (by omega)]
  ring

theorem residualAtom_signReal (hn : 3 ≤ n) :
    (∑ π : S n, residualAtom π * signReal π) = 0 := by
  have ht : (∑ π : S n, standardAtom π * signReal π) = 0 := by
    simp only [standardAtom, div_mul_eq_mul_div, mul_comm (fixedExcess _) (signReal _)]
    rw [← Finset.sum_div, ← Finset.sum_div, sum_signReal_fixedExcess hn, zero_div, zero_div]
  simp only [residualAtom, sub_mul, Finset.sum_sub_distrib]
  rw [wordMass_signReal (by omega), ht, ← Finset.mul_sum, sum_signReal (by omega)]
  ring

theorem residualAtom_signed_fixedExcess (hn : 5 ≤ n) :
    (∑ π : S n, residualAtom π * (signReal π * fixedExcess π)) = 0 := by
  have ht : (∑ π : S n, standardAtom π * (signReal π * fixedExcess π)) = 0 := by
    simp only [standardAtom, div_mul_eq_mul_div, mul_left_comm (fixedExcess _) (signReal _)]
    rw [← Finset.sum_div, ← Finset.sum_div, sum_signReal_fixedExcess_sq hn, zero_div, zero_div]
  simp only [residualAtom, sub_mul, Finset.sum_sub_distrib]
  rw [wordMass_signed_fixedExcess hn, ht, ← Finset.mul_sum,
    sum_signReal_fixedExcess (by omega)]
  ring

/-- Exact comparison before replacing the derangement probability by its limit. -/
theorem wordTV_derangement_error (hn : 2 ≤ n) :
    |wordTV n - (numDerangements n : ℝ) / n.factorial / ((n : ℝ)-1)| ≤ residualNorm n / 2 := by
  rw [← standardAtom_variation hn, wordTV, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    ← Finset.sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun π _ => abs_abs_sub_abs_le_abs_sub _ _)

/-- The standard term costs at most an extra inverse square. -/
theorem wordTV_leading_error (hn : 2 ≤ n) :
    |wordTV n - Real.exp (-1) / ((n : ℝ)-1)| ≤ residualNorm n / 2 + 1 / (n : ℝ)^2 := by
  have h := standardAtom_variation_error hn
  rw [standardAtom_variation hn] at h
  exact (abs_sub_le _ _ _).trans (add_le_add (wordTV_derangement_error hn) h)

/-- The exact posted conclusion, conditional on the analytic remainder estimate.
The estimate controls all output masses together, not their signed sum. -/
theorem sharp_rate_of_residual (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ᶠ n : ℕ in Filter.atTop, residualNorm n ≤ K / (n : ℝ)^2) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ 2 ≤ N ∧ ∀ n ≥ N,
      |wordTV n - Real.exp (-1) / ((n : ℝ)-1)| ≤ C / (n : ℝ)^2 := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
  refine ⟨K/2+1, max N 2, by positivity, le_max_right _ _, fun n hn => ?_⟩
  obtain ⟨ha, hb⟩ := max_le_iff.mp hn
  apply (wordTV_leading_error hb).trans
  calc
    _ ≤ K / (n : ℝ)^2 / 2 + 1 / (n : ℝ)^2 := by gcongr; exact hN n ha
    _ = _ := by ring

end
end FerayConjugatePowerWord.Mixture
