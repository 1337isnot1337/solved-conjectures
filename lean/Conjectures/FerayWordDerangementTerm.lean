import Conjectures.FerayWordProfileMoments
import Mathlib.Combinatorics.Derangements.Exponential
import Mathlib.Analysis.SpecificLimits.Normed

/-! The exact norm of the leading mode in Féray's word, with the
derangement probability controlled by the alternating-series remainder. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}

open NormedSpace

private theorem profile_zero_iff (π : S n) :
    cycleProfile π 1 = 0 ↔ π ∈ derangements (Fin n) := by
  simp [cycleProfile, cycleLength_one_iff, derangements]

/-- Since the fixed-point count is a nonnegative integer of mean one, its
centered absolute first moment is twice the probability of a derangement. -/
theorem sum_abs_fixedExcess (hn : 1 ≤ n) :
    (∑ π : S n, |fixedExcess π|) = 2 * (numDerangements n : ℝ) := by
  have h (π : S n) :
      |fixedExcess π| = fixedExcess π + if π ∈ derangements (Fin n) then (2 : ℝ) else 0 := by
    simp only [← profile_zero_iff]
    unfold fixedExcess
    by_cases he : cycleProfile π 1 = 0
    · norm_num [he]
    · have hp : (1 : ℝ) ≤ cycleProfile π 1 := by exact_mod_cast (Nat.pos_of_ne_zero he)
      rw [ite_eq_right he, add_zero, abs_of_nonneg (sub_nonneg.mpr hp)]
  simp_rw [h]
  rw [Finset.sum_add_distrib, sum_fixedExcess hn, zero_add, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype, mul_comm]
  exact congrArg (fun m : ℕ => (2 : ℝ) * m) card_derangements_fin_eq_numDerangements

private theorem derangement_series (n : ℕ) :
    (numDerangements n : ℝ) / n.factorial =
      ∑ j ∈ Finset.range (n+1), (-1 : ℝ) ^ j * (j.factorial : ℝ)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (numDerangements (n+1) : ℝ) =
        ((n : ℝ)+1) * numDerangements n - (-1 : ℝ)^n := by
      exact_mod_cast numDerangements_succ n
    rw [Finset.sum_range_succ, ← ih, h, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, pow_succ]
    have h₁ : (n.factorial : ℝ) ≠ 0 := by positivity
    have h₂ : (n : ℝ)+1 ≠ 0 := by positivity
    field_simp
    ring

theorem derangement_probability_error (n : ℕ) :
    |(numDerangements n : ℝ) / n.factorial - Real.exp (-1)| ≤ 1 / ((n+1).factorial : ℝ) := by
  let f := fun i : ℕ => (i.factorial : ℝ)⁻¹
  have ha : Antitone f := by
    intro i j h
    exact (inv_le_inv₀ (by positivity : (0 : ℝ) < j.factorial)
      (by positivity : (0 : ℝ) < i.factorial)).mpr (by exact_mod_cast Nat.factorial_le h)
  have hs : Summable f := by simpa [f] using Real.summable_pow_div_factorial 1
  have he : ∑' i, (-1 : ℝ) ^ i * f i = Real.exp (-1) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa only [f, div_eq_mul_inv] using (expSeries_div_hasSum_exp (-1 : ℝ)).tsum_eq
  rw [abs_sub_comm, derangement_series, ← he, one_div]
  exact alternating_series_error_bound f ha hs (n+1)

/-- The exact finite first-order correction to the uniform mass. -/
def standardAtom (π : S n) : ℝ :=
  fixedExcess π / (n.factorial : ℝ) / ((n : ℝ)-1)

theorem standardAtom_variation (hn : 2 ≤ n) :
    (∑ π : S n, |standardAtom π|) / 2 =
      (numDerangements n : ℝ) / n.factorial / ((n : ℝ)-1) := by
  have hp : (0 : ℝ) < (n : ℝ)-1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  simp only [standardAtom, abs_div, abs_of_pos hp, Nat.abs_cast]
  rw [← Finset.sum_div, ← Finset.sum_div, sum_abs_fixedExcess (by omega)]
  ring

theorem standardAtom_variation_error (hn : 2 ≤ n) :
    |(∑ π : S n, |standardAtom π|) / 2 - Real.exp (-1) / ((n : ℝ)-1)| ≤
      1 / (n : ℝ)^2 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (1 : ℝ) ≤ (n : ℝ)-1 := by linarith
  have hle : (n : ℝ)^2 ≤ (n+1).factorial := by
    have ht : n^2 ≤ (n+1).factorial := by
      rw [sq, Nat.factorial_succ]
      exact Nat.mul_le_mul (Nat.le_succ _) (Nat.self_le_factorial _)
    exact_mod_cast ht
  rw [standardAtom_variation hn, ← sub_div, abs_div, abs_of_pos (by linarith : (0 : ℝ) < n-1)]
  exact (div_le_self (abs_nonneg _) hp).trans ((derangement_probability_error n).trans
    (one_div_le_one_div_of_le (by positivity) hle))

end
end FerayConjugatePowerWord.Mixture
