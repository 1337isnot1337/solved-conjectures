import Conjectures.FerayWordRunCount

/-! The reciprocal binomial weight pays for the labels of the exits.
This leaves a bound depending only on support size and cycle count. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}

theorem label_cost {r a m : ℕ} (hn : 4*r ≤ n) (hr : 0 < r) (ha : a ≤ r) (hm : m ≤ r) :
    n^m ≤ (2*r)^r * (n-a).choose m := by
  have he : n ≤ 2 * (n-a + 1 - m) := by omega
  calc
    n^m ≤ (2 * (n-a + 1 - m))^m := Nat.pow_le_pow_left he m
    _ = 2^m * (n-a + 1 - m)^m := mul_pow _ _ _
    _ ≤ 2^m * (n-a).descFactorial m :=
      Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _)
    _ = 2^m * (m.factorial * (n-a).choose m) := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
    _ ≤ 2^m * (r^m * (n-a).choose m) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left hm _)))
    _ = (2*r)^m * (n-a).choose m := by rw [mul_pow, mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hm)

theorem exitSets_paid (g : S n) {r m : ℕ} (hn : 4*r ≤ n) (hr : 0 < r) (hm : m ≤ r) :
    (exitSets g r m).card ≤ (2 * (r + cycleCount g + 1)^3)^r * (n-r).choose m := by
  let P := r + cycleCount g + 1
  have he : r * (m + cycleCount g) * (2*r) ≤ 2 * P^3 := by
    have hs : r ≤ P := by unfold P; omega
    have ht : m + cycleCount g ≤ P := by unfold P; omega
    exact (Nat.mul_le_mul (Nat.mul_le_mul hs ht) (Nat.mul_le_mul_left 2 hs)).trans_eq (by ring)
  apply (exitSets_bound g r m).trans
  apply (Nat.mul_le_mul_left _ (label_cost hn hr le_rfl hm)).trans
  rw [← mul_assoc, ← mul_pow]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left he _)

theorem exit_weight_sum (g : S n) {r m : ℕ} (hn : 4*r ≤ n) (hr : 0 < r) (hm : m ≤ r) :
    (∑ B ∈ exitSets g r m, overlapWeight B g) ≤
      ((2 * (r + cycleCount g + 1)^3)^r : ℕ) := by
  have hp : 0 < ((n-r).choose m : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  calc
    _ = ∑ _ ∈ exitSets g r m, ((n-r).choose m : ℝ)⁻¹ := by
      apply Finset.sum_congr rfl
      intro B hB
      obtain ⟨hb,he⟩ := Finset.mem_filter.mp hB
      rw [overlapWeight, (Finset.mem_powersetCard.mp hb).2, he]
    _ = ((exitSets g r m).card : ℝ) / (n-r).choose m := by
      rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ _ := (div_le_iff₀ hp).mpr (by exact_mod_cast exitSets_paid g hn hr hm)

theorem run_weight_sum (g : S n) {r : ℕ} (hn : 4*r ≤ n) (hr : 0 < r) :
    (∑ B ∈ Finset.univ.powersetCard r, overlapWeight B g) ≤
      ((4 * (r + cycleCount g + 1)^3)^r : ℕ) := by
  have hmem (B : Finset (Fin n)) (hB : B ∈ Finset.univ.powersetCard r) :
      (leavingMarks B g).card ∈ Finset.range (r+1) := by
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    exact (Finset.card_le_card (Finset.filter_subset _ B)).trans_eq
      (Finset.mem_powersetCard.mp hB).2
  rw [← Finset.sum_fiberwise_of_maps_to hmem]
  apply (Finset.sum_le_sum (fun m hm =>
    exit_weight_sum g hn hr (Nat.le_of_lt_succ (Finset.mem_range.mp hm)))).trans
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h : (r+1) * (2 * (r + cycleCount g + 1)^3)^r ≤
      (4 * (r + cycleCount g + 1)^3)^r := by
    apply (Nat.mul_le_mul_right _ (show r+1 ≤ 2^r from Nat.lt_two_pow_self)).trans
    rw [← mul_pow, ← mul_assoc]
    exact le_rfl
  exact_mod_cast h


end
end FerayConjugatePowerWord.Mixture
