module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/Counting.lean
-- Import paths adapted for the shared package.

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Ordered counts, the diagonal correction, and the original quantifiers. -/

@[expose] public section

open Finset Filter
open scoped Topology Classical

namespace Erdos66

theorem ordered_eq_ncard (A : Set ℕ) (n : ℕ) :
    ((antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card =
      {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 + p.2 = n}.ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext p
  simp only [mem_coe, mem_filter, mem_antidiagonal, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ ⟨h.2.1, h.2.2, h.1⟩, fun h ↦ ⟨h.2.2, h.1, h.2.1⟩⟩

theorem ordered_eq_convolution (A : Set ℕ) (n : ℕ) :
    ((antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card =
    ∑ p ∈ antidiagonal n, A.indicator (fun _ ↦ (1 : ℕ)) p.1 *
      A.indicator (fun _ ↦ (1 : ℕ)) p.2 := by
  rw [card_eq_sum_ones, sum_filter]
  refine sum_congr rfl fun p _ ↦ ?_
  by_cases ha : p.1 ∈ A <;> by_cases hb : p.2 ∈ A <;> simp [ha, hb]

theorem unordered_correction (A : Set ℕ) (n : ℕ) :
    2 * ((antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≤ p.2)).card =
      ((antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card +
        ((antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 = p.2)).card := by
  let S := (antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)
  let U := (antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≤ p.2)
  let V := (antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.2 ≤ p.1)
  let D := (antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 = p.2)
  have he : U.card = V.card := by
    apply card_equiv (Equiv.prodComm ℕ ℕ)
    rintro ⟨a, b⟩
    simp [U, V, add_comm, and_left_comm]
  have hu : U ∪ V = S := by
    ext p
    simp only [U, V, S, mem_union, mem_filter]
    grind
  have hi : U ∩ V = D := by
    ext p
    simp only [U, V, D, mem_inter, mem_filter]
    grind
  change 2 * U.card = S.card + D.card
  rw [two_mul, ← hu, ← hi, card_union_add_card_inter, he]

theorem diagonal_le_one (A : Set ℕ) (n : ℕ) :
    ((antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 = p.2)).card ≤ 1 := by
  rw [card_le_one]
  rintro ⟨x,y⟩ h ⟨u,v⟩ k
  simp only [mem_filter, mem_antidiagonal] at h k
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

theorem tendsto_log_nat : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem unordered_of_ordered {A : Set ℕ} {c : ℝ}
    (h : Tendsto (fun n : ℕ ↦ (((antidiagonal n).filter
      (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card : ℝ) / Real.log n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ (((antidiagonal n).filter
      (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≤ p.2)).card : ℝ) / Real.log n)
      atTop (𝓝 (c / 2)) := by
  let D (n : ℕ) := ((antidiagonal n).filter
    (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 = p.2)).card
  have hd : Tendsto (fun n : ℕ ↦ (D n : ℝ) / Real.log n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_log_nat) ?_ ?_
    · filter_upwards [tendsto_log_nat.eventually (eventually_ge_atTop 0)] with n hn
      exact div_nonneg (Nat.cast_nonneg _) hn
    · filter_upwards [tendsto_log_nat.eventually (eventually_ge_atTop 0)] with n hn
      exact div_le_div_of_nonneg_right (by exact_mod_cast diagonal_le_one A n) hn
  have hsum := (h.add hd).div_const 2
  rw [add_zero] at hsum
  refine hsum.congr' (Eventually.of_forall fun n ↦ ?_)
  dsimp [D]
  rw [← add_div, ← Nat.cast_add, ← unordered_correction, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem prescribed_unordered_of_prescribed_ordered
    (h : ∀ c : ℝ, 0 < c → ∃ A : Set ℕ, (∀ a ∈ A, 0 < a) ∧
      Tendsto (fun n : ℕ ↦ (((antidiagonal n).filter
        (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card : ℝ) / Real.log n) atTop (𝓝 c))
    (c : ℝ) (hc : 0 < c) :
    ∃ A : Set ℕ, (∀ a ∈ A, 0 < a) ∧
      Tendsto (fun n : ℕ ↦ (((antidiagonal n).filter
        (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≤ p.2)).card : ℝ) / Real.log n) atTop (𝓝 c) := by
  obtain ⟨A, ha, hA⟩ := h (2*c) (mul_pos two_pos hc)
  exact ⟨A, ha, by simpa using unordered_of_ordered hA⟩

theorem positive_limit_of_prescribed
    (h : ∀ c : ℝ, 0 < c → ∃ A : Set ℕ, (∀ a ∈ A, 0 < a) ∧
      Tendsto (fun n : ℕ ↦ (((antidiagonal n).filter
        (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card : ℝ) / Real.log n) atTop (𝓝 c)) :
    ∃ A : Set ℕ, ∃ c : ℝ, 0 < c ∧ (∀ a ∈ A, 0 < a) ∧
      Tendsto (fun n : ℕ ↦ (((antidiagonal n).filter
        (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card : ℝ) / Real.log n) atTop (𝓝 c) := by
  obtain ⟨A, ha, hA⟩ := h 1 one_pos
  exact ⟨A, 1, one_pos, ha, hA⟩

theorem original_of_prescribed
    (h : ∀ c : ℝ, 0 < c → ∃ A : Set ℕ, (∀ a ∈ A, 0 < a) ∧
      Tendsto (fun n : ℕ ↦ (((antidiagonal n).filter
        (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card : ℝ) / Real.log n) atTop (𝓝 c)) :
    ∃ (A : Set ℕ) (c : ℝ), c ≠ 0 ∧
      Tendsto (fun n : ℕ ↦ (((antidiagonal n).filter
        (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card : ℝ) / Real.log n) atTop (𝓝 c) := by
  obtain ⟨A, c, hc, _, hA⟩ := positive_limit_of_prescribed h
  exact ⟨A, c, hc.ne', hA⟩

end Erdos66
