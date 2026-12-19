module

public import Conjectures.MajorityTournament.Profile
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Ordered prefixes constrain the row profile

Count the wins in earlier whole triples and separately those in the
preceding part of the vertex's own triple.
-/

@[expose] public section

noncomputable section
namespace MajorityTournament
open Finset
open scoped Classical
variable {m x : ℕ} {G : ℕ → ℕ → Prop}

namespace Tail

theorem interval_join (G : ℕ → ℕ → Prop) (x : ℕ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    interval G x a c = interval G x a b + interval G x b c := by
  unfold interval
  rw [← Ico_union_Ico_eq_Ico hab hbc,filter_union,
    card_union_of_disjoint (disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _))]

theorem interval_zero (G : ℕ → ℕ → Prop) (x b : ℕ) :
    interval G x 0 b = deg (range b) G x := by
  simp only [interval,Nat.Ico_zero_eq_range,deg,wins]

theorem interval_triple (G : ℕ → ℕ → Prop) (x i : ℕ) :
    interval G x (3*i) (3*i+3) = (slots G x i).card := by
  have e := interval_join G x (Nat.zero_le (3*i)) (Nat.le_add_right (3*i) 3)
  rw [interval_zero,interval_zero,← Nat.mul_succ,slot_size_sum,slot_size_sum,
    Fin.sum_univ_castSucc] at e
  exact (Nat.add_left_cancel e).symm

theorem freq_mono (G : ℕ → ℕ → Prop) (x k : ℕ) {i m : ℕ} (hi : i ≤ m) :
    freq i G x k ≤ freq m G x k := by
  unfold freq
  rw [Fin.sum_univ_eq_sum_range (fun j => other G x j k),
    Fin.sum_univ_eq_sum_range (fun j => other G x j k)]
  exact sum_le_sum_of_subset (range_mono hi)

theorem earlier_bound (G : ℕ → ℕ → Prop) (hx : x < 3*m) :
    deg (range (3*(x/3))) G x ≤ x/3 + freq m G x 2 + 2 * freq m G x 3 ∧
    deg (range (3*(x/3))) G x + (slots G x (x/3)).card ≤ deg (range (3*m)) G x := by
  let i := x/3
  have hi : i ≤ m := by unfold i; omega
  have h1 : deg (range (3*i)) G x ≤ i + freq i G x 2 + 2 * freq i G x 3 := by
    have one : i = ∑ _ : Fin i, (1 : ℕ) := by simp
    rw [slot_size_sum]
    conv_rhs => lhs; lhs; rw [one]
    simp only [freq,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro j _
    have hj : j.val ≠ x/3 := ne_of_lt j.isLt
    have bound := card_slots G x j
    simp only [other]
    split_ifs <;> omega
  have h2 : deg (range (3*i)) G x = freq i G x 1 + 2 * freq i G x 2 + 3 * freq i G x 3 := by
    rw [slot_size_sum]
    simp only [freq,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    have hj : j.val ≠ x/3 := ne_of_lt j.isLt
    have bound := card_slots G x j
    simp only [other]
    split_ifs <;> omega
  have := degree_freq G hx
  have le1 := freq_mono G x 1 hi
  have le2 := freq_mono G x 2 hi
  have le3 := freq_mono G x 3 hi
  unfold i at h1 h2 le1 le2 le3
  omega

end Tail

/-- The left prefix bound forces multiple wins in many triples and
a degree growing at least linearly with the position. -/
theorem Ordered.profile_bounds (ho : Ordered (3*m) G) (hx : x < 3*m) :
    x/3 ≤ 2*freq m G x 2 + 4*freq m G x 3 + (slots G x (x/3)).card ∧
    3*(x/3) + (slots G x (x/3)).card ≤ 2*deg (range (3*m)) G x := by
  have left := ho.left x hx 0 (Nat.zero_le _)
  have hi : 3*(x/3) ≤ x := by omega
  rw [Tail.interval_join G x (Nat.zero_le _) hi,Tail.interval_zero] at left
  have bound : interval G x (3*(x/3)) x ≤ (slots G x (x/3)).card := by
    rw [← Tail.interval_triple]
    exact card_le_card (filter_subset_filter _ (Ico_subset_Ico le_rfl (by omega)))
  have count : interval G x (3*(x/3)) x ≤ x - 3*(x/3) := by
    rw [← Nat.card_Ico]
    exact card_filter_le _ _
  obtain ⟨h1,h2⟩ := Tail.earlier_bound G hx
  omega

end MajorityTournament
