import Conjectures.FerayWordMarkedOverlap

/-! A reciprocal-binomial bound for the normalized coefficient at
minimal support. Every exchange either leaves the value unchanged or
reduces the number of escaping marks by exactly one. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}


variable {A : Finset (Fin n)} {φ : S n → ℂ}

theorem marked_overlap_recurrence
    (hz : ∀ x ∈ A, ∀ g : S n, (∑ u ∈ (A.erase x)ᶜ, φ (g * swap x u)) = 0)
    (hc : ∀ (g : S n) (x u : Fin n), g x ∉ A → g u ∉ A → φ (g * swap x u) = φ g)
    {g : S n} {x : Fin n} (hx : x ∈ leavingMarks A g) :
    ((n - A.card + 1 - (leavingMarks A g).card : ℕ) : ℝ) * ‖φ g‖ ≤
      ∑ u ∈ enteringMarks A g, ‖φ (g * swap x u)‖ := by
  have he := Finset.sum_sdiff (entering_subset A g x) (f := fun u => φ (g * swap x u))
  rw [hz x (Finset.mem_filter.mp hx).1 g] at he
  have hs : (∑ u ∈ (A.erase x)ᶜ \ enteringMarks A g, φ (g * swap x u)) =
      ((n - A.card + 1 - (leavingMarks A g).card : ℕ) : ℂ) * φ g := by
    have ht : (∑ u ∈ (A.erase x)ᶜ \ enteringMarks A g, φ (g * swap x u)) =
        ∑ _ ∈ (A.erase x)ᶜ \ enteringMarks A g, φ g := by
      exact Finset.sum_congr rfl fun u hu =>
        hc g x u (Finset.mem_filter.mp hx).2 (exchange_choices hx hu)
    rw [ht, Finset.sum_const, exchange_count hx, nsmul_eq_mul]
  rw [hs] at he
  have hn := congrArg norm (eq_neg_of_add_eq_zero_left he)
  rw [norm_mul, Complex.norm_natCast, norm_neg] at hn
  exact hn.le.trans (norm_sum_le _ _)

theorem marked_overlap_bound
    (hb : ∀ g : S n, ‖φ g‖ ≤ 1)
    (hz : ∀ x ∈ A, ∀ g : S n, (∑ u ∈ (A.erase x)ᶜ, φ (g * swap x u)) = 0)
    (hc : ∀ (g : S n) (x u : Fin n), g x ∉ A → g u ∉ A → φ (g * swap x u) = φ g)
    (g : S n) :
    ((n - A.card).choose (leavingMarks A g).card : ℝ) * ‖φ g‖ ≤ 1 := by
  let N := n - A.card
  suffices ∀ m : ℕ, ∀ t : S n, (leavingMarks A t).card = m →
      (N.choose m : ℝ) * ‖φ t‖ ≤ 1 from this _ g rfl
  intro m
  induction m with
  | zero =>
    intro t _
    simpa using hb t
  | succ m ih =>
    intro t ht
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (leavingMarks A t).card by omega)
    have he := marked_overlap_recurrence hz hc hx
    rw [ht, Nat.add_sub_add_right] at he
    have hm : (N.choose m : ℝ) * ((N - m : ℕ) * ‖φ t‖) ≤ ((m + 1 : ℕ) : ℝ) := by
      apply (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) (N.choose m))).trans
      rw [Finset.mul_sum, ← ht, ← entering_card A t]
      calc
        _ ≤ ∑ _ ∈ enteringMarks A t, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro u hu
          apply ih
          rw [exchange_leaving hu, Finset.card_erase_of_mem hx, ht, Nat.add_sub_cancel]
        _ = _ := by simp
    apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < (↑(m+1 : ℕ) : ℝ))
    rw [one_mul, mul_right_comm, ← Nat.cast_mul, Nat.choose_succ_right_eq,
      Nat.cast_mul, mul_assoc]
    exact hm


end
end FerayConjugatePowerWord.Mixture
