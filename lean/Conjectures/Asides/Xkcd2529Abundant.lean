import Conjectures.Asides.Xkcd2529Rare

/-! # Walks without the pattern and with many editable pieces are rare -/

namespace MarbleWalk.Patterns
open Finset Filter Slots
open scoped Classical
noncomputable section

def Abundant (f : Bool) (L : ℕ) (α : ℝ) (n : ℕ) (w : Path) :=
  ¬Has f w ∧ α*n ≤ ((room f L w).card:ℝ)

private theorem bound {f : Bool} {L n B t : ℕ} {α : ℝ}
    (ht : (budget L B:ℝ)*t ≤ α*n) :
    volume n (Abundant f L α n) * (B:ℝ)^t ≤ (upto (n+L*t)).card := by
  have sub : (space n).filter (Abundant f L α n) ⊆ stage f L (budget L B*t) n 0 := by
    intro w hw
    obtain ⟨hw,h,hr⟩ := mem_filter.mp hw
    have hz : spots f w = ∅ := by
      refine eq_empty_of_forall_notMem fun p hp => ?_
      obtain ⟨x,hx,_⟩ := (mem_filter.mp hp).2
      exact h ⟨x,hx⟩
    refine mem_filter.mpr ⟨mem_upto.mpr ⟨n,by simp,mem_space.mp hw⟩,?_,by simp [hz]⟩
    rw [Nat.mul_zero,Nat.add_zero]
    exact_mod_cast ht.trans hr
  rw [volume_eq]
  exact_mod_cast (Nat.mul_le_mul_right (B^t) (card_le_card sub)).trans
    (iterate (f := f) (L := L) (B := B) (t := t) le_rfl)

theorem abundant_rare (f : Bool) (L : ℕ) {α : ℝ} (ha : 0 < α) :
    Rare (Abundant f L α) := by
  obtain ⟨B,hB⟩ := exists_nat_gt (Real.exp (L*(Real.log μ + 1) + 2))
  have pos : 0 < (B:ℝ) := (Real.exp_pos _).trans hB
  have hl := Real.log_lt_log (Real.exp_pos _) hB
  rw [Real.log_exp] at hl
  have hb : 0 < (budget L B:ℝ) := by unfold budget; positivity
  let τ := min 1 (α / (budget L B:ℝ))
  have ht : 0 < τ := lt_min zero_lt_one (div_pos ha hb)
  have hD : (budget L B:ℝ)*τ ≤ α := by
    rw [mul_comm]
    exact (le_div_iff₀ hb).mp (min_le_right _ _)
  have hz : (L:ℝ)*(Real.log μ + τ) + 2 ≤ Real.log B := by
    refine le_trans ?_ hl.le
    have : τ ≤ 1 := min_le_left _ _
    gcongr
  obtain ⟨C,hC⟩ := upto_bound ht
  apply Rare.of_bound (C := C + 2) ht
  refine Eventually.of_forall fun n => ?_
  let t := ⌊τ*n⌋₊
  have h₁ : (budget L B:ℝ)*t ≤ α*n := by
    refine (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ τ*n)) hb.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg n)
  have h₂ : τ*n < (t:ℝ)+1 := Nat.lt_floor_add_one _
  have e := (bound (f := f) h₁).trans (hC _)
  rw [← Real.exp_log pos,← Real.exp_nat_mul] at e
  rw [weight]
  apply le_of_mul_le_mul_right _ (Real.exp_pos ((t:ℝ)*Real.log B))
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left e (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp,Nat.cast_add,Nat.cast_mul]
  linarith [mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg t)]

end
end MarbleWalk.Patterns
