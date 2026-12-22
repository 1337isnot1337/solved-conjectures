import Conjectures.Asides.Xkcd2529Few

/-! # Sub-ballisticity for bridges -/

namespace MarbleWalk.Bridges
open Finset Filter
open scoped Classical
noncomputable section

private theorem slow_step {v : ℝ} (hv : 0 < v) (h : Rare (fast (2*v))) : Rare (fast v) := by
  obtain ⟨c,hc,H⟩ := h
  obtain ⟨ε,he,he'⟩ := record_bound (show 0 < c/4 by positivity)
  have hf : Rare (few v ε) := by
    refine ⟨c/2,half_pos hc,?_⟩
    filter_upwards [H,eventually_ge_atTop (1:ℕ)] with n hn hn'
    apply (unfold_weight n v ε).trans
    have b := pow_le_pow_left₀ (Nat.cast_nonneg _) (he' n hn') 2
    apply (mul_le_mul hn b (by positivity) (Real.exp_pos _).le).trans
    rw [sq,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    exact le_of_eq (by ring)
  apply ((hf.union (renew_rare (half_pos hv))).union (zig_rare he)).mono
  refine Eventually.of_forall fun n w _ hw => ?_
  by_cases h₁ : ε*n ≤ ((zig w).card:ℝ)
  · exact Or.inr ⟨hw.1,h₁⟩
  by_cases h₂ : v/2*n ≤ ((renew w).card:ℝ)
  · exact Or.inl (Or.inr ⟨hw.1,h₂⟩)
  exact Or.inl (Or.inl ⟨hw,(le_of_not_ge h₂),(le_of_not_ge h₁)⟩)

private theorem slow_pow (k : ℕ) {v : ℝ} (hv : 0 < v) (h : 1 < 2^k*v) : Rare (fast v) := by
  induction k generalizing v with
  | zero =>
    rw [pow_zero,one_mul] at h
    refine ⟨1,zero_lt_one,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have he : (space n).filter (fast v n) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro w hw
      obtain ⟨hw,_,e⟩ := mem_filter.mp hw
      have hs := mem_space.mp hw
      have g : ((tip w).2:ℝ) ≤ n := by exact_mod_cast hs.high _ hs.has_tip
      linarith [mul_lt_mul_of_pos_right h (by exact_mod_cast hn : (0:ℝ)<n)]
    rw [weight,volume_eq,he,card_empty,Nat.cast_zero,mul_zero]
    exact (Real.exp_pos _).le
  | succ k ih =>
    rw [pow_succ,mul_assoc] at h
    exact slow_step hv (ih (by positivity) h)

/-- A bridge of length n has exponentially small critical weight
of reaching any prescribed positive fraction of n in height. -/
theorem bridge_speed {v : ℝ} (hv : 0 < v) : Rare (fast v) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/v)
  have hp : (k:ℝ) < 2^k := by exact_mod_cast Nat.lt_two_pow_self
  exact slow_pow k hv ((div_lt_iff₀ hv).mp (hk.trans hp))

end
end MarbleWalk.Bridges
