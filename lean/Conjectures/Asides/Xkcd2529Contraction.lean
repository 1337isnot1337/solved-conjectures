import Conjectures.Asides.Xkcd2529Short

/-! # Iterating the short unfolding comparison -/

namespace MarbleWalk.Bridges
open Finset
open scoped Classical
noncomputable section

variable {n j L : ℕ} {a ρ : ℝ}

private theorem reverse_count (a ρ : ℝ) (hρ : 0 ≤ ρ) (j n L : ℕ) :
    (∑ w ∈ (space n).filter (groupZ a j n), (↑(renew w).card:ℝ) * L) ≤
    (volume n (groupZ a j n) * (ρ*n) + volume n (often ρ n) * n) * L := by
  let S := (space n).filter (groupZ a j n)
  have he : ((S.filter (often ρ n)).card:ℝ) ≤ volume n (often ρ n) := by
    rw [volume_eq]
    apply Nat.cast_le.mpr
    exact card_le_card fun _ h => mem_filter.mpr
      ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
  rw [← sum_mul,volume_eq _ (groupZ a j n)]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  have h : (∑ w ∈ S, ((renew w).card:ℝ)) ≤
      ∑ w ∈ S, (ρ*n + bit (often ρ n w) * n) := by
    refine sum_le_sum fun w hw => ?_
    obtain ⟨hw,hg⟩ := mem_filter.mp hw
    have e := mem_space.mp hw
    have g : ((renew w).card:ℝ) ≤ n := by
      have h : (renew w).card ≤ (range (len w)).card := card_filter_le _ _
      rw [card_range,len_eq e] at h
      exact_mod_cast h
    by_cases hh : ρ*n ≤ ((renew w).card:ℝ)
    · rw [bit_true (show often ρ n w from ⟨hg.1,hh⟩),one_mul]
      exact g.trans (le_add_of_nonneg_left (mul_nonneg hρ (Nat.cast_nonneg n)))
    · rw [bit_false (show ¬often ρ n w from fun h => hh h.2),zero_mul,add_zero]
      exact (lt_of_not_ge hh).le
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul,bit_sum] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg n)))

theorem contraction (ha : 0 < a) (hL : 1 ≤ a*L) (hρ : 0 ≤ ρ) (he : ρ*L = a/2)
    (hn : 0 < n) (j : ℕ) :
    weight n (groupZ a (j+1) n) ≤
      weight n (groupZ a j n)/2 + (L/a) * weight n (often ρ n) := by
  have g : volume n (groupZ a (j+1) n) * (a*n) ≤
      (volume n (groupZ a j n) * (ρ*n) + volume n (often ρ n) * n) * L := by
    apply le_trans _ (reverse_count a ρ hρ j n L)
    have h := Nat.cast_le (α := ℝ) |>.mpr (unfold_count a j n L)
    simp only [Nat.cast_sum,Nat.cast_mul] at h
    apply le_trans _ h
    rw [volume_eq,← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun w hw =>
      short_count hL (mem_space.mp (mem_filter.mp hw).1) (mem_filter.mp hw).2
  have g' : volume n (groupZ a (j+1) n) ≤
      volume n (groupZ a j n)/2 + (L/a) * volume n (often ρ n) := by
    apply le_of_mul_le_mul_right _ (show 0 < a*n by positivity)
    apply g.trans_eq
    field_simp
    linarith [congrArg (fun x : ℝ => x * volume n (groupZ a j n)) he]
  unfold weight
  exact (mul_le_mul_of_nonneg_left g' (Real.exp_pos _).le).trans_eq (by ring)

theorem group_bound (ha : 0 < a) (hL : 1 ≤ a*L) (hρ : 0 ≤ ρ) (he : ρ*L = a/2)
    (hn : 0 < n) (j : ℕ) :
    weight n (groupZ a j n) ≤
      (1/2:ℝ)^j + 2*(L/a)*weight n (often ρ n) := by
  induction j with
  | zero =>
    have h : weight n (groupZ a 0 n) ≤ 1 := by
      rw [weight_mass]
      apply le_trans _ (mass_slice n)
      exact mass_le fun w hw => mem_filter.mpr ⟨(mem_filter.mp hw).1,(mem_filter.mp hw).2.1⟩
    rw [pow_zero]
    exact h.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (weight_nonneg _ _)))
  | succ j ih =>
    apply (contraction ha hL hρ he hn j).trans
    rw [pow_succ]
    linarith

end
end MarbleWalk.Bridges
