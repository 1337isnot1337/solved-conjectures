import Conjectures.Asides.Xkcd2529Contraction

/-! # Exponentially few bridges have linearly many zigzags -/

namespace MarbleWalk.Bridges
open Filter
noncomputable section

def manyZig (v : ℝ) (n : ℕ) (w : Path) := Bridge w ∧ v*n ≤ ((zig w).card:ℝ)

private theorem half_power (a : ℝ) (n : ℕ) :
    (1/2:ℝ)^⌊2*a*n⌋₊ ≤ 2 * Real.exp (-(2*a*Real.log 2)*n) := by
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have e := Nat.lt_floor_add_one (2*a*(n:ℝ))
  rw [one_div,inv_pow,← Real.exp_log (by norm_num : (0:ℝ)<2),
    ← Real.exp_nat_mul,← Real.exp_neg,← Real.exp_add,Real.exp_le_exp,Real.exp_log (by norm_num : (0:ℝ) < 2)]
  linarith [mul_le_mul_of_nonneg_right e.le h.le]

theorem zig_rare {v : ℝ} (hv : 0 < v) : Rare (manyZig v) := by
  let a := v/4
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨L,hL⟩ := exists_nat_gt (1/a)
  have hl : (0:ℝ) < L := (by positivity : 0 < 1/a).trans hL
  have hL' : 1 ≤ a*L := by rw [mul_comm]; exact ((div_lt_iff₀ ha).mp hL).le
  let ρ := a/2/L
  have hρ : 0 < ρ := by unfold ρ; positivity
  have he : ρ*L = a/2 := div_mul_cancel₀ _ hl.ne'
  obtain ⟨c,hc,h⟩ := renew_rare hρ
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let b := min c (2*a*Real.log 2)
  have hb : 0 < b := lt_min hc (by positivity)
  apply Rare.of_bound (C := Real.log (2+2*(L/a))) hb
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with n hw hn
  let j := ⌊2*a*n⌋₊
  have g : weight n (manyZig v n) ≤ weight n (groupZ a j n) := by
    apply weight_mono
    intro w _ hh
    refine ⟨hh.1,?_⟩
    have : 2*a*n+(j:ℝ) ≤ v*n := by
      have e : (j:ℝ) ≤ 2*a*n := Nat.floor_le (by positivity)
      unfold a at *
      linarith
    exact this.trans hh.2
  refine (g.trans (group_bound ha hL' hρ.le he hn j)).trans ?_
  rw [sub_eq_add_neg,← neg_mul,Real.exp_add,Real.exp_log (by positivity : 0 < 2+2*((L:ℝ)/a)),add_mul]
  apply add_le_add
  · refine (half_power a n).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (min_le_right _ _)) (Nat.cast_nonneg n))) (by norm_num)
  · exact mul_le_mul_of_nonneg_left (hw.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (min_le_left _ _)) (Nat.cast_nonneg n)))) (by positivity)

end
end MarbleWalk.Bridges
