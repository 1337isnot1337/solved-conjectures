import Conjectures.SumCurveImprove

namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}
open Rohrbach
variable {k : ℕ → ℕ}

/-- Refining the grid absorbs the fixed cost for exceptional rows. -/
theorem Density.with_padding (hk : Density k c) (hd : Dirichlet)
    (h : Profile n w) (hn : 0 < n) (ha : total n w < a) (hq : 0 < Q)
    (hf : overhead Q*a < c * Real.sqrt n) :
    2*(n:ℝ) - (2*n-score n w)*overhead Q^2 ≤ lower k * n := by
  by_contra! hlt
  let δ := 2*(n:ℝ) - (2*n-score n w)*overhead Q^2 - lower k * n
  have hp : 0 < δ := sub_pos.mpr hlt
  obtain ⟨R,hr⟩ := exists_nat_gt (((errors Q:ℝ)+6*lower k)/δ)
  have hR : 0 < R := by
    have := lower_bound k
    exact_mod_cast lt_of_le_of_lt (by positivity : 0 ≤ ((errors Q:ℝ)+6*lower k)/δ) hr
  have hl := hk.refined hd h hn ha hq hf hR
  rw [div_le_iff₀ (by positivity),kept] at hl
  push_cast at hl
  rw [div_lt_iff₀ hp] at hr
  unfold δ at hr
  linarith only [hr,hl,mul_le_mul_of_nonneg_right (h.score_fine hR) (sq_nonneg (overhead Q))]

theorem Density.with_slack (hk : Density k c) (hd : Dirichlet)
    (h : Profile n w) (hn : 0 < n) (ha : total n w < c * Real.sqrt n) :
    score n w ≤ lower k * n := by
  obtain ⟨a,h₁,h₂⟩ := exists_between ha
  have hf := overhead_limit.mul_const a
  rw [one_mul] at hf
  have hlim := tendsto_const_nhds (x:=2*(n:ℝ)) |>.sub
    ((overhead_limit.pow 2).const_mul (2*n-score n w))
  rw [one_pow,mul_one,sub_sub_cancel] at hlim
  apply le_of_tendsto hlim
  filter_upwards [eventually_gt_atTop 0,hf.eventually (gt_mem_nhds h₂)] with Q hq hq'
  exact hk.with_padding hd h hn h₁ hq hq'

end
end SumCurve
