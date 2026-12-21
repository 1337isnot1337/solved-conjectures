import Conjectures.SumCurveConvergence
import Conjectures.SumCurveScale

namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}
theorem saturation : curve threshold = threshold^2 / 2 := by
  refine le_antisymm (curve_pairs threshold_pos.le) ?_
  rw [threshold_sq,show (2:ℝ) / height / 2 = 1/height by ring]
  have h : ∀ a ∈ bounds, 1/a ≤ curve threshold := by
    intro a ha
    have hp := height_pos.trans_le (height_le ha)
    obtain ⟨n,w,hw,hb⟩ := ha
    exact hw.no_loss hb hp
  have hp : 0 < curve threshold := lt_of_lt_of_le (by norm_num) (h 1 first_bound)
  rw [div_le_iff₀ height_pos,mul_comm,← div_le_iff₀ hp]
  apply le_csInf ⟨1,first_bound⟩
  intro a ha
  rw [div_le_iff₀ hp,mul_comm]
  exact (div_le_iff₀ (height_pos.trans_le (height_le ha))).mp (h a ha)

def countAt (c : ℝ) (n : ℕ) := ⌊c * Real.sqrt n⌋₊

theorem countAt_density (hc : 0 < c) : Density (countAt c) c := by
  refine ⟨hc,?_⟩
  have hl := (tendsto_const_nhds (x:=c) (f:=atTop (α:=ℕ))).sub
    ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop root_large)
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : 0 < Real.sqrt n := by positivity
    change c - 1 / Real.sqrt n ≤ (⌊c*Real.sqrt n⌋₊:ℝ) / Real.sqrt n
    rw [le_div_iff₀ hp,sub_mul,div_mul_cancel₀ _ hp.ne']
    linarith [Nat.lt_floor_add_one (c*Real.sqrt n)]
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (div_le_iff₀ (by positivity : 0 < Real.sqrt n)).mpr
    (Nat.floor_le (by positivity : 0 ≤ c*Real.sqrt n))

variable {k : ℕ → ℕ}

theorem Density.grows (h : Density k c) : Tendsto (fun n => (k n:ℝ)) atTop atTop := by
  have ht := h.tends.pos_mul_atTop h.pos root_large
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact div_mul_cancel₀ _ (by positivity : Real.sqrt n ≠ 0)

end
end SumCurve
