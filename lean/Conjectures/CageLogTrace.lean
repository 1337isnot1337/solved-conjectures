import Conjectures.CageLogBasic

/-! Evaluation on the moments of the regular tree. -/
namespace MooreGap.Cage.Log
open Finset
noncomputable section

variable {r : ℝ}

theorem geom_le (hr : 0 ≤ r) (hh : r ≤ 1/2) (n : ℕ) :
    ∑ j ∈ range n, r^j ≤ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    simp only [pow_succ, ← sum_mul, pow_zero]
    nlinarith

theorem main_le (hr : 0 ≤ r) (hh : r ≤ 1/2) :
    mainTerm (fun j => r^j) ≤ 2 := by
  have h : r^256 ≤ 1/32 := by
    calc
      _ ≤ r^5 := pow_le_pow_of_le_one hr (by linarith) (by decide)
      _ ≤ (1/2:ℝ)^5 := pow_le_pow_left₀ hr hh _
      _ = _ := by norm_num
  unfold mainTerm b
  simp only [pow_zero]
  linarith [geom_le hr hh 257, show 0 ≤ r^257 by positivity]

theorem series_le (hr : 0 ≤ r) (hh : r ≤ 1/2) :
    series (fun j => r^j) ≤ -(3/5) := by
  unfold series
  refine (sum_le_sum_of_subset_of_nonpos
    (range_mono (show 2 ≤ 128 by decide)) ?_).trans ?_
  · intro j _ _
    have hb : 0 ≤ b := by unfold b; norm_num
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (pow_le_pow_of_le_one hr (by linarith) (by omega)))
  · rw [sum_range_succ,sum_range_succ,sum_range_zero]
    norm_num [b]
    nlinarith

theorem trace_le {z : ℝ} (hz : 2 ≤ z) :
    price (fun j => (z⁻¹)^j) ≤ 1/16 := by
  have hp : 0 < z := by linarith
  have hr : 0 ≤ z⁻¹ := by positivity
  have hh : z⁻¹ ≤ 1/2 := by rw [inv_eq_one_div]; gcongr
  rw [price,pow_zero]
  linarith [main_le hr hh,series_le hr hh]

end
end MooreGap.Cage.Log
