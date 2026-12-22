import Conjectures.CageEnergyAverage

namespace MooreGap.Cage.Energy
open Finset Filter
open scoped Topology
noncomputable section

variable {X : Type} [Fintype X]

theorem second_mode (w : X → ℝ) (u : X → ℂ) {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 2 ≤ n) :
    r^2 * (∑ i, w i*((u i)^2).re)^2 ≤
      ∑ k ∈ range n, coeff r k * (∑ i, w i*((u i)^(k+1)).re)^2 := by
  have low : ∀ k ∈ range n, 0 ≤ coeff r k * (∑ i, w i*((u i)^(k+1)).re)^2 := by
    intro k _
    unfold coeff
    positivity
  have a := single_le_sum low (mem_range.mpr (show 1 < n from hn))
  rw [show coeff r 1 = r^2 by unfold coeff; push_cast; ring] at a
  exact a

theorem tail {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    Tendsto (remainder r) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').mul_const (r*(1-r)⁻¹)
  rw [zero_mul] at h
  refine squeeze_zero (fun n => ?_) (fun n => ?_) h
  · unfold remainder
    exact div_nonneg (mul_nonneg (by positivity) (inv_nonneg.mpr (sub_nonneg.mpr hr'.le)))
      (by positivity)
  · rw [remainder,pow_succ,mul_assoc]
    exact div_le_self (mul_nonneg (by positivity)
      (mul_nonneg hr.le (inv_nonneg.mpr (sub_nonneg.mpr hr'.le)))) (by simp)

theorem damped_mean {w : X → ℝ} {u : X → ℂ} {r : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hu : ∀ i, ‖u i‖ = 1) (hr : 0 < r) (hr' : r < 1) :
    pairs w (fun i j => damped r (u i) (u j)) ≤ -r^2 * (∑ i, w i*((u i)^2).re)^2 := by
  have h := (((tail hr hr').const_mul 2).const_mul ((∑ i, w i)^2)).sub_const
    (r^2 * (∑ i, w i*((u i)^2).re)^2)
  rw [mul_zero,mul_zero,zero_sub,← neg_mul] at h
  refine ge_of_tendsto h ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact (fourier_upper hw hu hr hr' n).trans (sub_le_sub_left (second_mode w u hr hn) _)

end
end MooreGap.Cage.Energy
