import Conjectures.SumCurveLimit

namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}
open Rohrbach

theorem Profile.shrink (h : Profile n w) (ha : 0 ≤ a) :
    Profile n (fun i => w i / a) :=
  ⟨fun i => div_nonneg (h.pos i) ha,fun i hi => by rw [h.stop i hi,zero_div]⟩

theorem score_div (w : ℕ → ℝ) (n : ℕ) (ha : 1 ≤ a) :
    score n w ≤ score n (fun i => w i / a) * a^2 := by
  have hp : 0 < a := by linarith
  rw [score,score,sum_mul]
  apply sum_le_sum
  intro i _
  rw [capped,capped,square_div,min_mul_of_nonneg _ _ (sq_nonneg a),one_mul]
  apply le_min
  · exact (min_le_left _ _).trans (one_le_pow₀ ha)
  · rw [div_right_comm,div_mul_cancel₀ _ (by positivity)]
    exact min_le_right _ _

theorem one_overhead (Q : ℕ) : 1 ≤ overhead Q := by
  unfold overhead
  exact le_add_of_nonneg_right (by positivity)

theorem overhead_gt (hQ : 0 < Q) : 1 < overhead Q := by
  unfold overhead
  exact lt_add_of_pos_right _ (by positivity)

variable {k : ℕ → ℕ}

theorem Density.without_slack (hk : Density k c) (hd : Dirichlet)
    (h : Profile n w) (hn : 0 < n) (ha : total n w ≤ c * Real.sqrt n) :
    score n w ≤ lower k * n := by
  have hl := (overhead_limit.pow 2).const_mul (lower k * (n:ℝ))
  rw [one_pow,mul_one] at hl
  apply ge_of_tendsto hl
  filter_upwards [eventually_gt_atTop 0] with Q hQ
  have hq := overhead_gt hQ
  have hp : 0 < overhead Q := by linarith
  apply (score_div w n hq.le).trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply hk.with_slack hd (h.shrink hp.le) hn
  have := hk.pos
  rw [total_div,div_lt_iff₀ hp]
  exact ha.trans_lt (lt_mul_of_one_lt_right (by positivity) hq)

end
end SumCurve
