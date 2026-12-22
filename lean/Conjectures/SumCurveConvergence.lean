import Conjectures.SumCurveBound

namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}
variable {k : ℕ → ℕ}

theorem Density.sumset_limit (hk : Density k c) (hd : Dirichlet) :
    Tendsto (fun n => ratio n (k n)) atTop (𝓝 (curve c)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact eventually_lt_of_lt_liminf (hb.trans_le (hk.lower_curve hd))
      (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n => ratio_nonneg n (k n)))
  intro b hb
  have hq := (tendsto_const_nhds (x:=(1:ℝ))).max (hk.tends.div_const c)
  rw [div_self hk.pos.ne',max_self] at hq
  have he := ((hq.pow 2).const_mul (curve c)).add ((hk.tends.div_atTop root_large).div_const 2)
  rw [one_pow,mul_one,zero_div,add_zero] at he
  filter_upwards [hk.cost,he.eventually (gt_mem_nhds hb)] with n ha hn
  exact ha.trans_lt hn

end
end SumCurve
