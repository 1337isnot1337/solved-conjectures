import Conjectures.EightCyclePrimeScale
import Conjectures.EightCycleLimitScale
import Conjectures.EightCycleDimension

/-! Bipartite examples with a fixed power saving at all large
integer scales, before adjustment to a specified vertex count. -/

namespace EightCycle.Power
open Finset Filter
open scoped Classical
noncomputable section

theorem sequence (α : ℝ) (hα : 0 < α) (ha : α < 2/3) :
    ∃ v d : ℕ, 0 < d ∧ α*v < d ∧ ∀ᶠ y : ℕ in atTop,
      Example (y^v) (y^(d+2)) (2*y) (y^(2*d-1)) := by
  obtain ⟨k,hk,ratio⟩ := choose_dimension α hα ha
  obtain ⟨u,_,event⟩ := choose_scale k
  let U := u+10
  have hu : 0 < U := by unfold U; omega
  have up : P k u ≤ P k U := Nat.mul_le_mul_left _ (by unfold U; omega)
  have big : 10 ≤ P k U :=
    le_trans (show 10 ≤ U by unfold U; omega) (Nat.le_mul_of_pos_left _ (by omega))
  refine ⟨vertices k U,density k U,degree_pos hk hu,ratio U hu,?_⟩
  filter_upwards [event,eventually_gt_atTop 1,eventually_gt_atTop k,
    eventually_ge_atTop (width k),eventually_ge_atTop (2*escape k+1),
    eventually_ge_atTop (2^row k),eventually_ge_atTop (2^box k),
    eventually_ge_atTop baseCost,eventually_ge_atTop (2^one k),
    eventually_ge_atTop (cost (2*escape k) (rectangle k U))]
    with y h hy ky wy ey room size base one' slack
  obtain ⟨p,hp,lower,upper⟩ := prime_at (show 0 < y by omega) (P k U)
  have : Fact p.Prime := ⟨hp⟩
  have le := Nat.pow_le_pow_right hy.le up
  have design := design_at hk hu hy ky wy lower (h.1.trans le) (h.2.trans le)
  have ex := raw_example hk hy ((ey.trans (Nat.le_self_pow (by omega : P k U ≠ 0) _)).trans_lt lower)
    upper room design
  exact ex.weaken (order_at hp.pos upper size base) (degree_at hu lower)
    (limit_at hu hy big lower upper one' slack)

end
end EightCycle.Power
