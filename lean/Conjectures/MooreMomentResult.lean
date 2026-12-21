import Conjectures.MooreMomentTrace
import Conjectures.MooreRootsEstimate

/-! The normalized nonprincipal moments of a bipartite graph in the walk basis. -/

namespace MooreGap.Moment
open Roots Filter Real
open scoped Topology

theorem moments {k : ℕ} {d : ℕ → ℕ} {R : ℕ → Multiset ℝ}
    (_hk : 3 ≤ k) (grow : Tendsto d atTop atTop)
    (size : ∀ᶠ n in atTop, (d n - 1)^(k-1) ≤ (R n).card)
    (tr : ∀ᶠ n in atTop, ∀ j < k, ((R n).map (P ((d n:ℝ)-1) j)).sum +
      P ((d n:ℝ)-1) j (d n) + P ((d n:ℝ)-1) j (-(d n:ℝ)) =
      (((R n).card:ℝ)+2)*(if Even j then 1 else 0)) :
    ∀ h < k, Tendsto (fun n => ((R n).map (fun x => p h (x / √((d n:ℝ)-1)))).sum /
      ((R n).card:ℝ)) atTop (𝓝 (if h=0 then 1 else 0)) := by
  intro h hh
  by_cases hn : h = 0
  · subst h
    rw [ite_eq_left rfl]
    apply tendsto_const_nhds.congr'
    filter_upwards [grow.eventually_ge_atTop 2,size] with n hd bound
    exact (moment_zero hd bound).symm
  rw [ite_eq_right hn]
  have lim := (tendsto_const_nhds (x:=2*(h:ℝ)+5)).div_atTop (sqrt_growth grow)
  apply squeeze_zero_norm' _ lim
  filter_upwards [grow.eventually_ge_atTop 2,size,tr] with n hd bound eq
  rw [Real.norm_eq_abs]
  exact Moment.estimate hd bound (Nat.pos_of_ne_zero hn) hh (eq h hh)

end MooreGap.Moment
