import Conjectures.MooreRootsTrace
import Conjectures.MooreRootsFinal

/-! Normalized moments of the nonprincipal spectrum in the walk basis. -/

namespace MooreGap.Roots
open Filter Real
open scoped Topology
noncomputable section

variable {k : ℕ} {d : ℕ → ℕ} {R : ℕ → Multiset ℝ}

theorem sqrt_growth (grow : Tendsto d atTop atTop) :
    Tendsto (fun n => √((d n:ℝ)-1)) atTop atTop := by
  have h : Tendsto (fun n => (d n:ℝ)-1) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [(tendsto_natCast_atTop_atTop.comp grow).eventually_ge_atTop (b+1)] with n hn
    exact le_sub_iff_add_le.mpr hn
  exact tendsto_sqrt_atTop.comp h

theorem moments (_hk : 4 ≤ k) (grow : Tendsto d atTop atTop)
    (size : ∀ᶠ n in atTop, (d n - 1)^(k-1) ≤ (R n).card)
    (tr : ∀ᶠ n in atTop, ∀ j < k, ((R n).map (P ((d n:ℝ)-1) j)).sum +
      P ((d n:ℝ)-1) j (d n) = (((R n).card:ℝ)+1)*(if Even j then 1 else 0)) :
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
  have lim := (tendsto_const_nhds (x:=(h:ℝ)+3)).div_atTop (sqrt_growth grow)
  apply squeeze_zero_norm' _ lim
  filter_upwards [grow.eventually_ge_atTop 2,size,tr] with n hd bound eq
  rw [Real.norm_eq_abs]
  exact estimate hd bound (Nat.pos_of_ne_zero hn) hh (eq h hh)

end
end MooreGap.Roots
