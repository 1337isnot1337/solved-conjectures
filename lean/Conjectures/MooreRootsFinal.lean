import Conjectures.MooreRootsCount
import Conjectures.MooreRootsResult

/-! Cluster proportions from normalized moments in the recurrence basis.
A common bound on the unscaled displacement suffices here. -/

namespace MooreGap.Roots
open Finset Filter
open scoped Topology
noncomputable section

variable {k : ℕ} {R : ℕ → Multiset ℝ} {t : ℕ → ℝ} {b : ℕ → ℝ → Fin k} {B : ℝ}

theorem cluster_mean (large : Tendsto t atTop atTop)
    (close : ∀ᶠ n in atTop, ∀ x ∈ R n, |x - t n * alpha (b n x)| ≤ B) (h : ℕ) :
    Tendsto (fun n => (∑ i, proportion (R n) (b n) i * p h (alpha i)) -
      ((R n).map (fun x => p h (x / t n))).sum / ((R n).card:ℝ))
      atTop (𝓝 0) := by
  have lim : Tendsto (fun n => 8^h*|B| / t n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop large
  apply squeeze_zero_norm' _ lim
  filter_upwards [large.eventually_ge_atTop 1,large.eventually_ge_atTop |B|,close] with n one up ok
  have pos := zero_lt_one.trans_le one
  rw [Real.norm_eq_abs,grouped_mean (R n) (b n) (fun i => p h (alpha i))]
  refine mean_diff _ _ _ (by positivity) ?_
  intro x hx
  let a := alpha (b n x)
  have le : |x/t n - a| ≤ |B| / t n := by
    rw [show x/t n - a = (x-t n*a)/t n by field_simp,abs_div,abs_of_pos pos]
    exact div_le_div_of_nonneg_right ((ok x hx).trans (le_abs_self _)) pos.le
  have ba : |a| ≤ 2 := abs_alpha (b n x)
  have bx : |x/t n| ≤ 4 := by
    have e := abs_add_le (x/t n-a) a
    rw [sub_add_cancel] at e
    linarith only [ba,e,le,(div_le_one pos).mpr up]
  rw [abs_sub_comm,mul_div_assoc]
  exact (p_close bx (show |a| ≤ 4 by linarith) h).trans
    (mul_le_mul_of_nonneg_left le (by positivity))

theorem proportions (large : Tendsto t atTop atTop)
    (close : ∀ᶠ n in atTop, ∀ x ∈ R n, |x - t n * alpha (b n x)| ≤ B)
    (mom : ∀ h < k, Tendsto (fun n => ((R n).map (fun x => p h (x / t n))).sum /
      ((R n).card:ℝ)) atTop (𝓝 (if h=0 then 1 else 0))) (i : Fin k) :
    Tendsto (fun n => proportion (R n) (b n) i) atTop (𝓝 (weight i)) := by
  have column (h : Fin k) :
      Tendsto (fun n => ∑ j, proportion (R n) (b n) j * p h.val (alpha j)) atTop
        (𝓝 (∑ j : Fin k, weight j * p h.val (alpha j))) := by
    rw [moment h.isLt]
    simpa only [sub_add_cancel,zero_add] using (cluster_mean large close h.val).add (mom _ h.isLt)
  have full := tendsto_finsetSum (s := (univ : Finset (Fin k))) (fun h _ =>
    (column h).mul_const (p h.val (alpha i)*weight i))
  simpa only [reconstruct] using full

end
end MooreGap.Roots
