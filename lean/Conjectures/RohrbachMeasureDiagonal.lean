import Conjectures.RohrbachMeasureEmpirical
import Conjectures.RohrbachAsymptotic

namespace Rohrbach
open Finset
noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology Classical

variable {n m k t s j i z d h q r Q K N : ℕ} {C L c a b δ : ℝ}
  {u v w : ℕ → ℝ} {A B : Finset ℤ}

/-- Normalized counting measures of a choice of optimal bases. -/
def seq (n : ℕ) := empirical (optimal n).choose_spec.1

def estimate (K : Set ℝ) (n : ℕ) :=
  2*volume.real K * ((n:ℝ)/(g n:ℝ)^2) - 1/(g n:ℝ)

theorem estimate_le {K : Set ℝ} (hK : K ⊆ Set.Icc 0 1)
    (hn : 0 < n) (hd : 1/(n:ℝ) ≤ δ) :
    estimate K n ≤ (sums (seq n)).real (Metric.cthickening δ K) := by
  have hu := empirical_bound (optimal n).choose_spec.1
    (Metric.isClosed_cthickening (δ:=δ) (E:=K)).measurableSet
  change (2:ℝ)*(net n (Metric.cthickening δ K)).card ≤
    (sums (seq n)).real (Metric.cthickening δ K) * ((optimal n).choose.card:ℝ)^2 +
      (optimal n).choose.card at hu
  rw [(optimal n).choose_spec.2] at hu
  have hl := net_mass hK hn hd
  have hp : 0 < (g n:ℝ) := by exact_mod_cast g_pos n
  unfold estimate
  field_simp
  linarith

theorem g_large : Tendsto g atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_ge_atTop (k^2)] with n hn
  have h := g_sq n
  by_contra! hx
  have := Nat.pow_le_pow_left hx.le 2
  omega

theorem Limit.estimate (hc : Limit C) (K : Set ℝ) :
    Tendsto (Rohrbach.estimate K) atTop (𝓝 (2/C*volume.real K)) := by
  have hz := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop
    ((tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop).comp g_large)
  have ht := ((tendsto_const_nhds (x:=2*volume.real K)).mul hc.reverse).sub hz
  rw [sub_zero,show 2*volume.real K*(1/C)=2/C*volume.real K by ring] at ht
  exact ht

theorem estimate_eventually {K : Set ℝ} (hK : K ⊆ Set.Icc 0 1)
    (hd : 0 < δ) :
    ∀ᶠ n in atTop, ENNReal.ofReal (estimate K n) ≤ sums (seq n) (Metric.cthickening δ K) := by
  have hz := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  filter_upwards [eventually_gt_atTop 0,hz.eventually (ge_mem_nhds hd)] with n hn hδ
  exact (ENNReal.ofReal_le_ofReal (estimate_le hK hn hδ)).trans ENNReal.ofReal_toReal_le

end
end Rohrbach
