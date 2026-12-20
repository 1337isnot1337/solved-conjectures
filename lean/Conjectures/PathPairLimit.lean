import Conjectures.PathPairMaximum
import Conjectures.PathPairParamCap

/-! The logarithm of the maximum order is asymptotic to k log k. The
maximum is eventually achieved even with the degree prescribed exactly. -/

namespace PathPair
open Finset Filter SimpleGraph
open scoped Classical
noncomputable section

open Real
open scoped Topology

theorem order_lower (up : Upper) {ε : ℝ} (pe : 0 < ε) (small : ε ≤ 1/4) :
    ∀ᶠ k : ℕ in atTop, k < f k ∧ (1-2*ε)*k*log k ≤ log (f k) := by
  filter_upwards [test_size pe small,test_graph up pe small] with k size routed
  have cmp := le_maximum (show feasible k (test ε k) from ⟨test_even _ _,routed⟩)
  have pos := (Nat.zero_le k).trans_lt size.1
  exact ⟨size.1.trans_le cmp,size.2.1.trans
    (log_le_log (by positivity) (Nat.cast_le.mpr cmp))⟩

theorem eventual_exact (up : Upper) :
    ∀ᶠ k : ℕ in atTop, Even (f k) ∧
      ∃ G : SimpleGraph (Fin (f k)), PathPairable G ∧ G.maxDegree = k := by
  filter_upwards [order_lower up (ε:=1/4) (by norm_num) le_rfl] with k h
  exact achieved_exact h.1

theorem order_limit (up : Upper) :
    Tendsto (fun k : ℕ => log (f k)/(k*log k)) atTop (𝓝 1) := by
  apply tendsto_order.2
  constructor
  · intro x hx
    let ε := min ((1-x)/4) (1/4)
    have pe : 0 < ε := lt_min (by linarith) (by norm_num)
    have gap : x < 1-2*ε := by
      have : ε ≤ (1-x)/4 := min_le_left _ _
      linarith
    filter_upwards [order_lower up pe (min_le_right _ _),log_large 1,
      eventually_gt_atTop 0] with k h big pos
    rw [lt_div_iff₀ (by positivity : (0:ℝ) < k*log k)]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right gap (by positivity))
      (by rw [← mul_assoc]; exact h.2)
  · intro x hx
    filter_upwards [eventually_ge_atTop 2,log_large 1,log_large (log 8/(x-1)+1)]
      with k hk big large
    have gap : log 8/(x-1) < k*log k :=
      lt_of_lt_of_le (by linarith : log 8/(x-1) < log k)
        (le_mul_of_one_le_left (by linarith) (by exact_mod_cast (by omega : 1 ≤ k)))
    have saved := (div_lt_iff₀' (sub_pos.mpr hx)).mp gap
    rw [div_lt_iff₀ (by positivity : (0:ℝ) < k*log k)]
    linarith only [maximum_log hk,saved]

end
end PathPair
