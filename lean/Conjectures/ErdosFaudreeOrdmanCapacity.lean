import Conjectures.ErdosFaudreeOrdmanEmbedding
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-! The step between allowed cell counts is independent of the
order n. The additive cost of the internal cliques and the error
from rounding the scale vanish after division by n². -/

namespace ErdosFaudreeOrdmanRectangle.Lift
open Filter Finset ErdosFaudreeOrdmanCliqueRatio
open scoped Classical
noncomputable section

theorem factor_window (d c r : ℕ) (hd : 0 < d) (hc : 0 < c) (hr : 0 < r) (n : ℕ) :
    ∃ k : ℕ, n ≤ d * (c * (r*k+1)) ∧ d * (c * (r*k+1)) ≤ n + d*c*(r+1) := by
  have pos : 0 < d*c*r := by positivity
  let b := n / (d*c*r)
  refine ⟨b+1,?_,?_⟩
  · have small : n < (b+1)*(d*c*r) := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
    apply small.le.trans
    rw [show d * (c * (r*(b+1)+1)) = (b+1)*(d*c*r) + d*c by ring]
    omega
  have large : b*(d*c*r) ≤ n := Nat.div_mul_le_self _ _
  rw [show d * (c * (r*(b+1)+1)) = b*(d*c*r) + d*c*(r+1) by ring]
  omega

theorem cost_window {p v a d M : ℕ} (hp : 0 < p) (hd : 0 < d) {z : ℝ}
    (small : (a:ℝ) / (p*d^2 : ℝ) < z) :
    ∀ᶠ n : ℕ in atTop, ∀ L t : ℕ, d*L ≤ n+M → p*t ≤ p*v+a*L^2 → (t:ℝ) < z*n^2 := by
  let r : ℝ := (a:ℝ)/(p*d^2 : ℝ)
  have inv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have lim : Tendsto (fun n : ℕ => (v:ℝ)*((n:ℝ)⁻¹)^2 + r*(1+M*(n:ℝ)⁻¹)^2)
      atTop (nhds r) := by
    simpa using ((tendsto_const_nhds (x := (v:ℝ))).mul (inv.pow 2)).add
      ((tendsto_const_nhds (x := r)).mul
        (((tendsto_const_nhds (x := (1:ℝ))).add
          ((tendsto_const_nhds (x := (M:ℝ))).mul inv)).pow 2))
  filter_upwards [lim.eventually (gt_mem_nhds small),eventually_gt_atTop 0] with n hn hn'
  intro L t width cost
  have pos : (0:ℝ) < n := by exact_mod_cast hn'
  have p' : (0:ℝ) < p := by exact_mod_cast hp
  have d' : (0:ℝ) < d := by exact_mod_cast hd
  have cap : (d:ℝ)*L ≤ n+(M:ℝ) := by exact_mod_cast width
  have c : (p:ℝ)*t ≤ p*(v:ℝ)+a*(L:ℝ)^2 := by exact_mod_cast cost
  have rp : 0 ≤ r := by unfold r; positivity
  calc
    (t:ℝ) ≤ v + r*((d:ℝ)*L)^2 := by
      unfold r
      field_simp
      nlinarith
    _ ≤ v + r*((n:ℝ)+M)^2 :=
      add_le_add_right (mul_le_mul_of_nonneg_left (by gcongr) rp) _
    _ = (v*((n:ℝ)⁻¹)^2 + r*(1+M*(n:ℝ)⁻¹)^2)*n^2 := by field_simp
    _ < z*n^2 := mul_lt_mul_of_pos_right hn (by positivity)

end
end ErdosFaudreeOrdmanRectangle.Lift
