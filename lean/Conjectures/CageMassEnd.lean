import Conjectures.CageMassResult
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace MooreGap.Cage
open Filter Finset
noncomputable section

/-- At any fixed degree there are arbitrarily large even girths
for which no regular graph has excess bounded by the proposed constant. -/
theorem bb2_false {d : ℕ} (hd : 3 ≤ d) (C : ℝ) (H : ℕ) :
    ∃ h : ℕ, H ≤ h ∧ 2 ≤ h ∧ 257 ∣ h ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
        (G : SimpleGraph V) [DecidableRel G.Adj],
        G.IsRegularOfDegree d → ↑(2*h:ℕ) ≤ G.egirth →
        2 * (∑ j ∈ range h, ((d:ℝ)-1)^j) + C < Fintype.card V := by
  have z : 1 < (d:ℝ)-1 := by linarith [show (3:ℝ) ≤ d by exact_mod_cast hd]
  have grow : Tendsto (fun h : ℕ => (h:ℝ)/2048) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  have big := (tendsto_rpow_atTop_of_base_gt_one _ z).comp grow
  obtain ⟨N,est⟩ := eventually_atTop.1 ((progression hd).and (big.eventually_gt_atTop C))
  let h := 257*(N+H+2)
  have div : 257 ∣ h := dvd_mul_right _ _
  obtain ⟨f,b⟩ := est h (by unfold h;omega)
  refine ⟨h,by unfold h;omega,by unfold h;omega,div,?_⟩
  intro V ft de ne G adj reg girth
  exact lt_of_lt_of_le (add_lt_add_right b _) ((f div G).1 (fun v => (reg v).ge) girth)

end
end MooreGap.Cage
