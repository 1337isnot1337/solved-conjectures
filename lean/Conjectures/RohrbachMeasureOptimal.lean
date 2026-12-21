import Conjectures.RohrbachMeasureAttain
import Conjectures.RohrbachMeasureBand

namespace Rohrbach
open Finset
noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology Classical

variable {n m k t s j i z d h q r Q K N : ℕ} {C L c a b δ : ℝ}
  {u v w : ℕ → ℝ} {A B : Finset ℤ}

theorem Limit.greatest (hc : Limit C) (hr : Recovery C) :
    IsGreatest admissible (2/C) := by
  have hp : 0 < C := zero_lt_one.trans_le hc.one_le
  refine ⟨hc.attain,?_⟩
  rintro b ⟨μ,hb⟩
  by_cases h : 0 < b
  · rw [le_div_iff₀ hp,mul_comm]
    exact (hb.bands h).bound h hr
  exact (le_of_not_gt h).trans (by positivity)

theorem Limit.constants (hc : Limit C) (hr : Recovery C) :
    IsGreatest admissible beta ∧ 0 < beta ∧ beta ≤ 1 ∧
    2/beta = C ∧ beta/2 = 1/C := by
  have hp : 0 < C := zero_lt_one.trans_le hc.one_le
  have hg := hc.greatest hr
  obtain ⟨μ,hh⟩ := hg.1
  rw [beta,hg.csSup_eq]
  exact ⟨hg,by positivity,hh.one,by field_simp,by field_simp⟩

end
end Rohrbach
