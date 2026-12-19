import Conjectures.GrinshpanCases3
import Conjectures.GrinshpanCases4
import Conjectures.GrinshpanCases5
import Conjectures.GrinshpanCases6
import Conjectures.GrinshpanRanges

namespace Grinshpan.Scalar
open Finset
noncomputable section

theorem bounds {p j : ℕ} {cap : ℚ} (hc : check p j cap = true) (hu : cap < 1) :
    0 < h p j ∧ 0 < W p j ∧ 0 ≤ q p j ∧ 0 < q p (j+1) ∧
    d p (j+1) * h p (j+1) = W p (j+1) + e p j * h p j ∧
    0 ≤ test p j ∧ test p j < 1 := by
  rw [check,decide_eq_true_eq] at hc
  obtain ⟨ha,hb,hc,hd,he,hf,hg⟩ := hc
  exact ⟨ha,hb,hc,hd,he,hf,hg.trans_lt hu⟩

/-- All 320 finite scalar comparisons in (17), with the adjacent
coefficient recurrence and the signs used in the denominators. -/
theorem finite {p j : ℕ} (hp : p ≤ 6) (hw : Window p (j+1)) :
    0 < h p j ∧ 0 < W p j ∧ 0 ≤ q p j ∧ 0 < q p (j+1) ∧
    d p (j+1) * h p (j+1) = W p (j+1) + e p j * h p j ∧
    0 ≤ test p j ∧ test p j < 1 := by
  unfold Window at hw
  have he : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by omega
  rcases he with rfl|rfl|rfl|rfl
  · exact bounds (cases3.1 ⟨j,by omega⟩) (by norm_num)
  · exact bounds (cases4.1 ⟨j,by omega⟩) (by norm_num)
  · exact bounds (cases5.1 ⟨j,by omega⟩) (by norm_num)
  exact bounds (cases6.1 ⟨j,by omega⟩) (by norm_num)

end
end Grinshpan.Scalar
