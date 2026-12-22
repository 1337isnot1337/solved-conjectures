import Conjectures.GrinshpanTest3
import Conjectures.GrinshpanTest4
import Conjectures.GrinshpanTest5
import Conjectures.GrinshpanTest6
import Conjectures.GrinshpanTest7
import Conjectures.GrinshpanTest8
import Conjectures.GrinshpanTest9
import Conjectures.GrinshpanRanges

namespace Grinshpan.Scalar
open Finset
noncomputable section


theorem checked {p j : ℕ} {cap : ℚ} (hc : verify p j cap = true) (hu : cap < 1) :
    0 < h p j ∧ 0 < W p j ∧ 0 ≤ q p j ∧ 0 < q p (j+1) ∧
    d p (j+1) * h p (j+1) = W p (j+1) + e p j * h p j ∧
    0 ≤ repaired p j ∧ repaired p j < 1 := by
  rw [verify,decide_eq_true_eq] at hc
  obtain ⟨ha,hb,hc,hd,he,hf,hg⟩ := hc
  exact ⟨ha,hb,hc,hd,he,hf,hg.trans_lt hu⟩

/-- All 776 comparisons in the corrected small-degree argument. -/
theorem window_finite {p j : ℕ} (hp : p < 10) (hw : Window p (j+1)) :
    0 < h p j ∧ 0 < W p j ∧ 0 ≤ q p j ∧ 0 < q p (j+1) ∧
    d p (j+1) * h p (j+1) = W p (j+1) + e p j * h p j ∧
    0 ≤ repaired p j ∧ repaired p j < 1 := by
  unfold Window at hw
  have he : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 := by omega
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checked (test3.1 ⟨j,by omega⟩) (by norm_num)
  · exact checked (test4.1 ⟨j,by omega⟩) (by norm_num)
  · exact checked (test5.1 ⟨j,by omega⟩) (by norm_num)
  · exact checked (test6.1 ⟨j,by omega⟩) (by norm_num)
  · exact checked (test7.1 ⟨j,by omega⟩) (by norm_num)
  · exact checked (test8.1 ⟨j,by omega⟩) (by norm_num)
  exact checked (test9.1 ⟨j,by omega⟩) (by norm_num)

end
end Grinshpan.Scalar
