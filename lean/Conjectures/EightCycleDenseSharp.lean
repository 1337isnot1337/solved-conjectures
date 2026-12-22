import Conjectures.EightCycleDenseOrder
import Conjectures.EightCycleGuarantee

/-! Matching estimates through the positive endpoint. -/

namespace EightCycle
open Finset Filter
open scoped Classical
noncomputable section

theorem dense_order {β : ℝ} (hb : 0 < β) (ht : β ≤ 1/3) :
    SharpOrder β (2-2*β) := by
  obtain ⟨a,pa,N,low⟩ := ordinary_positive ht
  refine ⟨a,256,pa,by norm_num,?_⟩
  filter_upwards [dense_upper hb (by linarith),eventually_ge_atTop N] with n hi hn
  refine ⟨?_,hi⟩
  intro X _ G size edges
  subst n
  obtain ⟨H,hH,ho,_,h⟩ := low X G hn edges
  exact ⟨H,hH,ho,h⟩

end
end EightCycle
