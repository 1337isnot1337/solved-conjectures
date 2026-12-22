import Conjectures.ErdosFaudreeOrdmanSixLimit
import Conjectures.ErdosFaudreeOrdmanThreeLocal

/-! The three-label bound leaves exactly four and five covers. -/

namespace ErdosFaudreeOrdmanCliqueRatio
open Finset Filter ErdosFaudreeOrdmanRectangle
noncomputable section

theorem objective_three : Objective 3 := by
  intro x h Y d
  exact (Three.three_bound d h.1 h.2).trans (by norm_num)

theorem upper_three : FixedUpper 3 := of_objective (by decide) objective_three

theorem two_remaining :
    Tendsto R atTop (nhds (1/56)) ↔ FixedUpper 4 ∧ FixedUpper 5 := by
  rw [three_remaining]
  constructor
  · exact fun h => ⟨h 4 (by decide),h 5 (by decide)⟩
  rintro ⟨h4,h5⟩ q h
  rw [mem_Icc] at h
  rcases (show q = 3 ∨ q = 4 ∨ q = 5 by omega) with rfl|rfl|rfl
  · exact upper_three
  · exact h4
  exact h5

end
end ErdosFaudreeOrdmanCliqueRatio
