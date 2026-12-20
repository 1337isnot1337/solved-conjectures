import Conjectures.ErdosFaudreeOrdmanPrinciple
import Conjectures.ErdosFaudreeOrdmanTwoDual

/-! Remove the two-cover case. This uses only the weaker constant
needed for the overall limit, without asserting the sharper limit
for the two-periphery family. -/

namespace ErdosFaudreeOrdmanCliqueRatio
open Finset Filter ErdosFaudreeOrdmanRectangle
noncomputable section

theorem objective_two : Objective 2 := by
  intro x h Y d
  exact (Two.two_bound x h.1 h.2 Y d).trans (by norm_num)

theorem upper_two : FixedUpper 2 := of_objective (by decide) objective_two

theorem six_remaining : Tendsto R atTop (nhds (1/56)) ↔ ∀ q ∈ Icc 3 8, FixedUpper q := by
  rw [seven_remaining]
  constructor
  · intro all q h
    exact all q (mem_Icc.mpr ⟨(show 2 ≤ 3 by decide).trans (mem_Icc.mp h).1,(mem_Icc.mp h).2⟩)
  intro cases q h
  rw [mem_Icc] at h
  by_cases eq : q = 2
  · subst q; exact upper_two
  exact cases q (mem_Icc.mpr ⟨by omega,h.2⟩)

end
end ErdosFaudreeOrdmanCliqueRatio
