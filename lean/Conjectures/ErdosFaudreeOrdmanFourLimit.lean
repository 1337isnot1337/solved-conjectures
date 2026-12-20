import Conjectures.ErdosFaudreeOrdmanThreeLimit
import Conjectures.ErdosFaudreeOrdmanFourStar
import Conjectures.ErdosFaudreeOrdmanFourSquareFinish
import Conjectures.ErdosFaudreeOrdmanFourAlternative

/-! Four covers have the claimed upper bound. Only five remain. -/

namespace ErdosFaudreeOrdmanCliqueRatio
open Finset Filter ErdosFaudreeOrdmanRectangle
noncomputable section

theorem objective_four : Objective 4 := by
  intro x hx Y h
  obtain ⟨y,s,le⟩ := h.stationary hx.1 hx.2
  have hi : bilinear y Y y ≤ 1/7 := by
    by_contra! bad
    rcases Four.alternative h s.nn s.one bad with a|a
    · exact bad.not_ge (Four.star h s a.1 a.2)
    exact bad.not_ge (Four.Cycle.square h s a)
  norm_num
  linarith only [le,hi]

theorem upper_four : FixedUpper 4 := of_objective (by decide) objective_four

theorem only_five : Tendsto R atTop (nhds (1/56)) ↔ FixedUpper 5 := by
  rw [two_remaining]
  exact and_iff_right upper_four

end
end ErdosFaudreeOrdmanCliqueRatio
