import Conjectures.ErdosFaudreeOrdmanFiveOuter
import Conjectures.ErdosFaudreeOrdmanFiveHighCover
import Conjectures.ErdosFaudreeOrdmanFiveMixedEstimates

/-! The five-label dual bound, allowing all masks and zero masses. -/

namespace ErdosFaudreeOrdmanRectangle.Five
open Finset Lift

theorem bound {Y : Face → Face → ℝ} {x : Face → ℝ}
    (h : Dual (masks 5) Y) (hx : ∀ i, 0 ≤ x i) (sx : ∑ i, x i = 1) :
    bilinear x Y x / 2 ≤ 5/56 :=
  from_tests h hx sx High.checked Mixed.estimates

end ErdosFaudreeOrdmanRectangle.Five
