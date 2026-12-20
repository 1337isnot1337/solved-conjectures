import Conjectures.ErdosFaudreeOrdmanFourTypes
import Conjectures.ErdosFaudreeOrdmanPackGram
import Conjectures.ErdosFaudreeOrdmanAllocationEnd

/-! Inner product lower bounds in units of one hundred-thousandth.
The two systems differ only on types of size three. -/

namespace ErdosFaudreeOrdmanRectangle.Four
open Finset Lift
noncomputable section

open Packing Allocation

abbrev StarAxis := Axis 4 ⊕ Axis 4

def starGram (s : Bool) : ℕ → ℕ → ℕ → ℕ
  | 1, 2, 1 => 51627
  | 1, 3, 1 => if s then 51350 else 53100
  | 1, 4, 1 => 50000
  | 2, 2, 1 => 50000
  | 2, 3, 1 => if s then 52014 else 49317
  | 2, 3, 2 => 64000
  | 2, 4, 2 => 51627
  | 3, 3, 2 => 64000
  | 3, 4, 3 => 77000
  | _, _, _ => 0

end
end ErdosFaudreeOrdmanRectangle.Four
