import Conjectures.UlamOddDefs

namespace Ulam.Odd.Low
open Real

noncomputable def petals (d n : ℕ) : ℕ := ⌈(log n)^(2*d+8)⌉₊

end Ulam.Odd.Low
