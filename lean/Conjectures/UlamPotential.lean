import Conjectures.UlamDefs

namespace Ulam
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} {n k m r : ℕ}

def need (m M F : ℝ) := (m/F) * max ((m/M)^(1/6:ℝ)) (((m/M)^(1/6:ℝ))⁻¹)

def credit (m M F : ℝ) := F * ((m/M)^(1/6:ℝ) / (1+(m/M)^(1/6:ℝ)))

def rate (k : ℕ) (n : ℝ) : ℝ :=
  if k = 2 then n^(4/3:ℝ) / (Real.log n)^(2/3:ℝ)
  else if k = 3 then n^(3/2:ℝ)
  else (n^2 / Real.log n)^((3*((k:ℝ)-1))/(3*k-1))

end
end Ulam
