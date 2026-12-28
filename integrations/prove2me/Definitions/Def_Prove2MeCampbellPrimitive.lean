import Mathlib

namespace Prove2MeCampbellPrimitive

open MeasureTheory Filter

noncomputable section

def halfPlane : Set ℂ := {z | z.re < 1}

def primitive (z : ℂ) : ℂ :=
  (1-z) ^ (-(1 : ℂ)/20) - (1-z) ^ (-(1 : ℂ)/20 - Complex.I/2)

end

end Prove2MeCampbellPrimitive
