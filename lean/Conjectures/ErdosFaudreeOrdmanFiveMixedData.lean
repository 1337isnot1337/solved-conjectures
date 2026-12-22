import Conjectures.ErdosFaudreeOrdmanFiveWeights

/-! Scalar inequalities needed when a high and a low score meet at
a center of size three. The common positive denominator is cleared
from both estimates. -/

namespace ErdosFaudreeOrdmanRectangle.Five.Mixed
noncomputable section

def minimum (q : ℝ) := max (2*q-1) (q-1/3)

def product (q h : ℝ) := min h (2*q) * max (minimum q) (4*q-1-h)

def gap (k : Kind) (q h : ℝ) := Real.sqrt (product q h) - k.high q

def error (k : Kind) : ℝ := if k = .triple then 150/1000 else 265/1000

def scale (q h : ℝ) := (153/100)^2 * h / (4*q)

def maximum (u w : ℝ) :=
  if 42/1000 ≤ 4*u*w then 42/1000 * u else (42/1000 + 4*u*w)^2 / (16*w)

def Estimates : Prop :=
  ∀ (k : Kind) (q h : ℝ), (k = .cross ∨ k = .triple) →
    501/1000 ≤ q → q ≤ 1 → 1/6 ≤ h → minimum q ≤ h → h ≤ 2 →
    0 < gap k q h ∧
    k.high q * (42/1000)^2 * min (2*(1-q)) ((1-2*q+h)/2) ≤
      error k ^ 2 * gap k q h * h * (3/10 - (42/1000)^2) ∧
    k.high q * min (maximum (1-q) (scale q h))
        (maximum ((1-2*q+h)/2) (4*scale q h)) ≤
      error k ^ 2 * gap k q h * (h - 42/1000 * (501/1000))

end
end ErdosFaudreeOrdmanRectangle.Five.Mixed
