import SuffixLoss

/-!
# Conditional loss from a short initial set

A failed extension by a gap of g costs at least one witness for each
of min (g+1) (m-g) points. For m ≥ 3g+2, we can obtain g+1 such
witnesses inside 2g+2 points and still charge the remaining points.
-/

namespace Stars.Smaller

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Loss forced when no (m-g)-subset of a safe m-set is safe at the
next threshold. Both parameters are in logarithmic units. -/
def rate (m g : ℕ) (δ β : R) : R :=
  if 3 * g + 2 ≤ m then
    ((g : R) + 1) * β + ((m : R) - 2 * g - 2) * min δ ((β - δ) / g)
  else
    (↑(min (g + 1) (m - g)) : R) * β

end Stars.Smaller
