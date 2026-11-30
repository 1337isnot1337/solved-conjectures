import Mathlib

namespace Prove2MeStrictConvexColoring

abbrev Point := Fin 5 → ℝ

def StrictNorm (N : Point → ℝ) : Prop :=
  (∀ x, 0 ≤ N x) ∧ (∀ x, N x = 0 ↔ x = 0) ∧
  (∀ (a : ℝ) x, N (a • x) = |a| * N x) ∧
  (∀ x y, N (x+y) ≤ N x + N y) ∧
  (∀ x y, x ≠ y → N x = 1 → N y = 1 → N ((1/2 : ℝ) • (x+y)) < 1)

end Prove2MeStrictConvexColoring
