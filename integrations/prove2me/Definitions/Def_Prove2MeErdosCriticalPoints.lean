import Mathlib

namespace Prove2MeErdosCriticalPoints

def IsUniformRadius (R : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ 1) →
    ∃ P : Polynomial ℂ, P.natDegree = n + 1 ∧
      (∀ w : ℂ, P.IsRoot w → ‖w‖ ≤ R) ∧
      ∀ i, P.derivative.eval (z i) = 0

end Prove2MeErdosCriticalPoints
