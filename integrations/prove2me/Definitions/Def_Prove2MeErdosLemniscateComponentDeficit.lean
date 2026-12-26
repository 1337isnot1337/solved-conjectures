import Mathlib

namespace Prove2MeErdosLemniscateComponentDeficit

def twoOvals : Set ℂ :=
  {w : ℂ | ‖w ^ 2 - 100‖ = 1}

noncomputable def feketeDiameter (K : Set ℂ) (m : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ x : Fin m → ℂ, (∀ i, x i ∈ K) ∧
    r = Real.rpow (∏ i : Fin m, ∏ j : Fin m, if i < j then ‖x i - x j‖ else 1)
      (2 / ((m : ℝ) * ((m : ℝ) - 1)))}

abbrev ClosedComponents {n : ℕ} (z : Fin n → ℂ) : Type :=
  ConnectedComponents {w : ℂ // ‖∏ i : Fin n, (w - z i)‖ ≤ 1}

end Prove2MeErdosLemniscateComponentDeficit
