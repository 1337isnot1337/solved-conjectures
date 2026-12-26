import Definitions.Def_Prove2MeErdosLemniscate

open Prove2MeErdosLemniscate

theorem Prove2MeErdosLemniscate.weighted_area_maximum (n : ℕ) (hn : 2 ≤ n) :
    let Q : ℝ → Polynomial ℂ := fun t => Polynomial.X ^ n + Polynomial.C (t : ℂ)
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ Admissible n (Q a) ∧ HasIntegrableWeight (Q a) ∧
      (∀ t : ℝ, 0 ≤ t → t ≠ a → weightedArea (Q t) < weightedArea (Q a)) ∧
      ∀ P : Polynomial ℂ, P.Monic → P.natDegree = n →
        HasIntegrableWeight P ∧ weightedArea P ≤ weightedArea (Q a) ∧
        (weightedArea P = weightedArea (Q a) → IsConnected (lemniscate P)) ∧
        (weightedArea P = weightedArea (Q a) ↔
          ∃ c b : ℂ, ‖b‖ = a ∧ P = (Polynomial.X - Polynomial.C c) ^ n + Polynomial.C b) := by sorry
