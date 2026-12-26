import Definitions.Def_Prove2MeTriangleDegrees

open Prove2MeTriangleDegrees

theorem Prove2MeTriangleDegrees.feasible_triples_iff (a b c : ℝ)
    (hc : 0 ≤ c) (hcb : c ≤ b) (hba : b ≤ a) :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.edgeSet.ncard = n ^ 2 / 4 + 1 →
      ∃ d₁ d₂ d₃ : ℕ, HasTriangleDegrees G d₁ d₂ d₃ ∧
        a * (n : ℝ) < (d₁ : ℝ) ∧ b * (n : ℝ) < (d₂ : ℝ) ∧ c * (n : ℝ) < (d₃ : ℝ)) ↔
    a ≤ 1 / 2 ∧ b ≤ Real.sqrt 2 - 1 ∧ c ≤ 1 / 3 := by sorry
