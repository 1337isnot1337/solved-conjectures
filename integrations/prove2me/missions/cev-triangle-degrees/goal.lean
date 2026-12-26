import Definitions.Def_Prove2MeTriangleDegrees

open Prove2MeTriangleDegrees

theorem Prove2MeTriangleDegrees.sharp_triangle_degrees (n m : ℕ)
    (hlo : n ^ 2 < 4 * m) (hhi : m ≤ Nat.choose n 2) :
    let μ : ℝ := 2 * (m : ℝ) / (n : ℝ) ^ 2
    let B : ℝ := 2 * Real.sqrt μ - 1
    let C : ℝ :=
      if μ ≤ 5 / 8 then (2 - Real.sqrt (4 - 6 * μ)) / 3 else Real.sqrt (2 * μ - 1)
    let D₁ := ⌈(n : ℝ) * μ⌉₊
    let D₂ := ⌈(n : ℝ) * B⌉₊
    let D₃ := ⌈(n : ℝ) * C⌉₊
    (∀ G : SimpleGraph (Fin n), G.edgeSet.ncard = m →
      ∃ d₁ d₂ d₃ : ℕ, HasTriangleDegrees G d₁ d₂ d₃ ∧ D₁ ≤ d₁ ∧ D₂ ≤ d₂ ∧ D₃ ≤ d₃) ∧
    (∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = m ∧
      ∀ d₁ d₂ d₃ : ℕ, HasTriangleDegrees G d₁ d₂ d₃ → d₁ ≤ D₁) ∧
    (∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = m ∧
      ∀ d₁ d₂ d₃ : ℕ, HasTriangleDegrees G d₁ d₂ d₃ → d₂ ≤ D₂) ∧
    (∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = m ∧
      ∀ d₁ d₂ d₃ : ℕ, HasTriangleDegrees G d₁ d₂ d₃ → d₃ ≤ D₃) := by sorry
