module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/Factory.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66DigitsPeriodic
public import Conjectures.Erdos66RemoteHashScale

/-! The finite proposition, before the independent choice of any stage.
    The threshold and the constant are uniform in all supplied sets. -/

@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Classical
namespace Erdos66.Digit
open Remote

def FiniteInput : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1/2 → ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ q : ℕ in atTop,
    ∀ S : Finset (Finset ℕ), (S.card : ℝ) ≤ (log q)^5 →
      (∀ P ∈ S, P ⊆ range q) →
    ∃ A : Tile q, A.Good δ C ∧
      (∀ P ∈ S, CyclicBound q P A.D (C*(log q)^3*(1 + (P.card:ℝ)/√(q:ℝ)))) ∧
      ∀ P ∈ S, ∀ u : Fin q, CyclicBound q P (A.D.filter fun x ↦ A.τ x = u)
        (20*(log (log q))^2 + 20*((P.card:ℝ)/√(q:ℝ)/(hashSize q:ℝ)))

end Erdos66.Digit
