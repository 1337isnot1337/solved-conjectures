import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Conjectures.ABSSSize

/-! The initial state and the uniform grouped statement used in the all-orders deduction. -/

namespace ABSS
open Finset
open scoped Classical
noncomputable section

open Filter Real

def Board.initialState {V : Type} [Fintype V] [DecidableEq V] (G : Board V) : State G :=
  ⟨univ,univ,fun _ => 1⟩

def Nibble : Prop :=
  ∀ᶠ d : ℝ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Board V) (B : ℝ),
    d^(1.45:ℝ) ≤ B → B ≤ d^6 →
    Shape G B d (2*(((10:ℝ)^12)⁻¹*log d/d)*B) → G.initialState.solved

end
end ABSS
