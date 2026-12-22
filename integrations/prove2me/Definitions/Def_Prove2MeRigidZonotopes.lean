import Mathlib

namespace Prove2MeRigidZonotopes

abbrev Vec (d : ℕ) := Fin d → ℝ

def cosimple {d n : ℕ} (U : Fin n → Vec d) : Prop :=
  (∀ i j, ∃ z : ℤ, U i j = (z : ℝ)) ∧
  (∀ i, U i ≠ 0) ∧ (∀ i j, i ≠ j → ∀ c : ℝ, U i ≠ c • U j) ∧
  Submodule.span ℝ (Set.range U) = ⊤ ∧
  ∃ a : Fin n → ℝ, (∀ i, a i ≠ 0) ∧ Function.Injective (fun i => |a i|) ∧
    ∑ i, a i • U i = 0

def zone {d n : ℕ} (U : Fin n → Vec d) : Set (Vec d) :=
  {x | ∃ a : Fin n → ℝ, (∀ i, a i ∈ Set.Icc 0 1) ∧ ∑ i, a i • U i = x}

end Prove2MeRigidZonotopes
