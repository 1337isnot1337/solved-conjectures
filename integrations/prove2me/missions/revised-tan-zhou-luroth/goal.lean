import Definitions.Def_Prove2MeRevisedTanZhou

open Prove2MeRevisedTanZhou

open scoped BigOperators

theorem Prove2MeRevisedTanZhou.complete_dimension (ψ : ℕ → ℝ) (_hψ : ∀ q, ψ q ∈ Set.Ioc (0:ℝ) 1) (_hmono : Antitone ψ) :
    dimH (approximatedSet ψ) = (1+lowerOrder ψ)⁻¹ := by sorry
