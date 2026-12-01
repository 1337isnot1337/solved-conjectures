import Conjectures.NemethSeberryShuRookInclusionExclusion

/-! The pairing contribution to a labeled rook coefficient. -/

open Classical
open scoped BigOperators

namespace NemethSeberryShu

noncomputable section

/-- The permutations whose cycle partitions consist entirely of pairs. -/
def RookPairing (η : Type*) := {σ : Equiv.Perm η // Function.Involutive σ ∧ ∀ i, σ i ≠ i}

instance {η : Type*} [Fintype η] : Fintype (RookPairing η) :=
  inferInstanceAs (Fintype (Subtype _))

/-- The contribution from two fixed-point-free involutions in degree `m`. -/
def pairingRookCoefficient {α : Type*} [Fintype α] [DecidableEq α]
    (B : Matrix α α ℝ) (m : ℕ) : ℝ :=
  (∑ σ : RookPairing (Fin m), ∑ τ : RookPairing (Fin m), rookContraction B σ.1 τ.1) /
    (m.factorial : ℝ)

end

end NemethSeberryShu
