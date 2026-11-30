import Definitions.Def_Prove2MeWeightedComplement

open Prove2MeWeightedComplement

open scoped BigOperators

theorem Prove2MeWeightedComplement.weighted_sharp_bound (n : ℕ) (hn : 5 ≤ n) (w : Fin n → Fin n → ℝ)
    (hsymm : ∀ i j, w i j = w j i) (hdiag : ∀ i, w i i = 0)
    (hw : ∀ i j, 0 ≤ w i j ∧ w i j ≤ 1) :
    let x := algebraicConnectivity w
    let y := algebraicConnectivity (complement w)
    let bound := x+y-2*x*y/(n : ℝ)
    1 ≤ bound ∧ (x < 1 → y < 1 → (bound = 1 ↔ SpectrallyExtreme w)) := by sorry
