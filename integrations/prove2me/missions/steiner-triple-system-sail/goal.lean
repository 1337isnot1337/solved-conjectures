import Definitions.Def_Prove2MeSteinerSailSupersaturation

open Prove2MeSteinerSailSupersaturation

open scoped BigOperators

theorem Prove2MeSteinerSailSupersaturation.monochromatic_sail_bound (n : ℕ) (hn : 1 < n) (blocks : Finset (Finset (Fin n)))
    (h : SteinerSystem blocks) (color : Finset (Fin n) → Bool) :
    let N : ℤ := n
    (294*N-288) * (sailCount blocks color : ℤ) ≥ N*(N-1)*(N*(N-3)-81*(N-1)) := by sorry
