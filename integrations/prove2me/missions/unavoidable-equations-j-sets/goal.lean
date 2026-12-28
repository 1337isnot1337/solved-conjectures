import Definitions.Def_Prove2MeUnavoidableJ

open Prove2MeUnavoidableJ

theorem Prove2MeUnavoidableJ.bounded_degree_criterion (s : ℕ) (hs : 1 ≤ s) (R : MvPolynomial (Fin s) ℤ)
    (d : ℕ) (hd : 1 ≤ d) :
    (∀ A : Set ℕ, A ⊆ Set.Ioi 0 → Tests d A → Solves R A) ↔ Curve R d := by sorry
