import Definitions.Def_Prove2MeButterflyCut

open scoped Classical

open Prove2MeButterflyCut

theorem Prove2MeButterflyCut.sharp_cut_bound {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (ha : A.Nonempty) (hi : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (D y : ℝ) (hy : coefficient y)
    (hD : D = (∑ x ∈ A, deg G x) / A.card) (hlarge : 1 / 2 ≤ D)
    (hcut : ∀ x ∉ A, ∀ z ∉ A, G.Adj x z → deg G x + deg G z ≤ y - D) :
    4 * G.edgeFinset.card ≤ n ^ 2 := by sorry
