import Definitions.Def_Prove2MeErdosPurdyAbelianDesign

open Prove2MeErdosPurdyAbelianDesign

open scoped BigOperators

theorem Prove2MeErdosPurdyAbelianDesign.abelian_multiplicity {V Γ : Type*} [Fintype V] [DecidableEq V] [CommGroup Γ] [MulAction Γ V]
    (B : Finset (Finset V)) (hV : 3 ≤ Fintype.card V) (hB : Design B)
    (hTrans : ∀ u v : V, ∃ g : Γ, g • u=v)
    (hAuto : ∀ g : Γ, ∀ T ∈ B, T.image (fun x => g • x) ∈ B) :
    ∃ k : ℕ, Fintype.card V ≤ (B.filter (fun T => T.card=k)).card := by sorry
