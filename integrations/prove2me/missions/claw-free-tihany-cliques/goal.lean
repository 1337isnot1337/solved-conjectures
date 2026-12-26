import Definitions.Def_Prove2MeClawFree

open Prove2MeClawFree

theorem Prove2MeClawFree.tihany_cliques {V : Type*} [Finite V] (G : SimpleGraph V)
    (hG : IsClawFree G) (hω : G.cliqueNum < G.chromaticNumber.toNat)
    (r : ℕ) (hr : 2 ≤ r) (hrω : r ≤ G.cliqueNum) :
    ∃ Q : Finset V, G.IsNClique r Q ∧
      G.chromaticNumber.toNat - r + 1 ≤
        (G.induce ((Q : Set V)ᶜ)).chromaticNumber.toNat := by sorry
