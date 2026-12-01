import Definitions.Def_Prove2MeBraunBrueggeMinimum

open Prove2MeBraunBrueggeMinimum

open scoped BigOperators

theorem Prove2MeBraunBrueggeMinimum.minimum_and_equality {V : Type*} [Fintype V] (G : SimpleGraph V) (_hG : G.Connected)
    (_hn : 2 ≤ Fintype.card V) :
    let n := Fintype.card V
    minimum n ≤ facetCount G ∧
      (minimum n = facetCount G ↔
        Nonempty (G ≃g completeBipartiteGraph (Fin (n/2)) (Fin ((n+1)/2)))) := by sorry
