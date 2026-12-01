import Definitions.Def_Prove2MeBraunBrueggeMatching

open Prove2MeBraunBrueggeMatching

open scoped BigOperators

theorem Prove2MeBraunBrueggeMatching.sharp_matching_bound {V : Type*} [Fintype V] (G : SimpleGraph V) (_hG : G.Connected)
    (_hn : 3 ≤ Fintype.card V) :
    let n := Fintype.card V
    let m := matchingNumber G
    let bound := 2^(n-m)+2^m-2
    bound ≤ facetCount G ∧ (bound = facetCount G ↔
      Nonempty (G ≃g completeBipartiteGraph (Fin m) (Fin (n-m)))) := by sorry
