import Definitions.Def_Prove2MeGraffiti318

open Prove2MeGraffiti318

open scoped BigOperators

theorem Prove2MeGraffiti318.conjecture_318 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (_hconnected : G.Connected) (_horder : 2 ≤ Fintype.card V)
    (_hbound : ∃ v : V, missingEdgeCount G ≤ evenDistanceCount G v) :
    (∀ D : Finset V, TotalDominates G D →
      ∃ a b : V, a ∈ D ∧ b ∈ D ∧ G.Adj a b ∧ TotalDominates G {a,b}) ∧
    (∀ D : Finset V, MinimalTotalDominates G D → D.card = 2) ∧
    sInf {n : ℕ | ∃ D : Finset V, TotalDominates G D ∧ D.card = n} = 2 := by sorry
