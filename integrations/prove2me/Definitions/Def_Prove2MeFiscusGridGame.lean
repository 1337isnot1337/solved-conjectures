import Mathlib

namespace Prove2MeFiscusGridGame

abbrev Vertex := Fin 2 × Fin 7

def Adj (u v : Vertex) : Prop :=
  (u.1=v.1 ∧ Nat.dist u.2.val v.2.val=1) ∨ (u.1≠v.1 ∧ u.2=v.2)

def Dominates (S : Finset Vertex) : Prop :=
  ∀ v, v ∈ S ∨ ∃ w ∈ S, Adj v w

def Wins : ℕ → Finset Vertex → Prop
  | 0, _ => False
  | k+1, S => ¬ Dominates S ∧
      ∃ v : Vertex, v ∉ S ∧ (Dominates (insert v S) ∨ ¬ Wins k (insert v S))

def OpeningWins (v : Vertex) : Prop :=
  Dominates {v} ∨ ¬ Wins 13 {v}

end Prove2MeFiscusGridGame
