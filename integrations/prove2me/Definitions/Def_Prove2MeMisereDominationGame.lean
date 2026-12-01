import Mathlib

namespace Prove2MeMisereDominationGame

def pathEdge (n : ℕ) (u v : Fin n) : Prop :=
  u.val+1=v.val ∨ v.val+1=u.val

def cycleEdge (n : ℕ) (u v : Fin n) : Prop :=
  pathEdge n u v ∨ (u.val+1=n ∧ v.val=0) ∨ (v.val+1=n ∧ u.val=0)

def nextDominated {V : Type*} (E : V → V → Prop) (S : Set V) (v : V) : Set V :=
  S ∪ {u | u=v ∨ E v u}

def wins {V : Type*} (fuel : ℕ) (E : V → V → Prop) (S : Set V) : Prop :=
  match fuel with
  | 0 => True
  | k+1 => S=Set.univ ∨ ∃ v, S ⊂ nextDominated E S v ∧ ¬ wins k E (nextDominated E S v)

end Prove2MeMisereDominationGame
