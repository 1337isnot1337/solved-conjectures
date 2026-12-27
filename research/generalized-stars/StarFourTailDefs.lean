import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union

/-! # The two union-closed families in a four-position tail -/

namespace Stars.FourTail
open Finset

variable {V : Type*} [DecidableEq V]

structure System (F G : Finset V → Prop) : Prop where
  inc : ∀ {S}, F S → G S
  fc : ∀ {S T}, F S → F T → F (S ∪ T)
  gc : ∀ {S T}, G S → G T → G (S ∪ T)
  hitF : ∀ S : Finset V, S.card = 4 → ∃ T ⊆ S, T.Nonempty ∧ F T
  hitG : ∀ S : Finset V, S.card = 3 → ∃ T ⊆ S, T.Nonempty ∧ G T
  five : ∀ S : Finset V, S.card = 5 → ∃ T ⊆ S, T.card = 3 ∧ G T
  avoid : ∀ {S T : Finset V}, F S → S.card = 4 → G T → T.card = 3 → T ⊆ S → False

/-- A nontrivial component of the graph of F-pairs. -/
structure Block (F : Finset V → Prop) (P : Finset V) : Prop where
  lo : 2 ≤ P.card
  hi : P.card ≤ 3
  full : F P
  edge : ∀ x ∈ P, ∃ y ∈ P, x ≠ y ∧ F {x,y}
  closed : ∀ {x y}, x ∈ P → F {x,y} → y ∈ P

def Isolated (F : Finset V → Prop) (x : V) : Prop :=
  ∀ y, x ≠ y → ¬ F {x,y}

def Covered (F G : Finset V → Prop) : Prop :=
  ∀ T : Finset V, T.card = 3 → G T → ∃ S ⊆ T, S.Nonempty ∧ F S

def NoPairs (G : Finset V → Prop) (x y z : V) : Prop :=
  ¬ G {x,y} ∧ ¬ G {x,z} ∧ ¬ G {y,z}

/-- Two of the points have their own F-triple, and the G-sets on
the three points leave a short sequence of support bounds. -/
structure Transversal (F G : Finset V → Prop) (x y z : V) : Prop where
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z
  miss : ¬ F {x,y,z}
  tx : ∃ X : Finset V, X.card = 3 ∧ F X ∧ x ∈ X ∧ y ∉ X ∧ z ∉ X
  ty : ∃ Y : Finset V, Y.card = 3 ∧ F Y ∧ y ∈ Y ∧ x ∉ Y ∧ z ∉ Y
  alt : (NoPairs G x y z ∧ ¬ G {x} ∧ ¬ G {y} ∧ ¬ G {z}) ∨
    (¬ G {x,y,z} ∧ (NoPairs G x y z ∨ (¬ G {x,y} ∧ ¬ G {x} ∧ ¬ G {y})))

end Stars.FourTail
