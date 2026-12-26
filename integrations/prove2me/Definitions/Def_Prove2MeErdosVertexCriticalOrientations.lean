import Mathlib

namespace Prove2MeErdosVertexCriticalOrientations

def Orientation {V : Type*} (G : SimpleGraph V) (D : V → V → Prop) : Prop :=
  ∀ u v, (G.Adj u v ↔ D u v ∨ D v u) ∧ ¬ (D u v ∧ D v u)

def Dicolorable {V : Type*} (D : V → V → Prop) (q : ℕ) : Prop :=
  ∃ c : V → Fin q, ∀ v : V,
    ¬ Relation.TransGen (fun x y => D x y ∧ c x = c y) v v

def HasDichromaticNumber {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  IsLeast {q : ℕ | ∀ D : V → V → Prop, Orientation G D → Dicolorable D q} k

def VertexCritical {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  HasDichromaticNumber G k ∧
  ∀ v : V, ∃ q : ℕ, q < k ∧ HasDichromaticNumber (G.induce {w : V | w ≠ v}) q

def deletionCounts (e k : ℕ) : Set ℕ :=
  {r : ℕ | ∃ (n : ℕ) (G J : SimpleGraph (Fin n)),
    G.edgeSet.ncard = e ∧ VertexCritical G k ∧
    J ≤ G ∧ HasDichromaticNumber J k ∧ J.edgeSet.ncard + r = e}

end Prove2MeErdosVertexCriticalOrientations
