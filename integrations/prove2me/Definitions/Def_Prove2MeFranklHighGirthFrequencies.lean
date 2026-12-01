import Mathlib

namespace Prove2MeFranklHighGirthFrequencies

def Generated {V : Type*} [DecidableEq V] (F : Finset (Finset V)) : Finset (Finset V) :=
  F.powerset.image (fun T => T.biUnion id)

def frequency {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (x : V) : ℕ :=
  ((Generated F).filter (fun T => x ∈ T)).card

def ThreeRegular {V : Type*} [DecidableEq V] (F : Finset (Finset V)) : Prop :=
  ∀ x, (F.filter (fun B => x ∈ B)).card=3

abbrev Vertex {V : Type*} [DecidableEq V] (F : Finset (Finset V)) :=
  V ⊕ {B : Finset V // B ∈ F}

def Incident {V : Type*} [DecidableEq V] {F : Finset (Finset V)} (u v : Vertex F) : Prop :=
  match u,v with
  | .inl x,.inr b => x ∈ b.val
  | .inr b,.inl x => x ∈ b.val
  | _,_ => False

def GirthAtLeast {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (g : ℕ) : Prop :=
  ∀ k : ℕ, 3 ≤ k → k < g → ¬ ∃ p : Fin k ↪ Vertex F,
    ∀ i j : Fin k, j.val=(i.val+1)%k → Incident (p i) (p j)

end Prove2MeFranklHighGirthFrequencies
