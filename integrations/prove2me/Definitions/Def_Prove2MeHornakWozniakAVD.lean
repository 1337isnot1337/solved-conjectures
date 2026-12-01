import Mathlib

namespace Prove2MeHornakWozniakAVD

def order {q : ℕ} (a : Fin q → ℕ) : ℕ := 1+(∑ j, (a j-1))

def armResid {q : ℕ} (a : Fin q → ℕ) (i : ℕ) (j : Fin q) : ℕ := (a j-1)%i
def armQuot {q : ℕ} (a : Fin q → ℕ) (i : ℕ) (j : Fin q) : ℕ := (a j-1)/i
def totalResid {q : ℕ} (a : Fin q → ℕ) (i : ℕ) : ℕ := (order a-1)%i+1
def carry {q : ℕ} (a : Fin q → ℕ) (i : ℕ) : ℕ := (∑ j, armResid a i j)/i

def Counts {q : ℕ} (a : Fin q → ℕ) (i f g : ℕ) : Prop :=
  1 ≤ g ∧ f*i+g*(i+1)=order a

def tests {q : ℕ} (a : Fin q → ℕ) (i : ℕ) : Prop :=
  (∃! γ : ℕ, γ ≤ 1 ∧ (∑ j, armResid a i j)=totalResid a i-1+γ*i) ∧
  (carry a i=1 → ∃ j, totalResid a i ≤ armResid a i j) ∧
  ((carry a i=0 ∧ ∃ f g, Counts a i f g ∧ g ≤ i) →
    ∃ j, armResid a i j ≤ armQuot a (i+1) j) ∧
  ((carry a i=1 ∧ ∃ f g, Counts a i f g ∧ g ≤ i) →
    totalResid a i-1 ≤ (∑ j, min (armQuot a (i+1) j) (armResid a i j))) ∧
  ((carry a (i+1)=1 ∧ ∃ f g, Counts a i f g ∧ f ≤ i) →
    ∃ j, totalResid a (i+1) ≤ armResid a (i+1) j ∧
      i+1 ≤ armQuot a i j+armResid a (i+1) j)

def Admissible {q : ℕ} (a : Fin q → ℕ) (bound : ℕ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ bound → tests a i

abbrev Vertex {q : ℕ} (a : Fin q → ℕ) := Option (Σ i : Fin q, Fin (a i-1))

def Outward {q : ℕ} {a : Fin q → ℕ} (u v : Vertex a) : Prop :=
  match u,v with
  | none, some y => y.2.val=0
  | some x, some y => x.1=y.1 ∧ y.2.val=x.2.val+1
  | _,_ => False

def tree {q : ℕ} (a : Fin q → ℕ) : SimpleGraph (Vertex a) where
  Adj u v := u ≠ v ∧ (Outward u v ∨ Outward v u)
  symm := ⟨by intro u v h; simpa only [ne_comm,or_comm] using h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def AVD {q : ℕ} (a : Fin q → ℕ) : Prop :=
  ∀ t : List ℕ, t.sum=order a → (∀ x ∈ t, 0 < x) →
    ∃ P : Finset (Finset (Vertex a)),
      (∀ v, ∃! B : Finset (Vertex a), B ∈ P ∧ v ∈ B) ∧
      (∀ B ∈ P, B.Nonempty ∧ ((tree a).induce (B : Set (Vertex a))).Connected) ∧
      P.val.map Finset.card=(t : Multiset ℕ)

end Prove2MeHornakWozniakAVD
