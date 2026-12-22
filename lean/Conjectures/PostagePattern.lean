import Conjectures.PostageTensor

namespace Postage.Joint
open Finset
noncomputable section

variable {h n m k q Q R : ℕ} {T X Y Z : Type} [Fintype T] [DecidableEq T]
  [Fintype X] [Fintype Y] [Fintype Z] {s : Finset (Finset T)} {a b : Finset T}
  {A : Code h T X} {B : Code h T Y}

/-- Outside label groups in a possible second common bucket. -/
structure Pattern (h : ℕ) (s : Finset (Finset T)) : Prop where
  many : 2 ≤ s.card
  disjoint : (s : Set (Finset T)).PairwiseDisjoint id
  present : ∀ a ∈ s, a.Nonempty
  small : ∀ a ∈ s, a.card < h
  size : (∑ a ∈ s, a.card) = h*(s.card-1)

def pool (s : Finset (Finset T)) := s.biUnion id

abbrev Place (s : Finset (Finset T)) := ↥(pool s)
abbrev Words (s : Finset (Finset T)) (X : Type) := Place s → X

omit [Fintype T] in
theorem member {v : T} (ha : a ∈ s) (hv : v ∈ a) : v ∈ pool s :=
  mem_biUnion.mpr ⟨a,ha,hv⟩

omit [Fintype T] in
theorem Pattern.unique (hp : Pattern h s) {v : T} (ha : a ∈ s) (hb : b ∈ s)
    (hva : v ∈ a) (hvb : v ∈ b) : a = b := by
  by_contra h
  exact disjoint_left.mp (hp.disjoint ha hb h) hva hvb

omit [Fintype T] in
theorem Pattern.card (hp : Pattern h s) : Fintype.card (Place s) = h*(s.card-1) := by
  rw [Fintype.card_coe,pool,card_biUnion hp.disjoint]
  exact hp.size

omit [Fintype T] in
theorem Pattern.some (hp : Pattern h s) : (pool s).Nonempty := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < s.card by have := hp.many;omega)
  obtain ⟨v,hv⟩ := hp.present _ ha
  exact ⟨v,member ha hv⟩

def term (A : Code h T X) (x : Words s X) (v : T) :=
  if hv : v ∈ pool s then A.mark v (x ⟨v,hv⟩) else 0

def score (A : Code h T X) (x : Words s X) (a : Finset T) := ∑ v ∈ a, term A x v

def Represents (s : Finset (Finset T)) (A : Code h T X) (L : Finset (Words s X)) :=
  ∀ x : Words s X, ∃ y ∈ L, ∃ z : ℤ, ∀ a ∈ s, score A x a - score A y a = z

def Shrink (s : Finset (Finset T)) (A : Code h T X) (Q : ℕ) :=
  ∃ L, Represents s A L ∧ Q*L.card ≤ Fintype.card (Words s X)

def Save (s : Finset (Finset T)) (A : Code h T X) :=
  ∃ L, Represents s A L ∧ 4*L.card ≤ 3*Fintype.card (Words s X)

omit [Fintype T] in
theorem trivial (s : Finset (Finset T)) (A : Code h T X) : Represents s A univ :=
  fun x => ⟨x,mem_univ _,0,fun _ _ => sub_self _⟩

end
end Postage.Joint
