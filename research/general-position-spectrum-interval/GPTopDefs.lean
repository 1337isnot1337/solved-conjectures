import GPSourceForce
import GPSourceAnchor

/-! # Traceable exteriors at a missing score -/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A partition into a traceable exterior and a set of capacity one below the missing score. -/
structure Exterior (U : Arcs V) (t : ℕ) (J B : Finset V) : Prop where
  sym : ∀ u v, U u v ↔ U v u
  loopless : ∀ u, ¬ U u u
  miss : Bip.Missing U t
  cap_eq : cap U J + 1 = t
  cover : B = univ \ J
  path : HasPath U B
  ne : B.Nonempty
  p3 : ContainsP3 U J

/-- Initial orientation before ordering the vertices of J. -/
structure Initial (U : Arcs V) (t : ℕ) (J B : Finset V) (e : V) (r : V → ℕ)
    (D : Arcs V) : Prop where
  o : Orients U D
  high : t ≤ score D
  into : ∀ x ∈ B, ∀ y ∈ J, U x y → D x y
  at_e : ∀ x ∈ B.erase e, U x e → D x e
  along : ∀ x ∈ B.erase e, ∀ y ∈ B.erase e, r x + 1 = r y → D x y
  step : ∀ x ∈ B.erase e, ∀ y ∈ B.erase e, D x y → r y ≤ r x + 1

/-- The selected vertices receive arcs even from earlier omitted vertices. -/
structure Chosen (U : Arcs V) (t : ℕ) (J B : Finset V) (e : V) (r k : V → ℕ)
    (D : Arcs V) (S : Finset V) : Prop extends Initial U t J B e r D where
  gen : General D S
  big : t < S.card
  small : (S ∩ B.erase e).card ≤ 2
  early : ∀ x ∈ J, ∀ y ∈ S ∩ J, k x < k y → U x y → D x y

structure Distance (U : Arcs V) (B A : Finset V) (r : V → ℕ) (δ : ℕ) (L : V → ℕ)
    (T : Finset V) (infinity : ℕ) : Prop where
  ab : Disjoint A B
  at' : Disjoint A T
  boundB : B.card < infinity
  boundA : δ + 1 < infinity
  pos : 1 ≤ δ
  aux : ∀ x ∈ A, ∃ y ∈ B, U y x ∧ r y + 1 = δ
  viaB : ∀ x ∈ T, ∀ y ∈ B, U y x → L x ≤ r y + 1
  viaA : ∀ x ∈ T, ∀ y ∈ A, U y x → L x ≤ δ + 1
  hit : ∀ x ∈ T, L x < infinity →
    (∃ y ∈ B, U y x ∧ r y + 1 = L x) ∨ (∃ y ∈ A, U y x ∧ δ + 1 = L x)

end GPInterval.Rank.Pair.Top
