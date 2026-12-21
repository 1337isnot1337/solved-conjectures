import Conjectures.Erdos1032JoinEdges

/-! An abstract pair of embeddings meeting at exactly the identified vertex. The new bridge is the only cross-edge. -/

namespace Erdos1032.Join
open Finset Filter SimpleGraph Erdos917
open scoped Classical
noncomputable section

variable {V W D : Type} {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph D}
  {x y a b : V} {u v : W}

structure Glue (D : Type) (x : V) (u : W) where
  L : V ↪ D
  R : W ↪ D
  bond : L x = R u
  only : ∀ a b, L a = R b → a = x ∧ b = u
  all : ∀ p, (∃ a, L a = p) ∨ (∃ b, R b = p)

def side (G : SimpleGraph V) (i : V ↪ D) (p q : D) :=
  ∃ a b, G.Adj a b ∧ i a = p ∧ i b = q

theorem side.swap {i : V ↪ D} {p q : D} (e : side G i p q) : side G i q p := by
  obtain ⟨a,b,g,l,r⟩ := e
  exact ⟨b,a,g.symm,r,l⟩

theorem side.ne {i : V ↪ D} {p : D} (e : side G i p p) : False := by
  obtain ⟨a,b,g,l,r⟩ := e
  exact g.ne (i.injective (l.trans r.symm))

namespace Glue

variable (s : Glue D x u)

def flip : Glue D u x where
  L := s.R
  R := s.L
  bond := s.bond.symm
  only := fun a b e => (s.only b a e.symm).symm
  all := fun p => (s.all p).symm

def joined (G : SimpleGraph V) (H : SimpleGraph W) (y : V) (v : W) : SimpleGraph D where
  Adj p q := side (cut G x y) s.L p q ∨ side (cut H u v) s.R p q ∨
    (samePair (s.L y) (s.R v) p q ∧ p ≠ q)
  symm := ⟨by
    intro p q e
    rcases e with l|r|⟨c,n⟩
    · exact Or.inl l.swap
    · exact Or.inr (Or.inl r.swap)
    exact Or.inr (Or.inr ⟨c.swap,n.symm⟩)⟩
  loopless := ⟨by
    intro p e
    rcases e with h | h | h
    · exact h.ne
    · exact h.ne
    exact h.2 rfl⟩

theorem reversed : s.flip.joined H G v y = s.joined G H y v := by
  ext p q
  simp only [joined,flip,samePair]
  tauto

theorem left (e : (cut G x y).Adj a b) : (s.joined G H y v).Adj (s.L a) (s.L b) :=
  Or.inl ⟨a,b,e,rfl,rfl⟩

theorem right {a b : W} (e : (cut H u v).Adj a b) :
    (s.joined G H y v).Adj (s.R a) (s.R b) :=
  Or.inr (Or.inl ⟨a,b,e,rfl,rfl⟩)

theorem bridge (ne : x ≠ y) : (s.joined G H y v).Adj (s.L y) (s.R v) :=
  Or.inr (Or.inr ⟨Or.inl ⟨rfl,rfl⟩,fun e => ne (s.only y v e).1.symm⟩)

end Glue

end
end Erdos1032.Join
