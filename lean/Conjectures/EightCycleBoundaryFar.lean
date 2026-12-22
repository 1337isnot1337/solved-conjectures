import Conjectures.EightCycleBoundaryArc
import Conjectures.EightCycleBoundaryClosed

namespace EightCycle.Boundary
open Finset Quad
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] {R S : A → B → Prop}
  {x y z : A} {b c : B} {t D K E F : ℕ} {U : Finset A} {V Y : Finset B}

variable {X : Type} {H : SimpleGraph X} {L : A → X} {P : B → X}

structure View (H : SimpleGraph X) (S : A → B → Prop) (L : A → X) (P : B → X) : Prop where
  inj : Function.Injective L
  inj' : Function.Injective P
  sep : ∀ a b, L a ≠ P b
  left : ∀ ⦃a v⦄, H.Adj (L a) v → ∃ b, P b = v
  right : ∀ ⦃b v⦄, H.Adj (P b) v → ∃ a, L a = v
  iff : ∀ a b, H.Adj (L a) (P b) ↔ S a b

omit [Fintype A] [Fintype B] in
theorem View.dual (v : View H S L P) : View H (flip S) P L :=
  ⟨v.inj',v.inj,fun b a => (v.sep a b).symm,v.right,v.left,
    fun b a => ⟨fun h => (v.iff a b).mp h.symm,fun h => ((v.iff a b).mpr h).symm⟩⟩

omit [Fintype A] [Fintype B] in
theorem View.far (v : View H S L P) (ne : x ≠ y) (none : ¬∃ b, S x b ∧ S y b) :
    ¬ Close H (L x) (L y) := by
  rintro (eq|edge|⟨w,p,q⟩|⟨u,w,p,q,r⟩)
  · exact ne (v.inj eq)
  · obtain ⟨b,eq⟩ := v.left edge
    exact v.sep y b eq.symm
  · obtain ⟨b,rfl⟩ := v.left p
    exact none ⟨b,(v.iff _ _).mp p,(v.iff _ _).mp q.symm⟩
  · obtain ⟨b,rfl⟩ := v.left p
    obtain ⟨z,rfl⟩ := v.right q
    obtain ⟨c,eq⟩ := v.left r
    exact v.sep y c eq.symm

omit [Fintype A] [Fintype B] in
theorem view {G : SimpleGraph (A ⊕ B)} (h : G ≤ graph R) :
    View G (extract G) Sum.inl Sum.inr where
  inj := fun _ _ e => Sum.inl.inj e
  inj' := fun _ _ e => Sum.inr.inj e
  sep := by simp
  left := by
    rintro x (y|b) e
    · exact (no_left h e).elim
    exact ⟨b,rfl⟩
  right := by
    rintro b (y|c) e
    · exact ⟨y,rfl⟩
    exact (no_right h e).elim
  iff := fun _ _ => Iff.rfl

end
end EightCycle.Boundary
