import Conjectures.EightCyclePathDefs

namespace EightCycle
open Finset
open scoped Classical
noncomputable section

variable {X : Type} {G H : SimpleGraph X} {A B S T : Finset X}
  {u v w x y z a b c d e : X} {n m k : ℕ} {δ : ℝ}

namespace Path

variable {L R : X → X}

/-- The middle vertices name the paths. First and last neighbors
belong to opposite, disjoint layers within the same side of the cut. -/
structure Layer (G : SimpleGraph X) (A B S : Finset X) (L R : X → X) : Prop where
  sep : Disjoint A B
  center : S ⊆ A
  left : ∀ x ∈ S, L x ∈ B
  right : ∀ x ∈ S, R x ∈ B
  apart : ∀ x ∈ S, ∀ y ∈ S, L x ≠ R y
  arms : ∀ x ∈ S, G.Adj x (L x) ∧ G.Adj x (R x)

structure Tip (G : SimpleGraph X) (A S : Finset X) (R : X → X) (v : X) : Prop where
  side : v ∈ A
  off : v ∉ S
  edge : ∀ x ∈ S, G.Adj v (R x)

theorem Layer.shrink (h : Layer G A B S L R) (sub : T ⊆ S) : Layer G A B T L R :=
  ⟨h.sep,sub.trans h.center,fun _ hi => h.left _ (sub hi),fun _ hi => h.right _ (sub hi),
    fun _ hi _ hj => h.apart _ (sub hi) _ (sub hj),fun _ hi => h.arms _ (sub hi)⟩

theorem Tip.shrink (h : Tip G A S R v) (sub : T ⊆ S) : Tip G A T R v :=
  ⟨h.side,fun hv => h.off (sub hv),fun _ hi => h.edge _ (sub hi)⟩

theorem Layer.rev (h : Layer G A B S L R) : Layer G A B S R L :=
  ⟨h.sep,h.center,h.right,h.left,fun x hx y hy => (h.apart y hy x hx).symm,
    fun x hx => (h.arms x hx).symm⟩

theorem Layer.diff (h : Layer G A B S L R) (hx : x ∈ A) (hy : y ∈ B) : x ≠ y :=
  fun e => disjoint_left.mp h.sep (e ▸ hx) hy

theorem Tip.ne (h : Tip G A S R v) (hx : x ∈ S) : v ≠ x := fun e => h.off (e.symm ▸ hx)

def spoke (L R : X → X) (x u v : X) := (u = x ∧ v = L x) ∨ (u = x ∧ v = R x)

def tail (L R : X → X) (w x u v : X) := spoke L R x u v ∨ (u = w ∧ v = R x)

def full (L R : X → X) (a w x u v : X) := (u = a ∧ v = L x) ∨ tail L R w x u v

theorem tail_rev (h : tail R L a x u v) : full L R a w x u v := by
  rcases h with h|h
  · exact .inr (.inl h.symm)
  exact .inl h

theorem full_rev (h : full L R a w x u v) : full R L w a x u v := by
  rcases h with h|(h|h)
  · exact .inr (.inr h)
  · exact .inr (.inl h.symm)
  exact .inl h

end Path
end
end EightCycle
