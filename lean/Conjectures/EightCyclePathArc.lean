import Conjectures.EightCyclePathSpan

namespace EightCycle
open Finset
open scoped Classical
noncomputable section

variable {X : Type} {G H : SimpleGraph X} {A B S T : Finset X}
  {u v w x y z a b c d e : X} {n m k : ℕ} {δ : ℝ}

namespace Path

variable {L R : X → X} {P Q : X → X → Prop}

def Enclosed (H : SimpleGraph X) (P Q : X → X → Prop) :=
  ∃ a l, Circuit H a l ∧ (a::l).length ≤ 8 ∧
    ∀ ⦃u v⦄, P u v ∨ Q u v → Uses a l u v

theorem Enclosed.join (h : Enclosed H P Q) (hu : P u v ∨ Q u v) (hx : P x y ∨ Q x y) :
    Joins H 8 u v x y := by
  obtain ⟨a,l,c,b,k⟩ := h
  exact ⟨a,l,c,b,k hu,k hx⟩

theorem Layer.spokes (h : Layer G A B S L R) : Realizes G S (spoke L R) := by
  intro x hx u v e
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (h.arms _ hx).1
  exact (h.arms _ hx).2

theorem Layer.tails (h : Layer G A B S L R) (hw : Tip G A S R w) :
    Realizes G S (tail L R w) := by
  rintro x hx u v (hu|⟨rfl,rfl⟩)
  · exact h.spokes hx hu
  exact hw.edge x hx

theorem Layer.paths (h : Layer G A B S L R) (ha : Tip G A S L a) (hw : Tip G A S R w) :
    Realizes G S (full L R a w) := by
  rintro x hx u v (⟨rfl,rfl⟩|hu)
  · exact ha.edge x hx
  exact h.tails hw hx hu

theorem Realizes.tail_spoke (h : Realizes H S (tail L R w)) : Realizes H S (spoke L R) :=
  fun _ hx _ _ u => h hx (.inl u)

theorem Realizes.full_tail (h : Realizes H S (full L R a w)) : Realizes H S (tail L R w) :=
  fun _ hx _ _ u => h hx (.inr u)

theorem Realizes.full_rev_tail (h : Realizes H S (full L R a w)) :
    Realizes H S (tail R L a) := fun _ hx _ _ u => h hx (tail_rev u)

theorem Realizes.arms (h : Realizes H S (spoke L R)) (hx : x ∈ S) :
    H.Adj x (L x) ∧ H.Adj x (R x) :=
  ⟨h hx (.inl ⟨rfl,rfl⟩),h hx (.inr ⟨rfl,rfl⟩)⟩

theorem Realizes.tip (h : Realizes H S (tail L R w)) (hx : x ∈ S) :
    H.Adj w (R x) := h hx (.inr ⟨rfl,rfl⟩)

end Path
end
end EightCycle
