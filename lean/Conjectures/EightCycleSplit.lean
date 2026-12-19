import Conjectures.EightCycleDarts
import Conjectures.EightCycleLiftBlock

namespace EightCycle.Net
open Finset
noncomputable section

open scoped Classical
open Function
variable {C K F X Y U V M : Type*} {b n m k l D R L p q r t : ℕ}
open Base Shifts Copies
variable {Z I O : Type*} {N A Q : ℕ}
variable [Field F] [AddCommGroup M] [Module F M] [Fintype M]
  (P : Net C Z F M I O K D R) {z r₀ : Z} {i j h h' : C} {x y w : M × M} {u v : I}
  {a a' d d' e e' s s' : Node Z M O} {c : K} {H : SimpleGraph (Node Z M O)}

variable {P}

theorem places (hc : P.B.Center Node.root H z) (ha : live H a) :
    a.root = z ∨ (∃ i, P.level H z i a) ∨ ∃ i h, P.endAt H z i h a := by
  obtain ⟨l,hg,hl,he⟩ := (hc a ha).good
  rcases l with _|⟨i,_|⟨h,_|⟨j,l⟩⟩⟩
  · exact Or.inl he.symm
  · exact Or.inr (Or.inl ⟨i,ha,he.symm⟩)
  · exact Or.inr (Or.inr ⟨i,h,ha,(by simpa [Good] using hg),he.symm⟩)
  · simp at hl

theorem distinct_levels (hle : H ≤ P.graph c) (ha : P.level H z i a)
    (hd : P.level H z j d) (had : H.Adj a d) : False := by
  obtain ⟨k,hk⟩ := projections hle had
  have h₁ := P.B.color i z
  have h₂ := P.B.color j z
  have h₃ := P.B.color k a.root
  rw [hk,ha.2,hd.2] at h₃
  exact h₃ (Frame.same_tint h₂.symm h₁)

variable [Fintype Z] [Fintype O]

def innerEdges (H : SimpleGraph (Node Z M O)) (z : Z) :=
  event fun p : Node Z M O × Node Z M O => H.Adj p.1 p.2 ∧ p.1.root = z

def outerEdges (P : Net C Z F M I O K D R) (H : SimpleGraph (Node Z M O)) (z : Z) :=
  event fun p : Node Z M O × Node Z M O => H.Adj p.1 p.2 ∧ ∃ i h, P.endAt H z i h p.1

omit [AddCommGroup M] in
theorem mem_inner {p : Node Z M O × Node Z M O} :
    p ∈ innerEdges H z ↔ H.Adj p.1 p.2 ∧ p.1.root = z := mem_event

theorem mem_outer {p : Node Z M O × Node Z M O} :
    p ∈ P.outerEdges H z ↔ H.Adj p.1 p.2 ∧ ∃ i h, P.endAt H z i h p.1 := mem_event

theorem split [DecidableRel H.Adj] (hle : H ≤ P.graph c) (hc : P.B.Center Node.root H z) :
    H.edgeFinset.card ≤ #(innerEdges H z) + #(P.outerEdges H z) := by
  refine le_trans (orient (innerEdges H z ∪ P.outerEdges H z) ?_) (card_union_le _ _)
  intro a d had
  rcases places hc ⟨_,had⟩ with h|⟨i,hi⟩|h
  · exact Or.inl (mem_union_left _ (mem_inner.mpr ⟨had,h⟩))
  · rcases places hc ⟨_,had.symm⟩ with h|⟨j,hj⟩|h
    · exact Or.inr (mem_union_left _ (mem_inner.mpr ⟨had.symm,h⟩))
    · exact (distinct_levels hle hi hj had).elim
    · exact Or.inr (mem_union_right _ (mem_outer.mpr ⟨had.symm,h⟩))
  · exact Or.inl (mem_union_right _ (mem_outer.mpr ⟨had,h⟩))

end
end EightCycle.Net
