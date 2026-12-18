import Conjectures.EightCycleOffsets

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

def joins (i : C) (u : I) (a d : Node Z M O) :=
  P.B.step i a.root = d.root ∧ d.tag = P.advance a.root i a.tag u ∧
    P.rel u a.copy ∧ P.rel u d.copy

def graph (c : K) : SimpleGraph (Node Z M O) where
  Adj a d := (∃ i u, P.joins i u a d) ∧ P.hue a.root (a.tag,d.tag) = c
  symm := by
    constructor
    rintro a d ⟨⟨i,u,h₁,h₂,h₃,h₄⟩,hc⟩
    refine ⟨⟨i,u,?_,?_,h₄,h₃⟩,?_⟩
    · rw [← h₁,P.B.turn]
    · rw [h₂,← h₁,P.advance_reverse]
    · rw [← h₁,P.hue_reverse,hc]
  loopless := by
    constructor
    rintro a ⟨⟨i,_,h,_⟩,_⟩
    exact P.B.color i a.root (congrArg _ h)

variable {P}

theorem joins.same (h : P.joins i u a d) (he : P.B.step j a.root = d.root) :
    P.joins j u a d := by
  have hi := P.B.step_inj a.root (h.1.trans he.symm)
  rwa [← hi]

theorem joins.line (h : P.joins i u a d) : a.tag-d.tag ∈ P.S.line i := by
  rw [h.2.1,advance]
  have hs : P.drift a.root i u ∈ P.S.line i := by
    unfold drift
    split
    · exact (P.S.line i).neg_mem (P.loc i u)
    · exact P.loc i u
  simpa using (P.S.line i).neg_mem hs

theorem projections (hle : H ≤ P.graph c) : P.B.Projects Node.root H := by
  intro a d had
  obtain ⟨⟨i,u,h⟩,_⟩ := hle had
  exact ⟨i,h.1⟩

theorem directed (hle : H ≤ P.graph c) (had : H.Adj a d) (he : P.B.step i a.root = d.root) :
    ∃ u, P.joins i u a d := by
  obtain ⟨⟨j,u,h⟩,_⟩ := hle had
  exact ⟨u,h.same he⟩

theorem within (hle : H ≤ P.graph c) (had : H.Adj a d) (he : P.B.step i a.root = d.root) :
    a.tag-d.tag ∈ P.S.line i :=
  (directed hle had he).choose_spec.line

end
end EightCycle.Net
