import Conjectures.ABSSBackClash

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

namespace Round
variable {S : State G} (A : Round S)
variable (ω : V → Option V)

def spill (b : Bool) (x : V) :=
  (S.arcs b x).filter fun a =>
    a.1 ∈ A.back ω (!b) (S.line b x) ∨ a.2 ∈ A.extras ω

theorem spill_size {γ : ℝ} (h : A.Good γ ω) (n : 0 ≤ γ) {b : Bool} {x : V}
    (hx : x ∈ S.live b) :
    ((A.spill ω b x).card:ℝ) ≤ 6*γ*(A.B*A.d*A.Q) := by
  have c := State.arc_first A.sh hx
    (show ((A.back ω (!b) (S.line b x)).card:ℝ) ≤ γ*(2*A.B) from (h.groups (G.g x) (!b)).2)
  have p : 0 ≤ 2*γ*A.d*A.Q := mul_nonneg (mul_nonneg
    (mul_nonneg (by norm_num) n) A.sh.d0) A.sh.q0
  have d := State.arc_second A.sh hx (fun _ v => A.extras_clash ω h n v) p
  rw [show 6*γ*(A.B*A.d*A.Q) = γ*(2*A.B)*(A.d*A.Q) + 2*A.B*(2*γ*A.d*A.Q) by ring]
  refine union_size c d ?_
  intro a ha
  obtain ⟨e,w⟩ := mem_filter.mp ha
  exact w.imp (fun v => mem_filter.mpr ⟨e,v⟩) (fun v => mem_filter.mpr ⟨e,v⟩)

theorem arc_sub {b : Bool} {x : V} : (A.update ω).arcs b x ⊆ S.arcs b x := by
  intro a h
  obtain ⟨m,v,e⟩ := (A.update ω).arc.mp h
  exact S.arc.mpr ⟨A.part_sub ω _ _ m,A.update_valid ω v,e⟩

theorem arc_ok {b : Bool} {x : V} {a : State.Arc V} (ha : a ∈ (A.update ω).arcs b x)
    (pos : 0 < (A.update ω).w (cell b x a.1)) (pos' : 0 < (A.update ω).w a.2)
    (ok : a ∉ A.spill ω b x) :
    ¬probed A.P (edgeTest G b (cell b x a.1) a.2) ω := by
  have safe (t : Cell V) (v : 0 < (A.update ω).w t) : ¬probed A.P (G.edge t) ω := by
    intro f
    simp [update,f] at v
  obtain ⟨m,v,_⟩ := (A.update ω).arc.mp ha
  have inc := A.arc_sub ω ha
  have aux : a.2 ∈ S.cells := S.mem_cells.mpr (S.arc.mp inc).2.1
  rintro ⟨z,j,k,(((e|e)|e)|e)|e⟩
  · exact safe _ pos ⟨z,j,k,e⟩
  · exact safe _ pos' ⟨z,j,k,e⟩
  · apply ok
    have r := ((A.update ω).mem_line.mp m).1
    have l := (A.keep ω).mp r
    apply mem_filter.mpr
    refine ⟨inc,Or.inl (mem_filter.mpr ⟨(S.arc.mp inc).1,l.2,z,j,k,?_⟩)⟩
    simpa only [atIndex,side_other] using e
  · exact ok (mem_filter.mpr ⟨inc,Or.inr (mem_filter.mpr ⟨aux,Or.inl
      ⟨((A.keep ω (b:=false)).mp v.1).2,z,j,k,e⟩⟩)⟩)
  · exact ok (mem_filter.mpr ⟨inc,Or.inr (mem_filter.mpr ⟨aux,Or.inr
      ⟨((A.keep ω (b:=true)).mp v.2.1).2,z,j,k,e⟩⟩)⟩)

end Round

end
end ABSS
