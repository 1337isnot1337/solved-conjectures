import Conjectures.EightCycleBoundaryDefs
import Conjectures.EightCycleQuadRealize

namespace EightCycle.Boundary
open Finset Quad
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] {R S : A → B → Prop}
  {x y z : A} {b c : B} {t D K E F : ℕ} {U : Finset A} {V Y : Finset B}

section Circuit

variable {X : Type} {H : SimpleGraph X} {a b : X}

/-- Preserve the vertices of both length-four arcs, including the
two distinct neighbors at each end of the cycle. -/
theorem opposite_cycle (o : Ordinary H) (hx : live H a) (hy : live H b)
    (far : ¬ Close H a b) : ∃ p q r s t u, Circuit H a [p,q,r,b,s,t,u] := by
  obtain ⟨x,hx⟩ := hx
  obtain ⟨y,hy⟩ := hy
  have ne : ¬ ((a=b ∧ x=y) ∨ (a=y ∧ x=b)) := by
    rintro (⟨e,_⟩|⟨_,e⟩)
    · exact far (.inl e)
    exact far (.inr (.inl (e ▸ hx)))
  obtain ⟨l,hc,hl,_,hm⟩ := (o hx hy ne).start
  have hb : b ∈ l := (List.mem_cons.mp hm.mem).resolve_left (fun e => far (.inl e.symm))
  obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp hb
  have arcH := hc.edges
  change ∀ e ∈ arc a (p++b::q) a, _ at arcH
  rw [arc_split] at arcH
  have hp : 2 < p.length := by
    by_contra! ht
    exact far (arc_close ht (fun e he => arcH e (List.mem_append.mpr (.inl he))))
  have hq : 2 < q.length := by
    by_contra! ht
    exact far (arc_close ht (fun e he => arcH e (List.mem_append.mpr (.inr he)))).symm
  simp only [List.length_cons,List.length_append] at hl
  obtain ⟨p,r,s,rfl⟩ := list_three (l:=p) (by omega)
  obtain ⟨q,t,u,rfl⟩ := list_three (l:=q) (by omega)
  exact ⟨p,r,s,q,t,u,hc⟩

end Circuit

end
end EightCycle.Boundary
