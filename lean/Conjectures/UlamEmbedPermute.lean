import Conjectures.UlamEmbedCut

namespace Ulam.Embed
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {Q R : System V} {labels : Finset V → Finset V}
    {P : Finset (V × V)} {g f : V → V} {w : V → Bool}

def edge (p : V × V) : Finset V := {p.1,p.2}

theorem sides_injective (P : Finset (V × V)) (w : V → Bool) :
    Set.InjOn (edge (V:=V)) ↑(sides P w) := by
  intro p hp q hq eq
  have a := (mem_filter.mp hp).2
  have b := (mem_filter.mp hq).2
  have left : p.1 ∈ edge q := eq ▸ mem_insert_self p.1 {p.2}
  have right : p.2 ∈ edge q := eq ▸ mem_insert_of_mem (mem_singleton_self p.2)
  simp only [edge,mem_insert,mem_singleton] at left right
  exact Prod.ext (left.resolve_right fun h => Bool.noConfusion
    (a.1.symm.trans ((congrArg w h).trans b.2))) (right.resolve_left fun h =>
      Bool.noConfusion (a.2.symm.trans ((congrArg w h).trans b.1)))

theorem Placement.extend (h : Placement Q R labels P g f) (w : V → Bool) :
    ∃ p : Equiv.Perm V, ∀ e ∈ sides P w,
      (edge e).map p.toEmbedding = {g e.1,f e.2} := by
  let U := (sides P w).image Prod.fst ∪ (sides P w).image Prod.snd
  let v (x : V) := if w x then g x else f x
  have hi : Set.InjOn v ↑U := by
    intro x hx y hy he
    rcases mem_union.mp hx with hx|hx <;> obtain ⟨a,ha,rfl⟩ := mem_image.mp hx <;>
      rcases mem_union.mp hy with hy|hy <;> obtain ⟨b,hb,rfl⟩ := mem_image.mp hy <;>
      obtain ⟨ma,ta,fa⟩ := mem_filter.mp ha <;>
      obtain ⟨mb,tb,fb⟩ := mem_filter.mp hb <;> simp [v,ta,fa,tb,fb] at he
    · exact h.rows _ ma _ mb he
    · exact False.elim (h.cross _ ma _ mb he)
    · exact False.elim (h.cross _ mb _ ma he.symm)
    exact h.cols _ ma _ mb he
  obtain ⟨p,agree⟩ := Equiv.Perm.exists_extending_pair (fun x : ↥U => x.val)
    (fun x => v x.val) Subtype.val_injective
    (fun x y he => Subtype.ext (hi x.property y.property he))
  refine ⟨p,?_⟩
  intro e he
  have a : p e.1 = v e.1 := agree ⟨e.1,mem_union_left _ (mem_image_of_mem _ he)⟩
  have b : p e.2 = v e.2 := agree ⟨e.2,mem_union_right _ (mem_image_of_mem _ he)⟩
  obtain ⟨_,m,n⟩ := mem_filter.mp he
  simp [edge,a,b,v,m,n]

end
end Ulam.Embed
