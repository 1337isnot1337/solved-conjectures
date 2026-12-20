import Conjectures.FourierEdgesTerms

/-! With the initial endpoint and one other coordinate prescribed, a
remaining coordinate determines the oriented quadruple. -/

namespace FourierDim.Edges
open Finset
open Energy (r)
noncomputable section

variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {S : Finset G} {F : Finset (Quad G)} {s : ℝ}

theorem representation_bound (T : Finset (Quad G)) (d : G)
    (read : Quad G → G) (make : G → G → Quad G)
    (reconstruct : ∀ e ∈ T, read e ∈ S ∧ read e + d ∈ S ∧ make (read e) (read e + d) = e) :
    T.card ≤ r S d := by
  refine card_le_card_of_injOn read ?_ ?_
  · intro e he
    exact mem_filter.mpr ⟨(reconstruct e he).1,(reconstruct e he).2.1⟩
  intro a ha b hb eq
  exact (reconstruct a ha).2.2.symm.trans (by rw [eq]; exact (reconstruct b hb).2.2)

variable [Module (ZMod 2) G]

theorem dest_count (sub : F ⊆ edges S s) (u v : G) :
    ((row F u).filter fun e => e.2.1 = v).card ≤ r S (u+v) := by
  apply representation_bound _ _ (fun e => e.2.2.1) (fun x y => (u,v,x,y))
  rintro ⟨a,b,x,y⟩ h
  simp only [mem_filter,mem_row] at h
  obtain ⟨⟨inF,rfl⟩,rfl⟩ := h
  obtain ⟨_,_,hx,hy,_,eq,_⟩ := mem_edges.mp (sub inF)
  exact ⟨hx,by rwa [eq,Pairs.drop_two],by rw [eq,Pairs.drop_two]⟩

theorem left_count (sub : F ⊆ edges S s) (u x : G) :
    ((row F u).filter fun e => e.2.2.1 = x).card ≤ r S (u+x) := by
  apply representation_bound _ _ (fun e => e.2.1) (fun v y => (u,v,x,y))
  rintro ⟨a,v,b,y⟩ h
  simp only [mem_filter,mem_row] at h
  obtain ⟨⟨inF,rfl⟩,rfl⟩ := h
  obtain ⟨_,hv,_,hy,_,eq,_⟩ := mem_edges.mp (sub inF)
  have step : v+(a+b) = y := by
    rw [← add_assoc,add_comm v a,eq,add_comm (b+y) b,Pairs.drop_two]
  exact ⟨hv,step.symm ▸ hy,by rw [step]⟩

theorem right_count (sub : F ⊆ edges S s) (u y : G) :
    ((row F u).filter fun e => e.2.2.2 = y).card ≤ r S (u+y) := by
  apply representation_bound _ _ (fun e => e.2.1) (fun v x => (u,v,x,y))
  rintro ⟨a,v,x,b⟩ h
  simp only [mem_filter,mem_row] at h
  obtain ⟨⟨inF,rfl⟩,rfl⟩ := h
  obtain ⟨_,hv,hx,_,_,eq,_⟩ := mem_edges.mp (sub inF)
  have step : v+(a+b) = x := by rw [← add_assoc,add_comm v a,eq,Pairs.flip]
  exact ⟨hv,step.symm ▸ hx,by rw [step]⟩

end
end FourierDim.Edges
