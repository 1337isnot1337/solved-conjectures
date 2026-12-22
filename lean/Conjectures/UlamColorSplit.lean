import Conjectures.UlamColorCosts

namespace Ulam
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} {n k m r : ℕ}
variable {H K : Fin k → System V} {F : System V}

namespace Many
open UnavoidableBranching UnavoidablePartite
variable [DecidableEq V] [Fintype V] {A : System V}

theorem once (tr : Triple A) (T : Finset V) :
    ∃ U ⊆ T, (A.filter fun e => ∃ v ∈ e, v ∈ T).card ≤
      27*(A.filter fun e => (e ∩ U).card = 1).card := by
  let B := A.filter fun e => ∃ v ∈ e, v ∈ T
  have b : Triple B := fun e he => tr e (mem_filter.mp he).1
  have get (e : Finset V) (he : e ∈ B) : ∃ x : Fin 3 → V, edge x = e ∧ x 0 ∈ T := by
    obtain ⟨v,hv,ht⟩ := (mem_filter.mp he).2
    obtain ⟨x,y,_,eq⟩ := card_eq_two.mp (show (e.erase v).card = 2 by
      rw [card_erase_of_mem hv,b e he])
    refine ⟨![v,x,y],?_,ht⟩
    have l : edge ![v,x,y] = insert v {x,y} := by
      ext z
      simp [edge,Fin.exists_fin_succ,eq_comm]
    rw [l,← eq,insert_erase hv]
  obtain ⟨S,num,part,ok⟩ := roles b (fun x => x 0 ∈ T) get
  let U := S.image fun x => x 0
  refine ⟨U,?_,num.trans (Nat.mul_le_mul_left _ ?_)⟩
  · intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact (ok x hx).2
  refine card_le_card_of_injOn edge ?_ (Pairs.edge_inj part)
  intro x hx
  refine mem_filter.mpr ⟨(mem_filter.mp (ok x hx).1).1,card_eq_one.mpr ⟨x 0,?_⟩⟩
  ext v
  rw [mem_inter,mem_singleton]
  constructor
  · rintro ⟨a,c⟩
    simp only [edge,mem_image] at a
    obtain ⟨i,_,rfl⟩ := a
    obtain ⟨y,hy,e⟩ := mem_image.mp c
    rw [part x hx y hy i 0 e.symm]
  rintro rfl
  exact ⟨by simp only [edge,mem_image]; exact ⟨0,mem_univ _,rfl⟩,mem_image_of_mem _ hx⟩

end Many

end
end Ulam
