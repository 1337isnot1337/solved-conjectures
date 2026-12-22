import Conjectures.UlamOddMark

namespace Ulam.Odd
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n m d r q h : ℕ} {V : Type} {H : Fin 2 → System V} {A B F : System V}
open Duo

namespace Low
variable [DecidableEq V] {C T U : Finset V} {G M : System V} {p i j : ℕ} {u : Equiv.Perm V}

variable {A B : System (Fin n)} {T : Finset (Fin n)}

theorem rare (b : Uniform (arity d) B) (stop : Stop (arity d) p A B T)
    (av : Available A d p) :
    (B.filter fun e => (e ∩ T).card ≤ d).card ≤
      rules (arity d) * ((d+1) * (n^d * (arity d*p * (T.card+arity d*p)^d))) := by
  obtain ⟨C,cost,guide⟩ := local_guide b (by unfold arity; omega) stop av
  let D := univ.filter (Rule.Active (arity d) (holes (arity d) d))
  have get (f : Rule (arity d)) (hf : f ∈ D) :=
    forcing (d := d) (q := d) (r := arity d) (by unfold arity; omega) le_rfl
      (notMem_erase d (range (arity d))) (mem_filter.mp hf).2
  choose! S gen len using get
  let P (f : Rule (arity d)) := (S f)ᶜ.biUnion (fun x => Rule.family f (marked T C x))
  have size (f) (hf : f ∈ D) : (P f).card ≤
      (d+1) * (n^d * (arity d*p * (T.card+arity d*p)^d)) := by
    apply card_biUnion_le.trans
    refine (sum_le_sum (fun x hx => mark_bound cost (gen f hf) hx)).trans ?_
    rw [sum_const,smul_eq_mul,card_compl,Fintype.card_fin,len f hf,
      show arity d-d = d+1 by unfold arity; omega,Nat.add_sub_cancel]
  have sub : (B.filter fun e => (e ∩ T).card ≤ d) ⊆ D.biUnion P := by
    intro e he
    obtain ⟨be,small⟩ := mem_filter.mp he
    obtain ⟨f,act,g,inj,im,ob⟩ := Rule.assign b guide be
    have hf : f ∈ D := mem_filter.mpr ⟨mem_univ _,act⟩
    obtain ⟨x,hx,out⟩ := off_position (len f hf) rfl small inj im
    refine mem_biUnion.mpr ⟨f,hf,mem_biUnion.mpr ⟨x,hx,mem_image.mpr
      ⟨g,mem_filter.mpr ⟨mem_univ _,?_⟩,im⟩⟩⟩
    intro U i v
    unfold marked
    split
    next eq =>
      subst i
      exact (mem_union.mp (ob U x v)).resolve_left out
    exact ob U i v
  apply ((card_le_card sub).trans card_biUnion_le).trans
  apply (sum_le_sum size).trans
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_le_univ D)

end Low

end
end Ulam.Odd
