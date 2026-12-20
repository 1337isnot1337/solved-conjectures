import Conjectures.UlamEmbedParameters

namespace Ulam.Embed
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {Q : System V} {x y : V}

def nbr (Q : System V) (x : V) :=
  univ.filter fun y => x ≠ y ∧ ({x,y} : Finset V) ∈ Q

theorem mem_nbr : y ∈ nbr Q x ↔ x ≠ y ∧ ({x,y} : Finset V) ∈ Q := by simp [nbr]

theorem nbr_symm (h : y ∈ nbr Q x) : x ∈ nbr Q y := by
  obtain ⟨a,c⟩ := mem_nbr.mp h
  exact mem_nbr.mpr ⟨a.symm,by rwa [pair_comm]⟩

omit [Fintype V] in
theorem pair_inj {x u v : V} (a : x ≠ u)
    (h : ({x,u} : Finset V) = {x,v}) : u = v := by
  have m : u ∈ ({x,v} : Finset V) := h ▸ mem_insert_of_mem (mem_singleton_self u)
  exact mem_singleton.mp ((mem_insert.mp m).resolve_left a.symm)

theorem nbr_inj (Q : System V) (x : V) :
    Set.InjOn (fun y => ({x,y} : Finset V)) ↑(nbr Q x) :=
  fun _ hu _ _ h => pair_inj (mem_nbr.mp hu).1 h

theorem Pairs.nbr_card (q : Pairs Q) (x : V) : (nbr Q x).card = degree Q x := by
  apply card_bij (fun y _ => ({x,y} : Finset V))
  · intro y hy
    exact mem_filter.mpr ⟨(mem_nbr.mp hy).2,mem_insert_self _ _⟩
  · intro u hu v _ e
    exact pair_inj (mem_nbr.mp hu).1 e
  · intro e he
    obtain ⟨m,n⟩ := mem_filter.mp he
    obtain ⟨u,v,a,rfl⟩ := card_eq_two.mp (q e m)
    rcases mem_insert.mp n with rfl|h
    · exact ⟨v,mem_nbr.mpr ⟨a,m⟩,rfl⟩
    obtain rfl := mem_singleton.mp h
    exact ⟨u,mem_nbr.mpr ⟨a.symm,by rwa [pair_comm]⟩,pair_comm _ _⟩

theorem Pairs.total (q : Pairs Q) : ∑ x, degree Q x = 2*Q.card := by
  calc
    _ = ∑ e ∈ Q, (univ.filter fun x => x ∈ e).card := by
      simp only [degree,card_filter]
      rw [sum_comm]
    _ = ∑ _ ∈ Q, 2 := by
      refine sum_congr rfl fun e he => ?_
      simpa using q e he
    _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]

end
end Ulam.Embed
