import Conjectures.UlamEmbedConflict
import Conjectures.UlamConcentratedDefs

namespace Ulam.Embed
open Finset Function Real PCF
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {R : System V}
    {T D : Finset V} {labels : Finset V → Finset V} {N t L z W b : ℝ}

def clear (R : System V) (labels : Finset V → Finset V) (D : Finset V)
    (f : V → V) (x : V) : Prop :=
  (↑(hits D (nbr R x) f) : Set V).PairwiseDisjoint (fun u => labels {x,f u})

theorem row_conflict (s : Scale V N t L z W b) (r : Pairs R) (l : Labels R labels N)
    (x : V) (D : Finset V) :
    prob (fun f : V → V => ¬ clear R labels D f x) ≤
      (D.card:ℝ)^2 * (3*N^2) / Fintype.card V := by
  let bad (u : V) := if u ∈ nbr R x then blocked R labels {x,u} x else ∅
  have bound (u : V) : ((bad u).card:ℝ) ≤ 3*N^2 := by
    unfold bad
    split
    · next h => exact blocked_size r l (mem_nbr.mp h).2 s.one x
    · rw [card_empty,Nat.cast_zero]
      positivity
  refine collision_bound _ D bad (by positivity) bound ?_
  intro f h
  by_contra! a
  apply h
  intro i hi j hj ne
  obtain ⟨di,vi⟩ := mem_filter.mp hi
  obtain ⟨dj,vj⟩ := mem_filter.mp hj
  refine Finset.disjoint_left.mpr ?_
  intro v hv hy
  apply a i di j dj ne
  rw [show bad (f i) = _ from ite_eq_left vi]
  exact blocked_label (mem_nbr.mp vj).2 (mem_insert_self _ _)
    (mem_insert_of_mem (mem_singleton_self _)) hv hy
end
end Ulam.Embed
