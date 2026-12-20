import Conjectures.KitaevLastTours
import Conjectures.KitaevLastFull

/-! Open a positive-cost step in every remaining tour. -/

namespace KitaevTours.Last
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V} {D : SemiTransitive G}
    {R : Finset V} {T U : Tour V} {ts : List (Tour V)}

structure Opening (D : SemiTransitive G) (T : Tour V) (p : Chunk V) : Prop where
  perm : p.nodes.Perm T.nodes
  price : p.price D = T.price D.costs
  positive : 0 < p.weight D

theorem opening (D : SemiTransitive G) (T : Tour V) (size : 2 ≤ T.nodes.length)
    (uniq : T.nodes.Nodup) : ∃ p : Chunk V, Opening D T p := by
  obtain ⟨a,b,ys,perm,eq,le⟩ := OpenList.weighted_cut D.costs T (fun _ => 0)
    T.nodes.length 1 size (Nat.mul_le_mul_left _ (Tour.price_pos D.costs T size uniq))
  refine ⟨⟨a,ys,b⟩,perm,eq,?_⟩
  change 0 < D.costs.c a b
  by_contra! e
  simp [Nat.eq_zero_of_le_zero e] at le

theorem Opening.cut {p : Chunk V} (h : Opening D T p) : Cut D.costs T p.first p.last :=
  ⟨p.rest,h.perm,h.price⟩

theorem Opening.pair {p q : Chunk V} (first : Opening D T p) (second : Opening D U q)
    (ht : Half D.costs T) (hu : Half D.costs U) (un : U.nodes.Nodup)
    (fail : Separate D.costs T U) : Compatible D p q := by
  have pos := first.positive
  have pos' := second.positive
  by_cases e : p.weight D = 1
  · by_cases f : q.weight D = 1
    · unfold Compatible
      rw [e,f]
      exact unit_cross ht.large hu.large un ht.even hu.even ht.cheap hu.cheap fail
        first.cut second.cut e f
    have := bound D p.first q.last
    exact Or.inr (by omega)
  have := bound D q.first p.last
  exact Or.inl (by omega)

private theorem total_cost (ts : List (Tour V)) (f : Tour V → Chunk V)
    (cost : ∀ t ∈ ts, 2 * (f t).price D ≤ t.nodes.length) :
    2 * ((ts.map f).map fun p => p.price D).sum ≤ (ts.flatMap Tour.nodes).length := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have := cost t List.mem_cons_self
    have h := ih (fun u hu => cost u (List.mem_cons_of_mem _ hu))
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append]
    omega

variable [DecidableEq V]

theorem even_cuts (even : D.EvenCover R) : ∃ ps, Cuts D R ps (R.card / 2) := by
  obtain ⟨_,h⟩ := family_of_even even
  obtain ⟨us,fam,sep⟩ := h.reduce
  have pick (t : Tour V) : ∃ p, t ∈ us → Opening D t p := by
    by_cases m : t ∈ us
    · obtain ⟨p,hp⟩ := opening D t (fam.tours t m).large (fam.nodup m)
      exact ⟨p,fun _ => hp⟩
    exact ⟨⟨t.root,[],t.root⟩,fun h => (m h).elim⟩
  choose f hf using pick
  refine ⟨us.map f,?_,?_,List.pairwise_map.mpr ?_,?_⟩
  · intro p hp
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hp
    exact (hf t ht).positive
  · intro x
    rw [← fam.cover,List.mem_flatMap]
    constructor
    · rintro ⟨t,ht,hx⟩
      exact ⟨f t,List.mem_map.mpr ⟨t,ht,rfl⟩,(hf t ht).perm.mem_iff.mpr hx⟩
    rintro ⟨p,hp,hx⟩
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hp
    exact ⟨t,ht,(hf t ht).perm.mem_iff.mp hx⟩
  · exact sep.imp_of_mem fun {t u} ht hu no =>
      (hf t ht).pair (hf u hu) (fam.tours t ht) (fam.tours u hu) (fam.nodup hu) no
  have total := total_cost (D:=D) us f fun t ht => by
    rw [(hf t ht).price]
    have := (fam.tours t ht).cheap
    omega
  rw [fam.card] at total
  omega

end
end KitaevTours.Last
