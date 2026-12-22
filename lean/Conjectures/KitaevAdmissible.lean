import Conjectures.KitaevPortions
import Conjectures.KitaevRestoreOne
import Conjectures.KitaevOne

/-! For an admissible set, start with any one of the remaining tours.
If no tour remains, odd order forces the original surplus to be one. -/

namespace KitaevTours.Surplus
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {D : SemiTransitive G}
    {R P Q : Finset V}

private def Seed (D : SemiTransitive G) (R : Finset V) :=
  ∃ T : Tour V, T.nodes.Nodup ∧ 2 ≤ T.nodes.length ∧ T.price D.costs ≤ T.nodes.length / 2 ∧
    T.nodes.toFinset ⊆ R ∧ D.EvenCover (R \ T.nodes.toFinset)

private theorem Seed.more (h : Seed D P) (dj : Disjoint P Q) (even : D.EvenCover Q) :
    Seed D (P ∪ Q) := by
  obtain ⟨T,un,big,cost,sub,rest⟩ := h
  refine ⟨T,un,big,cost,sub.trans subset_union_left,?_⟩
  have eq : (P ∪ Q) \ T.nodes.toFinset = (P \ T.nodes.toFinset) ∪ Q := by
    ext x
    have a : x ∈ Q → x ∉ T.nodes.toFinset := fun hx ht => disjoint_left.mp dj (sub ht) hx
    simp only [mem_sdiff,mem_union]
    tauto
  rw [eq]
  exact .join (dj.mono_left sdiff_subset) rest even

private theorem seed_of_even (even : D.EvenCover R) (ne : R.Nonempty) : Seed D R := by
  induction even with
  | empty => simp at ne
  | @balanced P h =>
    obtain ⟨T,m,un,mem,len,_,cost⟩ := h.tour
    have eq : T.nodes.toFinset = P := by ext x; rw [List.mem_toFinset,mem]
    have := card_pos.mpr ne
    rw [← eq,List.toFinset_card_of_nodup un] at this
    refine ⟨T,un,by omega,by omega,eq.subset,?_⟩
    rw [eq,sdiff_self]
    exact .empty
  | join dj left right ih jh =>
    rcases union_nonempty.mp ne with l|r
    · exact (ih l).more dj right
    rw [union_comm]
    exact (jh r).more dj.symm left

private theorem seed_of_portions (h : Portions D R) (ne : R.Nonempty) : Seed D R := by
  cases h with
  | even e => exact seed_of_even e ne
  | @odd T m S g dj rest =>
    have := g.positive
    have := g.size
    have := g.cheap
    refine ⟨T,g.unique,by omega,by omega,subset_union_left,?_⟩
    rwa [union_sdiff_cancel_left dj]

variable [Fintype V] {X Y : Finset V}

theorem admissible_finish (opt : Optimum G X) (run : Run D X Y)
    (hn : 4 ≤ Fintype.card V) (odd : Fintype.card V % 2 = 1)
    (degree : ∀ a ∈ X, 2 ≤ (neighbors G {a}).card)
    (lo : (neighbors G Y).card + 1 ≤ Y.card) (hi : Y.card ≤ (neighbors G Y).card + 2)
    (ad : Admissible D.costs Y) (part : Portions D (univ \ (Y ∪ neighbors G Y))) :
    WithinBound G := by
  have ne := card_pos.mp (show 0 < Y.card by omega)
  have hs := degree_bound degree run.subset ne
  by_cases out : (univ \ (Y ∪ neighbors G Y)).Nonempty
  · obtain ⟨T,un,size,cost,inside,rest⟩ := seed_of_portions part out
    obtain ⟨g,pot⟩ := ad
    obtain ⟨_,matrix⟩ := source_shift D ne g pot
    obtain ⟨_,norm⟩ := matrix.normalize (card_pos.mp (by omega))
    exact OpenList.omit_even (e:=1) norm hs (by omega) lo T un size inside (by omega) rest
  have eq : Y ∪ neighbors G Y = univ := by
    apply eq_univ_of_forall
    intro v
    by_contra h
    exact out ⟨v,mem_sdiff.mpr ⟨mem_univ _,h⟩⟩
  have same : Y = X := by
    refine Subset.antisymm run.subset ?_
    intro x hx
    have h : x ∈ Y ∪ neighbors G Y := eq.symm ▸ mem_univ x
    rcases mem_union.mp h with m|m
    · exact m
    obtain ⟨a,ha,e⟩ := mem_neighbors.mp m
    exact (opt.independent a (run.subset ha) x hx e).elim
  have total := card_union_of_disjoint run.terminal.toStage.disjoint
  rw [eq,card_univ] at total
  have one : Y.card = (neighbors G Y).card + 1 := by omega
  rw [same] at one
  exact opt.one_word one D hn

end
end KitaevTours.Surplus
