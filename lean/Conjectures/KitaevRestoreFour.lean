import Conjectures.KitaevRegrow
import Conjectures.KitaevFourLetters

/-!
# Restoring the four exposed letters

Use the first step on a directed path between the first two comparable
letters. If its endpoint is on the current tour, insert all four letters
immediately before it. Otherwise break its matching edge and leave the
other endpoint as the root of one more tree.
-/

namespace KitaevTours.Surplus
open Finset Exposure
open scoped Classical
noncomputable section

variable {V : Type*} {G H : SimpleGraph V} {D : SemiTransitive G}
    {X Y K : Finset V} {a b c d s : V}

private theorem before (F : Costs V) (u z : V) (vs : List V) (hs : s ∈ vs ++ [z])
    (free : F.c b s = 0) (price : F.c c b + F.c d c + F.c a d + F.c s a = 2) :
    ∃ ys, ys.Perm (vs ++ [a,b,c,d]) ∧ F.cost u z ys ≤ F.cost u z vs + 2 := by
  induction vs generalizing u with
  | nil =>
    have eq := List.mem_singleton.mp hs
    subst z
    refine ⟨[b,c,d,a],List.perm_append_comm (l₁ := [b,c,d]) (l₂ := [a]),?_⟩
    have := F.tri b s u
    simp only [Costs.cost]
    omega
  | cons v vs ih =>
    rw [List.cons_append] at hs
    rcases List.mem_cons.mp hs with eq|tail
    · subst s
      refine ⟨b :: c :: d :: a :: v :: vs,?_,?_⟩
      · apply List.perm_iff_count.mpr
        intro x
        simp only [List.count_cons,List.count_nil,List.count_append]
        omega
      have := F.tri b v u
      simp only [Costs.cost]
      omega
    obtain ⟨ys,p,h⟩ := ih v tail
    exact ⟨v :: ys,p.cons _,by simp only [Costs.cost]; omega⟩

variable [DecidableEq V]

/-- A pair of good tours, one tree and a matching of all other
available vertices. -/
def Double (D : SemiTransitive G) (H : SimpleGraph V) (X Y : Finset V) : Prop :=
  ∃ (T U : Tour V) (p q : ℕ) (r : V) (A B : Finset V),
    Tour.Good D.costs T p ∧ Tour.Good D.costs U q ∧
    Disjoint T.nodes.toFinset U.nodes.toFinset ∧
    T.nodes.toFinset ∪ U.nodes.toFinset ⊆ Y ∧
    Active G H X Y (T.nodes.toFinset ∪ U.nodes.toFinset) {r} A B

theorem TwoTwo.restore (h : TwoTwo D a b c d)
    (key : [a,b,c,d].toFinset = K) (marked : K ⊆ X) (inside : K ⊆ Y)
    (zone : Region G H X Y) (done : Covered H D.costs (Y \ K)) :
    Covered H D.costs Y ∨ Double D H X Y := by
  obtain ⟨T,k,good,sub,m,paired⟩ := done
  have ak : a ∈ K := by rw [← key]; simp
  have ax := marked ak
  have ne : a ≠ b := fun e => (List.nodup_cons.mp h.unique).1 (by simp [e])
  obtain ⟨s,arc,reach⟩ := h.first.cases_head.resolve_left ne
  have edge := D.adj.mpr (.inl arc)
  have sy := zone.closed a ax (inside ak) s edge
  have sx : s ∉ X := fun hs => zone.independent a ax s hs edge
  have sk : s ∉ K := fun hs => sx (marked hs)
  have ty : T.nodes.toFinset ⊆ Y := sub.trans sdiff_subset
  have tk : Disjoint T.nodes.toFinset K :=
    disjoint_left.mpr fun _ ht => (mem_sdiff.mp (sub ht)).2
  have sa : D.costs.c s a = 0 := ite_eq_left (Relation.ReflTransGen.single arc)
  have bs : D.costs.c b s = 0 := ite_eq_left reach
  have ba : D.costs.c b a = 0 := ite_eq_left h.first
  have price := h.cost
  by_cases st : s ∈ T.nodes.toFinset
  · have hit : s ∈ T.tail ++ [T.root] :=
      List.perm_append_comm.mem_iff.mpr (List.mem_toFinset.mp st)
    obtain ⟨ys,perm,bound⟩ := before (a := a) (c := c) (d := d)
      D.costs T.root T.root T.tail hit bs (by omega)
    let W : Tour V := ⟨T.root,ys⟩
    have pw : W.nodes.Perm (T.nodes ++ [a,b,c,d]) := perm.cons _
    have unique : W.nodes.Nodup := by
      refine pw.nodup_iff.mpr (List.nodup_append'.mpr ⟨good.unique,h.unique,?_⟩)
      intro v hv hv'
      exact disjoint_left.mp tk (List.mem_toFinset.mpr hv) (key ▸ List.mem_toFinset.mpr hv')
    have eq : W.nodes.toFinset = T.nodes.toFinset ∪ K := by
      rw [List.toFinset_eq_of_perm _ _ pw,List.toFinset_append,key]
    have cost : W.price D.costs ≤ k + 2 := bound.trans (Nat.add_le_add_right good.cheap 2)
    refine .inl ⟨W,k+2,⟨unique,?_,by omega,cost⟩,by rw [eq]; exact union_subset ty inside,m,?_⟩
    · rw [pw.length_eq,List.length_append,good.size]
      simp only [List.length_cons,List.length_nil]
      omega
    have rest : Y \ W.nodes.toFinset = (Y \ K) \ T.nodes.toFinset := by
      rw [eq]
      ext z
      simp only [mem_sdiff,mem_union]
      tauto
    rw [rest]
    exact paired
  have hs := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨sy,sk⟩,st⟩
  obtain ⟨hm,_,e⟩ := paired s hs
  have mx : m s ∈ X := (zone.safe e).2.1 a ax edge
  obtain ⟨hm',mt⟩ := mem_sdiff.mp hm
  obtain ⟨my,mk⟩ := mem_sdiff.mp hm'
  let U : Tour V := ⟨a,[s,b,c,d]⟩
  have eq : U.nodes.toFinset = insert s K := by
    rw [← key]
    ext x
    simp only [List.mem_toFinset,mem_insert,U,Tour.nodes,List.mem_cons,List.not_mem_nil]
    tauto
  have unique : U.nodes.Nodup := by
    have hn := h.unique
    rw [← key] at sk
    simp [U,Tour.nodes] at sk hn ⊢
    grind
  have cheap : U.price D.costs ≤ 2 := by
    simp only [U,Tour.price,Costs.cost]
    omega
  refine .inr ⟨T,U,k,2,m s,{m s},∅,good,⟨unique,rfl,by omega,cheap⟩,?_,?_,
    .roots,singleton_subset_iff.mpr mx,?_,?_,m,?_⟩
  · rw [eq]
    exact disjoint_insert_right.mpr ⟨st,tk⟩
  · rw [eq]
    exact union_subset ty (insert_subset sy inside)
  · rw [union_empty]
    exact singleton_subset_iff.mpr my
  · rw [union_empty,eq]
    simp [mt,mk,e.ne.symm]
  have rest : Y \ ((T.nodes.toFinset ∪ U.nodes.toFinset) ∪ ({m s} ∪ ∅)) =
      ((Y \ K) \ T.nodes.toFinset) \ {s,m s} := by
    rw [union_empty,eq]
    ext z
    simp only [mem_sdiff,mem_union,mem_insert,mem_singleton]
    tauto
  rw [rest]
  exact OpenList.remove_pair paired hs

end
end KitaevTours.Surplus
