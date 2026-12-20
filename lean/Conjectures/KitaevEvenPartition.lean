import Conjectures.KitaevEvenInsert
import Conjectures.KitaevOpenCut

/-! A disjoint union of balanced even tours can be added to the
complement of an open list. This includes any matched pairs. -/

namespace KitaevTours
open Finset Surplus
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V} {D : SemiTransitive G}
    {F : Costs V} {A R S : Finset V} {mate : V → V}

namespace SemiTransitive
variable [DecidableEq V]

inductive EvenCover (D : SemiTransitive G) : Finset V → Prop where
  | empty : EvenCover D ∅
  | balanced {R : Finset V} : D.Balanced R → EvenCover D R
  | join {P Q : Finset V} : Disjoint P Q → EvenCover D P → EvenCover D Q → EvenCover D (P ∪ Q)

theorem EvenCover.pair (D : SemiTransitive G) {x y : V} (adj : G.Adj x y) :
    D.EvenCover {x,y} := by
  refine .balanced ⟨x,[y],1,by simp,by simp [adj.ne],rfl,?_⟩
  rw [Costs.cost,Costs.cost,add_comm,(D.pair_iff _ _ adj.ne).mpr adj]

theorem EvenCover.even (h : D.EvenCover R) : 2 * (R.card/2) = R.card := by
  induction h with
  | empty => simp
  | balanced h =>
    obtain ⟨_,_,_,_,hc,_,_⟩ := h
    omega
  | join dj _ _ ih₁ ih₂ =>
    rw [card_union_of_disjoint dj]
    omega


theorem EvenCover.matching (D : SemiTransitive G) (hm : MatchingOn G R mate) :
    D.EvenCover R := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    by_cases he : R.Nonempty
    · obtain ⟨x,hx⟩ := he
      obtain ⟨hy,_,e⟩ := hm x hx
      have sub : {x,mate x} ⊆ R := insert_subset hx (singleton_subset_iff.mpr hy)
      have hh := ih _ (sdiff_ssubset sub ⟨x,mem_insert_self _ _⟩) (OpenList.remove_pair hm hx)
      have h := join (show Disjoint {x,mate x} (R \ {x,mate x}) from
        disjoint_left.mpr fun _ hp hq => (mem_sdiff.mp hq).2 hp) (pair D e) hh
      rwa [union_sdiff_of_subset sub] at h
    rw [not_nonempty_iff_eq_empty.mp he]
    exact .empty

theorem Balanced.tour (h : D.Balanced R) :
    ∃ (T : Tour V) (m : ℕ), T.nodes.Nodup ∧ (∀ x, x ∈ T.nodes ↔ x ∈ R) ∧
      T.nodes.length = 2*m ∧ R.card = 2*m ∧ T.price D.costs ≤ m := by
  obtain ⟨u,vs,m,mem,hc,hl,cheap⟩ := h
  have eq : (u :: vs).toFinset = R := by ext x; rw [List.mem_toFinset,mem]
  refine ⟨⟨u,vs⟩,m,?_,fun x => (mem x).symm,hl,hc,cheap⟩
  change (u :: vs).Nodup
  apply Multiset.coe_nodup.mp
  apply Multiset.toFinset_card_eq_card_iff_nodup.mp
  change (u :: vs).toFinset.card = (u :: vs).length
  rw [eq,hc,List.length_cons,hl]

end SemiTransitive

namespace OpenList
variable [Fintype V] [DecidableEq V]

theorem fill_even (H : Normalized G A D.costs F) (even : D.EvenCover R)
    (away : ∀ x ∈ R, x ∉ A ∧ x ∉ S) {xs : List V} (fresh : ∀ x ∈ R, x ∉ xs)
    (un : xs.Nodup) {r : ℕ} (bd : price G S F xs ≤ r) (size : xs.length ≤ 2*r+2) :
    ∃ ys : List V, ys.Nodup ∧ (∀ x, x ∈ ys ↔ x ∈ xs ∨ x ∈ R) ∧
      ys.length = xs.length + R.card ∧ price G S F ys ≤ r + R.card/2 := by
  induction even generalizing xs r with
  | empty => exact ⟨xs,un,by simp,by simp,by simpa using bd⟩
  | @balanced R h =>
    obtain ⟨T,m,ut,mem,len,card,cheap⟩ := h.tour
    have ha (x) (hx : x ∈ T.nodes) := away x ((mem x).mp hx)
    have cost : T.price F ≤ m := by rw [H.tours T (fun x hx => (ha x hx).1)]; exact cheap
    obtain ⟨ys,p,small⟩ := insert_even H.graph T (fun x hx => (ha x hx).2) len cost xs bd size
    refine ⟨ys,p.nodup_iff.mpr (List.nodup_append'.mpr ⟨ut,un,?_⟩),?_,?_,by omega⟩
    · exact fun x hx => fresh x ((mem x).mp hx)
    · intro x
      rw [p.mem_iff,List.mem_append,mem,or_comm]
    rw [p.length_eq,List.length_append,len,card,add_comm]
  | @join P Q dj left _ ih₁ ih₂ =>
    obtain ⟨zs,uz,mz,lz,bz⟩ := ih₁ (fun x h => away x (mem_union_left _ h))
      (fun x h => fresh x (mem_union_left _ h)) un bd size
    have clean (x) (hx : x ∈ Q) : x ∉ zs :=
      fun h => ((mz x).mp h).elim (fresh x (mem_union_right _ hx)) (disjoint_right.mp dj hx)
    have ep := left.even
    obtain ⟨ys,uy,my,ly,by'⟩ := ih₂ (fun x h => away x (mem_union_right _ h)) clean
      uz bz (by omega)
    rw [card_union_of_disjoint dj]
    exact ⟨ys,uy,fun x => by rw [my,mz,mem_union,or_assoc],by omega,by omega⟩

end OpenList

end
end KitaevTours
