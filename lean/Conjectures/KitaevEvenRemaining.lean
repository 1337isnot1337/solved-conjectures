import Conjectures.KitaevEvenWord
import Conjectures.KitaevLastOdd

/-! Realize a partition at the ceiling budget on any closed set.
This includes the complement of an arbitrary set of isolates. -/

namespace KitaevTours.Surplus
open Finset Last
open scoped Classical
noncomputable section

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {D : SemiTransitive G} {R X : Finset V} {k : ℕ}

theorem Portions.word (h : Portions D R) (hk : 2 ≤ k)
    (closed : SemiTransitive.Closed G R) (room : R.card ≤ 2*k) :
    ∃ w, OnSet G R k w := by
  cases h with
  | even even => exact even.word hk closed room
  | @odd T m S good dj even =>
    obtain ⟨ts,fam⟩ := family_of_even even
    have un : (T.nodes ++ ts.flatMap Tour.nodes).Nodup := List.nodup_append'.mpr
      ⟨good.unique,fam.unique,fun _ hx hy =>
        disjoint_left.mp dj (List.mem_toFinset.mpr hx) ((fam.cover _).mp hy)⟩
    have size : 2 ≤ T.nodes.length := by have := good.positive; rw [good.size]; omega
    obtain ⟨W,p,cost⟩ := absorb ts size good.size (Nat.le_succ_of_le good.cheap) fam.tours un
    have len := p.length_eq
    rw [List.length_append,fam.card] at len
    rw [card_union_of_disjoint dj,List.toFinset_card_of_nodup good.unique] at room
    have price : W.price D.costs ≤ k := by omega
    apply D.pad W.root W.tail _ price
    intro x hx
    change x ∈ W.nodes
    rw [p.mem_iff,List.mem_append,fam.cover]
    simpa using hx

theorem Portions.full (h : Portions D univ) (hk : 2 ≤ k) (room : Fintype.card V ≤ 2*k) :
    ∃ w : List V, (∀ x, w.count x = k) ∧ Represents G w := by
  obtain ⟨w,hw⟩ := h.word hk (by simp [SemiTransitive.Closed]) (by rwa [card_univ])
  exact ⟨w,hw.represent (by omega)⟩

private theorem isolates (D : SemiTransitive G) (hk : 2 ≤ k)
    (iso : ∀ x ∈ X, ∀ y, ¬G.Adj x y) : ∃ w, OnSet G X k w := by
  induction X using Finset.induction_on with
  | empty => exact ⟨[],by constructor <;> simp⟩
  | @insert x X nx ih =>
    obtain ⟨w,hw⟩ := ih fun y hy => iso y (mem_insert_of_mem hy)
    obtain ⟨p,hp⟩ := D.pad (S:={x}) (k:=k) x [] (by simp)
      (by simp [Costs.cost,D.costs.diag])
    have closed : SemiTransitive.Closed G {x} := by
      intro z hz y adj
      rw [mem_singleton.mp hz] at adj
      exact (iso x (mem_insert_self _ _) y adj).elim
    have sep : Disjoint ({x} : Finset V) X := by simpa using nx
    exact ⟨_,by simpa using hp.concat hw sep closed hk⟩

theorem no_neighbors (nil : neighbors G X = ∅)
    (part : Portions D (univ \ (X ∪ neighbors G X))) (hk : 2 ≤ k)
    (room : Fintype.card V ≤ 2*k) :
    ∃ w : List V, (∀ x, w.count x = k) ∧ Represents G w := by
  rw [nil,union_empty] at part
  have iso : ∀ x ∈ X, ∀ y, ¬G.Adj x y := by
    intro x hx y adj
    have h : y ∈ neighbors G X := mem_neighbors.mpr ⟨x,hx,adj⟩
    rw [nil] at h
    exact notMem_empty _ h
  have closed : SemiTransitive.Closed G (univ \ X) := fun x _ y a =>
    mem_sdiff.mpr ⟨mem_univ _,fun hy => iso y hy x a.symm⟩
  obtain ⟨v,hv⟩ := part.word hk closed ((card_le_univ _).trans room)
  obtain ⟨u,hu⟩ := isolates D hk iso
  have sep : Disjoint X (univ \ X) := disjoint_left.mpr fun _ h m => (mem_sdiff.mp m).2 h
  have all := hu.concat hv sep (fun x hx y a => (iso x hx y a).elim) hk
  rw [union_sdiff_of_subset (subset_univ _)] at all
  exact ⟨_,all.represent (by omega)⟩

end
end KitaevTours.Surplus
