import Conjectures.KitaevNoLinks

/-! Concatenate the words from mutually nonadjacent pieces. The graph
and the orientation remain fixed throughout. -/

namespace KitaevTours
open Finset Last
open scoped Classical
noncomputable section

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {D : SemiTransitive G} {R : Finset V} {k : ℕ} {w : List V}

theorem OnSet.represent (h : OnSet G univ k w) (hk : 0 < k) :
    (∀ x, w.count x = k) ∧ Represents G w := by
  have count := fun x => h.copies x (mem_univ x)
  refine ⟨count,fun x => List.count_pos_iff.mp (by rw [count]; exact hk),fun x y ne => ?_⟩
  rw [← alternates_iff ne,h.adj x (mem_univ x) y (mem_univ y) ne]

variable (hk : 2 ≤ k)
include hk

private theorem family_word (ts : List (Tour V)) (fam : Family D.costs R ts)
    (sep : ts.Pairwise (Separate D.costs)) (closed : SemiTransitive.Closed G R)
    (room : R.card ≤ 2*k) : ∃ w, OnSet G R k w := by
  induction ts generalizing R with
  | nil =>
    have e : R = ∅ := by
      ext x
      rw [← fam.cover]
      simp
    rw [e]
    exact ⟨[],by constructor <;> simp⟩
  | cons T ts ih =>
    let P := T.nodes.toFinset
    let Q := (ts.flatMap Tour.nodes).toFinset
    have eq : R = P ∪ Q := by
      ext x
      rw [← fam.cover,List.flatMap_cons,List.mem_append,mem_union]
      simp [P,Q]
    have un := fam.unique
    rw [List.flatMap_cons] at un
    obtain ⟨ut,us,dj⟩ := List.nodup_append'.mp un
    have distinct : Disjoint P Q := disjoint_left.mpr fun _ hx hy =>
      dj (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy)
    have ht := fam.tours T List.mem_cons_self
    have rest : Family D.costs Q ts :=
      ⟨fun t m => fam.tours t (List.mem_cons_of_mem _ m),us,fun _ => List.mem_toFinset.symm⟩
    obtain ⟨apart,tail⟩ := List.pairwise_cons.mp sep
    have no (x) (hx : x ∈ P) (y) (hy : y ∈ Q) : ¬G.Adj x y := by
      obtain ⟨U,m,b⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hy)
      exact no_link ht (rest.tours U m) (rest.nodup m) (apart U m)
        x (List.mem_toFinset.mp hx) y b
    rw [eq] at closed room ⊢
    rw [card_union_of_disjoint distinct] at room
    have cp : SemiTransitive.Closed G P := fun x hx y adj =>
      (mem_union.mp (closed x (mem_union_left _ hx) y adj)).resolve_right fun hy => no x hx y hy adj
    have cq : SemiTransitive.Closed G Q := fun y hy x adj =>
      (mem_union.mp (closed y (mem_union_right _ hy) x adj)).resolve_left fun hx =>
        no x hx y hy adj.symm
    obtain ⟨b,hb⟩ := ih rest tail cq (by omega)
    have len : P.card = T.nodes.length := List.toFinset_card_of_nodup ut
    have price : T.price D.costs ≤ k := by have := ht.cheap; omega
    obtain ⟨a,ha⟩ := D.pad (S:=P) T.root T.tail (fun _ m => List.mem_toFinset.mp m) price
    exact ⟨_,ha.concat hb distinct cp hk⟩

theorem SemiTransitive.EvenCover.word (even : D.EvenCover R)
    (closed : SemiTransitive.Closed G R) (room : R.card ≤ 2*k) :
    ∃ w, OnSet G R k w := by
  obtain ⟨_,f⟩ := family_of_even even
  obtain ⟨ts,h,sep⟩ := f.reduce
  exact family_word hk ts h sep closed room

end
end KitaevTours
