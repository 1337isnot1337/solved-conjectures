import Conjectures.KitaevBipartiteRoute
import Conjectures.KitaevAssignment

/-! The empty remainder at surplus one, including the case in which
the normalized order has no comparable outside letters. -/

namespace KitaevTours.Bipartite
open Finset Surplus Costs OpenList
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {D F : Costs V} {A : Finset V} {i j z x y : V}
    {h : V → ℕ} {w : List V}

private theorem chain (H : Flat G A D F) (j z : V) (hz : z ∉ A)
    (t : ℕ) (i : V) (xs : List V) (un : (i :: xs).Nodup)
    (outside : ∀ x ∈ i :: xs, x ∉ A) (last : z ∉ xs) (endpt : xs = [] → i ≠ z) :
    ∃ w, F.Walk (base i t) (base z (t + (i :: xs).length)) w ∧
      ∀ x ∈ i :: xs, Round G A j (base i t) w x := by
  induction xs generalizing i t with
  | nil =>
    obtain ⟨w,hw,r⟩ := round H (outside i List.mem_cons_self) hz (endpt rfl) j t
    exact ⟨w,hw,fun x hx => by rwa [List.mem_singleton.mp hx]⟩
  | cons v vs ih =>
    have out (x) (hx : x ∈ v :: vs) := outside x (List.mem_cons_of_mem _ hx)
    obtain ⟨nn,unique⟩ := List.nodup_cons.mp un
    have ne : i ≠ v := fun e => nn (List.mem_cons.mpr (.inl e))
    obtain ⟨w,hw,r⟩ := round H (outside i List.mem_cons_self) (out v List.mem_cons_self) ne j t
    obtain ⟨p,hp,rest⟩ := ih (t+1) v unique out
      (fun h => last (List.mem_cons_of_mem _ h)) (fun _ e => last (List.mem_cons.mpr (.inl e.symm)))
    have eq : t + (i :: v :: vs).length = t + 1 + (v :: vs).length := by simp; omega
    rw [eq]
    refine ⟨w ++ p,F.join hw hp,fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl|hx
    · obtain ⟨s,seen⟩ := r
      exact ⟨s,fun k hk => (seen k hk).left p⟩
    obtain ⟨s,seen⟩ := rest x hx
    exact ⟨s,fun k hk => (seen k hk).right hw.1⟩

private theorem cross (hx : x ∈ A) (hy : y ∉ A) (visit : Round G A j h w y)
    (alt : Alternates x y w) : G.Adj x y := by
  by_contra no
  obtain ⟨s,seen⟩ := visit
  have e := (seen (width V) (by omega)).spread (seen _ le_rfl) alt
  have a := nonadjacent j no
  have b : turn G j y x < 2*width V+2 := by omega
  have c : ¬2*width V+2 ≤ width V := by omega
  have d : ¬2*width V+2 ≤ 2*width V+1 := by omega
  simp only [state,ite_eq_left hx,ite_eq_right hy,ite_true,ite_eq_left a,ite_eq_left b,
    ite_eq_right c,ite_eq_right d,le_refl] at e
  omega

private theorem separated (hx : x ∉ A) (hy : y ∉ A) (ne : x ≠ y)
    (p : Round G A j h w x) (q : Round G A j h w y) (alt : Alternates x y w) : False := by
  obtain ⟨s,seen⟩ := p
  obtain ⟨u,other⟩ := q
  have e := (other 0 (by omega)).spread (seen 0 (by omega)) alt
  rw [first G j hy,first G j hx] at e
  simp only [base,ite_eq_right ne,ite_eq_right ne.symm,ite_true] at e
  omega

private theorem ahead (H : Flat G A D F) (has : ∀ a ∈ A, ∃ z ∉ A, G.Adj a z)
    (hj : j ∉ A) (hi : i ∉ A) (ne : i ≠ j)
    (all : ∀ v ∉ A, Round G A j h w v) (hx : x ∈ A) (hy : y ∈ A) (diff : x ≠ y) :
    ∃ g, Hit h w g ∧ g x = g y + 1 := by
  obtain ⟨z,hz,small⟩ := earlier H.independent has hj hi ne hy diff
  obtain ⟨s,seen⟩ := all z hz
  have b := bound G j z y
  refine ⟨_,seen (turn G j z y) (by omega),?_⟩
  simp [state,hx,hy,small]

theorem word (H : Flat G A D F) (has : ∀ a ∈ A, ∃ z ∉ A, G.Adj a z)
    (large : 2 ≤ (univ \ A).card) :
    ∃ out : List V, (∀ x, out.count x = (univ \ A).card) ∧ Represents G out := by
  let B := univ \ A
  obtain ⟨j,hj,i,hi,ne⟩ := one_lt_card.mp (show 1 < B.card from large)
  have nj := (mem_sdiff.mp hj).2
  have ni := (mem_sdiff.mp hi).2
  have mem (x : V) : x ∈ B.toList ↔ x ∉ A := by simp [B]
  have len : B.toList.length = B.card := length_toList _
  have unique := B.nodup_toList
  change 2 ≤ B.card at large
  generalize B.toList = xs at mem len unique
  cases xs with
  | nil => simp at len; omega
  | cons v vs =>
    have outside (x) := (mem x).mp
    have nv := outside v List.mem_cons_self
    have long : vs ≠ [] := by intro h; simp [h] at len; omega
    obtain ⟨w,walk,visits⟩ := chain H j v nv 0 v vs unique outside
      (List.nodup_cons.mp unique).1 (fun e => (long e).elim)
    have all (x) (hx : x ∉ A) := visits x ((mem x).mpr hx)
    have count (x : V) : w.count x = B.card := by
      have e := congrFun walk.1 x
      simp only [after,base,zero_add,len] at e
      split at e <;> omega
    refine ⟨w,count,fun x => List.count_pos_iff.mp (by rw [count]; omega),?_⟩
    intro x y diff
    rw [← alternates_iff diff]
    refine ⟨fun alt => ?_,fun e => F.edge_alternates walk x y ((H.graph x y diff).mpr e)⟩
    by_cases hx : x ∈ A
    · by_cases hy : y ∈ A
      · obtain ⟨g,p,a⟩ := ahead H has nj ni ne.symm all hx hy diff
        obtain ⟨f,q,b⟩ := ahead H has nj ni ne.symm all hy hx diff.symm
        have := p.spread q alt
        omega
      exact cross hx hy (all y hy) alt
    by_cases hy : y ∈ A
    · exact (cross hy hx (all x hx) (fun l m r e => (alt l m r e).symm)).symm
    exact (separated hx hy diff (all x hx) (all y hy) alt).elim

end
end KitaevTours.Bipartite

namespace KitaevTours.Surplus
open Finset
open scoped Classical

theorem Optimum.one_empty {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {A : Finset V} (h : Optimum G A) (one : A.card = (neighbors G A).card + 1)
    (empty : ¬(univ \ (A ∪ neighbors G A)).Nonempty)
    (D : SemiTransitive G) (hn : 4 ≤ Fintype.card V) :
    ∃ out : List V, (∀ x, out.count x = Fintype.card V / 2) ∧ Represents G out := by
  have eq : univ \ A = neighbors G A := by
    ext x
    constructor
    · intro hx
      by_contra no
      exact empty ⟨x,mem_sdiff.mpr ⟨mem_univ _,fun e =>
        (mem_union.mp e).elim (mem_sdiff.mp hx).2 no⟩⟩
    intro hx
    exact mem_sdiff.mpr ⟨mem_univ _,disjoint_right.mp h.disjoint hx⟩
  have num := card_sdiff_of_subset (subset_univ A)
  rw [eq,card_univ] at num
  have le := card_le_univ A
  have size : 2 ≤ (neighbors G A).card := by omega
  have ne := card_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2) size)
  have half : (univ \ A).card = Fintype.card V / 2 := by rw [eq]; omega
  rcases h.one_normalized one ne D hn with word|⟨F,norm⟩
  · exact word
  by_cases flat : ∀ x ∉ A, ∀ y ∉ A, x ≠ y → F.c x y ≠ 0
  · have sub : neighborsIn G A (neighbors G A) ⊆ A := filter_subset _ _
    have full : neighborsIn G A (neighbors G A) = A :=
      eq_of_subset_of_card_le sub (by have := h.strict_hall _ (Subset.refl _) ne; omega)
    have has (x) (hx : x ∈ A) : ∃ y ∉ A, G.Adj x y := by
      rw [← full] at hx
      obtain ⟨_,y,hy,e⟩ := mem_within.mp hx
      exact ⟨y,disjoint_right.mp h.disjoint hy,e.symm⟩
    rw [← half]
    exact Bipartite.word (D:=D.costs) (F:=F) ⟨norm,flat⟩ has (by rw [eq]; exact size)
  push Not at flat
  obtain ⟨x,hx,y,hy,ne',zero⟩ := flat
  exact OpenList.comparable norm hy hx ne'.symm zero half.le

end KitaevTours.Surplus
