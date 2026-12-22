import Conjectures.KitaevChunks
import Conjectures.KitaevPortions

/-! A single odd tour can absorb all balanced even tours while staying
within the ceiling of half the combined length. -/

namespace KitaevTours.Last
open Surplus Finset
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V} {D : SemiTransitive G}
    {F : Costs V} {T : Tour V} {m : ℕ} {R : Finset V}

theorem absorb (ts : List (Tour V)) (hs : 2 ≤ T.nodes.length)
    (len : T.nodes.length = 2*m+1) (cost : T.price F ≤ m+1)
    (all : ∀ t ∈ ts, Half F t) (un : (T.nodes ++ ts.flatMap Tour.nodes).Nodup) :
    ∃ W : Tour V, W.nodes.Perm (T.nodes ++ ts.flatMap Tour.nodes) ∧
      2 * W.price F ≤ W.nodes.length + 1 := by
  induction ts generalizing T m with
  | nil =>
    refine ⟨T,by simp,?_⟩
    omega
  | cons U ts ih =>
    have hu := all U List.mem_cons_self
    rw [List.flatMap_cons] at un ⊢
    have uniq := (List.nodup_append'.mp (List.nodup_append'.mp un).2.1).1
    obtain ⟨W,p,bd⟩ := merge_odd hs hu.large uniq len hu.even cost hu.cheap
    have q : (W.nodes ++ ts.flatMap Tour.nodes).Perm
        (T.nodes ++ (U.nodes ++ ts.flatMap Tour.nodes)) := by
      rw [← List.append_assoc]
      exact p.append_right _
    have l := p.length_eq
    rw [List.length_append] at l
    have le : W.nodes.length = 2 * (m + U.nodes.length/2) + 1 := by
      have := hu.even
      omega
    obtain ⟨Z,r,c⟩ := ih (T:=W) (by omega) le (by omega)
      (fun t ht => all t (List.mem_cons_of_mem _ ht)) (q.nodup_iff.mpr un)
    exact ⟨Z,r.trans q,c⟩

variable [DecidableEq V]

theorem odd_cuts (good : Tour.Good D.costs T m) (dj : Disjoint T.nodes.toFinset R)
    (even : D.EvenCover R) :
    ∃ ps, Cuts D (T.nodes.toFinset ∪ R) ps (((T.nodes.toFinset ∪ R).card + 1) / 2) := by
  obtain ⟨ts,fam⟩ := family_of_even even
  have size : 2 ≤ T.nodes.length := by have := good.positive; rw [good.size]; omega
  have un : (T.nodes ++ ts.flatMap Tour.nodes).Nodup := List.nodup_append'.mpr
    ⟨good.unique,fam.unique,fun x hx hy =>
      disjoint_left.mp dj (List.mem_toFinset.mpr hx) ((fam.cover x).mp hy)⟩
  obtain ⟨W,p,le⟩ := absorb ts size good.size (Nat.le_succ_of_le good.cheap) fam.tours un
  have len := p.length_eq
  rw [List.length_append,fam.card] at len
  obtain ⟨c,cut⟩ := opening D W (by omega) (p.nodup_iff.mpr un)
  refine ⟨[c],?_,?_,by simp,?_⟩
  · intro d hd
    rw [List.mem_singleton.mp hd]
    exact cut.positive
  · intro x
    simp only [mem_union,List.mem_toFinset,List.mem_singleton,exists_eq_left]
    rw [cut.perm.mem_iff,p.mem_iff,List.mem_append,fam.cover]
  rw [card_union_of_disjoint dj,List.toFinset_card_of_nodup good.unique]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,cut.price]
  omega

theorem cuts_of_portions (h : Portions D R) :
    ∃ ps, Cuts D R ps ((R.card + 1) / 2) := by
  cases h with
  | even even =>
    obtain ⟨ps,p⟩ := even_cuts even
    exact ⟨ps,{ p with bound := p.bound.trans (by omega) }⟩
  | odd good dj even => exact odd_cuts good dj even

variable [Fintype V] {X : Finset V}

theorem large_surplus (none : NoTwoTwo D X) (dj : Disjoint X (neighbors G X))
    (pos : (neighbors G X).Nonempty) (gap : (neighbors G X).card + 3 ≤ X.card)
    (part : Portions D (univ \ (X ∪ neighbors G X))) :
    ∃ out : List V, (∀ x, out.count x = Fintype.card V / 2) ∧ Represents G out := by
  obtain ⟨ps,cuts⟩ := cuts_of_portions part
  have card := card_le_univ (X ∪ neighbors G X)
  rw [card_union_of_disjoint dj] at card
  have := card_pos.mpr pos
  apply cuts.word none dj pos (by omega)
  rw [card_sdiff_of_subset (subset_univ _),card_univ,card_union_of_disjoint dj]
  omega

end
end KitaevTours.Last
