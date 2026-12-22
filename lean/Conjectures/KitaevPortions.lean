import Conjectures.KitaevEvenPartition
import Conjectures.KitaevReduction

/-! Pair good odd tours at a charge of one per exchange, leaving at most
one unpaired tour. Balanced tours need no extra cost. -/

namespace KitaevTours.Surplus
open Finset Exposure
open scoped Classical
noncomputable section

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {D : SemiTransitive G}
    {P Q R S : Finset V} {T U : Tour V} {m n : ℕ}

inductive Portions (D : SemiTransitive G) : Finset V → Prop
  | even {R : Finset V} (h : D.EvenCover R) : Portions D R
  | odd {T : Tour V} {m : ℕ} {R : Finset V} (good : Tour.Good D.costs T m)
      (dj : Disjoint T.nodes.toFinset R) (rest : D.EvenCover R) :
      Portions D (T.nodes.toFinset ∪ R)

theorem pair_balanced (a : Tour.Good D.costs T m) (b : Tour.Good D.costs U n)
    (dj : Disjoint T.nodes.toFinset U.nodes.toFinset) :
    D.Balanced (T.nodes.toFinset ∪ U.nodes.toFinset) := by
  have ta := a.size
  have tb := b.size
  have := a.positive
  have := b.positive
  obtain ⟨W,perm,price⟩ := Tour.pair_rule D.costs T U (by omega) (by omega) b.unique
  refine ⟨W.root,W.tail,m+n+1,?_,?_,?_,?_⟩
  · intro x
    change _ ↔ x ∈ W.nodes
    rw [perm.mem_iff,List.mem_append,mem_union,List.mem_toFinset,List.mem_toFinset]
  · rw [card_union_of_disjoint dj,List.toFinset_card_of_nodup a.unique,
      List.toFinset_card_of_nodup b.unique]
    omega
  · change W.nodes.length = _
    rw [perm.length_eq,List.length_append]
    omega
  change W.price D.costs ≤ _
  have := a.cheap
  have := b.cheap
  omega

theorem Portions.add (h : Portions D P) (dj : Disjoint P Q) (other : D.EvenCover Q) :
    Portions D (P ∪ Q) := by
  cases h with
  | even e => exact .even (.join dj e other)
  | odd good apart even =>
    obtain ⟨x,y⟩ := disjoint_union_left.mp dj
    rw [union_assoc]
    exact .odd good (disjoint_union_right.mpr ⟨apart,x⟩) (.join y even other)

theorem Portions.join (h : Portions D P) (dj : Disjoint P Q) (k : Portions D Q) :
    Portions D (P ∪ Q) := by
  cases k with
  | even e => exact h.add dj e
  | @odd U n S b sep right =>
    cases h with
    | even e =>
      rw [union_comm]
      exact (Portions.odd b sep right).add dj.symm e
    | @odd T m R a apart left =>
      obtain ⟨x,y⟩ := disjoint_union_left.mp dj
      obtain ⟨tu,ts⟩ := disjoint_union_right.mp x
      obtain ⟨ru,rs⟩ := disjoint_union_right.mp y
      have cross : Disjoint (T.nodes.toFinset ∪ U.nodes.toFinset) (R ∪ S) :=
        disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨apart,ts⟩,
          disjoint_union_right.mpr ⟨ru.symm,sep⟩⟩
      rw [show T.nodes.toFinset ∪ R ∪ (U.nodes.toFinset ∪ S) =
        T.nodes.toFinset ∪ U.nodes.toFinset ∪ (R ∪ S) by ac_rfl]
      exact .even (.join cross (.balanced (pair_balanced a b tu)) (.join rs left right))

theorem Portions.covered (h : Covered G D.costs R) : Portions D R := by
  obtain ⟨T,m,good,sub,f,matchR⟩ := h
  have step := Portions.odd good (show Disjoint T.nodes.toFinset (R \ T.nodes.toFinset)
    from disjoint_left.mpr fun _ ht hr => (mem_sdiff.mp hr).2 ht)
    (SemiTransitive.EvenCover.matching D matchR)
  rwa [union_sdiff_of_subset sub] at step

end
end KitaevTours.Surplus
