import GPTopSelect

/-!
# Adjoining a vertex to two anticomplete sets

Reverse the old transitive orientation on the distant set A. This
makes the common vertex v a sink. On each clique of N order the
neighbours of v first, so adjoining v as a sink preserves transitivity
on both sides simultaneously.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U D : Arcs V}
  {J N A : Finset V} {v : V}

/-- A transitive set with source v can be enlarged by a whole cluster
graph N if there are no edges from N to the set apart from v. -/
theorem cluster_merge (sym : ∀ x y, U x y ↔ U y x) (loopless : ∀ x, ¬ U x x)
    (o : Orients U D) (nj : N ⊆ J) (aj : A ⊆ J) (vj : v ∈ J)
    (vn : v ∉ N) (va : v ∉ A) (dis : Disjoint N A)
    (sep : ∀ x ∈ N, ∀ y ∈ A, ¬ U x y) (cl : ¬ ContainsP3 U N)
    (tr : TransitiveOn D (insert v A)) (src : ∀ x ∈ A, U v x → D v x) :
    A.card + 1 + N.card ≤ cap U J := by
  classical
  obtain ⟨K, ok, key, chain⟩ := key_order sym loopless (fun x => if U x v then 1 else 0)
  let F : Arcs V := fun x y => if x ∈ N ∧ y ∈ N then K x y else D y x
  have of' : Orients U F := by
    intro x y
    by_cases h : x ∈ N ∧ y ∈ N
    · simpa [F, h.1, h.2] using ok x y
    have rev : ¬ (y ∈ N ∧ x ∈ N) := fun k => h k.symm
    simpa [F, h, rev, Bip.rev] using Bip.orients_rev sym o x y
  have side {x y : V} (hx : x ∈ N ∪ A) (hy : y ∈ N ∪ A) (xy : F x y) :
      x ∈ N ↔ y ∈ N := by
    have edge := (of' x y).1 xy
    exact ⟨fun xn => (mem_union.mp hy).resolve_right (fun ya => sep x xn y ya edge),
      fun yn => (mem_union.mp hx).resolve_right (fun xa => sep y yn x xa ((sym _ _).mp edge))⟩
  have tf : TransitiveOn F (N ∪ A) := by
    intro x hx y hy z hz xy yz
    by_cases yn : y ∈ N
    · have xn := (side hx hy xy).mpr yn
      have zn := (side hy hz yz).mp yn
      simp only [F, xn, yn, zn, and_self, ite_true] at xy yz ⊢
      obtain ⟨ne, shortcut⟩ := chain x y z xy yz
      apply shortcut
      by_contra gap
      exact cl ⟨x, xn, y, yn, z, zn, (ok x y).1 xy, (ok y z).1 yz, ne, gap⟩
    have xn := mt (side hx hy xy).mp yn
    have zn := mt (side hy hz yz).mpr yn
    simp only [F, xn, yn, false_and, ite_false] at xy yz ⊢
    exact tr z (mem_insert_of_mem ((mem_union.mp hz).resolve_left zn))
      y (mem_insert_of_mem ((mem_union.mp hy).resolve_left yn))
      x (mem_insert_of_mem ((mem_union.mp hx).resolve_left xn)) yz xy
  have pred (x : V) (hx : x ∈ N ∪ A) (_ : x ≠ v)
      (y : V) (hy : y ∈ N ∪ A) (xy : F x y) (yv : U y v) : U x v := by
    by_cases xn : x ∈ N
    · have yn := (side hx hy xy).mp xn
      simp only [F, xn, yn, and_self, ite_true] at xy
      by_contra no
      simpa [yv, no] using key x y xy
    have yn := mt (side hx hy xy).mpr xn
    have xa := (mem_union.mp hx).resolve_left xn
    have ya := (mem_union.mp hy).resolve_left yn
    simp only [F, xn, false_and, ite_false] at xy
    exact (sym v x).mp ((o v x).1 (tr v (mem_insert_self ..)
      y (mem_insert_of_mem ya) x (mem_insert_of_mem xa) (src y ya ((sym _ _).mp yv)) xy))
  obtain ⟨E, oe, te, _, _⟩ := insert_sink sym loopless of' tf v pred
  have bound := trans_bound oe (insert_subset vj (union_subset nj aj)) te
  rw [card_insert_of_notMem (show v ∉ N ∪ A by simp [vn, va]), card_union_of_disjoint dis] at bound
  omega

end GPInterval.Rank.Pair.Top
