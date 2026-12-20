import Conjectures.ABSSRowsPair

namespace ABSS.Rows
open ABSS.Part Finset Function Equiv
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V} {S : State G} {e : V → V → ℝ}
    {B d Q p K : ℝ} {b : ℕ} {i z x y t : V} {X Z : Finset V} {g : V → V}

theorem new_placed {h : V → V}
    (r : New S z (req G X (S.part false z) g) e b h) : Placed S e b (S.part false z) h := by
  let Y := S.part false z
  have block (i) (a : i ∈ Y) : SafeBlock S e b i (fiber Y h i) := by
    refine ⟨r.lo _ a,r.hi _ a,?_,?_,?_,?_⟩
    · rw [(G.mem_pool.mp a).2]
      exact r.col _ a
    · rw [(G.mem_pool.mp a).2]
      exact r.pair _ a
    · exact req_near (filter_subset _ _) (r.side _ a)
    intro x hx y hy edge
    obtain ⟨u,w⟩ := mem_fiber.mp hx
    obtain ⟨v,p⟩ := mem_fiber.mp hy
    exact r.apart x u y v edge (w.trans p.symm)
  refine ⟨r.kept,?_,block,?_⟩
  · intro x m
    exact (G.mem_pool.mp (r.kept _ m)).2.trans (G.mem_pool.mp m).2.symm
  intro i a j c
  by_cases eq : i = j
  · subst j
    exact (block i a).diag
  exact pair_bound (block _ c).few (r.cross _ a _ c eq)

theorem Placed.cross (p : Placed S e b X g) {h : V → V}
    (r : New S z (req G X (S.part false z) g) e b h)
    (i) (a : i ∈ S.part false z) (j) (c : j ∈ X) :
    (pairs G.R (fiber (S.part false z) h i) (fiber X g j):ℝ) ≤ 1600 :=
  pair_bound (p.block _ c).few (req_old (filter_subset _ _) (r.side _ a) j)

omit [Fintype V] in
theorem join_fiber {h f : V → V} (onX : ∀ x ∈ X, f x = g x)
    (onZ : ∀ z ∈ Z, f z = h z) (kept : ∀ z ∈ Z, h z ∈ Z)
    (dis : Disjoint X Z) (m : x ∈ X) :
    fiber (X ∪ Z) f x = fiber X g x := by
  ext y
  rw [mem_fiber,mem_fiber]
  constructor
  · rintro ⟨a,c⟩
    rcases mem_union.mp a with l|r
    · exact ⟨l,(onX _ l).symm.trans c⟩
    have z : h y = x := (onZ _ r).symm.trans c
    exact (disjoint_left.mp dis m (z ▸ kept _ r)).elim
  exact fun a => ⟨mem_union_left _ a.1,(onX _ a.1).trans a.2⟩

theorem Placed.join (p : Placed S e b X g) {h : V → V} (q : Placed S e b Z h)
    (dis : Disjoint X Z) (cross : ∀ i ∈ Z, ∀ j ∈ X,
      (pairs G.R (fiber Z h i) (fiber X g j):ℝ) ≤ 1600) :
    ∃ f, Placed S e b (X ∪ Z) f := by
  let f := fun x => if x ∈ X then g x else h x
  have ox (x) (m : x ∈ X) : f x = g x := ite_eq_left m
  have oz (z) (m : z ∈ Z) : f z = h z := ite_eq_right (disjoint_right.mp dis m)
  have a (x) (m : x ∈ X) : fiber (X ∪ Z) f x = fiber X g x :=
    join_fiber ox oz q.kept dis m
  have c (z) (m : z ∈ Z) : fiber (X ∪ Z) f z = fiber Z h z := by
    rw [union_comm]
    exact join_fiber oz ox p.kept dis.symm m
  refine ⟨f,?_,?_,?_,?_⟩
  · intro x m
    rcases mem_union.mp m with u|v
    · rw [ox _ u]; exact mem_union_left _ (p.kept _ u)
    rw [oz _ v]; exact mem_union_right _ (q.kept _ v)
  · intro x m
    rcases mem_union.mp m with u|v
    · rw [ox _ u]; exact p.parent _ u
    rw [oz _ v]; exact q.parent _ v
  · intro x m
    rcases mem_union.mp m with u|v
    · rw [a _ u]; exact p.block _ u
    rw [c _ v]; exact q.block _ v
  intro i m j n
  rcases mem_union.mp m with u|u <;> rcases mem_union.mp n with v|v
  · rw [a _ u,a _ v]
    exact p.pair _ u _ v
  · rw [a _ u,c _ v,pairs_symm (R:=G.R) (fun ⦃_ _⦄ h => G.rs h)]
    exact cross _ v _ u
  · rw [c _ u,a _ v]
    exact cross _ u _ v
  rw [c _ u,c _ v]
  exact q.pair _ u _ v
end
end ABSS.Rows
