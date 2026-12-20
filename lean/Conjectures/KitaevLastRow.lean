import Conjectures.KitaevEdgeWalk

/-! The outside row may advance a letter of the independent set above
its first-visit count. Only its incident edges constrain the increase.
All rows are defined at level zero, before adding the common shift. -/

namespace KitaevTours.Last
open Finset Surplus SemiTransitive Costs
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V} {D : SemiTransitive G} {X : Finset V}
    {x y z i j u v : V}

theorem zero : D.costs.c x y = 0 ↔ D.Reach y x := by
  simp only [costs,entry]
  split_ifs <;> simp_all

theorem bound (D : SemiTransitive G) (x y : V) : D.costs.c x y + D.costs.c y x ≤ 2 := by
  by_cases e : x = y
  · simp [e,D.costs.diag]
  have := D.costs.pair x y e
  omega

theorem missing (D : SemiTransitive G) (n : x ≠ y) (h : ¬G.Adj x y) :
    D.costs.c x y + D.costs.c y x = 2 :=
  (D.costs.pair x y n).resolve_left fun e => h ((D.pair_iff x y n).mp e)

def high (D : SemiTransitive G) (i x : V) := 2 - D.costs.c i x

theorem high_legal (D : SemiTransitive G) (i : V) : Legal D (high D i) := by
  intro x y _
  have := D.costs.tri i x y
  unfold high
  omega

theorem high_next (h : ¬D.Reach j i) (x : V) : high D i x ≤ D.costs.c x j + 1 := by
  have p := mt zero.mp h
  have := D.costs.tri i x j
  unfold high
  omega

def level (p : V → ℕ) (t : ℕ) (x : V) := p x + t

theorem Legal.level {p : V → ℕ} (h : Legal D p) (t : ℕ) : Legal D (Last.level p t) := by
  intro x y e
  have := h x y e
  unfold Last.level
  omega

variable [Fintype V]

private def caps (D : SemiTransitive G) (u x : V) : Finset ℕ :=
  insert 2 ((univ.filter fun i => G.Adj x i).image fun i => D.costs.c i u + D.costs.c x i)

private theorem cap_two (D : SemiTransitive G) (u x : V) : 2 ∈ caps D u x :=
  mem_insert_self _ _

def row (D : SemiTransitive G) (X : Finset V) (u x : V) : ℕ :=
  if x ∈ X then (caps D u x).min' ⟨2,cap_two D u x⟩ else D.costs.c x u

theorem row_eq (D : SemiTransitive G) (hx : x ∉ X) (u : V) : row D X u x = D.costs.c x u :=
  ite_eq_right hx

theorem row_bound (D : SemiTransitive G) (X : Finset V) (u x : V) : row D X u x ≤ 2 := by
  by_cases hx : x ∈ X
  · rw [row,ite_eq_left hx]
    exact min'_le _ _ (cap_two D u x)
  rw [row_eq D hx]
  have := bound D x u
  omega

theorem row_edge (D : SemiTransitive G) (X : Finset V) (u : V) (e : G.Adj x i) :
    row D X u x ≤ D.costs.c i u + D.costs.c x i := by
  by_cases hx : x ∈ X
  · rw [row,ite_eq_left hx]
    apply min'_le
    exact mem_insert_of_mem (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩)
  rw [row_eq D hx,add_comm]
  exact D.costs.tri x i u

theorem achieves (D : SemiTransitive G) (hx : x ∈ X) (u : V) :
    row D X u x = 2 ∨ ∃ i, G.Adj x i ∧ row D X u x = D.costs.c i u + D.costs.c x i := by
  have m : row D X u x ∈ caps D u x := by rw [row,ite_eq_left hx]; exact min'_mem _ _
  rcases mem_insert.mp m with e|h
  · exact .inl e
  obtain ⟨i,hi,eq⟩ := mem_image.mp h
  exact .inr ⟨i,(mem_filter.mp hi).2,eq.symm⟩

theorem first_le (D : SemiTransitive G) (X : Finset V) (u x : V) :
    D.costs.c x u ≤ row D X u x := by
  by_cases hx : x ∈ X
  · rcases achieves D hx u with h|⟨i,_,e⟩
    · have := bound D x u
      omega
    rw [e,add_comm]
    exact D.costs.tri x i u
  exact (row_eq D hx u).ge

theorem row_legal (D : SemiTransitive G) (X : Finset V) (u : V) : Legal D (row D X u) := by
  intro x i e
  exact (row_edge D X u e).trans (Nat.add_le_add_right (first_le D X u i) _)

theorem row_next (D : SemiTransitive G) (X : Finset V) (u v x : V) :
    row D X u x ≤ row D X v x + D.costs.c v u := by
  by_cases hx : x ∈ X
  · rcases achieves D hx v with h|⟨i,e,eq⟩
    · have := row_bound D X u x
      omega
    have := D.costs.tri i v u
    have := row_edge D X u e
    omega
  rw [row_eq D hx,row_eq D hx]
  exact D.costs.tri x v u

theorem row_exit (nj : j ∉ X) (h : D.costs.c j u ≤ 1) (x : V) :
    row D X u x ≤ D.costs.c x j + 1 := by
  by_cases hx : x ∈ X
  · have := row_bound D X u x
    by_cases e : D.costs.c x j = 0
    · obtain ⟨i,p,q,a⟩ := penultimate (zero.mp e) (fun ne => nj (ne ▸ hx))
      have := D.costs.tri i j u
      have := zero.mpr p
      have := zero.mpr q
      have := row_edge D X u a.symm
      omega
    omega
  rw [row_eq D hx]
  have := D.costs.tri x j u
  omega

end
end KitaevTours.Last
