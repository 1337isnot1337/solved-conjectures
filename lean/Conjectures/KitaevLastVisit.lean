import Conjectures.KitaevLastRow

/-!
# Prescribing the middle of a full visit

A tight edge is one for which advancing its first endpoint requires
advancing its second endpoint first. On the neighbors of a single
vertex, a path of two tight edges is itself a tight edge.
-/

namespace KitaevTours.Last
open Finset Surplus SemiTransitive Costs
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V} {D : SemiTransitive G} {X : Finset V}
    {i x y z : V}

def Tight (D : SemiTransitive G) (i x y : V) : Prop :=
  G.Adj x y ∧ D.costs.c x i = D.costs.c y i + D.costs.c x y

theorem Tight.trans (h : Tight D i x y) (p : Tight D i y z)
    (a : G.Adj x i) (b : G.Adj y i) (c : G.Adj z i) : Tight D i x z := by
  have e := h.2
  have f := p.2
  have ax := (D.pair_iff _ _ a.ne).mpr a
  have ay := (D.pair_iff _ _ b.ne).mpr b
  have az := (D.pair_iff _ _ c.ne).mpr c
  have xy := (D.pair_iff _ _ h.1.ne).mpr h.1
  have n : x ≠ z := by
    intro eq
    subst z
    omega
  refine ⟨?_,by have := D.costs.tri x z i; have := D.costs.tri x y z; omega⟩
  by_cases lo : D.costs.c x i = 0
  · have iz : D.Reach i z := zero.mp (by omega)
    have zx : D.Reach z x := zero.mp (by have := D.costs.tri x y z; omega)
    exact (D.clique a.symm iz zx .refl n.symm).symm
  by_cases hi : D.costs.c z i = 1
  · have xi : D.Reach x i := zero.mp (by omega)
    have zx : D.Reach z x := zero.mp (by have := D.costs.tri x y z; omega)
    exact (D.clique c .refl zx xi n.symm).symm
  have xi : D.Reach x i := zero.mp (by omega)
  have iz : D.Reach i z := zero.mp (by omega)
  by_cases mid : D.costs.c y i = 0
  · have zy : D.Reach z y := zero.mp (by omega)
    exact D.clique h.1 .refl (xi.trans iz) zy n
  have yx : D.Reach y x := zero.mp (by omega)
  exact D.clique p.1 yx (xi.trans iz) .refl n

def mid (D : SemiTransitive G) (i : V) (M : V → Prop) (x : V) :=
  if x = i then 1 else D.costs.c x i + if M x then 1 else 0

theorem mid_low (D : SemiTransitive G) (i : V) (M : V → Prop) (x : V) :
    D.costs.c x i ≤ mid D i M x := by
  by_cases e : x = i
  · simp [mid,e,D.costs.diag]
  simp [mid,e]

theorem mid_high {M : V → Prop} (moves : ∀ x, M x → G.Adj x i) (D : SemiTransitive G) (x : V) :
    mid D i M x ≤ high D i x := by
  by_cases e : x = i
  · simp [mid,e,D.costs.diag,high]
  rw [mid,ite_eq_right e,high]
  by_cases h : M x
  · have := (D.pair_iff _ _ e).mpr (moves x h)
    rw [ite_eq_left h]
    omega
  rw [ite_eq_right h]
  have := bound D x i
  omega

theorem mid_legal {M : V → Prop} (moves : ∀ x, M x → G.Adj x i)
    (closed : ∀ x y, M x → G.Adj y i → Tight D i x y → M y) :
    Legal D (mid D i M) := by
  intro x y e
  have low := mid_low D i M y
  have hi := mid_high moves D x
  have step := D.costs.tri x y i
  by_cases hx : x = i
  · subst x
    rw [mid,ite_eq_left rfl]
    have := (D.pair_iff _ _ e.ne).mpr e
    omega
  rw [mid,ite_eq_right hx]
  by_cases hy : y = i
  · subst y
    rw [mid,ite_eq_left rfl]
    split <;> omega
  by_cases hm : M x
  · rw [ite_eq_left hm]
    by_cases adj : G.Adj y i
    · by_cases tight : D.costs.c x i = D.costs.c y i + D.costs.c x y
      · rw [mid,ite_eq_right hy,ite_eq_left (closed x y hm adj ⟨e,tight⟩)]
        omega
      omega
    have hh := high_legal D i x y e
    have hy' : high D i y = D.costs.c y i := by
      have := missing D hy adj
      unfold high
      omega
    rw [mid,ite_eq_right hx,ite_eq_left hm] at hi
    omega
  rw [ite_eq_right hm]
  omega

variable [Fintype V]

def capacity (V : Type*) [Fintype V] := Fintype.card V * Fintype.card V + Fintype.card V

theorem num_bound (D : SemiTransitive G) (X : Finset V) (x : V) :
    number D X x ≤ capacity V := by
  have := Nat.mul_le_mul_right (Fintype.card V) (card_le_univ (before D X x))
  have := (Fintype.equivFin V x).isLt
  unfold number capacity
  omega

def priority (D : SemiTransitive G) (X : Finset V) (i x : V) : ℕ :=
  if x ∈ X then if D.costs.c x i = 1 then 1 else 2 + (capacity V - number D X x)
  else 0

def marked (D : SemiTransitive G) (X : Finset V) (i : V) (k : ℕ) (x : V) :=
  G.Adj x i ∧ ∃ y ∉ neighbors G X, G.Adj y i ∧ priority D X i y < k ∧ (y = x ∨ Tight D i y x)

theorem marked_free (D : SemiTransitive G) (nx : x ∉ neighbors G X) (e : G.Adj x i) (k : ℕ) :
    marked D X i k x ↔ priority D X i x < k := by
  refine ⟨?_,fun h => ⟨e,x,nx,e,h,.inl rfl⟩⟩
  rintro ⟨_,y,ny,_,low,rfl|tight⟩
  · exact low
  have n : x ∉ X := fun h => ny (mem_neighbors.mpr ⟨x,h,tight.1.symm⟩)
  rw [priority,ite_eq_right n]
  omega

def during (D : SemiTransitive G) (X : Finset V) (i : V) (k : ℕ) :=
  mid D i (marked D X i k)

theorem during_legal (D : SemiTransitive G) (X : Finset V) (i : V) (k : ℕ) :
    Legal D (during D X i k) := by
  refine mid_legal (fun _ h => h.1) ?_
  rintro x y ⟨e,z,nz,hz,low,h⟩ ey xy
  refine ⟨ey,z,nz,hz,low,.inr ?_⟩
  rcases h with rfl|t
  · exact xy
  exact t.trans xy hz e ey

theorem during_mono (D : SemiTransitive G) (X : Finset V) (i : V) (k : ℕ) (x : V) :
    during D X i k x ≤ during D X i (k+1) x := by
  have m : marked D X i k x → marked D X i (k+1) x := by
    rintro ⟨e,y,n,h,l,t⟩
    exact ⟨e,y,n,h,by omega,t⟩
  unfold during mid
  split_ifs <;> first | omega | tauto

theorem during_eq (D : SemiTransitive G) (nx : x ∉ neighbors G X) (e : G.Adj x i) (k : ℕ) :
    during D X i k x = D.costs.c x i + if priority D X i x < k then 1 else 0 := by
  simp only [during,mid,ite_eq_right e.ne,marked_free D nx e]

end
end KitaevTours.Last
