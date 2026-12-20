import Conjectures.KitaevOddTours
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The obstruction to inserting a matched pair into an odd tour

Indices carry a successor permutation. A step from x to y has cost D.c y x,
as in the list tour. The assertions below are local consequences of the
failure of cheap exchanges with the tour.
-/

namespace KitaevTours.Obstruction
open Finset
open scoped Classical
noncomputable section

variable {V I : Type*} [Fintype I] {D : Costs V} {a : ℕ}

/-- Adjacency encoded by the permitted cost matrix. -/
def Link (D : Costs V) (x y : V) := D.c y x + D.c x y = 1

theorem Link.symm {x y : V} (h : Link D x y) : Link D y x := by
  rw [Link,add_comm]
  exact h

private theorem opposite (D : Costs V) (x y : V) : D.c y x + D.c x y ≤ 2 := by
  by_cases h : x = y
  · simp [h,D.diag]
  have := D.pair _ _ h
  omega

/-- A tour of length 2a+1 using its full allowance a. -/
structure Frame (D : Costs V) (I : Type*) [Fintype I] (a : ℕ) where
  u : I → V
  next : Equiv.Perm I
  moves : ∀ i, next i ≠ i
  order : Fintype.card I = 2*a + 1
  price : ∑ i, D.c (u (next i)) (u i) = a

private theorem single_zero {f : I → ℕ} (small : ∀ i, f i ≤ 1)
    (total : (∑ i, f i) + 1 = Fintype.card I) : ∃! i, f i = 0 := by
  have hs : (∑ i, if f i = 0 then (1:ℕ) else 0) + (∑ i, f i) = Fintype.card I := by
    rw [← sum_add_distrib]
    have hh (i) : (if f i = 0 then (1:ℕ) else 0) + f i = 1 := by
      have := small i
      split <;> omega
    simp [hh]
  rw [sum_boole] at hs
  simp only [Nat.cast_id] at hs
  obtain ⟨i,hi⟩ := card_eq_one.mp
    (show (univ.filter fun i => f i = 0).card = 1 by omega)
  have he (j) : f j = 0 ↔ j = i := by
    simpa using (show j ∈ univ.filter (fun i => f i = 0) ↔ j ∈ ({i} : Finset I) by rw [hi])
  exact ⟨i,(he i).mpr rfl,fun j hj => (he j).mp hj⟩

namespace Frame
variable (C : Frame D I a) {x y z t : V} {i : I}

/-- Slack of the triangle through the next position. -/
def b (i : I) (v : V) :=
  D.c (C.u (C.next i)) (C.u i) + D.c v (C.u (C.next i)) - D.c v (C.u i)

/-- Cost from v to w after changing the origin to the current position. -/
def h (i : I) (v w : V) := D.c v (C.u i) + D.c w v - D.c w (C.u i)

theorem b_eq (i : I) (v : V) :
    C.b i v + D.c v (C.u i) =
      D.c (C.u (C.next i)) (C.u i) + D.c v (C.u (C.next i)) := by
  unfold b
  apply Nat.sub_add_cancel
  rw [add_comm]
  exact D.tri _ _ _

theorem h_eq (i : I) (v w : V) :
    C.h i v w + D.c w (C.u i) = D.c v (C.u i) + D.c w v := by
  unfold h
  apply Nat.sub_add_cancel
  rw [add_comm]
  exact D.tri _ _ _

theorem sum_b (v : V) : ∑ i, C.b i v = a := by
  have he := sum_congr (s₁ := univ) rfl (fun i _ => C.b_eq i v)
  rw [sum_add_distrib, sum_add_distrib, C.price,
    Equiv.sum_comp C.next (fun j => D.c v (C.u j))] at he
  exact Nat.add_right_cancel he

theorem change (i : I) (v w : V) :
    C.h (C.next i) v w + C.b i w = C.h i v w + C.b i v := by
  have := C.h_eq i v w
  have := C.h_eq (C.next i) v w
  have := C.b_eq i v
  have := C.b_eq i w
  omega

theorem opposite_h (i : I) (v w : V) :
    C.h i v w + C.h i w v = D.c w v + D.c v w := by
  have := C.h_eq i v w
  have := C.h_eq i w v
  omega

/-- Each exchange with the exterior step v → w costs at least one. -/
def Expensive (v w : V) : Prop :=
  ∀ i, D.c (C.u (C.next i)) (C.u i) + D.c w v + 1 ≤
    D.c w (C.u i) + D.c (C.u (C.next i)) v

structure Pair (v w : V) : Prop where
  edge : Link D v w
  forward : C.Expensive v w
  backward : C.Expensive w v

variable {C}

theorem Expensive.charge (e : C.Expensive x y) (i : I) :
    C.b i x + C.h i x y ≤ 1 ∧ (Link D (C.u (C.next i)) x → C.b i x + C.h i x y = 0) := by
  have := e i
  have := C.b_eq i x
  have := C.h_eq i x y
  have := opposite D (C.u (C.next i)) x
  unfold Link
  omega

namespace Pair

theorem flip (p : C.Pair x y) : C.Pair y x := ⟨p.edge.symm,p.backward,p.forward⟩

theorem sum_h (p : C.Pair x y) (i : I) : C.h i x y + C.h i y x = 1 :=
  (C.opposite_h i x y).trans p.edge

theorem flags (p : C.Pair x y) (i : I) : C.b i x + C.b i y ≤ 1 := by
  have := (p.forward.charge i).1
  have := (p.backward.charge i).1
  have := p.sum_h i
  omega

/-- Exactly one position is unused by the two endpoint sequences. -/
theorem unused (p : C.Pair x y) : ∃! i, C.b i x + C.b i y = 0 := by
  apply single_zero p.flags
  rw [sum_add_distrib, C.sum_b, C.sum_b, C.order]
  omega

theorem separated (p : C.Pair x y) (i : I) :
    C.b i x + C.b (C.next i) x ≤ 1 := by
  have := p.flags i
  have := C.change i x y
  have := (p.forward.charge (C.next i)).1
  have := (p.forward.charge i).1
  have := (p.backward.charge i).1
  have := p.sum_h i
  omega

/-- Each endpoint sequence has a unique consecutive pair of zeros. -/
theorem gap (p : C.Pair x y) : ∃! i, C.b i x + C.b (C.next i) x = 0 := by
  apply single_zero p.separated
  rw [sum_add_distrib, Equiv.sum_comp C.next (fun j => C.b j x), C.sum_b, C.order]
  omega

theorem mate_gap (p : C.Pair x y) (h₀ : C.b i x = 0) (h₁ : C.b (C.next i) x = 0) :
    C.h i x y = 1 := by
  have hx := p.sum_h i
  have hy := p.sum_h (C.next i)
  have := (p.backward.charge i).1
  have := (p.backward.charge (C.next i)).1
  have := C.change i x y
  by_contra hn
  exact C.moves i (p.unused.unique (by omega) (by omega))

theorem before_gap (p : C.Pair x y) (h₀ : C.b i x = 0) (h₁ : C.b (C.next i) x = 0) :
    C.b (C.next.symm i) x = 1 := by
  have h := p.separated (C.next.symm i)
  rw [C.next.apply_symm_apply] at h
  by_contra hn
  have he : C.next.symm i = i := p.gap.unique
    (by rw [C.next.apply_symm_apply]; omega) (by omega)
  exact C.moves i ((congrArg C.next he.symm).trans (C.next.apply_symm_apply i))

end Pair

/-- A contact of x with the successor of i determines the local pattern (4). -/
structure Attached (C : Frame D I a) (i : I) (x y : V) : Prop where
  bx : C.b i x = 0
  by0 : C.b i y = 0
  hx : C.h i x y = 0
  hy : C.h i y x = 1
  next_x : C.b (C.next i) x = 1
  next_y : C.b (C.next i) y = 0
  prev_y : C.b (C.next.symm i) y = 1
  later_y : C.b (C.next (C.next i)) y = 1

theorem Pair.attach (p : C.Pair x y) (contact : Link D (C.u (C.next i)) x) :
    C.Attached i x y := by
  have hh := (p.forward.charge i).2 contact
  have := p.sum_h i
  have := (p.backward.charge i).1
  have h₀ : C.b i y = 0 := by omega
  have := C.change i x y
  have := p.sum_h (C.next i)
  have := (p.backward.charge (C.next i)).1
  have h₁ : C.b (C.next i) y = 0 := by omega
  have hnx := p.flags (C.next i)
  have hne : C.b (C.next i) x = 1 := by
    by_contra h
    exact C.moves i (p.unused.unique (by omega) (by omega))
  refine ⟨by omega,h₀,by omega,by omega,hne,h₁,p.flip.before_gap h₀ h₁,?_⟩
  have := p.flip.separated (C.next i)
  by_contra h
  exact C.moves i (p.flip.gap.unique (by omega) (by omega))

theorem Pair.only_contact (p : C.Pair x y) (contact : Link D (C.u (C.next i)) x) :
    (∀ j, ¬ Link D (C.u j) y) ∧ (∀ j, Link D (C.u j) x → j = C.next i) := by
  have at_i := p.attach contact
  have unused : C.b i x + C.b i y = 0 := by rw [at_i.bx,at_i.by0]
  constructor
  · intro j hj
    obtain ⟨k,rfl⟩ := C.next.surjective j
    have at_k := p.flip.attach hj
    have he : k = i := p.unused.unique (by rw [at_k.by0, at_k.bx]) unused
    subst k
    exact absurd at_i.hy (by rw [at_k.hx]; decide)
  intro j hj
  obtain ⟨k,rfl⟩ := C.next.surjective j
  have at_k := p.attach hj
  exact congrArg C.next (p.unused.unique (by rw [at_k.bx,at_k.by0]) unused)

/-- For two matched edges, a tour on their four vertices cannot cost
less than two. If equality holds, each new step must be expensive. -/
def Four (C : Frame D I a) (v w z t : V) : Prop :=
  let cost := D.c w v + D.c z w + D.c t z + D.c v t
  2 ≤ cost ∧ (cost = 2 → C.Expensive v w ∧ C.Expensive z t)

private theorem alternatives (p : C.Pair x y) (q : C.Pair z t)
    (edge : Link D y z) (one : C.Four z y x t) (two : C.Four y z t x) :
    C.Expensive z y ∨
    (C.Expensive t x ∧ ∀ i, C.h i y z + C.h i t x = C.h i y x + C.h i t z) := by
  have h₁ := p.edge
  have h₂ := q.edge
  have h₃ := opposite D x t
  unfold Link at h₁ h₂ edge
  dsimp only [Four] at one two
  by_cases h : D.c y z + D.c x y + D.c t x + D.c z t = 2
  · exact .inl (one.2 h).1
  refine .inr ⟨(two.2 (by omega)).2,?_⟩
  intro i
  have := C.h_eq i y z
  have := C.h_eq i t x
  have := C.h_eq i y x
  have := C.h_eq i t z
  omega

private theorem mate_at_origin (p : C.Pair x y) (q : C.Pair z t) (at_i : C.Attached i x y)
    (edge : Link D y z) (one : C.Four z y x t) (two : C.Four y z t x) :
    C.h i y z = 1 := by
  have he : C.h i y z + C.h i z y = 1 := (C.opposite_h i y z).trans edge
  by_contra bad
  have hz : C.h i y z = 0 := by omega
  rcases alternatives p q edge one two with h|⟨h,hid⟩
  · have := (h.charge i).1
    have := C.change i z y
    have := at_i.by0
    have := (h.charge (C.next i)).1
    have before := q.before_gap (i := i) (by omega) (by omega)
    have ch := C.change (C.next.symm i) z y
    rw [C.next.apply_symm_apply] at ch
    have := at_i.prev_y
    have := (h.charge (C.next.symm i)).1
    omega
  · have := hid i
    have := at_i.hy
    have := (h.charge i).1
    have := C.change i t x
    have := at_i.bx
    have := (h.charge (C.next i)).1
    have := q.flip.mate_gap (i := i) (by omega) (by omega)
    omega

theorem neighbor_external (p : C.Pair x y) (q : C.Pair z t) (at_i : C.Attached i x y)
    (edge : Link D y z) (one : C.Four z y x t) (two : C.Four y z t x) :
    C.h i y z = 1 ∧ ¬ Link D (C.u i) z := by
  have origin := mate_at_origin p q at_i edge one two
  refine ⟨origin,?_⟩
  intro hz
  have hz' : Link D (C.u (C.next (C.next.symm i))) z := by simpa
  have at_j := q.attach hz'
  rcases alternatives p q edge one two with h|⟨h,hid⟩
  · have := (h.charge (C.next.symm i)).2 hz'
    have ch := C.change (C.next.symm i) z y
    rw [C.next.apply_symm_apply] at ch
    have := at_i.prev_y
    omega
  · have hb := at_j.next_x
    have hc := at_j.later_y
    rw [C.next.apply_symm_apply] at hb hc
    have := q.sum_h i
    have := (q.forward.charge i).1
    have := hid i
    have := at_i.hy
    have := C.change i t x
    have := at_i.bx
    have := (h.charge (C.next i)).1
    omega

/-- Under the one-pair and two-pair exchange obstructions, every neighbor
of y = mate x has cost one from y in the origin at u_i and is a nonneighbor
of u_i. These are the two conclusions of (5). -/
theorem obstruction [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (C : Frame D I a) (graph : ∀ v w, v ≠ w → (Link D v w ↔ G.Adj v w))
    (mate : V → V)
    (matching : MatchingOn G (univ \ univ.image C.u) mate)
    (bad : ∀ v ∈ univ \ univ.image C.u, C.Expensive v (mate v))
    (four : ∀ v ∈ univ \ univ.image C.u, ∀ w ∈ univ \ univ.image C.u,
      v ≠ w → mate v ≠ w → G.Adj (mate v) w →
        C.Four w (mate v) v (mate w) ∧ C.Four (mate v) w (mate w) v)
    (hx : x ∈ univ \ univ.image C.u) (contact : G.Adj (C.u (C.next i)) x) :
    ∀ z, G.Adj (mate x) z → C.h i (mate x) z = 1 ∧ ¬ G.Adj (C.u i) z := by
  have pairs (v) (hv : v ∈ univ \ univ.image C.u) : C.Pair v (mate v) := by
    obtain ⟨hm,hi,ha⟩ := matching v hv
    have back := bad (mate v) hm
    rw [hi] at back
    exact ⟨(graph _ _ ha.ne).mpr ha,bad v hv,back⟩
  have p := pairs x hx
  have h := (graph _ _ contact.ne).mpr contact
  have attached := p.attach h
  obtain ⟨none,only⟩ := p.only_contact h
  intro z hz
  by_cases heq : x = z
  · subst z
    exact ⟨attached.hy, fun e => C.moves i (only i ((graph _ _ e.ne).mpr e)).symm⟩
  have hout : z ∈ univ \ univ.image C.u := by
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro hin
    obtain ⟨j,_,rfl⟩ := mem_image.mp hin
    exact none j ((graph _ _ hz.symm.ne).mpr hz.symm)
  obtain ⟨one,two⟩ := four x hx z hout heq hz.ne hz
  obtain ⟨hc,hn⟩ := neighbor_external p (pairs z hout) attached
    ((graph _ _ hz.ne).mpr hz) one two
  exact ⟨hc,fun e => hn ((graph _ _ e.ne).mpr e)⟩

end Frame
end
end KitaevTours.Obstruction
