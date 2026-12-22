import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-!
# Edge transport in a Conway 99-graph: local structure

Basic facts about a graph with `G.IsSRGWith 99 14 1 2` and about a subgraph `H` whose
edge set is closed under passing to the opposite side of a four-cycle.
-/

namespace ConwayNinetyNineTransport

open Finset Matrix

section Definitions

variable {V : Type*} {G : SimpleGraph V}

/-- `x y z w` is a four-cycle of `G`, in this cyclic order. -/
structure IsSquare (G : SimpleGraph V) (x y z w : V) : Prop where
  xy : G.Adj x y
  yz : G.Adj y z
  zw : G.Adj z w
  wx : G.Adj w x
  xz : x ≠ z
  yw : y ≠ w

theorem IsSquare.rot {x y z w : V} (s : IsSquare G x y z w) : IsSquare G y z w x :=
  ⟨s.yz, s.zw, s.wx, s.xy, s.yw, s.xz.symm⟩

theorem IsSquare.flip {x y z w : V} (s : IsSquare G x y z w) : IsSquare G w z y x :=
  ⟨s.zw.symm, s.yz.symm, s.xy.symm, s.wx.symm, s.yw.symm, s.xz.symm⟩

/-- The graph whose vertices are the edges of `G`, two of them being joined when they are
opposite sides of a four-cycle. -/
def edgeTransport (G : SimpleGraph V) : SimpleGraph G.edgeSet where
  Adj e e' := ∃ x y z w, IsSquare G x y z w ∧ (e : Sym2 V) = s(x, y) ∧ (e' : Sym2 V) = s(z, w)
  symm := ⟨by
    rintro e e' ⟨x, y, z, w, s, h1, h2⟩
    exact ⟨z, w, x, y, s.rot.rot, h2, h1⟩⟩
  loopless := ⟨by
    rintro e ⟨x, y, z, w, s, h1, h2⟩
    rw [h1, Sym2.eq_iff] at h2
    rcases h2 with h2 | h2
    · exact s.xz h2.1
    · exact s.wx.ne h2.1.symm⟩

/-- The graph whose vertices are the ordered edges of `G`, joined when they are parallel
opposite sides of a four-cycle: across the square `x y z w` the dart `(x, y)` is joined to
`(w, z)`. -/
def dartTransport (G : SimpleGraph V) : SimpleGraph G.Dart where
  Adj d d' := ∃ x y z w, IsSquare G x y z w ∧ d.toProd = (x, y) ∧ d'.toProd = (w, z)
  symm := ⟨by
    rintro e e' ⟨x, y, z, w, s, h1, h2⟩
    exact ⟨w, z, y, x, s.flip, h2, h1⟩⟩
  loopless := ⟨by
    rintro e ⟨x, y, z, w, s, h1, h2⟩
    rw [h1, Prod.mk.injEq] at h2
    exact s.wx.ne h2.1.symm⟩

end Definitions

variable {V : Type*} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel H.Adj]

omit [DecidableEq V] in
theorem third_exists (h : G.IsSRGWith 99 14 1 2) {x y : V} (hxy : G.Adj x y) :
    ∃ z, ∀ t, (G.Adj x t ∧ G.Adj y t) ↔ t = z := by
  have h1 := h.of_adj x y hxy
  rw [Fintype.card_eq_one_iff] at h1
  obtain ⟨⟨z, hz⟩, hu⟩ := h1
  refine ⟨z, fun t => ⟨fun ht => ?_, ?_⟩⟩
  · exact congrArg Subtype.val (hu ⟨t, ht⟩)
  · rintro rfl
    exact hz

omit [DecidableEq V] in
theorem pair_exists (h : G.IsSRGWith 99 14 1 2) {x y : V} (hne : x ≠ y) (hxy : ¬ G.Adj x y) :
    ∃ z w, z ≠ w ∧ ∀ t, (G.Adj x t ∧ G.Adj y t) ↔ t = z ∨ t = w := by
  have h1 := h.of_not_adj hne hxy
  rw [← Nat.card_eq_fintype_card, Nat.card_eq_two_iff] at h1
  obtain ⟨⟨z, hz⟩, ⟨w, hw⟩, hzw, hu⟩ := h1
  refine ⟨z, w, fun e => hzw (Subtype.ext e), fun t => ⟨fun ht => ?_, ?_⟩⟩
  · have := (Set.eq_univ_iff_forall.1 hu) ⟨t, ht⟩
    simpa [Subtype.ext_iff] using this
  · rintro (rfl | rfl)
    · exact hz
    · exact hw

omit [DecidableEq V] in
/-- Two distinct vertices cannot both be joined to both ends of an edge. -/
theorem third_unique (h : G.IsSRGWith 99 14 1 2) {x y s t : V} (hxy : G.Adj x y)
    (hs : G.Adj x s) (hs' : G.Adj y s) (ht : G.Adj x t) (ht' : G.Adj y t) : s = t := by
  obtain ⟨z, hz⟩ := third_exists h hxy
  rw [(hz s).1 ⟨hs, hs'⟩, (hz t).1 ⟨ht, ht'⟩]

omit [DecidableEq V] in
/-- A nonadjacent pair has at most two common neighbours. -/
theorem common_le_two (h : G.IsSRGWith 99 14 1 2) {x y r s t : V} (hne : x ≠ y)
    (hr : G.Adj x r) (hr' : G.Adj y r) (hs : G.Adj x s) (hs' : G.Adj y s)
    (ht : G.Adj x t) (ht' : G.Adj y t) : r = s ∨ r = t ∨ s = t := by
  by_cases hxy : G.Adj x y
  · exact Or.inl (third_unique h hxy hr hr' hs hs')
  · obtain ⟨z, w, -, hz⟩ := pair_exists h hne hxy
    rcases (hz r).1 ⟨hr, hr'⟩ with rfl | rfl <;> rcases (hz s).1 ⟨hs, hs'⟩ with rfl | rfl <;>
      rcases (hz t).1 ⟨ht, ht'⟩ with rfl | rfl <;> simp

omit [DecidableEq V] in
/-- Squares have no chords. -/
theorem IsSquare.not_adj (h : G.IsSRGWith 99 14 1 2) {x y z w : V} (s : IsSquare G x y z w) :
    ¬ G.Adj x z := fun hc =>
  s.yw (third_unique h hc s.xy s.yz.symm s.wx.symm s.zw)

omit [DecidableEq V] in
theorem other_exists (h : G.IsSRGWith 99 14 1 2) {x y z : V} (hne : x ≠ y) (hxy : ¬ G.Adj x y)
    (hz : G.Adj x z) (hz' : G.Adj y z) :
    ∃ w, IsSquare G x z y w ∧ ∀ t, (G.Adj x t ∧ G.Adj y t) ↔ t = z ∨ t = w := by
  obtain ⟨a, b, hab, hh⟩ := pair_exists h hne hxy
  rcases (hh z).1 ⟨hz, hz'⟩ with rfl | rfl
  · have := (hh b).2 (Or.inr rfl)
    exact ⟨b, ⟨hz, hz'.symm, this.2, this.1.symm, hne, hab⟩, hh⟩
  · have := (hh a).2 (Or.inl rfl)
    exact ⟨a, ⟨hz, hz'.symm, this.2, this.1.symm, hne, hab.symm⟩,
      fun t => (hh t).trans or_comm⟩

/-- A matrix supported on the edges and the diagonal. -/
def Loc {R : Type*} [Zero R] (G : SimpleGraph V) (M : Matrix V V R) : Prop :=
  ∀ x y, x ≠ y → ¬ G.Adj x y → M x y = 0

section Mul
variable {R : Type*} [CommRing R] {P Q : Matrix V V R}

theorem mul_edge (hP : Loc G P) (hQ : Loc G Q) {x y z : V} (hxy : G.Adj x y)
    (hz : ∀ t, (G.Adj x t ∧ G.Adj y t) ↔ t = z) :
    (P * Q) x y = P x x * Q x y + P x y * Q y y + P x z * Q z y := by
  have hz0 := (hz z).2 rfl
  rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ ({x, y, z} : Finset V))]
  · rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton, add_assoc]
    · simpa using hz0.2.ne
    · simpa using ⟨hxy.ne, hz0.1.ne⟩
  · intro t _ ht
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    by_cases h1 : G.Adj x t
    · by_cases h2 : G.Adj y t
      · exact absurd ((hz t).1 ⟨h1, h2⟩) ht.2.2
      · rw [hQ t y ht.2.1 (fun e => h2 e.symm), mul_zero]
    · rw [hP x t (Ne.symm ht.1) h1, zero_mul]

theorem mul_nonedge (hP : Loc G P) (hQ : Loc G Q) {x y z w : V} (hne : x ≠ y)
    (hxy : ¬ G.Adj x y) (hzw : z ≠ w)
    (hz : ∀ t, (G.Adj x t ∧ G.Adj y t) ↔ t = z ∨ t = w) :
    (P * Q) x y = P x z * Q z y + P x w * Q w y := by
  rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ ({z, w} : Finset V))]
  · rw [Finset.sum_pair hzw]
  · intro t _ ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    by_cases h1 : G.Adj x t
    · by_cases h2 : G.Adj y t
      · exact absurd ((hz t).1 ⟨h1, h2⟩) ht
      · by_cases hty : t = y
        · exact absurd (hty ▸ h1) hxy
        · rw [hQ t y hty (fun e => h2 e.symm), mul_zero]
    · by_cases htx : t = x
      · rw [htx, hQ x y hne hxy, mul_zero]
      · rw [hP x t (Ne.symm htx) h1, zero_mul]

end Mul

/-- Integer edge indicator. -/
def ind (H : SimpleGraph V) [DecidableRel H.Adj] (x y : V) : ℤ := if H.Adj x y then 1 else 0

/-- Integer degree. -/
def deg (H : SimpleGraph V) [DecidableRel H.Adj] (x : V) : ℤ := ∑ t, ind H x t

omit [Fintype V] [DecidableEq V] in
theorem ind_comm (x y : V) : ind H x y = ind H y x := by simp [ind, H.adj_comm]

omit [Fintype V] [DecidableEq V] in
@[simp] theorem ind_self (x : V) : ind H x x = 0 := by simp [ind]

omit [Fintype V] [DecidableEq V] in
theorem ind_pos {x y : V} (e : H.Adj x y) : ind H x y = 1 := by simp [ind, e]

omit [Fintype V] [DecidableEq V] in
theorem ind_neg {x y : V} (e : ¬ H.Adj x y) : ind H x y = 0 := by simp [ind, e]

omit [Fintype V] [DecidableEq V] in
theorem ind_cases (x y : V) : ind H x y = 0 ∨ ind H x y = 1 := by
  unfold ind; split_ifs <;> simp

omit [DecidableEq V] in
theorem deg_eq (x : V) : deg H x = H.degree x := by
  simp [deg, ind, ← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]

omit [DecidableEq V] in
theorem deg_G (h : G.IsSRGWith 99 14 1 2) (x : V) : deg G x = 14 := by
  rw [deg_eq, h.regular x]; norm_num

/-- `H` is a union of edge classes: it is closed under moving to the opposite edge of a square. -/
structure Transp (G H : SimpleGraph V) : Prop where
  le : ∀ {x y}, H.Adj x y → G.Adj x y
  move : ∀ {x y z w}, IsSquare G x y z w → H.Adj x y → H.Adj w z

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [DecidableRel H.Adj] in
theorem Transp.iff (T : Transp G H) {x y z w : V} (s : IsSquare G x y z w) :
    H.Adj x y ↔ H.Adj w z := ⟨T.move s, T.move s.flip⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem Transp.ind_eq (T : Transp G H) {x y z w : V} (s : IsSquare G x y z w) :
    ind H x y = ind H w z := by simp [ind, T.iff s]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [DecidableRel H.Adj] in
theorem Transp.compl (T : Transp G H) : Transp G (G \ H) where
  le e := e.1
  move s e := ⟨s.zw.symm, fun e' => e.2 ((T.iff s).2 e')⟩

omit [Fintype V] [DecidableEq V] in
theorem Transp.ind_compl (T : Transp G H) (x y : V) :
    ind (G \ H) x y = ind G x y - ind H x y := by
  by_cases h1 : H.Adj x y
  · simp [ind, h1, T.le h1]
  · by_cases h2 : G.Adj x y <;> simp [ind, h1, h2]

omit [DecidableEq V] in
theorem Transp.deg_compl (h : G.IsSRGWith 99 14 1 2) (T : Transp G H) (x : V) :
    deg (G \ H) x = 14 - deg H x := by
  rw [← deg_G h x]
  simp [deg, T.ind_compl, Finset.sum_sub_distrib]

/-! ### The triangle relation -/

theorem outside_card_le (h : G.IsSRGWith 99 14 1 2) (T : Transp G H) {x y z : V}
    (hxy : G.Adj x y) (hz : ∀ t, (G.Adj x t ∧ G.Adj y t) ↔ t = z) :
    (univ.filter fun u => H.Adj x u ∧ u ≠ y ∧ u ≠ z).card ≤
      (univ.filter fun v => H.Adj y v ∧ v ≠ x ∧ v ≠ z).card := by
  have hz0 := (hz z).2 rfl
  apply Finset.card_le_card_of_forall_subsingleton (fun u v => G.Adj u v)
  · intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu
    have hxu := T.le hu.1
    have hyu : ¬ G.Adj y u := fun e => hu.2.2 ((hz u).1 ⟨hxu, e⟩)
    obtain ⟨v, sq, -⟩ := other_exists h (Ne.symm hu.2.1) hyu hxy.symm hxu.symm
    refine ⟨v, ?_, sq.zw⟩
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨T.move sq.rot hu.1 |>.symm |> fun e => e.symm, sq.yw.symm, ?_⟩
    rintro rfl
    exact hu.2.1 (third_unique h hz0.1 hxu sq.zw.symm hxy hz0.2.symm)
  · intro v hv u hu u' hu'
    simp only [mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv hu hu'
    have hyv := T.le hv.1
    rcases common_le_two h (Ne.symm hv.2.1) hxy hyv.symm (T.le hu.1.1) hu.2.symm
      (T.le hu'.1.1) hu'.2.symm with e | e | e
    · exact absurd e.symm hu.1.2.1
    · exact absurd e.symm hu'.1.2.1
    · exact e

omit [DecidableRel G.Adj] in
theorem outside_card (T : Transp G H) {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ((univ.filter fun u => H.Adj x u ∧ u ≠ y ∧ u ≠ z).card : ℤ) =
      deg H x - ind H x y - ind H x z := by
  have _ := T
  rw [Finset.card_filter]
  push_cast
  have e : ∀ u, (if H.Adj x u ∧ u ≠ y ∧ u ≠ z then (1 : ℤ) else 0) =
      ind H x u - (if u = y then ind H x y else 0) - (if u = z then ind H x z else 0) := by
    intro u
    by_cases h1 : u = y
    · subst h1; simp [hyz]
    · by_cases h2 : u = z
      · subst h2; simp [h1]
      · simp [h1, h2, ind]
  simp_rw [e]
  have _ := hxy
  have _ := hxz
  simp [Finset.sum_sub_distrib, deg]

/-- Equation (1): in a triangle, degree minus the local degree is constant. -/
theorem tri_eq (h : G.IsSRGWith 99 14 1 2) (T : Transp G H) {x y z : V}
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) :
    deg H x - ind H x y - ind H x z = deg H y - ind H x y - ind H y z := by
  have hz : ∀ t, (G.Adj x t ∧ G.Adj y t) ↔ t = z := fun t =>
    ⟨fun ht => third_unique h hxy ht.1 ht.2 hxz hyz, by rintro rfl; exact ⟨hxz, hyz⟩⟩
  have h1 := outside_card_le h T hxy hz
  have h2 := outside_card_le h T hxy.symm (fun t => and_comm.trans (hz t))
  have h3 := outside_card (H := H) T hxy.ne hxz.ne hyz.ne
  have h4 := outside_card (H := H) T hxy.ne' hyz.ne hxz.ne
  rw [ind_comm y x] at h4
  rw [← h3, ← h4, le_antisymm h1 h2]

/-! ### Matrices -/

section Matrices
variable (R : Type*) [CommRing R]

/-- Adjacency matrix over `R`. -/
def adj (H : SimpleGraph V) [DecidableRel H.Adj] : Matrix V V R := fun x y => (ind H x y : R)

/-- Laplacian over `R`. -/
def lap (H : SimpleGraph V) [DecidableRel H.Adj] : Matrix V V R :=
  fun x y => if x = y then (deg H x : R) else - (ind H x y : R)

/-- The all-ones matrix. -/
def allOne (V : Type*) : Matrix V V R := fun _ _ => 1

variable {R}

omit [Fintype V] [DecidableEq V] in
theorem adj_eq_adjMatrix : adj R G = G.adjMatrix R := by
  ext x y; simp [adj, ind, SimpleGraph.adjMatrix_apply]

omit [Fintype V] [DecidableEq V] in
theorem adj_transpose : (adj R H)ᵀ = adj R H := by
  ext x y; simp [adj, ind_comm x y]

theorem lap_transpose : (lap R H)ᵀ = lap R H := by
  ext x y
  by_cases e : x = y
  · subst e; simp [lap]
  · simp [lap, e, Ne.symm e, ind_comm x y]

omit [Fintype V] [DecidableEq V] in
theorem adj_loc : Loc G (adj R G) := fun x y _ h2 => by simp [adj, ind_neg h2]

omit [DecidableRel G.Adj] in
theorem lap_loc (T : Transp G H) : Loc G (lap R H) := fun x y h1 h2 => by
  simp [lap, h1, ind_neg (fun e => h2 (T.le e))]

theorem adj_sq (h : G.IsSRGWith 99 14 1 2) :
    adj R G * adj R G = (12 : R) • (1 : Matrix V V R) + (2 : R) • allOne R V - adj R G := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    have h14 : ((deg G x : ℤ) : R) = 14 := by rw [deg_G h]; norm_num
    have : (adj R G * adj R G) x x = ((deg G x : ℤ) : R) := by
      rw [Matrix.mul_apply, deg, Int.cast_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [adj]
      rw [ind_comm t x]
      rcases ind_cases (H := G) x t with e | e <;> simp [e]
    rw [this, h14]
    simp [allOne, adj]; norm_num
  · by_cases ha : G.Adj x y
    · obtain ⟨z, hz⟩ := third_exists h ha
      have hz0 := (hz z).2 rfl
      rw [mul_edge adj_loc adj_loc ha hz]
      simp [allOne, adj, hxy, ind_pos ha, ind_pos hz0.1, ind_pos hz0.2.symm]; norm_num
    · obtain ⟨z, w, hzw, hz⟩ := pair_exists h hxy ha
      have h1 := (hz z).2 (Or.inl rfl)
      have h2 := (hz w).2 (Or.inr rfl)
      rw [mul_nonedge adj_loc adj_loc hxy ha hzw hz]
      simp [allOne, adj, hxy, ind_neg ha, ind_pos h1.1, ind_pos h1.2.symm, ind_pos h2.1,
        ind_pos h2.2.symm]; norm_num

/-- The identity `(3 - A)^2 = 7 (3 - A) + 2 J`. -/
theorem shift_sq (h : G.IsSRGWith 99 14 1 2) :
    ((3 : R) • (1 : Matrix V V R) - adj R G) * ((3 : R) • (1 : Matrix V V R) - adj R G) =
      (7 : R) • ((3 : R) • (1 : Matrix V V R) - adj R G) + (2 : R) • allOne R V := by
  have e := adj_sq (R := R) h
  rw [sub_mul, mul_sub, mul_sub, e]
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  module

theorem lap_comm (h : G.IsSRGWith 99 14 1 2) (T : Transp G H) :
    adj R G * lap R H = lap R H * adj R G := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [mul_comm, ← congrFun (congrFun (lap_transpose (R := R) (H := H)) x) t,
      ← congrFun (congrFun (adj_transpose (R := R) (H := G)) x) t]
    simp [Matrix.transpose_apply]
  · by_cases ha : G.Adj x y
    · obtain ⟨z, hz⟩ := third_exists h ha
      have hz0 := (hz z).2 rfl
      rw [mul_edge adj_loc (lap_loc T) ha hz, mul_edge (lap_loc T) adj_loc ha hz]
      have key := tri_eq h T ha hz0.1 hz0.2
      have key' : ((deg H x : ℤ) : R) - ind H x z = deg H y - ind H y z := by
        have : deg H x - ind H x z = deg H y - ind H y z := by linarith
        exact_mod_cast congrArg (Int.cast : ℤ → R) this
      simp only [adj, lap, ind_self, hxy, hz0.1.ne, hz0.2.ne', ite_true, ite_false, ind_pos ha,
        ind_pos hz0.1, ind_pos hz0.2.symm, ind_comm z y]
      push_cast
      linear_combination -key'
    · obtain ⟨z, w, hzw, hz⟩ := pair_exists h hxy ha
      have h1 := (hz z).2 (Or.inl rfl)
      have h2 := (hz w).2 (Or.inr rfl)
      have sq : IsSquare G x z y w := ⟨h1.1, h1.2.symm, h2.2, h2.1.symm, hxy, hzw⟩
      rw [mul_nonedge adj_loc (lap_loc T) hxy ha hzw hz,
        mul_nonedge (lap_loc T) adj_loc hxy ha hzw hz]
      simp only [adj, lap, h1.1.ne, h1.2.ne', h2.1.ne, h2.2.ne', ite_false, ind_pos h1.1,
        ind_pos h1.2.symm, ind_pos h2.1, ind_pos h2.2.symm]
      rw [T.ind_eq sq, T.ind_eq sq.rot]
      push_cast; ring

theorem allOne_lap : allOne R V * lap R H = 0 := by
  ext x y
  rw [Matrix.mul_apply]
  have : ∀ t, allOne R V x t * lap R H t y =
      (if t = y then (deg H y : R) else 0) - (ind H y t : R) := by
    intro t
    by_cases e : t = y
    · subst e; simp [allOne, lap]
    · simp [allOne, lap, e, ind_comm t y]
  simp_rw [this]
  simp [Finset.sum_sub_distrib, deg]

end Matrices

theorem four_ne : (4 : ZMod 7) ≠ 0 := by decide

theorem seven_dvd (h : G.IsSRGWith 99 14 1 2) (T : Transp G H) : (7 : ℤ) ∣ ∑ x, deg H x := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  set A := adj (ZMod 7) G
  set L := lap (ZMod 7) H
  have hc : A * L = L * A := lap_comm h T
  have hJ : allOne (ZMod 7) V * L = 0 := allOne_lap
  have h7 : (7 : ZMod 7) = 0 := by rfl
  set N : Matrix V V (ZMod 7) := (3 : ZMod 7) • 1 - A with hN
  have hNN : N * N = (2 : ZMod 7) • allOne (ZMod 7) V := by
    have := shift_sq (R := ZMod 7) h
    rw [h7, zero_smul, zero_add] at this
    exact this
  have hNL : L * N = N * L := by
    rw [hN, mul_sub, sub_mul, hc]; simp
  have hsq : (N * L) * (N * L) = 0 := by
    calc (N * L) * (N * L) = N * (L * N) * L := by noncomm_ring
      _ = (N * N) * L * L := by rw [hNL]; noncomm_ring
      _ = 0 := by rw [hNN, smul_mul_assoc, hJ, smul_zero, zero_mul]
  have hn : IsNilpotent ((N * L).trace) :=
    Matrix.isNilpotent_trace_of_isNilpotent ⟨2, by rw [pow_two, hsq]⟩
  have h0 := hn.eq_zero
  have t1 : (N * L).trace = 4 * ((∑ x, deg H x : ℤ) : ZMod 7) := by
    rw [hN, sub_mul, Matrix.trace_sub]
    have a1 : (((3 : ZMod 7) • (1 : Matrix V V (ZMod 7))) * L).trace =
        3 * ((∑ x, deg H x : ℤ) : ZMod 7) := by
      rw [smul_mul_assoc, one_mul, Matrix.trace_smul]
      simp [Matrix.trace, L, lap]
    have a2 : (A * L).trace = - ((∑ x, deg H x : ℤ) : ZMod 7) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      push_cast
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [deg]
      push_cast
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases e : t = x
      · subst e; simp [A, adj]
      · by_cases e2 : H.Adj x t
        · simp [A, L, adj, lap, e, ind_pos (T.le e2), ind_comm t x]
        · simp [L, lap, e, ind_comm t x, ind_neg e2]
    rw [a1, a2]; ring
  rw [t1] at h0
  have h4 : (4 : ZMod 7) ≠ 0 := four_ne
  have := (mul_eq_zero.1 h0).resolve_left h4
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).1 this

theorem fourteen_dvd (h : G.IsSRGWith 99 14 1 2) (T : Transp G H) :
    (14 : ℤ) ∣ ∑ x, deg H x := by
  have h1 := seven_dvd h T
  have h2 : (2 : ℤ) ∣ ∑ x, deg H x := by
    have := H.sum_degrees_eq_twice_card_edges
    refine ⟨H.edgeFinset.card, ?_⟩
    simp_rw [deg_eq]
    exact_mod_cast this
  omega

omit [DecidableEq V] in
theorem card_V (h : G.IsSRGWith 99 14 1 2) : Fintype.card V = 99 := h.card

/-! ### The quadratic identity and its Cauchy-Schwarz consequence -/

/-- Quadratic form of the adjacency matrix. -/
def qA (G : SimpleGraph V) [DecidableRel G.Adj] (u : V → ℤ) : ℤ :=
  ∑ x, u x * ∑ y, ind G x y * u y

theorem norm_sq (h : G.IsSRGWith 99 14 1 2) (u : V → ℤ) :
    ∑ x, ((∑ y, ind G x y * u y) - 3 * u x) ^ 2 =
      21 * ∑ x, u x ^ 2 - 7 * qA G u + 2 * (∑ x, u x) ^ 2 := by
  have e : ∑ x, (∑ y, ind G x y * u y) ^ 2 =
      12 * ∑ x, u x ^ 2 + 2 * (∑ x, u x) ^ 2 - qA G u := by
    have h1 := congrArg (fun M => u ⬝ᵥ (M *ᵥ u)) (adj_sq (R := ℤ) h)
    have h2 : u ⬝ᵥ ((adj ℤ G * adj ℤ G) *ᵥ u) = ∑ x, (∑ y, ind G x y * u y) ^ 2 := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        adj_transpose]
      simp [dotProduct, Matrix.mulVec, adj, pow_two]
    have h3 : u ⬝ᵥ (((12 : ℤ) • (1 : Matrix V V ℤ) + (2 : ℤ) • allOne ℤ V - adj ℤ G) *ᵥ u) =
        12 * ∑ x, u x ^ 2 + 2 * (∑ x, u x) ^ 2 - qA G u := by
      rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul]
      have : u ⬝ᵥ (allOne ℤ V *ᵥ u) = (∑ x, u x) ^ 2 := by
        simp [dotProduct, Matrix.mulVec, allOne, pow_two, Finset.sum_mul]
      rw [this]
      simp [dotProduct, Matrix.mulVec, adj, qA, pow_two]
    rw [← h2, h1, h3]
  have e2 : ∀ x, ((∑ y, ind G x y * u y) - 3 * u x) ^ 2 =
      (∑ y, ind G x y * u y) ^ 2 - 6 * (u x * ∑ y, ind G x y * u y) + 9 * u x ^ 2 :=
    fun x => by ring
  simp_rw [e2]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, e, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [qA]; ring

omit [DecidableEq V] in
theorem sum_adj (h : G.IsSRGWith 99 14 1 2) (u : V → ℤ) :
    ∑ x, ((∑ y, ind G x y * u y) - 3 * u x) = 11 * ∑ x, u x := by
  rw [Finset.sum_sub_distrib, Finset.sum_comm, ← Finset.mul_sum]
  have : ∀ y, ∑ x, ind G x y * u y = 14 * u y := by
    intro y
    rw [← Finset.sum_mul, ← deg_G h y, deg]
    simp_rw [ind_comm _ y]
  simp_rw [this]
  rw [← Finset.mul_sum]; ring

/-- Cauchy-Schwarz on a set outside which `(A - 3)u` vanishes. -/
theorem cs_bound (h : G.IsSRGWith 99 14 1 2) (u : V → ℤ) (S : Finset V)
    (hS : ∀ x ∉ S, (∑ y, ind G x y * u y) - 3 * u x = 0) :
    121 * (∑ x, u x) ^ 2 ≤
      S.card * (21 * ∑ x, u x ^ 2 - 7 * qA G u + 2 * (∑ x, u x) ^ 2) := by
  have h1 := sum_adj h u
  have h2 := norm_sq h u
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun x _ hx => hS x hx)] at h1
  rw [← Finset.sum_subset (Finset.subset_univ S)
    (fun x _ hx => by rw [hS x hx]; norm_num)] at h2
  have := sq_sum_le_card_mul_sum_sq (s := S)
    (f := fun x => (∑ y, ind G x y * u y) - 3 * u x)
  rw [h1, h2] at this
  linarith [this]

/-! ### Mates -/

/-- The third vertex of the triangle on an edge. -/
noncomputable def mate (G : SimpleGraph V) (x y : V) : V :=
  open Classical in if h : ∃ z, G.Adj x z ∧ G.Adj y z then h.choose else x

omit [DecidableEq V] in
theorem mate_spec (h : G.IsSRGWith 99 14 1 2) {x y : V} (hxy : G.Adj x y) :
    G.Adj x (mate G x y) ∧ G.Adj y (mate G x y) := by
  classical
  obtain ⟨z, hz⟩ := third_exists h hxy
  have : ∃ z, G.Adj x z ∧ G.Adj y z := ⟨z, (hz z).2 rfl⟩
  rw [mate, dite_eq_left this]
  exact this.choose_spec

omit [DecidableEq V] in
theorem mate_eq (h : G.IsSRGWith 99 14 1 2) {x y z : V} (hxy : G.Adj x y) (hxz : G.Adj x z)
    (hyz : G.Adj y z) : mate G x y = z := by
  classical
  exact third_unique h hxy (mate_spec h hxy).1 (mate_spec h hxy).2 hxz hyz

omit [DecidableEq V] in
theorem mate_mate (h : G.IsSRGWith 99 14 1 2) {x y : V} (hxy : G.Adj x y) :
    mate G x (mate G x y) = y :=
  mate_eq h (mate_spec h hxy).1 hxy (mate_spec h hxy).2.symm

omit [DecidableEq V] in
theorem sum_mate (h : G.IsSRGWith 99 14 1 2) (x : V) (F : V → ℤ) :
    ∑ y, ind G x y * F (mate G x y) = ∑ y, ind G x y * F y := by
  have e : ∀ F : V → ℤ, ∑ y, ind G x y * F y = ∑ y ∈ univ.filter (G.Adj x), F y := by
    intro F
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun y _ => by simp [ind]
  rw [e (fun y => F (mate G x y)), e F]
  refine Finset.sum_bij' (fun y _ => mate G x y) (fun y _ => mate G x y) ?_ ?_ ?_ ?_ ?_
  · intro y hy; simp only [mem_filter, mem_univ, true_and] at hy ⊢; exact (mate_spec h hy).1
  · intro y hy; simp only [mem_filter, mem_univ, true_and] at hy ⊢; exact (mate_spec h hy).1
  · intro y hy; simp only [mem_filter, mem_univ, true_and] at hy; exact mate_mate h hy
  · intro y hy; simp only [mem_filter, mem_univ, true_and] at hy; exact mate_mate h hy
  · intro y _; rfl

omit [DecidableEq V] in
/-- Compare two sums over neighbours triangle by triangle. -/
theorem sum_le_of_pair (h : G.IsSRGWith 99 14 1 2) (x : V) (F K : V → ℤ)
    (hp : ∀ y z, G.Adj x y → G.Adj x z → G.Adj y z → F y + F z ≤ K y + K z) :
    ∑ y, ind G x y * F y ≤ ∑ y, ind G x y * K y := by
  have h1 : ∑ y, (ind G x y * F y + ind G x y * F (mate G x y)) ≤
      ∑ y, (ind G x y * K y + ind G x y * K (mate G x y)) := by
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases e : G.Adj x y
    · have := hp y _ e (mate_spec h e).1 (mate_spec h e).2
      simp only [ind_pos e, one_mul]; exact this
    · simp [ind_neg e]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_mate h, sum_mate h] at h1
  linarith

omit [DecidableEq V] in
/-- A mate-invariant indicator has even sum over the neighbours of a vertex. -/
theorem even_of_mate (h : G.IsSRGWith 99 14 1 2) (x : V) (F : V → ℤ)
    (hp : ∀ y z, G.Adj x y → G.Adj x z → G.Adj y z → F y = F z) :
    (2 : ℤ) ∣ ∑ y, ind G x y * F y := by
  have : ((∑ y, ind G x y * F y : ℤ) : ZMod 2) = 0 := by
    have e : ∑ y, ind G x y * F y = ∑ y ∈ univ.filter (G.Adj x), F y := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun y _ => by simp [ind]
    rw [e, Int.cast_sum]
    refine Finset.sum_involution (fun y _ => mate G x y) ?_ ?_ ?_ ?_
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      rw [← hp y _ hy (mate_spec h hy).1 (mate_spec h hy).2]
      exact CharTwo.add_self_eq_zero _
    · intro y hy _
      simp only [mem_filter, mem_univ, true_and] at hy
      exact (mate_spec h hy).2.ne'
    · intro y hy; simp only [mem_filter, mem_univ, true_and] at hy ⊢; exact (mate_spec h hy).1
    · intro y hy; simp only [mem_filter, mem_univ, true_and] at hy; exact mate_mate h hy
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 this

end ConwayNinetyNineTransport
