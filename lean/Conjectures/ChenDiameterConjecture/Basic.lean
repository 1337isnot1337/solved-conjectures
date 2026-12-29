import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Graphs with two local intersection numbers

`IsLocalGraph G s c a k` is the class of connected graphs of maximum degree `k` and girth `2s-1`
or `2s` with `c` steps toward a vertex at distance `s` and `a` steps that stay at the same distance
from a vertex at distance `s-1`. The structure `Core G t c a`, with `t = s-1`, records what the
arguments use: below distance `t` every vertex has one neighbour closer to a fixed root and no
neighbour at the same distance.
-/

namespace ChenDiameterConjecture

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

/-- A connected graph of maximum degree `k` and girth `2s-1` or `2s`, in which a vertex `x` has
exactly `c` neighbours at distance `s-1` from `y` whenever `d(x,y) = s`, and exactly `a` such
neighbours whenever `d(x,y) = s-1`. The graph may be infinite. -/
structure IsLocalGraph (G : SimpleGraph V) [G.LocallyFinite] (s c a k : ℕ) : Prop where
  connected : G.Connected
  degree_le : ∀ v, G.degree v ≤ k
  exists_degree : ∃ v, G.degree v = k
  girth_eq : G.girth = 2 * s - 1 ∨ G.girth = 2 * s
  count_c : ∀ x y, G.dist x y = s → #{z ∈ G.neighborFinset x | G.dist z y = s - 1} = c
  count_a : ∀ x y, G.dist x y = s - 1 → #{z ∈ G.neighborFinset x | G.dist z y = s - 1} = a

/-- The local facts used below, with `t = s-1`. -/
structure Core (G : SimpleGraph V) [G.LocallyFinite] (t c a : ℕ) : Prop where
  pos : 1 ≤ t
  connected : G.Connected
  parent : ∀ x u p q, G.Adj u p → G.Adj u q → G.dist x p + 1 = G.dist x u →
    G.dist x q + 1 = G.dist x u → G.dist x u ≤ t → p = q
  no_level : ∀ x u v, G.Adj u v → G.dist x u = G.dist x v → t ≤ G.dist x u
  count_c : ∀ x u, G.dist x u = t + 1 → #{v ∈ G.neighborFinset u | G.dist x v = t} = c
  count_a : ∀ x u, G.dist x u = t → #{v ∈ G.neighborFinset u | G.dist x v = t} = a

omit [G.LocallyFinite] in
theorem exists_geodesic_via (hc : G.Connected) {x u p : V} (h : G.Adj u p)
    (hp : G.dist x p + 1 = G.dist x u) :
    ∃ w : G.Walk u x, w.IsPath ∧ w.length = G.dist x u ∧ w.snd = p := by
  obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist p x
  refine ⟨Walk.cons h w, ?_, ?_, by simp⟩
  · apply Walk.isPath_of_length_eq_dist
    rw [Walk.length_cons, hw, dist_comm, hp, dist_comm]
  · rw [Walk.length_cons, hw, dist_comm, hp]

theorem IsLocalGraph.core {s c a k : ℕ} (h : IsLocalGraph G s c a k) (hs : 2 ≤ s) :
    Core G (s - 1) c a where
  pos := by omega
  connected := h.connected
  parent := by
    intro x u p q hp hq hpd hqd hle
    by_contra hne
    obtain ⟨w₁, h₁, l₁, e₁⟩ := exists_geodesic_via h.connected hp hpd
    obtain ⟨w₂, h₂, l₂, e₂⟩ := exists_geodesic_via h.connected hq hqd
    have hw : w₁ ≠ w₂ := by rintro rfl; exact hne (e₁.symm.trans e₂)
    obtain ⟨_, _, _, C, hC, hl⟩ := h₁.exists_isCycle_length_le_add_of_ne h₂ hw
    have := hC.girth_le_length
    rcases h.girth_eq with e | e <;> omega
  no_level := by
    intro x u v huv he
    obtain ⟨w₁, h₁, l₁⟩ := h.connected.exists_path_of_dist u x
    obtain ⟨w₂, h₂, l₂⟩ := h.connected.exists_path_of_dist v x
    have hu : u ∉ w₂.support := by
      intro hu
      have h3 := w₂.take_spec hu
      have h4 := congrArg Walk.length h3
      rw [Walk.length_append] at h4
      have h5 := dist_le (w₂.dropUntil u hu)
      have h6 := dist_le (w₂.takeUntil u hu)
      rw [dist_eq_one_iff_adj.mpr huv.symm] at h6
      rw [dist_comm (u := x), dist_comm (u := x)] at he
      omega
    have h3 : (Walk.cons huv w₂).IsPath := h₂.cons hu
    have hw : w₁ ≠ Walk.cons huv w₂ := by
      intro e
      have := congrArg Walk.length e
      rw [Walk.length_cons] at this
      rw [dist_comm (u := x), dist_comm (u := x)] at he
      omega
    obtain ⟨_, _, _, C, hC, hl⟩ := h₁.exists_isCycle_length_le_add_of_ne h3 hw
    have := hC.girth_le_length
    rw [Walk.length_cons] at hl
    rw [dist_comm (u := x), dist_comm (u := x)] at he
    rw [dist_comm (u := x)]
    rcases h.girth_eq with e | e <;> omega
  count_c := by
    intro x u hu
    rw [← h.count_c u x (by rw [dist_comm]; omega)]
    simp only [dist_comm (v := x)]
  count_a := by
    intro x u hu
    rw [← h.count_a u x (by rw [dist_comm]; omega)]
    simp only [dist_comm (v := x)]

omit [G.LocallyFinite] in
theorem dist_adj_le (hc : G.Connected) {u v : V} (h : G.Adj u v) (x : V) :
    G.dist x v ≤ G.dist x u + 1 := by
  have := hc.dist_triangle (u := x) (v := u) (w := v)
  rwa [dist_eq_one_iff_adj.mpr h] at this

omit [G.LocallyFinite] in
theorem dist_adj_le' (hc : G.Connected) {x y : V} (h : G.Adj x y) (u : V) :
    G.dist y u ≤ G.dist x u + 1 := by
  rw [dist_comm, dist_comm (u := x)]; exact dist_adj_le hc h u

omit [G.LocallyFinite] in
theorem exists_parent (hc : G.Connected) {x u : V} (h : 1 ≤ G.dist x u) :
    ∃ p, G.Adj u p ∧ G.dist x p + 1 = G.dist x u := by
  obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist u x
  cases w with
  | nil => simp at h
  | @cons _ p _ hp w' =>
    refine ⟨p, hp, ?_⟩
    have h1 := dist_le w'
    have h2 := dist_adj_le hc hp.symm x
    rw [Walk.length_cons, dist_comm] at hw
    rw [dist_comm] at h1
    omega

/-! ### Finite spheres and balls -/

/-- The closed ball, built by adding neighbours. -/
noncomputable def ballSet (G : SimpleGraph V) [G.LocallyFinite] (x : V) : ℕ → Finset V
  | 0 => {x}
  | i + 1 => (ballSet G x i).biUnion fun u => insert u (G.neighborFinset u)

theorem mem_ballSet (hc : G.Connected) (x u : V) (i : ℕ) :
    u ∈ ballSet G x i ↔ G.dist x u ≤ i := by
  induction i generalizing u with
  | zero => rw [ballSet, mem_singleton, Nat.le_zero, hc.dist_eq_zero_iff, eq_comm]
  | succ i ih =>
    simp only [ballSet, mem_biUnion, mem_insert, mem_neighborFinset, ih]
    constructor
    · rintro ⟨v, hv, rfl | h⟩
      · omega
      · have := dist_adj_le hc h x; omega
    · intro h
      by_cases h0 : G.dist x u ≤ i
      · exact ⟨u, h0, Or.inl rfl⟩
      · obtain ⟨p, hp, hd⟩ := exists_parent hc (x := x) (u := u) (by omega)
        exact ⟨p, by omega, Or.inr hp.symm⟩

/-- The vertices at distance `i` from `x`. -/
noncomputable def sph (G : SimpleGraph V) [G.LocallyFinite] (x : V) (i : ℕ) : Finset V :=
  {u ∈ ballSet G x i | G.dist x u = i}

theorem mem_sph (hc : G.Connected) {x u : V} {i : ℕ} : u ∈ sph G x i ↔ G.dist x u = i := by
  rw [sph, mem_filter, mem_ballSet hc]; omega

namespace Core

variable {t c a : ℕ} (C : Core G t c a)
include C

theorem step (x : V) {u v : V} (h : G.Adj u v) :
    G.dist x v ≤ G.dist x u + 1 ∧ G.dist x u ≤ G.dist x v + 1 :=
  ⟨dist_adj_le C.connected h x, dist_adj_le C.connected h.symm x⟩

theorem step' {x y : V} (h : G.Adj x y) (u : V) :
    G.dist y u ≤ G.dist x u + 1 ∧ G.dist x u ≤ G.dist y u + 1 :=
  ⟨dist_adj_le' C.connected h u, dist_adj_le' C.connected h.symm u⟩

theorem no_level' {x y : V} (h : G.Adj x y) (u : V) (he : G.dist x u = G.dist y u) :
    t ≤ G.dist x u := by
  rw [dist_comm]; apply C.no_level u x y h; rw [dist_comm, he, dist_comm]

theorem parent' {u x y z : V} (h1 : G.Adj x y) (h2 : G.Adj x z)
    (hy : G.dist y u + 1 = G.dist x u) (hz : G.dist z u + 1 = G.dist x u)
    (h : G.dist x u ≤ t) : y = z := by
  rw [dist_comm, dist_comm (u := x)] at hy hz
  rw [dist_comm] at h
  exact C.parent u x y z h1 h2 hy hz h

/-- The parent of a vertex on the outer sphere of `x` stays at distance `t` from an adjacent
centre in another direction. -/
theorem parent_far {x y u p : V} (hxy : G.Adj x y)
    (hy : t ≤ G.dist y u) (hp : G.Adj u p) (hd : G.dist x p + 1 = t) : G.dist y p = t := by
  have h1 := C.step' hxy p
  have h2 := C.step y hp
  by_contra hne
  have := C.no_level' hxy p (by omega)
  omega

/-- The neighbours of `u` in `U_{y|x}`, for `u` in `U_{x|y}`. -/
theorem card_row {x y u : V} (hxy : G.Adj x y) (hu : G.dist x u = t) (hy : t ≤ G.dist y u) :
    #{v ∈ G.neighborFinset u | G.dist y v = t ∧ t ≤ G.dist x v} + 1 =
      if G.dist y u = t then a else c := by
  have ht := C.pos
  obtain ⟨p, hp, hd⟩ := exists_parent C.connected (x := x) (u := u) (by omega)
  have hpy := C.parent_far hxy hy hp (by omega)
  have e : {v ∈ G.neighborFinset u | G.dist y v = t ∧ t ≤ G.dist x v} =
      ({v ∈ G.neighborFinset u | G.dist y v = t} : Finset V).erase p := by
    ext v
    simp only [mem_filter, mem_erase, mem_neighborFinset]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨by rintro rfl; omega, h1, h2⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h2, h3, ?_⟩
      by_contra h4
      have := C.step x h2
      exact h1 (C.parent x u v p h2 hp (by omega) hd (by omega))
  have hmem : p ∈ ({v ∈ G.neighborFinset u | G.dist y v = t} : Finset V) := by
    simp [hp, hpy]
  rw [e, card_erase_add_one hmem]
  have h1 := C.step' hxy u
  split_ifs with h
  · exact C.count_a y u h
  · exact C.count_c y u (by omega)

theorem a_pos_of {x y u : V} (hxy : G.Adj x y) (hu : G.dist x u = t) (hy : G.dist y u = t) :
    1 ≤ a := by
  have := C.card_row hxy hu hy.ge
  rw [ite_eq_left hy] at this; omega

/-- Children: a vertex at distance `i`, `1 ≤ i ≤ t`, has all neighbours but one at distance at
least `i`. -/
theorem card_children {x u : V} (h1 : 1 ≤ G.dist x u) (h2 : G.dist x u ≤ t) :
    #{v ∈ G.neighborFinset u | G.dist x u ≤ G.dist x v} + 1 = G.degree u := by
  obtain ⟨p, hp, hd⟩ := exists_parent C.connected h1
  have e : {v ∈ G.neighborFinset u | G.dist x u ≤ G.dist x v} = (G.neighborFinset u).erase p := by
    ext v
    simp only [mem_filter, mem_erase, mem_neighborFinset]
    constructor
    · rintro ⟨h, h'⟩; exact ⟨by rintro rfl; omega, h⟩
    · rintro ⟨h, h'⟩
      refine ⟨h', ?_⟩
      by_contra h4
      have := C.step x h'
      exact h (C.parent x u v p h' hp (by omega) hd h2)
  rw [e, card_erase_add_one (by simpa using hp), card_neighborFinset_eq_degree]

/-! ### The degree comparison -/

theorem weight_row {x y : V} (hd : G.dist x y = t) {z₀ w : V} (hz₀ : G.Adj y z₀)
    (hz₀d : G.dist x z₀ + 1 = t) (hw : G.Adj x w) (hwd : t ≤ G.dist w y) :
    ∑ z ∈ (G.neighborFinset y).erase z₀,
      (if G.dist w z = t then (1 : ℝ) else if G.dist w z + 1 = t then (c : ℝ) - a else 0) =
      c - 1 := by
  have ht := C.pos
  have h0 : G.dist w z₀ = t := by
    exact C.parent_far hw hwd hz₀ hz₀d
  have key : ∑ z ∈ G.neighborFinset y,
      (if G.dist w z = t then (1 : ℝ) else if G.dist w z + 1 = t then (c : ℝ) - a else 0) = c := by
    have e : ∀ z, (if G.dist w z = t then (1 : ℝ) else
        if G.dist w z + 1 = t then (c : ℝ) - a else 0) =
        (if G.dist w z = t then (1 : ℝ) else 0) +
          (if G.dist w z + 1 = t then (c : ℝ) - a else 0) := by
      intro z; split_ifs <;> first | omega | simp
    simp only [e, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have h1 := C.step' hw y
    by_cases h : G.dist w y = t
    · rw [C.count_a w y h]
      obtain ⟨p, hp, hpd⟩ := exists_parent C.connected (x := w) (u := y) (by omega)
      have : ({z ∈ G.neighborFinset y | G.dist w z + 1 = t} : Finset V) = {p} := by
        ext z
        simp only [mem_filter, mem_neighborFinset, mem_singleton]
        constructor
        · rintro ⟨h2, h3⟩; exact C.parent w y z p h2 hp (by omega) hpd (by omega)
        · rintro rfl; exact ⟨hp, by omega⟩
      rw [this]; simp
    · rw [C.count_c w y (by omega)]
      have : ({z ∈ G.neighborFinset y | G.dist w z + 1 = t} : Finset V) = ∅ := by
        rw [filter_eq_empty_iff]
        intro z hz h3
        have := C.step w ((mem_neighborFinset _ _ _).mp hz); omega
      rw [this]; simp
  have := add_sum_erase (G.neighborFinset y)
    (fun z => if G.dist w z = t then (1 : ℝ) else if G.dist w z + 1 = t then (c : ℝ) - a else 0)
    (by simpa using hz₀ : z₀ ∈ G.neighborFinset y)
  rw [key] at this
  simp only [h0, ite_true] at this
  linarith

/-- Two vertices at distance `t` have the same degree. -/
theorem degree_eq_of_dist (hc2 : 2 ≤ c) {x y : V} (hd : G.dist x y = t) :
    G.degree x = G.degree y := by
  have ht := C.pos
  obtain ⟨z₀, hz₀, hz₀d⟩ := exists_parent C.connected (x := x) (u := y) (by omega)
  have hd' : G.dist y x = t := by rw [dist_comm]; exact hd
  obtain ⟨w₀, hw₀, hw₀d⟩ := exists_parent C.connected (x := y) (u := x) (by omega)
  have far : ∀ {x y w₀ w : V}, G.dist y x = t → G.Adj x w₀ → G.dist y w₀ + 1 = G.dist y x →
      w ∈ (G.neighborFinset x).erase w₀ → G.Adj x w ∧ t ≤ G.dist w y := by
    intro x y w₀ w h h1 h2 h3
    rw [mem_erase, mem_neighborFinset] at h3
    refine ⟨h3.2, ?_⟩
    by_contra h4
    rw [dist_comm] at h4
    have := C.step y h3.2
    exact h3.1 (C.parent y x w w₀ h3.2 h1 (by omega) h2 (by omega))
  have hrow := sum_congr rfl fun w hw =>
    C.weight_row hd hz₀ (by omega) (far hd' hw₀ hw₀d hw).1 (far hd' hw₀ hw₀d hw).2
  have hcol := sum_congr rfl fun z hz =>
    C.weight_row hd' hw₀ (by omega) (far hd hz₀ hz₀d hz).1 (far hd hz₀ hz₀d hz).2
  rw [sum_comm] at hrow
  have e : (∑ z ∈ (G.neighborFinset y).erase z₀, ∑ w ∈ (G.neighborFinset x).erase w₀,
      (if G.dist w z = t then (1 : ℝ) else if G.dist w z + 1 = t then (c : ℝ) - a else 0)) =
      ∑ z ∈ (G.neighborFinset y).erase z₀, ∑ w ∈ (G.neighborFinset x).erase w₀,
      (if G.dist z w = t then (1 : ℝ) else if G.dist z w + 1 = t then (c : ℝ) - a else 0) := by
    refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
    rw [dist_comm]
  rw [e, hcol] at hrow
  simp only [sum_const, nsmul_eq_mul] at hrow
  have h2 : (c : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ c := by exact_mod_cast hc2
    linarith
  have h3 := mul_right_cancel₀ h2 hrow
  have h4 : #((G.neighborFinset y).erase z₀) = #((G.neighborFinset x).erase w₀) := by
    exact_mod_cast h3
  have h5 := card_erase_add_one (by simpa using hz₀ : z₀ ∈ G.neighborFinset y)
  have h6 := card_erase_add_one (by simpa using hw₀ : w₀ ∈ G.neighborFinset x)
  rw [card_neighborFinset_eq_degree] at h5 h6
  omega

end Core

end ChenDiameterConjecture
