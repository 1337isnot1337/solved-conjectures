import Conjectures.Erdos132RareDistances.ConvexOrder

/-!
# The smallest distance in strictly convex position

Among `b` points in strictly convex position the smallest distance occurs at most `b + 2` times.
The proof cuts the polygon along chords of smallest length.  For the part `i, …, j` of the boundary
put `f = (number of shortest pairs) - (j - i)`.  If the boundary turns by less than `180` degrees along
the part then `f ≤ 1`, and `f = 1` forces a turn of at least `120` degrees.
-/

namespace Erdos132RareDistances

open Finset

noncomputable section
open Classical

/-- The number of index pairs in `[i, j]` at distance `a`. -/
def gp (v : ℕ → ℂ) (a : ℝ) (i j : ℕ) : ℕ :=
  ((Icc i j ×ˢ Icc i j).filter fun p => p.1 < p.2 ∧ dist (v p.1) (v p.2) = a).card

section Count
variable {v : ℕ → ℂ} {a : ℝ} {i j k : ℕ}

private theorem mem_gp {i j : ℕ} {p : ℕ × ℕ} :
    (p ∈ (Icc i j ×ˢ Icc i j).filter fun p => p.1 < p.2 ∧ dist (v p.1) (v p.2) = a) ↔
      i ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ j ∧ dist (v p.1) (v p.2) = a := by
  simp only [mem_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩; exact ⟨h1, h5, h4, h6⟩
  · rintro ⟨h1, h5, h4, h6⟩; exact ⟨⟨⟨h1, by omega⟩, by omega, h4⟩, h5, h6⟩

theorem gp_self : gp v a i i = 0 := by
  refine card_eq_zero.2 (eq_empty_of_forall_notMem fun p hp => ?_)
  obtain ⟨h1, h2, h3, -⟩ := mem_gp.1 hp; omega

theorem gp_succ_le : gp v a i (i + 1) ≤ 1 := by
  refine card_le_one.2 fun p hp q hq => ?_
  obtain ⟨h1, h2, h3, -⟩ := mem_gp.1 hp
  obtain ⟨g1, g2, g3, -⟩ := mem_gp.1 hq
  exact Prod.ext (by omega) (by omega)

theorem gp_succ_eq (h : dist (v i) (v (i + 1)) ≠ a) : gp v a i (i + 1) = 0 := by
  refine card_eq_zero.2 (eq_empty_of_forall_notMem fun p hp => h ?_)
  obtain ⟨h1, h2, h3, h4⟩ := mem_gp.1 hp
  rwa [show p.1 = i by omega, show p.2 = i + 1 by omega] at h4

theorem gp_split (h : ∀ s t, i ≤ s → s < k → k < t → t ≤ j → dist (v s) (v t) ≠ a) :
    gp v a i j ≤ gp v a i k + gp v a k j := by
  refine (card_le_card fun p hp => ?_).trans (card_union_le _ _)
  obtain ⟨h1, h2, h3, h4⟩ := mem_gp.1 hp
  rcases le_or_gt p.2 k with h5 | h5
  · exact mem_union_left _ (mem_gp.2 ⟨h1, h2, h5, h4⟩)
  · rcases le_or_gt k p.1 with h6 | h6
    · exact mem_union_right _ (mem_gp.2 ⟨h6, h2, h3, h4⟩)
    · exact absurd h4 (h _ _ h1 h6 h5 h3)

theorem gp_split_add (h : ∀ s t, i ≤ s → s < k → k < t → t ≤ j → dist (v s) (v t) = a → s = i ∧ t = j) :
    gp v a i j ≤ 1 + (gp v a i k + gp v a k j) := by
  have hs : ((Icc i j ×ˢ Icc i j).filter fun p => p.1 < p.2 ∧ dist (v p.1) (v p.2) = a) ⊆
      {(i, j)} ∪ (((Icc i k ×ˢ Icc i k).filter fun p => p.1 < p.2 ∧ dist (v p.1) (v p.2) = a) ∪
        ((Icc k j ×ˢ Icc k j).filter fun p => p.1 < p.2 ∧ dist (v p.1) (v p.2) = a)) := by
    intro p hp
    obtain ⟨h1, h2, h3, h4⟩ := mem_gp.1 hp
    rcases le_or_gt p.2 k with h5 | h5
    · exact mem_union_right _ (mem_union_left _ (mem_gp.2 ⟨h1, h2, h5, h4⟩))
    · rcases le_or_gt k p.1 with h6 | h6
      · exact mem_union_right _ (mem_union_right _ (mem_gp.2 ⟨h6, h2, h3, h4⟩))
      · obtain ⟨g1, g2⟩ := h _ _ h1 h6 h5 h3 h4
        exact mem_union_left _ (mem_singleton.2 (Prod.ext g1 g2))
  refine (card_le_card hs).trans ((card_union_le _ _).trans ?_)
  rw [card_singleton]
  exact Nat.add_le_add_left (card_union_le _ _) 1

end Count

private theorem third_le {δ : ℝ} (h0 : 0 < δ) (hc : Real.cos δ ≤ 1 / 2) : Real.pi / 3 ≤ δ := by
  by_contra h
  push Not at h
  have := Real.cos_lt_cos_of_nonneg_of_le_pi h0.le (by linarith [Real.pi_pos]) h
  rw [Real.cos_pi_div_three] at this; linarith

private theorem two_thirds_le {δ : ℝ} (h0 : 0 < δ) (hc : Real.cos δ ≤ -(1 / 2)) : 2 * Real.pi / 3 ≤ δ := by
  by_contra h
  push Not at h
  have := Real.cos_lt_cos_of_nonneg_of_le_pi h0.le (by linarith [Real.pi_pos]) h
  have e : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  rw [e] at this; linarith

namespace Cyclic
variable {N : ℕ} {v : ℕ → ℂ} {α : ℕ → ℝ} {a : ℝ}

/-- All distances among the vertices are at least `a`. -/
def Sep (N : ℕ) (v : ℕ → ℂ) (a : ℝ) : Prop := ∀ i j, i < j → j < i + N → a ≤ dist (v i) (v j)

private theorem law_a {p q : ℝ} (x z : ℝ) : (p * Real.cos x + q * Real.cos z) ^ 2 + (p * Real.sin x + q * Real.sin z) ^ 2
    = p ^ 2 + q ^ 2 + 2 * (p * q * Real.cos (z - x)) := by
  rw [Real.cos_sub]
  linear_combination p ^ 2 * Real.sin_sq_add_cos_sq x + q ^ 2 * Real.sin_sq_add_cos_sq z

private theorem law_b {p q : ℝ} (x z : ℝ) : (q * Real.cos z - p * Real.cos x) ^ 2 + (q * Real.sin z - p * Real.sin x) ^ 2
    = p ^ 2 + q ^ 2 - 2 * (p * q * Real.cos (z - x)) := by
  rw [Real.cos_sub]
  linear_combination p ^ 2 * Real.sin_sq_add_cos_sq x + q ^ 2 * Real.sin_sq_add_cos_sq z

/-- A chord of smallest length is opposite to a turn of at least `120` degrees. -/
theorem turn_opposite (h : Cyclic N v α) (ha : 0 < a) (hs : Sep N v a) {i j k : ℕ} (hij : i < j) (hjk : j < k)
    (hk : k < i + N) (hU : dist (v i) (v k) = a) : 2 * Real.pi / 3 ≤ ang v α j k - ang v α i j := by
  obtain ⟨o1, o2, o3⟩ := h.ang_lt hij hjk hk
  obtain ⟨-, -, a3, a4⟩ := h.ang_spec hij (hjk.trans hk)
  obtain ⟨-, -, c3, c4⟩ := h.ang_spec hjk (by omega : k < j + N)
  have p1 := hs i j hij (hjk.trans hk); have p2 := hs j k hjk (by omega)
  have e := dist_sq (v i) (v k)
  have l := law_a (p := dist (v i) (v j)) (q := dist (v j) (v k)) (ang v α i j) (ang v α j k)
  rw [← a3, ← a4, ← c3, ← c4] at l
  have e2 : a ^ 2 = dist (v i) (v j) ^ 2 + dist (v j) (v k) ^ 2
      + 2 * (dist (v i) (v j) * dist (v j) (v k) * Real.cos (ang v α j k - ang v α i j)) := by
    rw [← l, ← hU, e]; ring
  refine two_thirds_le (by linarith) ?_
  by_contra hn
  push Not at hn
  have h1 : a * a ≤ dist (v i) (v j) * dist (v j) (v k) := mul_le_mul p1 p2 ha.le (ha.le.trans p1)
  have h2 : dist (v i) (v j) * dist (v j) (v k) * -(1 / 2) < dist (v i) (v j) * dist (v j) (v k) * _ :=
    mul_lt_mul_of_pos_left hn ((mul_pos ha ha).trans_le h1)
  linarith [sq_nonneg (dist (v i) (v j) - dist (v j) (v k))]

theorem turn_left (h : Cyclic N v α) (ha : 0 < a) (hs : Sep N v a) {i j k : ℕ} (hij : i < j) (hjk : j < k)
    (hk : k < i + N) (hU : dist (v i) (v k) = a) (hU' : dist (v i) (v j) = a) :
    Real.pi / 3 ≤ ang v α i k - ang v α i j := by
  obtain ⟨o1, o2, o3⟩ := h.ang_lt hij hjk hk
  obtain ⟨-, -, a3, a4⟩ := h.ang_spec hij (hjk.trans hk)
  obtain ⟨-, -, c3, c4⟩ := h.ang_spec (hij.trans hjk) hk
  have p2 := pow_le_pow_left₀ ha.le (hs j k hjk (by omega)) 2
  have l := law_b (p := dist (v i) (v j)) (q := dist (v i) (v k)) (ang v α i j) (ang v α i k)
  rw [← a3, ← a4, ← c3, ← c4, hU, hU'] at l
  rw [dist_sq] at p2
  refine third_le (by linarith) ?_
  refine le_of_mul_le_mul_left ?_ (mul_pos ha ha)
  linarith

theorem turn_right (h : Cyclic N v α) (ha : 0 < a) (hs : Sep N v a) {i j k : ℕ} (hij : i < j) (hjk : j < k)
    (hk : k < i + N) (hU : dist (v i) (v k) = a) (hU' : dist (v j) (v k) = a) :
    Real.pi / 3 ≤ ang v α j k - ang v α i k := by
  obtain ⟨o1, o2, o3⟩ := h.ang_lt hij hjk hk
  obtain ⟨-, -, a3, a4⟩ := h.ang_spec (hij.trans hjk) hk
  obtain ⟨-, -, c3, c4⟩ := h.ang_spec hjk (by omega : k < j + N)
  have p2 := pow_le_pow_left₀ ha.le (hs i j hij (by omega)) 2
  have l := law_b (p := dist (v i) (v k)) (q := dist (v j) (v k)) (ang v α i k) (ang v α j k)
  rw [← a3, ← a4, ← c3, ← c4, hU, hU'] at l
  rw [dist_sq] at p2
  refine third_le (by linarith) ?_
  refine le_of_mul_le_mul_left ?_ (mul_pos ha ha)
  linarith

/-- Two chords of smallest length do not cross. -/
theorem not_cross (h : Cyclic N v α) (ha : 0 < a) (hs : Sep N v a) {i j k l : ℕ} (hij : i < j) (hjk : j < k)
    (hkl : k < l) (hl : l < i + N) (h1 : dist (v i) (v k) = a) (h2 : dist (v j) (v l) = a) : False := by
  have t1 := h.turn_opposite ha hs hij hjk (by omega) h1
  have t2 := h.turn_opposite ha hs hjk hkl (by omega) h2
  have t3 := h.turn_opposite ha hs hkl hl (by omega) (by rw [h.period, dist_comm]; exact h1)
  rw [h.ang_rev (by omega) hl] at t3
  have := (h.ang_lt (hij.trans hjk) hkl hl).2.2
  have b := (h.ang_lt hij (hjk.trans hkl) hl)
  have b1 := (h.ang_spec hij (by omega)).1
  have b2 := (h.ang_spec hl (by omega : i + N < l + N)).2.1
  rw [h.ang_rev (by omega) hl, h.turn] at b2
  linarith

theorem edge_mono (h : Cyclic N v α) (hN : 1 < N) {s t : ℕ} (hst : s ≤ t) :
    ang v α s (s + 1) ≤ ang v α t (t + 1) := by
  rcases hst.eq_or_lt with rfl | h1
  · exact le_rfl
  · exact (h.edge_lt hN h1).le

theorem last_mono (h : Cyclic N v α) (hN : 1 < N) {s t : ℕ} (h0 : 0 < s) (hst : s ≤ t) :
    ang v α (s - 1) s ≤ ang v α (t - 1) t := by
  have := h.edge_mono hN (by omega : s - 1 ≤ t - 1)
  rwa [Nat.sub_add_cancel h0, Nat.sub_add_cancel (by omega : 1 ≤ t)] at this

theorem last_lt (h : Cyclic N v α) (hN : 1 < N) {s t : ℕ} (h0 : 0 < s) (hst : s ≤ t) :
    ang v α (s - 1) s < ang v α t (t + 1) := by
  have := h.edge_lt hN (by omega : s - 1 < t)
  rwa [Nat.sub_add_cancel h0] at this

/-- A witness for a part with more shortest pairs than boundary steps. -/
def Witness (v : ℕ → ℂ) (α : ℕ → ℝ) (a : ℝ) (i j : ℕ) : Prop := ∃ p q, i ≤ p ∧ p < q ∧ q ≤ j ∧
  dist (v p) (v q) = a ∧ Real.pi / 3 ≤ ang v α p q - ang v α p (p + 1) ∧
  Real.pi / 3 ≤ ang v α (q - 1) q - ang v α p q

theorem Witness.turn {i j : ℕ} (h : Cyclic N v α) (hN : 1 < N) (hw : Witness v α a i j) :
    2 * Real.pi / 3 ≤ ang v α (j - 1) j - ang v α i (i + 1) := by
  obtain ⟨p, q, h1, h2, h3, -, h5, h6⟩ := hw
  have := h.edge_mono hN h1
  have := h.last_mono hN (by omega : 0 < q) h3
  linarith

private theorem base_le {A x : ℝ} (hA : 0 ≤ A) (h1 : Real.pi / 3 ≤ x) (h2 : x ≤ 2 * Real.pi / 3)
    (h : Real.sin x ≤ Real.sin A) : Real.pi / 3 ≤ A := by
  by_contra hn
  push Not at hn
  have hpi := Real.pi_pos
  have h3 : Real.sin A < Real.sin (Real.pi / 3) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) hn
  have h4 : Real.sin (Real.pi / 3) ≤ Real.sin x := by
    rcases le_total x (Real.pi / 2) with h5 | h5
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h5 h1
    · rw [← Real.sin_pi_sub x]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  linarith

/-- If a part under a shortest chord contains a witness, the chord itself has both base angles at least `60`
degrees. -/
theorem Witness.base {i j : ℕ} (h : Cyclic N v α) (hN : 1 < N) (ha : 0 < a) (hij : i < j) (hj : j < i + N)
    (hU : dist (v i) (v j) = a) (ht : ang v α (j - 1) j - ang v α i (i + 1) < Real.pi) (hw : Witness v α a i j) :
    Real.pi / 3 ≤ ang v α i j - ang v α i (i + 1) ∧ Real.pi / 3 ≤ ang v α (j - 1) j - ang v α i j := by
  obtain ⟨p, q, h1, h2, h3, h4, h5, h6⟩ := hw
  let L : ℝ → ℕ → ℝ := fun φ s => Real.cos φ * (v s).im - Real.sin φ * (v s).re
  have hL : ∀ φ s t, s < t → t < s + N → L φ t - L φ s = dist (v s) (v t) * Real.sin (ang v α s t - φ) := by
    intro φ s t h7 h8
    obtain ⟨-, -, e1, e2⟩ := h.ang_spec h7 h8
    simp only [L]; rw [Real.sin_sub]
    linear_combination Real.cos φ * e2 - Real.sin φ * e1
  have m1 := h.edge_mono hN h1
  have m2 := h.last_mono hN (by omega : 0 < q) h3
  have r : ∀ s t, i ≤ s → s < t → t ≤ j → ang v α i (i + 1) ≤ ang v α s t ∧ ang v α s t ≤ ang v α (j - 1) j := by
    intro s t g1 g2 g3
    obtain ⟨g4, g5⟩ := h.edge_le_ang g2 (by omega : t < s + N)
    exact ⟨(h.edge_mono hN g1).trans g4, g5.trans (h.last_mono hN (by omega) g3)⟩
  have hpi := Real.pi_pos
  have a0 := r i j le_rfl hij le_rfl
  have pos : ∀ s t, i ≤ s → s ≤ t → t ≤ j → L (ang v α i (i + 1)) s ≤ L (ang v α i (i + 1)) t ∧
      L (ang v α (j - 1) j) t ≤ L (ang v α (j - 1) j) s := by
    intro s t g1 g2 g3
    rcases g2.eq_or_lt with rfl | g2
    · exact ⟨le_rfl, le_rfl⟩
    obtain ⟨g4, g5⟩ := r s t g1 g2 g3
    have e1 := hL (ang v α i (i + 1)) s t g2 (by omega)
    have e2 := hL (ang v α (j - 1) j) s t g2 (by omega)
    have s1 := mul_nonneg (dist_nonneg (x := v s) (y := v t))
      (Real.sin_nonneg_of_nonneg_of_le_pi (x := ang v α s t - ang v α i (i + 1)) (by linarith) (by linarith))
    have s2 := mul_nonpos_of_nonneg_of_nonpos (dist_nonneg (x := v s) (y := v t))
      (Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := ang v α s t - ang v α (j - 1) j) (by linarith) (by linarith))
    constructor <;> linarith
  constructor
  · refine base_le (x := ang v α p q - ang v α i (i + 1)) (by linarith) (by linarith) (by linarith) ?_
    refine le_of_mul_le_mul_left ?_ ha
    have e1 := hL (ang v α i (i + 1)) i j hij hj
    have e2 := hL (ang v α i (i + 1)) p q h2 (by omega)
    rw [hU] at e1; rw [h4] at e2
    linarith [(pos i p le_rfl h1 (by omega)).1, (pos q j (by omega) h3 le_rfl).1]
  · refine base_le (x := ang v α (j - 1) j - ang v α p q) (by linarith) (by linarith) (by linarith) ?_
    refine le_of_mul_le_mul_left ?_ ha
    have e1 := hL (ang v α (j - 1) j) i j hij hj
    have e2 := hL (ang v α (j - 1) j) p q h2 (by omega)
    rw [hU] at e1; rw [h4] at e2
    have n : ∀ x y : ℝ, Real.sin (x - y) = -Real.sin (y - x) := fun x y => by rw [← Real.sin_neg, neg_sub]
    rw [n] at e1 e2
    linarith [(pos i p le_rfl h1 (by omega)).2, (pos q j (by omega) h3 le_rfl).2]

private theorem close_aux {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x + y < Real.pi) :
    1 + Real.cos (x + y) < Real.cos x + Real.cos y := by
  have h1 : Real.cos ((x + y) / 2) < Real.cos ((x - y) / 2) := by
    rw [← Real.cos_abs ((x - y) / 2)]
    refine Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) (abs_lt.2 ⟨by linarith, by linarith⟩)
  have h2 : 0 < Real.cos ((x + y) / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h3 := mul_lt_mul_of_pos_left h1 h2
  have e1 : Real.cos (x + y) = 2 * Real.cos ((x + y) / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; ring_nf
  have e2 : Real.cos x + Real.cos y = 2 * Real.cos ((x + y) / 2) * Real.cos ((x - y) / 2) := Real.cos_add_cos x y
  rw [e1, e2]; linarith

/-- Shortest chords `i k`, `l j` and `i j` with `k < l` under a turn below `180` degrees are impossible. -/
theorem no_gap (h : Cyclic N v α) (ha : 0 < a) (hs : Sep N v a) {i k l j : ℕ} (hik : i < k) (hkl : k < l)
    (hlj : l < j) (hj : j < i + N) (h1 : dist (v i) (v k) = a) (h2 : dist (v l) (v j) = a)
    (h3 : dist (v i) (v j) = a) (ht : ang v α l j - ang v α i k < Real.pi) : False := by
  obtain ⟨-, -, a3, a4⟩ := h.ang_spec hik (by omega)
  obtain ⟨-, -, b3, b4⟩ := h.ang_spec hlj (by omega)
  obtain ⟨-, -, c3, c4⟩ := h.ang_spec (by omega : i < j) hj
  have o1 := (h.ang_lt hik (hkl.trans hlj) hj).1
  have o2 := (h.ang_lt (hik.trans hkl) hlj hj).2.1
  rw [h1] at a3 a4; rw [h2] at b3 b4; rw [h3] at c3 c4
  set x := ang v α i k; set y := ang v α i j; set z := ang v α l j
  have key := close_aux (x := y - x) (y := z - y) (by linarith) (by linarith) (by linarith)
  rw [show y - x + (z - y) = z - x by ring] at key
  have hd := pow_le_pow_left₀ ha.le (hs k l hkl (by omega)) 2
  have e : dist (v k) (v l) ^ 2 = a ^ 2 * (3 - 2 * Real.cos (y - x) - 2 * Real.cos (z - y) + 2 * Real.cos (z - x)) := by
    have e1 : (v k).re - (v l).re = a * (Real.cos x + Real.cos z - Real.cos y) := by linarith
    have e2 : (v k).im - (v l).im = a * (Real.sin x + Real.sin z - Real.sin y) := by linarith
    rw [dist_sq, e1, e2, Real.cos_sub, Real.cos_sub, Real.cos_sub]
    linear_combination a ^ 2 * (Real.sin_sq_add_cos_sq x + Real.sin_sq_add_cos_sq y + Real.sin_sq_add_cos_sq z)
  rw [e] at hd
  have := mul_lt_mul_of_pos_left key (pow_pos ha 2)
  linarith

/-- The bound for a part of the boundary turning by less than `180` degrees. -/
theorem cap (h : Cyclic N v α) (hN : 1 < N) (ha : 0 < a) (hs : Sep N v a) (n : ℕ) : ∀ i j, j = i + n → j < i + N →
    (i < j → ang v α (j - 1) j - ang v α i (i + 1) < Real.pi) →
    gp v a i j + i ≤ j + 1 ∧ (gp v a i j + i = j + 1 → Witness v α a i j) := by
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro i j hjn hj ht
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · have : j = i := by omega
    rw [this, gp_self]; constructor <;> omega
  have hij : i < j := by omega
  have ht := ht hij
  have sub : ∀ p q, i ≤ p → q ≤ j → q - p < n → p ≤ q →
      gp v a p q + p ≤ q + 1 ∧ (gp v a p q + p = q + 1 → Witness v α a p q) := by
    intro p q h1 h2 h3 h4
    refine IH (q - p) h3 p q (by omega) (by omega) fun h5 => ?_
    have := h.edge_mono hN h1
    have := h.last_mono hN (by omega : 0 < q) h2
    linarith
  have wid : ∀ p q, i ≤ p → q ≤ j → Witness v α a p q → Witness v α a i j := by
    rintro p q h1 h2 ⟨r, s, h3, h4, h5, h6⟩
    exact ⟨r, s, h1.trans h3, h4, h5.trans h2, h6⟩
  by_cases hU : dist (v i) (v j) = a
  · -- the chord itself is shortest
    by_cases hn1 : n = 1
    · subst hn1; subst hjn
      have := gp_succ_le (v := v) (a := a) (i := i)
      constructor <;> omega
    by_cases hK : ∃ k, i < k ∧ k < j ∧ dist (v i) (v k) = a
    · by_cases hL : ∃ l, i < l ∧ l < j ∧ dist (v l) (v j) = a
      · obtain ⟨k, hk, hmax⟩ := exists_max_image ((Ioo i j).filter fun k => dist (v i) (v k) = a) id
          (by obtain ⟨k, h1, h2, h3⟩ := hK; exact ⟨k, mem_filter.2 ⟨mem_Ioo.2 ⟨h1, h2⟩, h3⟩⟩)
        obtain ⟨hk1, hk3⟩ := mem_filter.1 hk
        obtain ⟨hk1, hk2⟩ := mem_Ioo.1 hk1
        obtain ⟨l, hl, hmin⟩ := exists_min_image ((Ioo i j).filter fun l => dist (v l) (v j) = a) id
          (by obtain ⟨k, h1, h2, h3⟩ := hL; exact ⟨k, mem_filter.2 ⟨mem_Ioo.2 ⟨h1, h2⟩, h3⟩⟩)
        obtain ⟨hl1, hl3⟩ := mem_filter.1 hl
        obtain ⟨hl1, hl2⟩ := mem_Ioo.1 hl1
        have a1 := h.turn_left ha hs hk1 hk2 hj hU hk3
        have a2 := h.turn_right ha hs hl1 hl2 hj hU hl3
        have b1 := (h.edge_le_ang hk1 (by omega)).1
        have b2 := (h.edge_le_ang hl2 (by omega)).2
        refine ⟨?_, fun _ => ⟨i, j, le_rfl, hij, le_rfl, hU, by linarith, by linarith⟩⟩
        have hkl : k = l := by
          rcases lt_trichotomy k l with h1 | h1 | h1
          · exact (h.no_gap ha hs hk1 h1 hl2 hj hk3 hl3 hU (by linarith)).elim
          · exact h1
          · exact (h.not_cross ha hs hl1 h1 hk2 hj hk3 hl3).elim
        subst hkl
        have g := gp_split_add (v := v) (a := a) (i := i) (j := j) (k := k) fun s t h1 h2 h3 h4 h5 => by
          rcases h1.eq_or_lt with h6 | h6
          · subst h6
            refine ⟨rfl, ?_⟩
            by_contra h7
            exact absurd (hmax t (mem_filter.2 ⟨mem_Ioo.2 ⟨by omega, by omega⟩, h5⟩)) (not_le.2 h3)
          · exact (h.not_cross ha hs h6 h2 h3 (by omega) hk3 h5).elim
        obtain ⟨c1, c2⟩ := sub i k le_rfl hk2.le (by omega) hk1.le
        obtain ⟨d1, d2⟩ := sub k j hk1.le le_rfl (by omega) hk2.le
        by_contra hlt
        have hc : gp v a i k + i = k + 1 ∨ gp v a k j + k = j + 1 := by omega
        rcases hc with hc | hc
        · have := ((c2 hc).base h hN ha hk1 (by omega) hk3 (by
            have := h.last_mono hN (by omega : 0 < k) hk2.le; linarith)).1
          linarith
        · have := ((d2 hc).base h hN ha hk2 (by omega) hl3 (by
            have := h.edge_mono hN hk1.le; linarith)).2
          linarith
      · -- no second chord at the right end
        push Not at hL
        have g := gp_split_add (v := v) (a := a) (i := i) (j := j) (k := j - 1) fun s t h1 h2 h3 h4 h5 => by
          have : t = j := by omega
          refine ⟨?_, this⟩
          by_contra h6
          rw [this] at h5
          exact hL s (by omega) (by omega) h5
        have g0 : gp v a (j - 1) j = 0 := by
          have := gp_succ_eq (v := v) (a := a) (i := j - 1) (by
            rw [Nat.sub_add_cancel (by omega)]; exact hL _ (by omega) (by omega))
          rwa [Nat.sub_add_cancel (by omega)] at this
        obtain ⟨c1, c2⟩ := sub i (j - 1) le_rfl (by omega) (by omega) (by omega)
        refine ⟨by omega, fun h1 => wid i (j - 1) le_rfl (by omega) (c2 (by omega))⟩
    · -- no second chord at the left end
      push Not at hK
      have g := gp_split_add (v := v) (a := a) (i := i) (j := j) (k := i + 1) fun s t h1 h2 h3 h4 h5 => by
        have : s = i := by omega
        refine ⟨this, ?_⟩
        by_contra h6
        rw [this] at h5
        exact hK t (by omega) (by omega) h5
      have g0 := gp_succ_eq (v := v) (a := a) (i := i) (hK _ (by omega) (by omega))
      obtain ⟨c1, c2⟩ := sub (i + 1) j (by omega) le_rfl (by omega) (by omega)
      refine ⟨by omega, fun h1 => wid (i + 1) j (by omega) le_rfl (c2 (by omega))⟩
  · by_cases hK : ∃ k, i < k ∧ k < j ∧ dist (v i) (v k) = a
    · obtain ⟨k, hk, hmax⟩ := exists_max_image ((Ioo i j).filter fun k => dist (v i) (v k) = a) id
        (by obtain ⟨k, h1, h2, h3⟩ := hK; exact ⟨k, mem_filter.2 ⟨mem_Ioo.2 ⟨h1, h2⟩, h3⟩⟩)
      obtain ⟨hk1, hk3⟩ := mem_filter.1 hk
      obtain ⟨hk1, hk2⟩ := mem_Ioo.1 hk1
      have g := gp_split (v := v) (a := a) (i := i) (j := j) (k := k) fun s t h1 h2 h3 h4 h5 => by
        rcases h1.eq_or_lt with h6 | h6
        · subst h6
          rcases h4.eq_or_lt with h7 | h7
          · rw [h7] at h5; exact hU h5
          · exact absurd (hmax t (mem_filter.2 ⟨mem_Ioo.2 ⟨by omega, h7⟩, h5⟩)) (not_le.2 h3)
        · exact h.not_cross ha hs h6 h2 h3 (by omega) hk3 h5
      obtain ⟨c1, c2⟩ := sub i k le_rfl hk2.le (by omega) hk1.le
      obtain ⟨d1, d2⟩ := sub k j hk1.le le_rfl (by omega) hk2.le
      have hnot : ¬ (gp v a i k + i = k + 1 ∧ gp v a k j + k = j + 1) := by
        rintro ⟨h1, h2⟩
        have w1 := (c2 h1).turn h hN
        have w2 := (d2 h2).turn h hN
        have := h.last_lt hN (by omega : 0 < k) le_rfl
        linarith [Real.pi_pos]
      refine ⟨by omega, fun h1 => ?_⟩
      by_cases h2 : gp v a i k + i = k + 1
      · exact wid i k le_rfl hk2.le (c2 h2)
      · exact wid k j hk1.le le_rfl (d2 (by omega))
    · push Not at hK
      have hK' : ∀ t, i < t → t ≤ j → dist (v i) (v t) ≠ a := fun t h1 h2 => by
        rcases h2.eq_or_lt with h3 | h3
        · rw [h3]; exact hU
        · exact hK t h1 h3
      have g := gp_split (v := v) (a := a) (i := i) (j := j) (k := i + 1) fun s t h1 h2 h3 h4 => by
        have : s = i := by omega
        rw [this]; exact hK' t (by omega) h4
      have g0 := gp_succ_eq (v := v) (a := a) (i := i) (hK' _ (by omega) (by omega))
      obtain ⟨c1, c2⟩ := sub (i + 1) j (by omega) le_rfl (by omega) (by omega)
      constructor <;> omega

private theorem cap_real (h : Cyclic N v α) (hN : 1 < N) (ha : 0 < a) (hs : Sep N v a) {i j : ℕ} (hij : i < j)
    (hj : j < i + N) (ht : ang v α (j - 1) j - ang v α i (i + 1) < Real.pi) :
    2 * Real.pi / 3 * ((gp v a i j : ℝ) - (j - i)) ≤ ang v α (j - 1) j - ang v α i (i + 1) := by
  obtain ⟨h1, h2⟩ := h.cap hN ha hs (j - i) i j (by omega) hj fun _ => ht
  have hpi := Real.pi_pos
  by_cases h3 : gp v a i j + i = j + 1
  · have e : (gp v a i j : ℝ) + i = j + 1 := by exact_mod_cast h3
    rw [show (gp v a i j : ℝ) - (j - i) = 1 by linarith, mul_one]
    exact (h2 h3).turn h hN
  · have e : (gp v a i j : ℝ) + i ≤ j := by exact_mod_cast (by omega : gp v a i j + i ≤ j)
    have h4 := h.edge_mono hN (by omega : i ≤ j - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at h4
    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2 * Real.pi / 3)
      (by linarith : (gp v a i j : ℝ) - (j - i) ≤ 0)
    linarith

/-- A part all of whose shortest chords cut off less than a half turn. -/
private theorem small (h : Cyclic N v α) (hN : 1 < N) (ha : 0 < a) (hs : Sep N v a) (n : ℕ) : ∀ i j, j = i + n →
    i < j → j < i + N → (∀ p q, i ≤ p → p < q → q ≤ j → dist (v p) (v q) = a →
      ang v α (q - 1) q - ang v α p (p + 1) < Real.pi) →
    2 * Real.pi / 3 * ((gp v a i j : ℝ) - (j - i)) ≤ ang v α (j - 1) j - ang v α i (i + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro i j hjn hij hj ht
  have hpi := Real.pi_pos
  by_cases hU : dist (v i) (v j) = a
  · exact h.cap_real hN ha hs hij hj (ht i j le_rfl hij le_rfl hU)
  by_cases hK : ∃ k, i < k ∧ k < j ∧ dist (v i) (v k) = a
  · obtain ⟨k, hk, hmax⟩ := exists_max_image ((Ioo i j).filter fun k => dist (v i) (v k) = a) id
      (by obtain ⟨k, h1, h2, h3⟩ := hK; exact ⟨k, mem_filter.2 ⟨mem_Ioo.2 ⟨h1, h2⟩, h3⟩⟩)
    obtain ⟨hk1, hk3⟩ := mem_filter.1 hk
    obtain ⟨hk1, hk2⟩ := mem_Ioo.1 hk1
    have g := gp_split (v := v) (a := a) (i := i) (j := j) (k := k) fun s t h1 h2 h3 h4 h5 => by
      rcases h1.eq_or_lt with h6 | h6
      · subst h6
        rcases h4.eq_or_lt with h7 | h7
        · rw [h7] at h5; exact hU h5
        · exact absurd (hmax t (mem_filter.2 ⟨mem_Ioo.2 ⟨by omega, h7⟩, h5⟩)) (not_le.2 h3)
      · exact h.not_cross ha hs h6 h2 h3 (by omega) hk3 h5
    have c := h.cap_real hN ha hs hk1 (by omega) (ht i k le_rfl hk1 hk2.le hk3)
    have d := IH (j - k) (by omega) k j (by omega) hk2 (by omega) fun p q h1 h2 h3 => ht p q (by omega) h2 h3
    have e := h.last_lt hN (by omega : 0 < k) le_rfl
    have g' : (gp v a i j : ℝ) ≤ gp v a i k + gp v a k j := by exact_mod_cast g
    have := mul_le_mul_of_nonneg_left g' (by positivity : 0 ≤ 2 * Real.pi / 3)
    linarith
  · push Not at hK
    have hK' : ∀ t, i < t → t ≤ j → dist (v i) (v t) ≠ a := fun t h1 h2 => by
      rcases h2.eq_or_lt with h3 | h3
      · rw [h3]; exact hU
      · exact hK t h1 h3
    have g := gp_split (v := v) (a := a) (i := i) (j := j) (k := i + 1) fun s t h1 h2 h3 h4 => by
      have : s = i := by omega
      rw [this]; exact hK' t (by omega) h4
    have g0 := gp_succ_eq (v := v) (a := a) (i := i) (hK' _ (by omega) (by omega))
    rw [g0, zero_add] at g
    have g' : (gp v a i j : ℝ) ≤ gp v a (i + 1) j := by exact_mod_cast g
    have g2 := mul_le_mul_of_nonneg_left g' (by positivity : 0 ≤ 2 * Real.pi / 3)
    rcases (by omega : i + 1 ≤ j).eq_or_lt with h1 | h1
    · subst h1
      rw [gp_self] at g2
      simp only [Nat.add_sub_cancel, sub_self]
      push_cast at g2 ⊢
      linarith
    · have d := IH (j - (i + 1)) (by omega) (i + 1) j (by omega) h1 (by omega)
        fun p q h1 h2 h3 => ht p q (by omega) h2 h3
      have e := h.edge_lt hN (Nat.lt_succ_self i)
      push_cast at d
      have e' : ang v α i (i + 1) < ang v α (i + 1) (i + 1 + 1) := e
      linarith

/-- The number of shortest index pairs in one period. -/
theorem exists_window (h : Cyclic N v α) (hN : 1 < N) (ha : 0 < a) (hs : Sep N v a) :
    ∃ i, gp v a i (i + N - 1) ≤ N + 2 := by
  have hpi := Real.pi_pos
  let big : ℕ → Prop := fun n => ∃ i j, j = i + n ∧ i < j ∧ j < i + N ∧ dist (v i) (v j) = a ∧
    Real.pi ≤ ang v α (j - 1) j - ang v α i (i + 1)
  by_cases hb : ∃ n, big n
  · obtain ⟨i, j, hjn, hij, hj, hU, hT⟩ := Nat.find_spec hb
    have hmin : ∀ p q, p < q → q < p + N → q - p < j - i → dist (v p) (v q) = a →
        ang v α (q - 1) q - ang v α p (p + 1) < Real.pi := by
      intro p q h1 h2 h3 h4
      by_contra h5
      exact Nat.find_min hb (m := q - p) (by omega) ⟨p, q, by omega, h1, h2, h4, not_lt.1 h5⟩
    refine ⟨i, ?_⟩
    have hij2 : i + 1 < j := by
      by_contra h1
      have : j = i + 1 := by omega
      subst this
      rw [Nat.add_sub_cancel, sub_self] at hT; linarith
    -- the inner part
    obtain ⟨k, hk1, hk2, hk3, hk4⟩ : ∃ k, i < k ∧ k < j ∧
        (∀ s t, i ≤ s → s < k → k < t → t ≤ j → dist (v s) (v t) = a → s = i ∧ t = j) ∧
        2 * Real.pi / 3 * ((gp v a i k : ℝ) - (k - i)) ≤ ang v α (k - 1) k - ang v α i (i + 1) := by
      by_cases hK : ∃ k, i < k ∧ k < j ∧ dist (v i) (v k) = a
      · obtain ⟨k, hk, hmax⟩ := exists_max_image ((Ioo i j).filter fun k => dist (v i) (v k) = a) id
          (by obtain ⟨k, h1, h2, h3⟩ := hK; exact ⟨k, mem_filter.2 ⟨mem_Ioo.2 ⟨h1, h2⟩, h3⟩⟩)
        obtain ⟨hk1, hk3⟩ := mem_filter.1 hk
        obtain ⟨hk1, hk2⟩ := mem_Ioo.1 hk1
        refine ⟨k, hk1, hk2, fun s t h1 h2 h3 h4 h5 => ?_,
          h.cap_real hN ha hs hk1 (by omega) (hmin i k hk1 (by omega) (by omega) hk3)⟩
        rcases h1.eq_or_lt with h6 | h6
        · subst h6
          refine ⟨rfl, ?_⟩
          by_contra h7
          exact absurd (hmax t (mem_filter.2 ⟨mem_Ioo.2 ⟨by omega, by omega⟩, h5⟩)) (not_le.2 h3)
        · exact (h.not_cross ha hs h6 h2 h3 (by omega) hk3 h5).elim
      · push Not at hK
        refine ⟨i + 1, by omega, hij2, fun s t h1 h2 h3 h4 h5 => ?_, ?_⟩
        · have : s = i := by omega
          refine ⟨this, ?_⟩
          by_contra h6
          rw [this] at h5
          exact hK t (by omega) (by omega) h5
        · rw [gp_succ_eq (hK _ (by omega) hij2), Nat.add_sub_cancel, sub_self]
          push_cast; linarith
    have g1 := gp_split_add (v := v) (a := a) (i := i) (j := j) (k := k) hk3
    have g2 := h.small hN ha hs (j - k) k j (by omega) hk2 (by omega) fun p q h1 h2 h3 h4 =>
      hmin p q h2 (by omega) (by omega) h4
    have e1 := h.last_lt hN (by omega : 0 < k) le_rfl
    have g1' : (gp v a i j : ℝ) ≤ 1 + (gp v a i k + gp v a k j) := by exact_mod_cast g1
    -- the outer part
    have e2 := h.last_lt hN (by omega : 0 < j) le_rfl
    have e3 := h.edge_lt_turn hN (by omega : i + N - 1 < i + N)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i + N)] at e3
    have g3 := h.cap_real hN ha hs hj (by omega) (by linarith)
    have hsum : (gp v a i j : ℝ) + gp v a j (i + N) < N + 4 := by
      have h1 : 2 * Real.pi / 3 * ((gp v a i j : ℝ) + gp v a j (i + N)) < 2 * Real.pi / 3 * (N + 4) := by
        have := mul_le_mul_of_nonneg_left g1' (by positivity : 0 ≤ 2 * Real.pi / 3)
        push_cast at g3
        linarith
      exact lt_of_mul_lt_mul_left h1 (by positivity)
    have hsum' : gp v a i j + gp v a j (i + N) < N + 4 := by exact_mod_cast hsum
    -- gluing along the chord
    have hglue : gp v a i (i + N - 1) + 1 ≤ gp v a i j + gp v a j (i + N) := by
      let A := (Icc i j ×ˢ Icc i j).filter fun p => p.1 < p.2 ∧ dist (v p.1) (v p.2) = a
      let B := (Icc j (i + N) ×ˢ Icc j (i + N)).filter fun p => p.1 < p.2 ∧ dist (v p.1) (v p.2) = a
      let C := (Icc i (i + N - 1) ×ˢ Icc i (i + N - 1)).filter fun p => p.1 < p.2 ∧ dist (v p.1) (v p.2) = a
      have hB : (j, i + N) ∈ B := mem_gp.2 ⟨le_rfl, hj, le_rfl, by rw [h.period, dist_comm]; exact hU⟩
      have hC : C.card ≤ (A ∪ (B.erase (j, i + N)).image fun p => if p.2 = i + N then (i, p.1) else p).card := by
        refine card_le_card fun p hp => ?_
        obtain ⟨h1, h2, h3, h4⟩ := mem_gp.1 hp
        rcases le_or_gt p.2 j with h5 | h5
        · exact mem_union_left _ (mem_gp.2 ⟨h1, h2, h5, h4⟩)
        refine mem_union_right _ (mem_image.2 ?_)
        rcases le_or_gt j p.1 with h6 | h6
        · refine ⟨p, mem_erase.2 ⟨fun h7 => ?_, mem_gp.2 ⟨h6, h2, by omega, h4⟩⟩, ite_eq_right (by omega)⟩
          rw [h7] at h3; simp only at h3; omega
        · rcases h1.eq_or_lt with h7 | h7
          · refine ⟨(p.2, i + N), mem_erase.2 ⟨fun h8 => ?_, mem_gp.2 ⟨h5.le, by simp only; omega, le_rfl, ?_⟩⟩, ?_⟩
            · have := congrArg Prod.fst h8; simp only at this; omega
            · simp only; rw [h.period, dist_comm, h7]; exact h4
            · rw [ite_eq_left rfl]; exact Prod.ext h7 rfl
          · exact (h.not_cross ha hs h7 h6 h5 (by omega) hU h4).elim
      have h1 := hC.trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
      rw [card_erase_of_mem hB] at h1
      have h2 : 0 < B.card := card_pos.2 ⟨_, hB⟩
      have e1 : gp v a i j = A.card := rfl
      have e2 : gp v a j (i + N) = B.card := rfl
      have e3 : gp v a i (i + N - 1) = C.card := rfl
      omega
    omega
  · push Not at hb
    refine ⟨0, ?_⟩
    have g := h.small hN ha hs (N - 1) 0 (N - 1) (by omega) (by omega) (by omega) fun p q h1 h2 h3 h4 => by
      by_contra h5
      exact hb (q - p) ⟨p, q, by omega, h2, by omega, h4, not_lt.1 h5⟩
    have e3 := h.edge_lt_turn hN (by omega : N - 1 - 1 < 0 + N)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ N - 1)] at e3
    rw [zero_add]
    have h1 : (gp v a 0 (N - 1) : ℝ) - ((N - 1 : ℕ) - (0 : ℕ)) < 3 := by
      refine lt_of_mul_lt_mul_left (a := 2 * Real.pi / 3) ?_ (by positivity); linarith
    have h2 : (gp v a 0 (N - 1) : ℝ) < ((N - 1 : ℕ) : ℝ) + 3 := by push_cast at h1 ⊢; linarith
    have h3 : gp v a 0 (N - 1) < N - 1 + 3 := by exact_mod_cast h2
    omega

end Cyclic

/-- Every index can be moved into a given period. -/
theorem Cyclic.exists_index {N : ℕ} {v : ℕ → ℂ} {α : ℕ → ℝ} (h : Cyclic N v α) (i : ℕ) {r : ℕ} (hr : r < N) :
    ∃ s, i ≤ s ∧ s ≤ i + N - 1 ∧ v s = v r := by
  have hp : ∀ m, v (r + m * N) = v r := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.succ_mul, ← add_assoc, h.period, ih]
  have h1 := Nat.div_add_mod i N
  have h2 := Nat.mod_lt i h.pos
  rw [mul_comm] at h1
  rcases le_or_gt (i % N) r with h3 | h3
  · exact ⟨r + i / N * N, by omega, by omega, hp _⟩
  · refine ⟨r + (i / N + 1) * N, ?_, ?_, hp _⟩ <;> rw [Nat.add_mul] <;> omega

/-- In strictly convex position the smallest distance occurs at most `#P + 2` times. -/
theorem Exposed.pairCount_min_le {P : Finset ℂ} (h : Exposed P) {a : ℝ} (ha : 0 < a)
    (hmin : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → a ≤ dist x y) : pairCount P a ≤ P.card + 2 := by
  by_cases h2 : P.card < 2
  · have h1 := two_mul_pairCount P ha
    have h3 : (opairs P a).card = 0 := card_eq_zero.2 (eq_empty_of_forall_notMem fun p hp => by
      obtain ⟨h4, h5⟩ := mem_filter.1 hp
      obtain ⟨h6, h7⟩ := mem_product.1 h4
      rw [card_le_one.1 (by omega : P.card ≤ 1) _ h6 _ h7, dist_self] at h5
      exact ha.ne h5)
    omega
  obtain ⟨v, α, hv, hP⟩ := h.exists_cyclic (by omega)
  have hmem : ∀ s, v s ∈ P := fun s => by
    have hp : Function.Periodic v P.card := hv.period
    rw [← hp.map_mod_nat]
    have := mem_image_of_mem v (mem_range.2 (Nat.mod_lt s hv.pos))
    rwa [hP] at this
  obtain ⟨i, hi⟩ := hv.exists_window (by omega) ha fun s t h3 h4 =>
    hmin _ (hmem s) _ (hmem t) (dist_pos.1 (hv.dist_pos h3 h4))
  refine le_trans ?_ hi
  refine (card_le_card (s := P.sym2.filter fun e => Sym2.lift ⟨fun x y => dist x y, dist_comm⟩ e = a)
    (t := ((Icc i (i + P.card - 1) ×ˢ Icc i (i + P.card - 1)).filter
      fun p => p.1 < p.2 ∧ dist (v p.1) (v p.2) = a).image fun p => s(v p.1, v p.2)) ?_).trans card_image_le
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
    simp only [mem_filter, mk_mem_sym2_iff, Sym2.lift_mk] at he
    obtain ⟨⟨hx, hy⟩, hxy⟩ := he
    have idx : ∀ z ∈ P, ∃ s, i ≤ s ∧ s ≤ i + P.card - 1 ∧ v s = z := fun z hz => by
      rw [← hP] at hz
      obtain ⟨r, hr, rfl⟩ := mem_image.1 hz
      exact hv.exists_index i (mem_range.1 hr)
    obtain ⟨s, s1, s2, rfl⟩ := idx x hx
    obtain ⟨t, t1, t2, rfl⟩ := idx y hy
    rcases lt_trichotomy s t with h3 | h3 | h3
    · exact mem_image.2 ⟨(s, t), mem_gp.2 ⟨s1, h3, t2, hxy⟩, rfl⟩
    · rw [h3, dist_self] at hxy; exact absurd hxy ha.ne
    · exact mem_image.2 ⟨(t, s), mem_gp.2 ⟨t1, h3, s2, by rw [dist_comm]; exact hxy⟩, Sym2.eq_swap⟩

end

end Erdos132RareDistances
