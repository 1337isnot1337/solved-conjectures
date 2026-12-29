import Conjectures.RamaniCrownBlocks.Basic

/-!
# Upper bounds for the ratio of a block

Sections 2 and 3 of the written proof. Throughout, `G` is a `(q + 1)`-uniform block, `B` is a
minimum `h`-fold transversal, `2 ≤ h < q`, and the ratio `#G / #B` is at least
`(q ^ 2 + h) / (h q)`. The deficit of a point is `q + 1` minus its degree.
-/

open Finset

namespace RamaniCrownBlocks

variable {V : Type*} [DecidableEq V] {G : Finset (Finset V)} {B : Finset V} {q h : ℕ}

/-- The deficit `q + 1 - d(x)` of a point, as an integer. -/
def deficit (q : ℕ) (G : Finset (Finset V)) (x : V) : ℤ := q + 1 - deg G x

/-! ### Deficit identities in a block with `q² + q + 1` points -/

section Deficit

variable (hG : IsBlock (q + 1) G)
include hG

lemma deficit_edge {F : Finset V} (hF : F ∈ G) :
    ∑ x ∈ F, deficit q G x = q ^ 2 + q + 1 - #G := by
  have h1 := hG.sum_deg_edge hF
  have h2 := hG.card_edge F hF
  zify at h1
  simp only [deficit, sum_sub_distrib, sum_const, nsmul_eq_mul, h2]
  push_cast at h1 ⊢
  linarith

lemma deficit_codeg (y : V) : ∑ z ∈ points G, (codeg G y z : ℤ) * deficit q G z =
    deg G y * (q ^ 2 + q + 1 - #G) := by
  have h1 := sum_sum_inter {F ∈ G | y ∈ F} (points G) (deficit q G)
  simp only [filter_filter_mem] at h1
  rw [← h1, sum_congr rfl fun F hF => by
    rw [inter_eq_left.2 (subset_points (mem_filter.1 hF).1), deficit_edge hG (mem_filter.1 hF).1],
    sum_const, nsmul_eq_mul]
  rfl

lemma deficit_deg : ∑ z ∈ points G, (deg G z : ℤ) * deficit q G z =
    #G * (q ^ 2 + q + 1 - #G) := by
  have h1 := sum_sum_inter G (points G) (deficit q G)
  rw [show ∑ z ∈ points G, (deg G z : ℤ) * deficit q G z = _ from h1.symm,
    sum_congr rfl fun F hF => by
      rw [inter_eq_left.2 (subset_points hF), deficit_edge hG hF], sum_const, nsmul_eq_mul]

lemma deficit_total (hN : #(points G) = q ^ 2 + q + 1) :
    ∑ z ∈ points G, deficit q G z = (q + 1) * (q ^ 2 + q + 1 - #G) := by
  have h1 : ∑ x ∈ points G, deg G x = #G * (q + 1) := by
    rw [sum_deg, ← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun F hF => by
      rw [inter_eq_left.2 (subset_points hF), hG.card_edge F hF]
  zify at h1
  simp only [deficit, sum_sub_distrib, sum_const, nsmul_eq_mul, h1, hN]
  push_cast
  ring

/-- The sum of `δ (δ - 1)` over all points. -/
lemma deficit_sq (hN : #(points G) = q ^ 2 + q + 1) :
    ∑ z ∈ points G, deficit q G z * (deficit q G z - 1) =
      (q ^ 2 + q + 1 - #G - 1) * (q ^ 2 + q + 1 - #G) := by
  have h1 : ∀ z ∈ points G, deficit q G z * (deficit q G z - 1) =
      q * deficit q G z - deg G z * deficit q G z := fun z _ => by
    simp only [deficit]; ring
  rw [sum_congr rfl h1, sum_sub_distrib, ← mul_sum, deficit_total hG hN, deficit_deg hG]
  ring

/-- Equation (9): a bound for the number of full points. -/
lemma full_count (hN : #(points G) = q ^ 2 + q + 1) (h0 : ∀ x, 0 ≤ deficit q G x) :
    2 * (#{x ∈ points G | deg G x = q + 1} : ℤ) ≤
      2 * (q ^ 2 + q + 1) - 2 * (q + 1) * (q ^ 2 + q + 1 - #G) +
        (q ^ 2 + q + 1 - #G - 1) * (q ^ 2 + q + 1 - #G) := by
  have h1 : ∑ x ∈ points G, (if deg G x = q + 1 then (2 : ℤ) else 0) ≤
      ∑ x ∈ points G, (2 - 2 * deficit q G x + deficit q G x * (deficit q G x - 1)) := by
    refine sum_le_sum fun x _ => ?_
    have h2 := h0 x
    split_ifs with hx
    · have : deficit q G x = 0 := by simp [deficit, hx]
      simp [this]
    · obtain h3 | h3 | h3 : deficit q G x = 1 ∨ deficit q G x = 2 ∨ 3 ≤ deficit q G x := by
        have : deficit q G x ≠ 0 := fun h => hx (by simp only [deficit] at h; omega)
        omega
      · simp [h3]
      · simp [h3]
      · nlinarith
  rw [← sum_filter, sum_const, nsmul_eq_mul, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    deficit_total hG hN, deficit_sq hG hN, sum_const, nsmul_eq_mul, hN] at h1
  push_cast at h1
  linarith

end Deficit

/-! ### Elementary consequences of a large ratio -/

section Ratio

variable (hG : IsBlock (q + 1) G) (hB : IsMinTransversal h G B) (h2 : 2 ≤ h) (hq : h < q)
include hG hB h2

/-- A block whose ratio is at least one is not a star. -/
lemma not_star (hR : #B ≤ #G) (c : V) : ∃ F ∈ G, c ∉ F := by
  by_contra! hc
  have h1 := hG.star_bound hB.1.2 (by omega) hc
  have : 1 * #G ≤ (h - 1) * #G := Nat.mul_le_mul_right _ (by omega)
  omega

include hq

omit [DecidableEq V] hG hB in
lemma card_le_of_ratio (hR : #B * (q ^ 2 + h) ≤ #G * (h * q)) : #B ≤ #G := by
  by_contra! hc
  have h1 : #G * (h * q) ≤ #G * (q ^ 2 + h) := Nat.mul_le_mul_left _ (by nlinarith)
  have h3 : #G * (q ^ 2 + h) < #B * (q ^ 2 + h) := Nat.mul_lt_mul_of_pos_right hc (by positivity)
  omega

/-- The transversal contains a full point. -/
lemma exists_full (hR : #B * (q ^ 2 + h) ≤ #G * (h * q)) : ∃ x ∈ B, deg G x = q + 1 := by
  by_contra! hc
  have h1 : ∑ x ∈ B, deg G x ≤ ∑ _x ∈ B, q := sum_le_sum fun x hx => by
    obtain ⟨F, hF, hxF⟩ := not_star hG hB h2 (card_le_of_ratio h2 hq hR) x
    have := hG.deg_le hF hxF
    have := hc x hx
    omega
  have h3 := sum_le_sum hB.1.2
  rw [sum_deg, sum_const, smul_eq_mul] at h1
  rw [sum_const, smul_eq_mul] at h3
  have h4 : #G * h * q ≤ #B * q * q := Nat.mul_le_mul_right _ (h3.trans h1)
  have h5 := card_pos.2 hG.nonempty
  have h6 : 0 < #B := by
    obtain ⟨F, hF⟩ := hG.nonempty
    have := hB.1.2 F hF
    have := card_le_card (inter_subset_right (s₁ := F) (s₂ := B))
    omega
  nlinarith

/-- Such a block has as many points as a plane of order `q`. -/
lemma card_points_of_ratio (hR : #B * (q ^ 2 + h) ≤ #G * (h * q)) :
    #(points G) = q ^ 2 + q + 1 := by
  obtain ⟨x, hx, hf⟩ := exists_full hG hB h2 hq hR
  have := hG.card_points (hB.1.1 hx) hf
  nlinarith

/-- Equation (2): a lower bound for the transversal. -/
lemma lower_bound (hR : #B * (q ^ 2 + h) ≤ #G * (h * q)) : h * q + h ≤ #B + q := by
  obtain ⟨x, hx, hf⟩ := exists_full hG hB h2 hq hR
  have h1 := hG.sum_full_mem hf hB.1.1 hx
  have h3 : ∑ F ∈ G with x ∈ F, h ≤ ∑ F ∈ G with x ∈ F, #(F ∩ B) :=
    sum_le_sum fun F hF => hB.1.2 F (mem_filter.1 hF).1
  rw [sum_const, smul_eq_mul, show #{F ∈ G | x ∈ F} = q + 1 from hf] at h3
  nlinarith

omit h2 hq in
/-- A point outside the transversal has degree at most `⌊b / h⌋`. -/
lemma deg_outside (h0 : 0 < h) {y : V} (hy : y ∉ B) : deg G y ≤ #B / h := by
  have h1 := hG.sum_notMem_le hy
  have h3 : ∑ F ∈ G with y ∈ F, h ≤ ∑ F ∈ G with y ∈ F, #(F ∩ B) :=
    sum_le_sum fun F hF => hB.1.2 F (mem_filter.1 hF).1
  rw [sum_const, smul_eq_mul] at h3
  exact (Nat.le_div_iff_mul_le h0).2 (h3.trans h1)

lemma card_lt_of_ratio (hR : #B * (q ^ 2 + h) ≤ #G * (h * q)) : #B < h * (q + 1) := by
  obtain ⟨F, hF⟩ := hG.nonempty
  have h1 := hG.sum_deg_edge hF
  have h3 : ∑ x ∈ F, deg G x ≤ ∑ _x ∈ F, (q + 1) := sum_le_sum fun x _ => by
    obtain ⟨E, hE, hxE⟩ := not_star hG hB h2 (card_le_of_ratio h2 hq hR) x
    exact hG.deg_le hE hxE
  rw [sum_const, smul_eq_mul, hG.card_edge F hF] at h3
  have h4 : #G ≤ q ^ 2 + q + 1 := by nlinarith
  by_contra! hc
  have h5 := Nat.mul_le_mul_right (h * q) h4
  have h6 := Nat.mul_le_mul_right (q ^ 2 + h) hc
  have h7 : (q ^ 2 + q + 1) * (h * q) < h * (q + 1) * (q ^ 2 + h) := by nlinarith
  omega

/-- Equation (4), from a tight edge. -/
lemma tight_bound (hR : #B * (q ^ 2 + h) ≤ #G * (h * q)) :
    #G + q ≤ h * (q + 1) + (q + 1 - h) * (#B / h) := by
  obtain ⟨x, hx, -⟩ := exists_full hG hB h2 hq hR
  obtain ⟨F, hF, -, ht⟩ := hB.exists_tight hx
  have h1 := hG.sum_deg_edge hF
  rw [← sum_inter_add_sum_sdiff F B] at h1
  have h3 : ∑ x ∈ F ∩ B, deg G x ≤ ∑ _x ∈ F ∩ B, (q + 1) := sum_le_sum fun x _ => by
    obtain ⟨E, hE, hxE⟩ := not_star hG hB h2 (card_le_of_ratio h2 hq hR) x
    exact hG.deg_le hE hxE
  have h4 : ∑ x ∈ F \ B, deg G x ≤ ∑ _x ∈ F \ B, #B / h := sum_le_sum fun x hx =>
    deg_outside hG hB (by omega) (mem_sdiff.1 hx).2
  have h5 := card_inter_add_card_sdiff F B
  rw [hG.card_edge F hF, ht] at h5
  rw [sum_const, smul_eq_mul, ht] at h3
  rw [sum_const, smul_eq_mul, show #(F \ B) = q + 1 - h by omega] at h4
  omega

/-- Equation (5): the bound for the number of edges when `#B = h q - j`. -/
lemma edges_bound (hR : #B * (q ^ 2 + h) ≤ #G * (h * q)) {j : ℕ} (hj : #B + j = h * q) :
    #G + (q - h + 1) * ((j + h - 1) / h) ≤ q ^ 2 + h := by
  have h1 := tight_bound hG hB h2 hq hR
  have h3 := Nat.div_mul_le_self #B h
  generalize #B / h = c at *
  have hc : c ≤ q := by
    by_contra! hc
    have := Nat.mul_le_mul_right h hc
    have : q.succ * h = h * q + h := by rw [Nat.succ_eq_add_one]; ring
    omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hc
  have h4 : (j + h - 1) / h ≤ d := by
    refine Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by omega)).2 ?_)
    have : h * (c + d) = c * h + d * h := by ring
    have : d.succ * h = d * h + h := by rw [Nat.succ_eq_add_one]; ring
    omega
  have h5 := Nat.mul_le_mul_left (c + d - h + 1) h4
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_lt hq
  rw [show c + d - h + 1 = u + 2 by omega] at h5 ⊢
  rw [show c + d + 1 - h = u + 2 by omega] at h1
  zify at *
  have hd : (d : ℤ) = h + u + 1 - c := by linarith
  rw [hd] at h1 h5 ⊢
  linarith

/-- **The case `b ≥ h q` in every order.** If the ratio is at least `(q² + h) / (h q)` and the
transversal has at least `h q` points, then it has exactly `h q` points and the block has
`q² + h` edges. -/
theorem eq_of_le_card (hR : #B * (q ^ 2 + h) ≤ #G * (h * q)) (hb : h * q ≤ #B) :
    #B = h * q ∧ #G = q ^ 2 + h := by
  have h1 := card_lt_of_ratio hG hB h2 hq hR
  have h3 := tight_bound hG hB h2 hq hR
  have h4 : #B / h = q := by
    apply le_antisymm
    · exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [mul_comm]; exact h1))
    · exact (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; exact hb)
  rw [h4] at h3
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_lt hq
  rw [show h + u + 1 + 1 - h = u + 2 by omega] at h3
  have h5 : #G ≤ (h + u + 1) ^ 2 + h := by nlinarith
  have h6 := Nat.mul_le_mul_right (h * (h + u + 1)) h5
  have h7 : #B = h * (h + u + 1) := by
    refine le_antisymm ?_ hb
    refine Nat.le_of_mul_le_mul_right (c := (h + u + 1) ^ 2 + h) ?_ (by positivity)
    linarith
  refine ⟨h7, le_antisymm h5 ?_⟩
  rw [h7] at hR
  refine Nat.le_of_mul_le_mul_right (c := h * (h + u + 1)) ?_ (by positivity)
  linarith

end Ratio

end RamaniCrownBlocks
