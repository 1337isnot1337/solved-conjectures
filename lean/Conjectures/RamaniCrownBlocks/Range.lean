import Conjectures.RamaniCrownBlocks.Bounds
import Mathlib.Tactic.LinearCombination

/-!
# Transversals with fewer than `h q` points

Here `#B < h q`, and the ratio is still at least `(q² + h) / (h q)`. Counting from a point outside
`B` excludes `2 (q - h) ≤ h` (`false_of_high`). Counting full points shows that
`h² ≥ q (q - h)` and `h < 2 (q - h)` force `#G = q²` and `#B = 1 + (q + 1) (h - 1)`
(`eq_of_middle`).
-/

open Finset

namespace RamaniCrownBlocks

variable {V : Type*} [DecidableEq V] {G : Finset (Finset V)} {B : Finset V} {q h : ℕ}

variable (hG : IsBlock (q + 1) G) (hB : IsMinTransversal h G B) (h2 : 2 ≤ h) (hq : h < q)
  (hR : #B * (q ^ 2 + h) ≤ #G * (h * q)) (hlt : #B < h * q)
include hG hB h2 hq hR

lemma deficit_nonneg (x : V) : 0 ≤ deficit q G x := by
  obtain ⟨E, hE, hxE⟩ := not_star hG hB h2 (card_le_of_ratio h2 hq hR) x
  have := hG.deg_le hE hxE
  simp only [deficit]; omega

include hlt

omit hq hR in
lemma two_le_deficit {y : V} (hy : y ∉ B) : 2 ≤ deficit q G y := by
  have h1 := deg_outside hG hB (by omega) hy
  have h3 : #B / h < q := (Nat.div_lt_iff_lt_mul (by omega)).2 (by rwa [mul_comm])
  simp only [deficit]; omega

omit hq hR in
lemma mem_of_full {x : V} (hx : deg G x = q + 1) : x ∈ B := by
  by_contra hxB
  have := two_le_deficit hG hB h2 hlt hxB
  simp [deficit, hx] at this

omit h2 hR hlt in
/-- There is a point outside the transversal. -/
lemma exists_outside : ∃ y ∈ points G, y ∉ B := by
  by_contra! hc
  obtain ⟨F, hF⟩ := hG.nonempty
  have hFB : ∀ F ∈ G, F ⊆ B := fun F hF => (subset_points hF).trans hc
  have hcF := hG.card_edge F hF
  obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < #F)
  obtain ⟨E, hE, -, ht⟩ := hB.exists_tight (hFB F hF hx)
  rw [inter_eq_left.2 (hFB E hE), hG.card_edge E hE] at ht
  omega

/-- Equation (7): the number of missing edges is large. -/
lemma missing_bound :
    (q : ℤ) + (q - h) + (h * q - #B) ≤ 2 * (q ^ 2 + q + 1 - #G - 2) := by
  have hN := card_points_of_ratio hG hB h2 hq hR
  obtain ⟨y, hyY, hmin⟩ := exists_min_image (points G \ B) (deficit q G) (by
    obtain ⟨y, h1, h3⟩ := exists_outside hG hB hq
    exact ⟨y, mem_sdiff.2 ⟨h1, h3⟩⟩)
  obtain ⟨hyG, hyB⟩ := mem_sdiff.1 hyY
  have ha := two_le_deficit hG hB h2 hlt hyB
  have hd : (deg G y : ℤ) = q + 1 - deficit q G y := by simp [deficit]
  -- the total weight of the points not joined to `y`
  have e1 := deficit_total hG hN
  have e2 := deficit_codeg hG y
  have e3 : ∑ z ∈ points G, (codeg G y z : ℤ) = deg G y * (q + 1) := by
    have : ∑ z ∈ points G, codeg G y z = deg G y * (q + 1) := by
      rw [sum_codeg, deg, ← smul_eq_mul, ← sum_const]
      exact sum_congr rfl fun F hF => by
        rw [inter_eq_left.2 (subset_points (mem_filter.1 hF).1),
          hG.card_edge F (mem_filter.1 hF).1]
    exact_mod_cast this
  have e4 : ∑ z ∈ points G, (1 : ℤ) = q ^ 2 + q + 1 := by
    rw [sum_const, nsmul_eq_mul, hN]; push_cast; ring
  rw [← add_sum_erase _ _ hyG] at e1 e2 e3 e4
  rw [codeg_self] at e2 e3
  have e5 : ∑ z ∈ (points G).erase y, (1 - (codeg G y z : ℤ)) * (deficit q G z - 1) =
      deficit q G y * (q ^ 2 + q + 1 - #G - deficit q G y) := by
    have : ∀ z ∈ (points G).erase y, (1 - (codeg G y z : ℤ)) * (deficit q G z - 1) =
        deficit q G z - codeg G y z * deficit q G z - 1 + codeg G y z := fun z _ => by ring
    rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib, sum_sub_distrib]
    rw [hd] at e2 e3
    linear_combination e1 - e2 - e4 + e3
  -- the points outside `B` carry a large part of it
  have e6 : ∑ z ∈ (points G \ B).erase y, (1 - (codeg G y z : ℤ)) * (deficit q G y - 1) ≤
      ∑ z ∈ (points G).erase y, (1 - (codeg G y z : ℤ)) * (deficit q G z - 1) := by
    have hco : ∀ z ∈ (points G).erase y, (codeg G y z : ℤ) ≤ 1 := fun z hz => by
      exact_mod_cast hG.codeg_le_one (ne_of_mem_erase hz).symm
    refine (sum_le_sum fun z hz => ?_).trans (sum_le_sum_of_subset_of_nonneg
      (erase_subset_erase _ sdiff_subset) fun z hz _ => ?_)
    · have h1 := hmin z (mem_of_mem_erase hz)
      have h3 := hco z (erase_subset_erase _ sdiff_subset hz)
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    · have h3 := hco z hz
      by_cases hf : deg G z = q + 1
      · rw [codeg_comm, hG.codeg_eq_one hf hyG (ne_of_mem_erase hz)]
        simp
      · have h4 := deficit_nonneg hG hB h2 hq hR z
        have h5 : deficit q G z ≠ 0 := fun h => hf (by simp only [deficit] at h; omega)
        exact mul_nonneg (by linarith) (by omega)
  have e7 : ((q : ℤ) ^ 2 + q + 1 - #B - 1) - (deg G y * (q + 1 - h) - deg G y) ≤
      ∑ z ∈ (points G \ B).erase y, (1 - (codeg G y z : ℤ)) := by
    have h1 : ∑ z ∈ points G \ B, codeg G y z ≤ deg G y * (q + 1 - h) := by
      rw [sum_codeg, deg, ← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun F hF => ?_
      have hF := (mem_filter.1 hF).1
      have h3 : F ∩ (points G \ B) = F \ B := by
        ext x; simp only [mem_inter, mem_sdiff]
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, subset_points hF h.1, h.2⟩⟩
      have h4 := card_inter_add_card_sdiff F B
      have h5 := hB.1.2 F hF
      rw [hG.card_edge F hF] at h4
      rw [h3]; omega
    rw [← add_sum_erase _ _ hyY, codeg_self] at h1
    have h3 : #((points G \ B).erase y) + #B + 1 = q ^ 2 + q + 1 := by
      have := card_sdiff_add_card_eq_card hB.1.1
      have := card_pos.2 ⟨y, hyY⟩
      rw [card_erase_of_mem hyY]; omega
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    zify [show h ≤ q + 1 by omega] at h1 h3
    linarith
  rw [← sum_mul, e5] at e6
  have hb : (#B : ℤ) < h * q := by exact_mod_cast hlt
  have hq' : (h : ℤ) < q := by exact_mod_cast hq
  rw [hd] at e7
  generalize deficit q G y = a at *
  have e8 := mul_le_mul_of_nonneg_right e7 (by linarith : 0 ≤ a - 1)
  have e9 : (a - 1) * (q + (h * q - #B) + (a - 1) * (q - h)) ≤ a * (q ^ 2 + q + 1 - #G - a) := by
    linarith
  have e10 : a * (q + (h * q - #B) + (q - h)) ≤ a * (2 * (q ^ 2 + q + 1 - #G - a)) := by
    have h1 : 0 ≤ (a - 2) * ((q : ℤ) + (h * q - #B)) := mul_nonneg (by linarith) (by linarith)
    have h3 : 0 ≤ (a - 2) * (2 * a - 1) * ((q : ℤ) - h) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    nlinarith
  have := le_of_mul_le_mul_left e10 (by linarith)
  linarith

/-- Section 2: no such pair exists when `2 (q - h) ≤ h`. -/
lemma false_of_high (hh : 2 * q ≤ 3 * h) : False := by
  have h1 := missing_bound hG hB h2 hq hR hlt
  have h3 := lower_bound hG hB h2 hq hR
  zify at h3 hlt hq hh h2 hR
  generalize (#G : ℤ) = m at *
  obtain ⟨j, hj⟩ : ∃ j : ℤ, (#B : ℤ) = h * q - j := ⟨h * q - #B, by ring⟩
  rw [hj] at h1 h3 hR
  have hq0 : (0 : ℤ) < h * q := mul_pos (by linarith) (by linarith)
  have h4 := mul_le_mul_of_nonneg_left h1 hq0.le
  have h5 : (h : ℤ) * q * (h + 2 + j) ≤ 2 * j * (q ^ 2 + h) := by nlinarith
  have h6 : (j : ℤ) * (2 * q ^ 2 + 2 * h - h * q) ≤ (q - h) * (2 * q ^ 2 + 2 * h - h * q) :=
    mul_le_mul_of_nonneg_right (by linarith) (by nlinarith)
  have h7 : 2 * ((q : ℤ) - h) * (q ^ 2 + h) ≤ h * (q ^ 2 + h) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h8 : (h : ℤ) * (q * (q + 2)) ≤ h * (q ^ 2 + h) := by nlinarith
  have h9 := le_of_mul_le_mul_left h8 (by linarith)
  nlinarith

/-- Equation (10), first part: a lower bound for the total excess. -/
lemma excess_bound :
    ((q : ℤ) + 1) * #B - h * #G - (q + 1) * (q ^ 2 + q + 1 - #G) + 2 * (q ^ 2 + q + 1 - #B) ≤
      ∑ F ∈ G, ((#(F ∩ B) : ℤ) - h) := by
  have hN := card_points_of_ratio hG hB h2 hq hR
  have h1 := deficit_total hG hN
  rw [← sum_sdiff hB.1.1] at h1
  have h3 : ∑ _x ∈ points G \ B, (2 : ℤ) ≤ ∑ x ∈ points G \ B, deficit q G x :=
    sum_le_sum fun x hx => two_le_deficit hG hB h2 hlt (mem_sdiff.1 hx).2
  have h4 := card_sdiff_add_card_eq_card hB.1.1
  rw [hN] at h4
  have h5 := sum_deg (G := G) B
  have h6 : ∑ x ∈ B, deficit q G x = (q + 1) * #B - ∑ x ∈ B, (deg G x : ℤ) := by
    simp only [deficit, sum_sub_distrib, sum_const, nsmul_eq_mul]; ring
  rw [sum_const, nsmul_eq_mul] at h3
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  zify at h4 h5
  linarith

omit [DecidableEq V] hG hB h2 hq hR hlt in
/-- The arithmetic at the end of Section 3. -/
lemma middle_arith {q h w t n E : ℤ} (h2 : 2 ≤ h) (hq : h < q) (hm : h < 2 * (q - h))
    (hw : 0 ≤ w) (hwt : w ≤ t) (htq : t ≤ q) (ht : 0 < t)
    (h8 : w * (q ^ 2 + h) ≤ t * (h * q) + (q - h) * h)
    (h9 : 2 * n ≤ q ^ 2 - q + t ^ 2 + t) (hE : (q - h + 1 + t - w) * E ≤ w * n)
    (hE' : (q - 1) * w + (q - h + 1) * (t + 1) ≤ E) : False := by
  obtain ⟨u, hu'⟩ : ∃ u, q - h = u := ⟨q - h, rfl⟩
  rw [hu'] at hm h8 hE hE'
  have hqh : q = h + u := by linarith
  have hu : 0 < u := by linarith
  have hh : 0 < h := by linarith
  have hq0 : 0 < q := by linarith
  have hEpos : 0 < E := by
    have h3 : 0 ≤ (q - 1) * w := mul_nonneg (by linarith) hw
    have h4 : 0 < (u + 1) * (t + 1) := mul_pos (by linarith) (by linarith)
    linarith
  have hA : 0 < u + 1 + t - w := by linarith
  have hAE := mul_pos hA hEpos
  have hwpos : 0 < w := by
    rcases hw.eq_or_lt with h0 | h0
    · rw [← h0, zero_mul] at hE
      rw [← h0] at hAE
      linarith
    · exact h0
  have hn : 0 < n := pos_of_mul_pos_right (hAE.trans_le hE) hw
  have hwh : 0 < w * h := mul_pos hwpos hh
  have huq : u * h < q * h := mul_lt_mul_of_pos_right (by linarith) hh
  have s1 : w * q < h * (t + 1) := by
    refine lt_of_mul_lt_mul_left (a := q) ?_ hq0.le
    linarith
  have s2 : w * q ^ 2 < h * E := by
    have := mul_le_mul_of_nonneg_left hE' hh.le
    have h3 := mul_lt_mul_of_pos_left s1 (by linarith : 0 < u + 1)
    have h4 : w * q ^ 2 + w * u = h * ((q - 1) * w) + (u + 1) * (w * q) := by
      rw [hqh]; ring
    have h5 := mul_pos hwpos hu
    linarith
  have s3 : u * t < q * (1 + t - w) := by
    refine lt_of_mul_lt_mul_left (a := q) ?_ hq0.le
    have h3 : q * h < q * q := mul_lt_mul_of_pos_left hq hq0
    have h5 : q * (t * q) = q * (t * h) + q * (u * t) := by rw [hqh]; ring
    linarith
  have s4 : (u + 1 + t - w) * q ^ 2 < h * n := by
    refine lt_of_mul_lt_mul_left (a := w) ?_ hw
    have := mul_lt_mul_of_pos_left s2 hA
    have := mul_le_mul_of_nonneg_left hE hh.le
    linarith
  have s5 : q * (u * (q + t)) < h * n := by
    have : q * (u * (q + t)) ≤ q * (q * (u + 1 + t - w)) :=
      mul_le_mul_of_nonneg_left (by linarith) hq0.le
    linarith
  have s6 : u * (q * (q + t)) < u * (2 * n) := by
    have := mul_lt_mul_of_pos_right hm hn
    linarith
  have s7 := lt_of_mul_lt_mul_left s6 hu.le
  have := mul_nonneg (by linarith : 0 ≤ q - t) (by linarith : 0 ≤ t + 1)
  linarith

omit hq hR in
/-- The excesses on the edges through a full point add up to `b - 1 - (q + 1) (h - 1)`. -/
lemma excess_full {x : V} (hx : deg G x = q + 1) :
    ∑ F ∈ G with x ∈ F, ((#(F ∩ B) : ℤ) - h) = #B + q - h * q - h := by
  have h1 := hG.sum_full_mem hx hB.1.1 (mem_of_full hG hB h2 hlt hx)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, show #{F ∈ G | x ∈ F} = q + 1 from hx]
  zify at h1
  push_cast
  linarith

/-- Section 3: the middle range leaves just one pair of parameters. -/
lemma eq_of_middle (hr : q * (q - h) ≤ h ^ 2) (hm : 3 * h < 2 * q) :
    #G = q ^ 2 ∧ #B + q = h * q + h := by
  have hN := card_points_of_ratio hG hB h2 hq hR
  have hlow := lower_bound hG hB h2 hq hR
  have h0 := deficit_nonneg hG hB h2 hq hR
  have htb := tight_bound hG hB h2 hq hR
  have hE := excess_bound hG hB h2 hq hR hlt
  have hfc := full_count hG hN h0
  have hr' : (q : ℤ) * (q - h) ≤ h * h := by
    zify [hq.le] at hr; linarith
  have h8 : ((#B : ℤ) + q - h * q - h) * (q ^ 2 + h) ≤
      (#G - q ^ 2) * (h * q) + (q - h) * h := by
    zify at hR
    nlinarith
  have hw : (0 : ℤ) ≤ #B + q - h * q - h := by zify at hlow; linarith
  have h2' : (2 : ℤ) ≤ h := by exact_mod_cast h2
  have hq' : (h : ℤ) < q := by exact_mod_cast hq
  have hm' : 3 * (h : ℤ) < 2 * q := by exact_mod_cast hm
  have htq : (#G : ℤ) - q ^ 2 ≤ q := by
    have h3 : #B / h ≤ q - 1 := by
      have : #B / h < q := (Nat.div_lt_iff_lt_mul (by omega)).2 (by rwa [mul_comm])
      omega
    have h4 := htb.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h3) _)
    zify [show h ≤ q + 1 by omega, show 1 ≤ q by omega] at h4
    nlinarith
  have hhq : ((q : ℤ) - h) * h < h * q := by nlinarith
  have hhq2 : (h : ℤ) * q ≤ q ^ 2 := by nlinarith
  have hwt : (#B : ℤ) + q - h * q - h ≤ #G - q ^ 2 := by
    by_contra! hc
    have ht0 : (0 : ℤ) ≤ #G - q ^ 2 := by
      by_contra! hc'
      have : 0 ≤ ((#B : ℤ) + q - h * q - h) * (q ^ 2 + h) := mul_nonneg hw (by positivity)
      nlinarith
    have h3 : ((#G : ℤ) - q ^ 2 + 1) * (q ^ 2 + h) ≤ (#B + q - h * q - h) * (q ^ 2 + h) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h4 := mul_le_mul_of_nonneg_left hhq2 ht0
    nlinarith
  by_cases ht : (0 : ℤ) < #G - q ^ 2
  · exfalso
    set FP := {x ∈ points G | deg G x = q + 1} with hFP
    -- every edge has a full point, so its excess is at most `w`
    have hle : ∀ F ∈ G, (#(F ∩ B) : ℤ) - h ≤ #B + q - h * q - h := fun F hF => by
      obtain ⟨x, hxF, hx⟩ : ∃ x ∈ F, deg G x = q + 1 := by
        by_contra! hc
        have h3 : ∑ _x ∈ F, (1 : ℤ) ≤ ∑ x ∈ F, deficit q G x := sum_le_sum fun x hx => by
          have := h0 x
          have := hc x hx
          simp only [deficit] at *
          omega
        rw [deficit_edge hG hF, sum_const, hG.card_edge F hF] at h3
        simp only [nsmul_eq_mul] at h3
        push_cast at h3
        linarith
      rw [← excess_full hG hB h2 hlt hx]
      refine single_le_sum (f := fun F => (#(F ∩ B) : ℤ) - h) (fun E hE => ?_)
        (mem_filter.2 ⟨hF, hxF⟩)
      have := hB.1.2 E (mem_filter.1 hE).1
      omega
    -- the number of full points on an edge
    have hfp : ∀ F ∈ G, 2 * ((q : ℤ) + 1) - #(F ∩ FP) - #(F ∩ B) ≤ q ^ 2 + q + 1 - #G := by
      intro F hF
      rw [← deficit_edge hG hF]
      have h3 : ∑ x ∈ F, ((2 : ℤ) - (if x ∈ FP then 1 else 0) - (if x ∈ B then 1 else 0)) ≤
          ∑ x ∈ F, deficit q G x := sum_le_sum fun x hx => by
        have h4 := h0 x
        by_cases hx1 : x ∈ FP
        · have := mem_of_full hG hB h2 hlt (mem_filter.1 hx1).2
          simp [hx1, this, h4]
        · have h5 : deg G x ≠ q + 1 := fun h => hx1 (mem_filter.2 ⟨subset_points hF hx, h⟩)
          by_cases hx2 : x ∈ B
          · simp only [hx1, hx2, ite_true, ite_false, deficit] at *
            omega
          · have := two_le_deficit hG hB h2 hlt hx2
            simp [hx1, hx2, this]
      refine le_trans (le_of_eq ?_) h3
      rw [sum_sub_distrib, sum_sub_distrib, sum_const, hG.card_edge F hF, ← sum_filter,
        ← sum_filter, sum_const, sum_const, filter_mem_eq_inter, filter_mem_eq_inter]
      simp only [nsmul_eq_mul]
      push_cast
      ring
    have hsum := sum_sum_edges G FP (fun F => (#(F ∩ B) : ℤ) - h)
    rw [sum_congr rfl fun x hx => excess_full hG hB h2 hlt (mem_filter.1 hx).2, sum_const,
      nsmul_eq_mul] at hsum
    have hfin : ((q : ℤ) - h + 1 + (#G - q ^ 2) - (#B + q - h * q - h)) *
        ∑ F ∈ G, ((#(F ∩ B) : ℤ) - h) ≤ (#B + q - h * q - h) * #FP := by
      rw [mul_comm _ (#FP : ℤ), hsum, mul_sum]
      refine sum_le_sum fun F hF => mul_le_mul_of_nonneg_right ?_ ?_
      · linarith [hfp F hF, hle F hF]
      · have := hB.1.2 F hF
        omega
    refine middle_arith h2' hq' (by linarith) hw hwt htq ht h8 ?_ hfin ?_
    · rw [hFP]; refine hfc.trans (le_of_eq (by ring))
    · refine le_trans (le_of_eq (by ring)) hE
  · have h3 : (#G : ℤ) = q ^ 2 := by linarith
    have h4 : (#B : ℤ) + q = h * q + h := by linarith
    exact ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩

end RamaniCrownBlocks
