import Conjectures.BBKQProductMonotonicity.OuterData.Logs

/-!
# The outer arc, data part 6
-/

set_option linter.style.longLine false

namespace BBKQProductMonotonicity

open Real Finset

/-- Cell 8a: `n ≥ 120`, `n s ≤ 7/10`. -/
theorem side_8a {n : ℕ} {s : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s) (hs' : n * s ≤ (7 / 10)) :
    OuterBound n (7 / 10) (73 / 200) (351 / 100) 7 s := by
  have hP := log_P7_10
  have hT := log_T7
  have h3 : -log (49 / 100) ≤ (3567 / 5000) := by
    rw [neg_log_eq (show (49 / 100) * (100 / 49) = (1 : ℝ) by norm_num)]
    exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  have hm : ∀ v, 0.12 * (7 / 10) ≤ v → v ≤ 1.0417 * (7 / 10) → RightPiece 120 (7 / 10) (73 / 200) (351 / 100) v :=
    fun v => cell_mid (D := (33371 / 100000)) (V1 := (20513 / 50000)) (V2 := (1193 / 3125)) (V3 := (30683 / 100000))
      (by norm_num) log_n120 hP.1 hP.2 (by norm_num) (by norm_num) h3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fun θ => cell_left (d1 := (19079 / 100000)) (D := (33371 / 100000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) log_n120 hP.1 hP.2
      (le_trans (by norm_num) hT.1) hT.2.1 hT.2.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hn hs hs',
    fun δ => cell_right (D := (33371 / 100000)) (V0 := (5207 / 25000)) (by norm_num) (by norm_num) (by norm_num) log_n120 hP.1 hP.2
      (by norm_num) (by norm_num) (by norm_num) hm ?_ (by norm_num) (by norm_num) (by norm_num) hn hs hs'⟩
  rw [log_mul_const (by norm_num) (by norm_num)]
  have h4 : 2.12 ≤ log (1 / 0.12) := le_log_of_sum (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  linarith only [h4, hP.1]

theorem grid_8a_0 {n : ℕ} {s θ : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (7 / 10)) (hθ0 : 0 < θ) (hθ : (9 / 10) ≤ n * θ) (hθ' : n * θ ≤ (6 / 5)) :
    (73 / 200) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 12) (N := 41) (n0 := 120) (x := (83 / 1000)) (d := (483 / 8000)) (k3 := (141 / 5000)) (k4 := (602 / 625))
    (mm := fun j => ([(37 / 500), (37 / 250), (111 / 500), (147 / 500), (91 / 250), (433 / 1000), (499 / 1000), (281 / 500), (311 / 500), (679 / 1000), (183 / 250), (781 / 1000)] : List ℝ).getD j 0)
    (S := fun j => ([(169 / 50000), (1357 / 100000), (307 / 10000), (11 / 200), (4341 / 50000), (1267 / 10000), (7 / 40), (93 / 400), (1501 / 5000), (379 / 1000), (2351 / 5000), (5751 / 10000)] : List ℝ).getD j 0)
    (q := fun j => ([(81 / 50), (161 / 100), (8 / 5), (157 / 100), (38 / 25), (147 / 100), (71 / 50), (27 / 20), (32 / 25), (121 / 100), (113 / 100), (53 / 50)] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n120 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (747 / 10000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (249 / 2500)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (581 / 10000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (747 / 5000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (249 / 1250)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (581 / 5000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (2241 / 10000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (747 / 2500)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (1743 / 10000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (747 / 2500)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (249 / 625)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (581 / 2500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (747 / 2000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (249 / 500)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (581 / 2000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (2241 / 5000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (747 / 1250)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (1743 / 5000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (5229 / 10000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (1743 / 2500)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (4067 / 10000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (747 / 1250)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (498 / 625)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (581 / 1250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (6723 / 10000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (2241 / 2500)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (5229 / 10000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (747 / 1000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (249 / 250)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (581 / 1000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (8217 / 10000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (2739 / 2500)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (6391 / 10000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (2241 / 2500)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (747 / 625)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (1743 / 2500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_8a_1 {n : ℕ} {s θ : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (7 / 10)) (hθ0 : 0 < θ) (hθ : (6 / 5) ≤ n * θ) (hθ' : n * θ ≤ (12 / 5)) :
    (73 / 200) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 17) (n0 := 120) (x := (1 / 4)) (d := (133 / 800)) (k3 := (3607 / 5000)) (k4 := (13377 / 10000))
    (mm := fun j => ([(59 / 200), (141 / 250), (783 / 1000), (167 / 250)] : List ℝ).getD j 0)
    (S := fun j => ([(619 / 20000), (1277 / 10000), (3029 / 10000), (1161 / 2000)] : List ℝ).getD j 0)
    (q := fun j => ([(281 / 100), (249 / 100), (101 / 50), (19 / 25)] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n120 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (3 / 10)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (3 / 5)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (7 / 40)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (3 / 5)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (6 / 5)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (7 / 20)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (9 / 10)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (9 / 5)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (21 / 40)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (6 / 5)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (12 / 5)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (7 / 10)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_8a_2 {n : ℕ} {s θ : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (7 / 10)) (hθ0 : 0 < θ) (hθ : (12 / 5) ≤ n * θ) (hθ' : n * θ ≤ (18 / 5)) :
    (73 / 200) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 23) (n0 := 120) (x := (109 / 500)) (d := (1047 / 4000)) (k3 := (2817 / 2500)) (k4 := (24511 / 10000))
    (mm := fun j => ([(499 / 1000), (173 / 200), (351 / 500), 0] : List ℝ).getD j 0)
    (S := fun j => ([(2347 / 100000), (2403 / 25000), (2251 / 10000), (847 / 2000)] : List ℝ).getD j 0)
    (q := fun j => ([(53 / 5), (389 / 50), (109 / 50), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n120 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (327 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (981 / 1250)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (763 / 5000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (654 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (981 / 625)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (763 / 2500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (981 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (2943 / 1250)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (2289 / 5000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (763 / 1250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_8a_3 {n : ℕ} {s θ : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (7 / 10)) (hθ0 : 0 < θ) (hθ : (18 / 5) ≤ n * θ) (hθ' : n * θ ≤ (24 / 5)) :
    (73 / 200) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 30) (n0 := 120) (x := (163 / 1000)) (d := (197 / 800)) (k3 := (2829 / 2000)) (k4 := (15967 / 5000))
    (mm := fun j => ([(553 / 1000), (461 / 500), (707 / 1000), 0] : List ℝ).getD j 0)
    (S := fun j => ([(327 / 25000), (53 / 1000), (1219 / 10000), (559 / 2500)] : List ℝ).getD j 0)
    (q := fun j => ([(2337 / 100), (1603 / 100), (41 / 10), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n120 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (1467 / 2500)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (489 / 625)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (1141 / 10000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (1467 / 1250)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (978 / 625)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (1141 / 5000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (4401 / 2500)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (1467 / 625)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (3423 / 10000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (1141 / 2500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_8a_4 {n : ℕ} {s θ : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (7 / 10)) (hθ0 : 0 < θ) (hθ : (24 / 5) ≤ n * θ) (hθ' : n * θ ≤ 6) :
    (73 / 200) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 36) (n0 := 120) (x := (13 / 100)) (d := (11 / 50)) (k3 := (16377 / 10000)) (k4 := (18697 / 5000))
    (mm := fun j => ([(73 / 125), (237 / 250), (89 / 125), 0] : List ℝ).getD j 0)
    (S := fun j => ([(519 / 62500), (67 / 2000), (3821 / 50000), (693 / 5000)] : List ℝ).getD j 0)
    (q := fun j => ([(4107 / 100), (1341 / 50), (663 / 100), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n120 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (78 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (39 / 50)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (91 / 1000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (156 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (39 / 25)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (91 / 500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (234 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (117 / 50)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (273 / 1000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (91 / 250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_8a_5 {n : ℕ} {s θ : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (7 / 10)) (hθ0 : 0 < θ) (hθ : 6 ≤ n * θ) (hθ' : n * θ ≤ 7) :
    (73 / 200) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 40) (n0 := 120) (x := (14 / 125)) (d := (39 / 200)) (k3 := (8959 / 5000)) (k4 := (2598 / 625))
    (mm := fun j => ([(311 / 500), (487 / 500), (88 / 125), 0] : List ℝ).getD j 0)
    (S := fun j => ([(77 / 12500), (2479 / 100000), (1409 / 25000), (1017 / 10000)] : List ℝ).getD j 0)
    (q := fun j => ([(314 / 5), (1913 / 50), (879 / 100), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n120 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (84 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (98 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (49 / 625)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (168 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (196 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (98 / 625)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (252 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (294 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (147 / 625)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (196 / 625)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

/-- Cell 8a, all angles. -/
theorem cell_8a {n : ℕ} {s : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s) (hs' : n * s ≤ (7 / 10)) :
    OuterBound n (7 / 10) (73 / 200) (351 / 100) (9 / 10) s :=
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  side_8a hn hs hs')
    (by norm_num) fun _ h0 h1 h2 => grid_8a_5 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_8a_4 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_8a_3 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_8a_2 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_8a_1 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_8a_0 hn hs hs' h0 h1 h2

/-- Cell 8b: `n ≥ 120`, `n s ≤ 4/5`. -/
theorem side_8b {n : ℕ} {s : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s) (hs' : n * s ≤ (4 / 5)) :
    OuterBound n (4 / 5) (1383 / 5000) (351 / 100) 7 s := by
  have hP := log_P4_5
  have hT := log_T7
  have h3 : -log (14 / 25) ≤ (5799 / 10000) := by
    rw [neg_log_eq (show (14 / 25) * (25 / 14) = (1 : ℝ) by norm_num)]
    exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  have hm : ∀ v, 0.12 * (4 / 5) ≤ v → v ≤ 1.0417 * (4 / 5) → RightPiece 120 (4 / 5) (1383 / 5000) (351 / 100) v :=
    fun v => cell_mid (D := (36161 / 100000)) (V1 := (4133 / 10000)) (V2 := (3879 / 10000)) (V3 := (32459 / 100000))
      (by norm_num) log_n120 hP.1 hP.2 (by norm_num) (by norm_num) h3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fun θ => cell_left (d1 := (11173 / 50000)) (D := (36161 / 100000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) log_n120 hP.1 hP.2
      (le_trans (by norm_num) hT.1) hT.2.1 hT.2.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hn hs hs',
    fun δ => cell_right (D := (36161 / 100000)) (V0 := (22529 / 100000)) (by norm_num) (by norm_num) (by norm_num) log_n120 hP.1 hP.2
      (by norm_num) (by norm_num) (by norm_num) hm ?_ (by norm_num) (by norm_num) (by norm_num) hn hs hs'⟩
  rw [log_mul_const (by norm_num) (by norm_num)]
  have h4 : 2.12 ≤ log (1 / 0.12) := le_log_of_sum (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  linarith only [h4, hP.1]

theorem grid_8b_0 {n : ℕ} {s θ : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (4 / 5)) (hθ0 : 0 < θ) (hθ : (21 / 20) ≤ n * θ) (hθ' : n * θ ≤ (9 / 4)) :
    (1383 / 5000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 12) (n0 := 120) (x := (1 / 4)) (d := (123 / 1250)) (k3 := (5233 / 10000)) (k4 := (4873 / 5000))
    (mm := fun j => ([(259 / 1000), (501 / 1000), (177 / 250), (387 / 500)] : List ℝ).getD j 0)
    (S := fun j => ([(2027 / 50000), (1689 / 10000), (2037 / 5000), (7999 / 10000)] : List ℝ).getD j 0)
    (q := fun j => ([(33 / 20), (37 / 25), (123 / 100), (37 / 50)] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n120 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (21 / 80)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (9 / 16)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (1 / 5)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (21 / 40)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (9 / 8)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (2 / 5)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (63 / 80)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (27 / 16)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (3 / 5)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (21 / 20)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (9 / 4)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (4 / 5)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_8b_1 {n : ℕ} {s θ : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (4 / 5)) (hθ0 : 0 < θ) (hθ : (9 / 4) ≤ n * θ) (hθ' : n * θ ≤ (69 / 20)) :
    (1383 / 5000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 19) (n0 := 120) (x := (227 / 1000)) (d := (10501 / 40000)) (k3 := (2377 / 2500)) (k4 := (20969 / 10000))
    (mm := fun j => ([(61 / 125), (213 / 250), (353 / 500), 0] : List ℝ).getD j 0)
    (S := fun j => ([(667 / 20000), (69 / 500), (657 / 2000), (396 / 625)] : List ℝ).getD j 0)
    (q := fun j => ([(357 / 50), (263 / 50), (151 / 100), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n120 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (2043 / 4000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (15663 / 20000)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (227 / 1250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (2043 / 2000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (15663 / 10000)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (227 / 625)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (6129 / 4000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (46989 / 20000)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (681 / 1250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (454 / 625)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_8b_2 {n : ℕ} {s θ : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (4 / 5)) (hθ0 : 0 < θ) (hθ : (69 / 20) ≤ n * θ) (hθ' : n * θ ≤ (93 / 20)) :
    (1383 / 5000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 26) (n0 := 120) (x := (21 / 125)) (d := (1347 / 5000)) (k3 := (3123 / 2500)) (k4 := (14297 / 5000))
    (mm := fun j => ([(547 / 1000), (229 / 250), (71 / 100), 0] : List ℝ).getD j 0)
    (S := fun j => ([(909 / 50000), (7403 / 100000), (859 / 5000), (3191 / 10000)] : List ℝ).getD j 0)
    (q := fun j => ([(329 / 20), (1133 / 100), (293 / 100), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n120 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (1449 / 2500)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (1953 / 2500)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (84 / 625)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (1449 / 1250)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (1953 / 1250)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (168 / 625)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (4347 / 2500)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (5859 / 2500)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (252 / 625)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (336 / 625)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_8b_3 {n : ℕ} {s θ : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (4 / 5)) (hθ0 : 0 < θ) (hθ : (93 / 20) ≤ n * θ) (hθ' : n * θ ≤ (117 / 20)) :
    (1383 / 5000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 32) (n0 := 120) (x := (67 / 500)) (d := (1297 / 5000)) (k3 := (3697 / 2500)) (k4 := (34171 / 10000))
    (mm := fun j => ([(583 / 1000), (947 / 1000), (88 / 125), 0] : List ℝ).getD j 0)
    (S := fun j => ([(577 / 50000), (4669 / 100000), (1071 / 10000), (1957 / 10000)] : List ℝ).getD j 0)
    (q := fun j => ([(589 / 20), (96 / 5), (231 / 50), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n120 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (6231 / 10000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (7839 / 10000)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (67 / 625)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (6231 / 5000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (7839 / 5000)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (134 / 625)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (18693 / 10000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (23517 / 10000)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (201 / 625)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (268 / 625)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_8b_4 {n : ℕ} {s θ : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (4 / 5)) (hθ0 : 0 < θ) (hθ : (117 / 20) ≤ n * θ) (hθ' : n * θ ≤ 7) :
    (1383 / 5000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 37) (n0 := 120) (x := (14 / 125)) (d := (1207 / 5000)) (k3 := (16583 / 10000)) (k4 := (38517 / 10000))
    (mm := fun j => ([(609 / 1000), (483 / 500), (88 / 125), 0] : List ℝ).getD j 0)
    (S := fun j => ([(161 / 20000), (1623 / 50000), (7403 / 100000), (671 / 5000)] : List ℝ).getD j 0)
    (q := fun j => ([(4607 / 100), (1437 / 50), (669 / 100), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n120 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (819 / 1250)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (98 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (56 / 625)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (819 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (196 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (112 / 625)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (2457 / 1250)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (294 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (168 / 625)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (224 / 625)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

/-- Cell 8b, all angles. -/
theorem cell_8b {n : ℕ} {s : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s) (hs' : n * s ≤ (4 / 5)) :
    OuterBound n (4 / 5) (1383 / 5000) (351 / 100) (21 / 20) s :=
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  side_8b hn hs hs')
    (by norm_num) fun _ h0 h1 h2 => grid_8b_4 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_8b_3 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_8b_2 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_8b_1 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_8b_0 hn hs hs' h0 h1 h2

/-- Cell 8c: `n ≥ 120`, `n s ≤ 1`. -/
theorem side_8c {n : ℕ} {s : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s) (hs' : n * s ≤ 1) :
    OuterBound n 1 (2113 / 10000) (351 / 100) 7 s := by
  have hP := log_P1_1
  have hT := log_T7
  have h3 : -log (7 / 10) ≤ (3567 / 10000) := by
    rw [neg_log_eq (show (7 / 10) * (10 / 7) = (1 : ℝ) by norm_num)]
    exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  have hm : ∀ v, 0.12 * 1 ≤ v → v ≤ 1.0417 * 1 → RightPiece 120 1 (2113 / 10000) (351 / 100) v :=
    fun v => cell_mid (D := (8259 / 25000)) (V1 := (21001 / 50000)) (V2 := (42851 / 100000)) (V3 := (35181 / 100000))
      (by norm_num) log_n120 hP.1 hP.2 (by norm_num) (by norm_num) h3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fun θ => cell_left (d1 := (10009 / 50000)) (D := (8259 / 25000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) log_n120 hP.1 hP.2
      (le_trans (by norm_num) hT.1) hT.2.1 hT.2.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hn hs hs',
    fun δ => cell_right (D := (8259 / 25000)) (V0 := (25503 / 100000)) (by norm_num) (by norm_num) (by norm_num) log_n120 hP.1 hP.2
      (by norm_num) (by norm_num) (by norm_num) hm ?_ (by norm_num) (by norm_num) (by norm_num) hn hs hs'⟩
  rw [log_mul_const (by norm_num) (by norm_num)]
  have h4 : 2.12 ≤ log (1 / 0.12) := le_log_of_sum (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  linarith only [h4, hP.1]

theorem grid_8c_0 {n : ℕ} {s θ : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ 1) (hθ0 : 0 < θ) (hθ : (6 / 5) ≤ n * θ) (hθ' : n * θ ≤ (12 / 5)) :
    (2113 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 6) (N := 16) (n0 := 120) (x := (83 / 500)) (d := (1207 / 10000)) (k3 := (3647 / 10000)) (k4 := (4357 / 5000))
    (mm := fun j => ([(197 / 1000), (387 / 1000), (281 / 500), (143 / 200), (839 / 1000), (27 / 40)] : List ℝ).getD j 0)
    (S := fun j => ([(1391 / 50000), (143 / 1250), (2699 / 10000), (2567 / 5000), (4381 / 5000), (14069 / 10000)] : List ℝ).getD j 0)
    (q := fun j => ([(139 / 100), (13 / 10), (117 / 100), (99 / 100), (4 / 5), (8 / 25)] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n120 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (249 / 1250)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (249 / 625)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (83 / 500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (249 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (498 / 625)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (83 / 250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (747 / 1250)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (747 / 625)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (249 / 500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (498 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (996 / 625)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (83 / 125)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (249 / 250)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (249 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (83 / 100)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (747 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (1494 / 625)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (249 / 250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_8c_1 {n : ℕ} {s θ : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ 1) (hθ0 : 0 < θ) (hθ : (12 / 5) ≤ n * θ) (hθ' : n * θ ≤ (18 / 5)) :
    (2113 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 6) (N := 26) (n0 := 120) (x := (29 / 200)) (d := (5199 / 20000)) (k3 := (3851 / 5000)) (k4 := (18703 / 10000))
    (mm := fun j => ([(341 / 1000), (641 / 1000), (108 / 125), (867 / 1000), (123 / 250), 0] : List ℝ).getD j 0)
    (S := fun j => ([(1059 / 50000), (2163 / 25000), (1009 / 5000), (236 / 625), (6307 / 10000), (1973 / 2000)] : List ℝ).getD j 0)
    (q := fun j => ([(549 / 100), (237 / 50), (369 / 100), (199 / 100), (19 / 50), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n120 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (87 / 250)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (261 / 500)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (29 / 200)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (87 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (261 / 250)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (29 / 100)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (261 / 250)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (783 / 500)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (87 / 200)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (174 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (261 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (29 / 50)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (87 / 50)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (261 / 100)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (29 / 40)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (87 / 100)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_8c_2 {n : ℕ} {s θ : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ 1) (hθ0 : 0 < θ) (hθ : (18 / 5) ≤ n * θ) (hθ' : n * θ ≤ (24 / 5)) :
    (2113 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 23) (n0 := 120) (x := (163 / 1000)) (d := (10293 / 40000)) (k3 := (10579 / 10000)) (k4 := (12589 / 5000))
    (mm := fun j => ([(553 / 1000), (461 / 500), (707 / 1000), 0] : List ℝ).getD j 0)
    (S := fun j => ([(2681 / 100000), (551 / 5000), (1297 / 5000), (2461 / 5000)] : List ℝ).getD j 0)
    (q := fun j => ([(57 / 5), (771 / 100), (48 / 25), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n120 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (1467 / 2500)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (489 / 625)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (163 / 1000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (1467 / 1250)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (978 / 625)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (163 / 500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (4401 / 2500)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (1467 / 625)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (489 / 1000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (163 / 250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_8c_3 {n : ℕ} {s θ : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ 1) (hθ0 : 0 < θ) (hθ : (24 / 5) ≤ n * θ) (hθ' : n * θ ≤ 6) :
    (2113 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 28) (n0 := 120) (x := (13 / 100)) (d := (2437 / 10000)) (k3 := (1281 / 1000)) (k4 := (15237 / 5000))
    (mm := fun j => ([(73 / 125), (237 / 250), (89 / 125), 0] : List ℝ).getD j 0)
    (S := fun j => ([(17 / 1000), (1729 / 25000), (801 / 5000), (1483 / 5000)] : List ℝ).getD j 0)
    (q := fun j => ([(1003 / 50), (1299 / 100), (79 / 25), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n120 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (78 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (39 / 50)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (13 / 100)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (156 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (39 / 25)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (13 / 50)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (234 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (117 / 50)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (39 / 100)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (13 / 25)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_8c_4 {n : ℕ} {s θ : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ 1) (hθ0 : 0 < θ) (hθ : 6 ≤ n * θ) (hθ' : n * θ ≤ 7) :
    (2113 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 32) (n0 := 120) (x := (14 / 125)) (d := (2367 / 10000)) (k3 := (14351 / 10000)) (k4 := (8641 / 2500))
    (mm := fun j => ([(311 / 500), (487 / 500), (88 / 125), 0] : List ℝ).getD j 0)
    (S := fun j => ([(63 / 5000), (5103 / 100000), (1173 / 10000), (2149 / 10000)] : List ℝ).getD j 0)
    (q := fun j => ([(307 / 10), (1859 / 100), (211 / 50), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n120 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (84 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (98 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (14 / 125)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (168 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (196 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (28 / 125)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (252 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (294 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (42 / 125)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (56 / 125)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

/-- Cell 8c, all angles. -/
theorem cell_8c {n : ℕ} {s : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s) (hs' : n * s ≤ 1) :
    OuterBound n 1 (2113 / 10000) (351 / 100) (6 / 5) s :=
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  side_8c hn hs hs')
    (by norm_num) fun _ h0 h1 h2 => grid_8c_4 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_8c_3 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_8c_2 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_8c_1 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_8c_0 hn hs hs' h0 h1 h2

/-- Cell 9: `n ≥ 80`, `n s ≤ 1`. -/
theorem side_9 {n : ℕ} {s : ℝ} (hn : (80 : ℝ) ≤ n) (hs : 0 < s) (hs' : n * s ≤ 1) :
    OuterBound n 1 (151 / 1000) (53 / 10) 7 s := by
  have hP := log_P1_1
  have hT := log_T7
  have h3 : -log (7 / 10) ≤ (3567 / 10000) := by
    rw [neg_log_eq (show (7 / 10) * (10 / 7) = (1 : ℝ) by norm_num)]
    exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  have hm : ∀ v, 0.12 * 1 ≤ v → v ≤ 1.0417 * 1 → RightPiece 80 1 (151 / 1000) (53 / 10) v :=
    fun v => cell_mid (D := (19533 / 50000)) (V1 := (21001 / 50000)) (V2 := (42851 / 100000)) (V3 := (35181 / 100000))
      (by norm_num) log_n80 hP.1 hP.2 (by norm_num) (by norm_num) h3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fun θ => cell_left (d1 := (814 / 3125)) (D := (19533 / 50000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) log_n80 hP.1 hP.2
      (le_trans (by norm_num) hT.1) hT.2.1 hT.2.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hn hs hs',
    fun δ => cell_right (D := (19533 / 50000)) (V0 := (25503 / 100000)) (by norm_num) (by norm_num) (by norm_num) log_n80 hP.1 hP.2
      (by norm_num) (by norm_num) (by norm_num) hm ?_ (by norm_num) (by norm_num) (by norm_num) hn hs hs'⟩
  rw [log_mul_const (by norm_num) (by norm_num)]
  have h4 : 2.12 ≤ log (1 / 0.12) := le_log_of_sum (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  linarith only [h4, hP.1]

theorem grid_9_0 {n : ℕ} {s θ : ℝ} (hn : (80 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ 1) (hθ0 : 0 < θ) (hθ : (7 / 5) ≤ n * θ) (hθ' : n * θ ≤ (13 / 5)) :
    (151 / 1000) * n + 1 / 2 * log n + (53 / 10) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 11) (n0 := 80) (x := (1 / 4)) (d := (771 / 4000)) (k3 := (4447 / 10000)) (k4 := (10403 / 10000))
    (mm := fun j => ([(171 / 500), (161 / 250), (867 / 1000), (501 / 1000)] : List ℝ).getD j 0)
    (S := fun j => ([(6383 / 100000), (2723 / 10000), (3419 / 5000), (14223 / 10000)] : List ℝ).getD j 0)
    (q := fun j => ([(183 / 100), (38 / 25), (109 / 100), (17 / 100)] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n80 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (7 / 20)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (13 / 20)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (1 / 4)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (7 / 10)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (13 / 10)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (1 / 2)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (21 / 20)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (39 / 20)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (3 / 4)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (7 / 5)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (13 / 5)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_9_1 {n : ℕ} {s θ : ℝ} (hn : (80 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ 1) (hθ0 : 0 < θ) (hθ : (13 / 5) ≤ n * θ) (hθ' : n * θ ≤ (19 / 5)) :
    (151 / 1000) * n + 1 / 2 * log n + (53 / 10) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 17) (n0 := 80) (x := (103 / 500)) (d := (1147 / 4000)) (k3 := (4121 / 5000)) (k4 := (19517 / 10000))
    (mm := fun j => ([(51 / 100), (877 / 1000), (353 / 500), 0] : List ℝ).getD j 0)
    (S := fun j => ([(861 / 20000), (899 / 5000), (871 / 2000), (1721 / 2000)] : List ℝ).getD j 0)
    (q := fun j => ([(151 / 25), (427 / 100), (57 / 50), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n80 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (1339 / 2500)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (1957 / 2500)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (103 / 500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (1339 / 1250)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (1957 / 1250)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (103 / 250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (4017 / 2500)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (5871 / 2500)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (309 / 500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (103 / 125)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_9_2 {n : ℕ} {s θ : ℝ} (hn : (80 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ 1) (hθ0 : 0 < θ) (hθ : (19 / 5) ≤ n * θ) (hθ' : n * θ ≤ 5) :
    (151 / 1000) * n + 1 / 2 * log n + (53 / 10) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 23) (n0 := 80) (x := (157 / 1000)) (d := (2403 / 8000)) (k3 := (10987 / 10000)) (k4 := (13069 / 5000))
    (mm := fun j => ([(561 / 1000), (929 / 1000), (351 / 500), 0] : List ℝ).getD j 0)
    (S := fun j => ([(1243 / 50000), (51 / 500), (2393 / 10000), (4517 / 10000)] : List ℝ).getD j 0)
    (q := fun j => ([(253 / 20), (423 / 50), (41 / 20), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n80 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (2983 / 5000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (157 / 200)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (157 / 1000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (2983 / 2500)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (157 / 100)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (157 / 500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (8949 / 5000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (471 / 200)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (471 / 1000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (157 / 250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_9_3 {n : ℕ} {s θ : ℝ} (hn : (80 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ 1) (hθ0 : 0 < θ) (hθ : 5 ≤ n * θ) (hθ' : n * θ ≤ (31 / 5)) :
    (151 / 1000) * n + 1 / 2 * log n + (53 / 10) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 29) (n0 := 80) (x := (63 / 500)) (d := (1223 / 4000)) (k3 := (6569 / 5000)) (k4 := (31233 / 10000))
    (mm := fun j => ([(589 / 1000), (119 / 125), (71 / 100), 0] : List ℝ).getD j 0)
    (S := fun j => ([(1597 / 100000), (811 / 12500), (3 / 20), (277 / 1000)] : List ℝ).getD j 0)
    (q := fun j => ([(543 / 25), (349 / 25), (84 / 25), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n80 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (63 / 100)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (1953 / 2500)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (63 / 500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (63 / 50)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (1953 / 1250)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (63 / 250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (189 / 100)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (5859 / 2500)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (189 / 500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (63 / 125)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_9_4 {n : ℕ} {s θ : ℝ} (hn : (80 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ 1) (hθ0 : 0 < θ) (hθ : (31 / 5) ≤ n * θ) (hθ' : n * θ ≤ 7) :
    (151 / 1000) * n + 1 / 2 * log n + (53 / 10) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 32) (n0 := 80) (x := (14 / 125)) (d := (297 / 1000)) (k3 := (14351 / 10000)) (k4 := (17543 / 5000))
    (mm := fun j => ([(639 / 1000), (983 / 1000), (88 / 125), 0] : List ℝ).getD j 0)
    (S := fun j => ([(63 / 5000), (5103 / 100000), (1173 / 10000), (2149 / 10000)] : List ℝ).getD j 0)
    (q := fun j => ([(162 / 5), (1893 / 100), (211 / 50), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n80 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (434 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (98 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (14 / 125)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (868 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (196 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (28 / 125)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (1302 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (294 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (42 / 125)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (56 / 125)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

/-- Cell 9, all angles. -/
theorem cell_9 {n : ℕ} {s : ℝ} (hn : (80 : ℝ) ≤ n) (hs : 0 < s) (hs' : n * s ≤ 1) :
    OuterBound n 1 (151 / 1000) (53 / 10) (7 / 5) s :=
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  side_9 hn hs hs')
    (by norm_num) fun _ h0 h1 h2 => grid_9_4 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_9_3 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_9_2 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_9_1 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_9_0 hn hs hs' h0 h1 h2

end BBKQProductMonotonicity
