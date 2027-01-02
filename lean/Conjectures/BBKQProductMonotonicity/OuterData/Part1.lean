import Conjectures.BBKQProductMonotonicity.OuterData.Logs

/-!
# The outer arc, data part 1
-/

set_option linter.style.longLine false

namespace BBKQProductMonotonicity

open Real Finset

/-- Cell 1a: `n ≥ 36`, `n s ≤ 1/10`. -/
theorem side_1a {n : ℕ} {s : ℝ} (hn : (36 : ℝ) ≤ n) (hs : 0 < s) (hs' : n * s ≤ (1 / 10)) :
    OuterBound n (1 / 10) (6999 / 10000) (351 / 100) 6 s := by
  have hP := log_P1_10
  have hT := log_T6
  have h3 : -log (103 / 1000) ≤ (22731 / 10000) := by
    rw [neg_log_eq (show (103 / 1000) * (1000 / 103) = (1 : ℝ) by norm_num)]
    exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  have hm : ∀ v, 0.12 * (1 / 10) ≤ v → v ≤ 1.0417 * (1 / 10) → RightPiece 36 (1 / 10) (6999 / 10000) (351 / 100) v :=
    fun v => cell_mid (D := (11897 / 12500)) (V1 := (59 / 250)) (V2 := (1873 / 12500)) (V3 := (1153 / 12500))
      (by norm_num) log_n36 hP.1 hP.2 (by norm_num) (by norm_num) h3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fun θ => cell_left (d1 := (71037 / 100000)) (D := (11897 / 12500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) log_n36 hP.1 hP.2
      (le_trans (by norm_num) hT.1) hT.2.1 hT.2.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hn hs hs',
    fun δ => cell_right (D := (11897 / 12500)) (V0 := (1327 / 25000)) (by norm_num) (by norm_num) (by norm_num) log_n36 hP.1 hP.2
      (by norm_num) (by norm_num) (by norm_num) hm ?_ (by norm_num) (by norm_num) (by norm_num) hn hs hs'⟩
  rw [log_mul_const (by norm_num) (by norm_num)]
  have h4 : 2.12 ≤ log (1 / 0.12) := le_log_of_sum (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  linarith only [h4, hP.1]

theorem grid_1a_0 {n : ℕ} {s θ : ℝ} (hn : (36 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (1 / 10)) (hθ0 : 0 < θ) (hθ : (4 / 5) ≤ n * θ) (hθ' : n * θ ≤ 2) :
    (6999 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 65) (n0 := 36) (x := (1 / 4)) (d := (26627 / 20000)) (k3 := (497 / 200)) (k4 := (2597 / 625))
    (mm := fun j => ([(99 / 500), (389 / 1000), (141 / 250), (717 / 1000)] : List ℝ).getD j 0)
    (S := fun j => ([(1563 / 2500000), (2503 / 1000000), (1409 / 250000), (251 / 25000)] : List ℝ).getD j 0)
    (q := fun j => ([(627 / 10), (1209 / 20), (1411 / 25), (256 / 5)] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n36 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (1 / 5)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (1 / 2)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (1 / 40)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (2 / 5)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := 1) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (1 / 20)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (3 / 5)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (3 / 2)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (3 / 40)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (4 / 5)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := 2) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (1 / 10)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_1a_1 {n : ℕ} {s θ : ℝ} (hn : (36 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (1 / 10)) (hθ0 : 0 < θ) (hθ : 2 ≤ n * θ) (hθ' : n * θ ≤ (16 / 5)) :
    (6999 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 64) (n0 := 36) (x := (49 / 200)) (d := (12601 / 10000)) (k3 := (591 / 200)) (k4 := (29573 / 5000))
    (mm := fun j => ([(47 / 100), (83 / 100), (88 / 125), 0] : List ℝ).getD j 0)
    (S := fun j => ([(1501 / 2500000), (2403 / 1000000), (1353 / 250000), (1927 / 200000)] : List ℝ).getD j 0)
    (q := fun j => ([(9198 / 25), (7167 / 25), (9157 / 100), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n36 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (49 / 100)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (98 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (49 / 2000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (49 / 50)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (196 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (49 / 1000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (147 / 100)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (294 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (147 / 2000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (49 / 500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_1a_2 {n : ℕ} {s θ : ℝ} (hn : (36 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (1 / 10)) (hθ0 : 0 < θ) (hθ : (16 / 5) ≤ n * θ) (hθ' : n * θ ≤ (22 / 5)) :
    (6999 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 73) (n0 := 36) (x := (89 / 500)) (d := (18487 / 20000)) (k3 := (16367 / 5000)) (k4 := (6833 / 1000))
    (mm := fun j => ([(539 / 1000), (227 / 250), (353 / 500), 0] : List ℝ).getD j 0)
    (S := fun j => ([(3169 / 10000000), (317 / 250000), (571 / 200000), (5079 / 1000000)] : List ℝ).getD j 0)
    (q := fun j => ([(3667 / 4), (3251 / 5), (8729 / 50), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n36 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (356 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (979 / 1250)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (89 / 5000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (712 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (979 / 625)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (89 / 2500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (1068 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (2937 / 1250)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (267 / 5000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (89 / 1250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_1a_3 {n : ℕ} {s θ : ℝ} (hn : (36 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (1 / 10)) (hθ0 : 0 < θ) (hθ : (22 / 5) ≤ n * θ) (hθ' : n * θ ≤ (28 / 5)) :
    (6999 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 80) (n0 := 36) (x := (7 / 50)) (d := (7001 / 10000)) (k3 := (17573 / 5000)) (k4 := (74587 / 10000))
    (mm := fun j => ([(577 / 1000), (943 / 1000), (88 / 125), 0] : List ℝ).getD j 0)
    (S := fun j => ([(1961 / 10000000), (7843 / 10000000), (883 / 500000), (157 / 50000)] : List ℝ).getD j 0)
    (q := fun j => ([(6791 / 4), (113381 / 100), (7016 / 25), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n36 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (77 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (98 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (7 / 500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (154 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (196 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (7 / 250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (231 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (294 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (21 / 500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (7 / 125)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_1a_4 {n : ℕ} {s θ : ℝ} (hn : (36 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (1 / 10)) (hθ0 : 0 < θ) (hθ : (28 / 5) ≤ n * θ) (hθ' : n * θ ≤ 6) :
    (6999 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 83) (n0 := 36) (x := (13 / 100)) (d := (12977 / 20000)) (k3 := (8959 / 2500)) (k4 := (15803 / 2000))
    (mm := fun j => ([(133 / 200), (993 / 1000), (89 / 125), 0] : List ℝ).getD j 0)
    (S := fun j => ([(1691 / 10000000), (3381 / 5000000), (761 / 500000), (2707 / 1000000)] : List ℝ).getD j 0)
    (q := fun j => ([(65379 / 25), (72911 / 50), (33307 / 100), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n36 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (91 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (39 / 50)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (13 / 1000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (182 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (39 / 25)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (13 / 500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (273 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (117 / 50)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (39 / 1000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (13 / 250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

/-- Cell 1a, all angles. -/
theorem cell_1a {n : ℕ} {s : ℝ} (hn : (36 : ℝ) ≤ n) (hs : 0 < s) (hs' : n * s ≤ (1 / 10)) :
    OuterBound n (1 / 10) (6999 / 10000) (351 / 100) (4 / 5) s :=
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  side_1a hn hs hs')
    (by norm_num) fun _ h0 h1 h2 => grid_1a_4 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_1a_3 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_1a_2 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_1a_1 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_1a_0 hn hs hs' h0 h1 h2

/-- Cell 1b: `n ≥ 36`, `n s ≤ 3/20`. -/
theorem side_1b {n : ℕ} {s : ℝ} (hn : (36 : ℝ) ≤ n) (hs : 0 < s) (hs' : n * s ≤ (3 / 20)) :
    OuterBound n (3 / 20) (6383 / 10000) (351 / 100) 6 s := by
  have hP := log_P3_20
  have hT := log_T6
  have h3 : -log (309 / 2000) ≤ (4669 / 2500) := by
    rw [neg_log_eq (show (309 / 2000) * (2000 / 309) = (1 : ℝ) by norm_num)]
    exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  have hm : ∀ v, 0.12 * (3 / 20) ≤ v → v ≤ 1.0417 * (3 / 20) → RightPiece 36 (3 / 20) (6383 / 10000) (351 / 100) v :=
    fun v => cell_mid (D := (40559 / 50000)) (V1 := (14567 / 50000)) (V2 := (19443 / 100000)) (V3 := (3079 / 25000))
      (by norm_num) log_n36 hP.1 hP.2 (by norm_num) (by norm_num) h3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fun θ => cell_left (d1 := (14667 / 25000)) (D := (40559 / 50000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) log_n36 hP.1 hP.2
      (le_trans (by norm_num) hT.1) hT.2.1 hT.2.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hn hs hs',
    fun δ => cell_right (D := (40559 / 50000)) (V0 := (226 / 3125)) (by norm_num) (by norm_num) (by norm_num) log_n36 hP.1 hP.2
      (by norm_num) (by norm_num) (by norm_num) hm ?_ (by norm_num) (by norm_num) (by norm_num) hn hs hs'⟩
  rw [log_mul_const (by norm_num) (by norm_num)]
  have h4 : 2.12 ≤ log (1 / 0.12) := le_log_of_sum (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  linarith only [h4, hP.1]

theorem grid_1b_0 {n : ℕ} {s θ : ℝ} (hn : (36 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (3 / 20)) (hθ0 : 0 < θ) (hθ : (4 / 5) ≤ n * θ) (hθ' : n * θ ≤ 2) :
    (6383 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 52) (n0 := 36) (x := (1 / 4)) (d := (9867 / 10000)) (k3 := (4159 / 2000)) (k4 := (269 / 80))
    (mm := fun j => ([(99 / 500), (389 / 1000), (141 / 250), (717 / 1000)] : List ℝ).getD j 0)
    (S := fun j => ([(1407 / 1000000), (1409 / 250000), (1271 / 100000), (2267 / 100000)] : List ℝ).getD j 0)
    (q := fun j => ([(1393 / 50), (671 / 25), (1251 / 50), (2267 / 100)] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n36 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (1 / 5)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (1 / 2)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (3 / 80)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (2 / 5)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := 1) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (3 / 40)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (3 / 5)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (3 / 2)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (9 / 80)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (4 / 5)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := 2) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (3 / 20)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_1b_1 {n : ℕ} {s θ : ℝ} (hn : (36 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (3 / 20)) (hθ0 : 0 < θ) (hθ : 2 ≤ n * θ) (hθ' : n * θ ≤ (16 / 5)) :
    (6383 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 54) (n0 := 36) (x := (49 / 200)) (d := (20309 / 20000)) (k3 := (5099 / 2000)) (k4 := (6379 / 1250))
    (mm := fun j => ([(47 / 100), (83 / 100), (88 / 125), 0] : List ℝ).getD j 0)
    (S := fun j => ([(169 / 125000), (1353 / 250000), (1221 / 100000), (2177 / 100000)] : List ℝ).getD j 0)
    (q := fun j => ([(8169 / 50), (12729 / 100), (4059 / 100), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n36 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (49 / 100)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (98 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (147 / 4000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (49 / 50)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (196 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (147 / 2000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (147 / 100)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (294 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (441 / 4000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (147 / 1000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_1b_2 {n : ℕ} {s θ : ℝ} (hn : (36 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (3 / 20)) (hθ0 : 0 < θ) (hθ : (16 / 5) ≤ n * θ) (hθ' : n * θ ≤ (22 / 5)) :
    (6383 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 64) (n0 := 36) (x := (89 / 500)) (d := (7857 / 10000)) (k3 := (717 / 250)) (k4 := (60163 / 10000))
    (mm := fun j => ([(539 / 1000), (227 / 250), (353 / 500), 0] : List ℝ).getD j 0)
    (S := fun j => ([(7131 / 10000000), (571 / 200000), (643 / 100000), (229 / 20000)] : List ℝ).getD j 0)
    (q := fun j => ([(2037 / 5), (28877 / 100), (7751 / 100), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n36 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (356 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (979 / 1250)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (267 / 10000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (712 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (979 / 625)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (267 / 5000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (1068 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (2937 / 1250)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (801 / 10000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (267 / 2500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_1b_3 {n : ℕ} {s θ : ℝ} (hn : (36 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (3 / 20)) (hθ0 : 0 < θ) (hθ : (22 / 5) ≤ n * θ) (hθ' : n * θ ≤ (28 / 5)) :
    (6383 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 70) (n0 := 36) (x := (7 / 50)) (d := (5867 / 10000)) (k3 := (31091 / 10000)) (k4 := (4148 / 625))
    (mm := fun j => ([(577 / 1000), (943 / 1000), (88 / 125), 0] : List ℝ).getD j 0)
    (S := fun j => ([(4411 / 10000000), (883 / 500000), (159 / 40000), (7073 / 1000000)] : List ℝ).getD j 0)
    (q := fun j => ([(18869 / 25), (50353 / 100), (3117 / 25), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n36 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (77 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (98 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (21 / 1000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (154 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (196 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (21 / 500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (231 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (294 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (63 / 1000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (21 / 250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_1b_4 {n : ℕ} {s θ : ℝ} (hn : (36 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (3 / 20)) (hθ0 : 0 < θ) (hθ : (28 / 5) ≤ n * θ) (hθ' : n * θ ≤ 6) :
    (6383 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 6) (N := 120) (n0 := 36) (x := (87 / 1000)) (d := (6667 / 10000)) (k3 := (31781 / 10000)) (k4 := (17939 / 2500))
    (mm := fun j => ([(117 / 250), (827 / 1000), (993 / 1000), (867 / 1000), (123 / 250), 0] : List ℝ).getD j 0)
    (S := fun j => ([(213 / 1250000), (3407 / 5000000), (767 / 500000), (341 / 125000), (533 / 125000), (96 / 15625)] : List ℝ).getD j 0)
    (q := fun j => ([(25707 / 20), (100371 / 100), (64279 / 100), (13777 / 50), (1419 / 25), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n36 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (609 / 1250)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (261 / 500)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (261 / 20000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (609 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (261 / 250)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (261 / 10000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (1827 / 1250)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (783 / 500)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (783 / 20000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (1218 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (261 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (261 / 5000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (609 / 250)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (261 / 100)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (261 / 4000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (783 / 10000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

/-- Cell 1b, all angles. -/
theorem cell_1b {n : ℕ} {s : ℝ} (hn : (36 : ℝ) ≤ n) (hs : 0 < s) (hs' : n * s ≤ (3 / 20)) :
    OuterBound n (3 / 20) (6383 / 10000) (351 / 100) (4 / 5) s :=
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  side_1b hn hs hs')
    (by norm_num) fun _ h0 h1 h2 => grid_1b_4 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_1b_3 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_1b_2 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_1b_1 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_1b_0 hn hs hs' h0 h1 h2

/-- Cell 2a: `n ≥ 36`, `n s ≤ 1/5`. -/
theorem side_2a {n : ℕ} {s : ℝ} (hn : (36 : ℝ) ≤ n) (hs : 0 < s) (hs' : n * s ≤ (1 / 5)) :
    OuterBound n (1 / 5) (9 / 16) (351 / 100) 6 s := by
  have hP := log_P1_5
  have hT := log_T6
  have h3 : -log (103 / 500) ≤ (15799 / 10000) := by
    rw [neg_log_eq (show (103 / 500) * (500 / 103) = (1 : ℝ) by norm_num)]
    exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  have hm : ∀ v, 0.12 * (1 / 5) ≤ v → v ≤ 1.0417 * (1 / 5) → RightPiece 36 (1 / 5) (9 / 16) (351 / 100) v :=
    fun v => cell_mid (D := (37193 / 50000)) (V1 := (4123 / 12500)) (V2 := (23061 / 100000)) (V3 := (1873 / 12500))
      (by norm_num) log_n36 hP.1 hP.2 (by norm_num) (by norm_num) h3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fun θ => cell_left (d1 := (10627 / 20000)) (D := (37193 / 50000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) log_n36 hP.1 hP.2
      (le_trans (by norm_num) hT.1) hT.2.1 hT.2.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hn hs hs',
    fun δ => cell_right (D := (37193 / 50000)) (V0 := (8953 / 100000)) (by norm_num) (by norm_num) (by norm_num) log_n36 hP.1 hP.2
      (by norm_num) (by norm_num) (by norm_num) hm ?_ (by norm_num) (by norm_num) (by norm_num) hn hs hs'⟩
  rw [log_mul_const (by norm_num) (by norm_num)]
  have h4 : 2.12 ≤ log (1 / 0.12) := le_log_of_sum (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  linarith only [h4, hP.1]

theorem grid_2a_0 {n : ℕ} {s θ : ℝ} (hn : (36 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (1 / 5)) (hθ0 : 0 < θ) (hθ : (4 / 5) ≤ n * θ) (hθ' : n * θ ≤ 2) :
    (9 / 16) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 43) (n0 := 36) (x := (1 / 4)) (d := (25 / 32)) (k3 := (8959 / 5000)) (k4 := (28131 / 10000))
    (mm := fun j => ([(99 / 500), (389 / 1000), (141 / 250), (717 / 1000)] : List ℝ).getD j 0)
    (S := fun j => ([(2503 / 1000000), (251 / 25000), (2267 / 100000), (2027 / 50000)] : List ℝ).getD j 0)
    (q := fun j => ([(783 / 50), (1507 / 100), (1403 / 100), (317 / 25)] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n36 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (1 / 5)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (1 / 2)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (1 / 20)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (2 / 5)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := 1) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (1 / 10)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (3 / 5)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (3 / 2)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (3 / 20)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (4 / 5)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := 2) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (1 / 5)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_2a_1 {n : ℕ} {s θ : ℝ} (hn : (36 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (1 / 5)) (hθ0 : 0 < θ) (hθ : 2 ≤ n * θ) (hθ' : n * θ ≤ (16 / 5)) :
    (9 / 16) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 47) (n0 := 36) (x := (49 / 200)) (d := (1403 / 1600)) (k3 := (11309 / 5000)) (k4 := (2833 / 625))
    (mm := fun j => ([(47 / 100), (83 / 100), (88 / 125), 0] : List ℝ).getD j 0)
    (S := fun j => ([(2403 / 1000000), (1927 / 200000), (2177 / 100000), (973 / 25000)] : List ℝ).getD j 0)
    (q := fun j => ([(2298 / 25), (7149 / 100), (569 / 25), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n36 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (49 / 100)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (98 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (49 / 1000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (49 / 50)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (196 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (49 / 500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (147 / 100)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (294 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (147 / 1000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (49 / 250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_2a_2 {n : ℕ} {s θ : ℝ} (hn : (36 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (1 / 5)) (hθ0 : 0 < θ) (hθ : (16 / 5) ≤ n * θ) (hθ' : n * θ ≤ (22 / 5)) :
    (9 / 16) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 57) (n0 := 36) (x := (89 / 500)) (d := (2823 / 4000)) (k3 := (25803 / 10000)) (k4 := (27203 / 5000))
    (mm := fun j => ([(539 / 1000), (227 / 250), (353 / 500), 0] : List ℝ).getD j 0)
    (S := fun j => ([(317 / 250000), (5079 / 1000000), (229 / 20000), (1021 / 50000)] : List ℝ).getD j 0)
    (q := fun j => ([(22911 / 100), (4058 / 25), (4353 / 100), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n36 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (356 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (979 / 1250)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (89 / 2500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (712 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (979 / 625)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (89 / 1250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (1068 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (2937 / 1250)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (267 / 2500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (89 / 625)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_2a_3 {n : ℕ} {s θ : ℝ} (hn : (36 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (1 / 5)) (hθ0 : 0 < θ) (hθ : (22 / 5) ≤ n * θ) (hθ' : n * θ ≤ (28 / 5)) :
    (9 / 16) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 63) (n0 := 36) (x := (7 / 50)) (d := (27 / 50)) (k3 := (14107 / 5000)) (k4 := (60573 / 10000))
    (mm := fun j => ([(577 / 1000), (943 / 1000), (88 / 125), 0] : List ℝ).getD j 0)
    (S := fun j => ([(7843 / 10000000), (157 / 50000), (7073 / 1000000), (63 / 5000)] : List ℝ).getD j 0)
    (q := fun j => ([(42449 / 100), (1416 / 5), (7007 / 100), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n36 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (77 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (98 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (7 / 250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (154 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (196 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (7 / 125)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (231 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (294 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (21 / 250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (14 / 125)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_2a_4 {n : ℕ} {s θ : ℝ} (hn : (36 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (1 / 5)) (hθ0 : 0 < θ) (hθ : (28 / 5) ≤ n * θ) (hθ' : n * θ ≤ 6) :
    (9 / 16) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 6) (N := 109) (n0 := 36) (x := (87 / 1000)) (d := (4983 / 8000)) (k3 := (3613 / 1250)) (k4 := (65933 / 10000))
    (mm := fun j => ([(117 / 250), (827 / 1000), (993 / 1000), (867 / 1000), (123 / 250), 0] : List ℝ).getD j 0)
    (S := fun j => ([(757 / 2500000), (303 / 250000), (341 / 125000), (1213 / 250000), (7589 / 1000000), (547 / 50000)] : List ℝ).getD j 0)
    (q := fun j => ([(18083 / 25), (56429 / 100), (7229 / 20), (3873 / 25), (3189 / 100), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n36 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (609 / 1250)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (261 / 500)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (87 / 5000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (609 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (261 / 250)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (87 / 2500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (1827 / 1250)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (783 / 500)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (261 / 5000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (1218 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (261 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (87 / 1250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (609 / 250)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (261 / 100)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (87 / 1000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (261 / 2500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

/-- Cell 2a, all angles. -/
theorem cell_2a {n : ℕ} {s : ℝ} (hn : (36 : ℝ) ≤ n) (hs : 0 < s) (hs' : n * s ≤ (1 / 5)) :
    OuterBound n (1 / 5) (9 / 16) (351 / 100) (4 / 5) s :=
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  side_2a hn hs hs')
    (by norm_num) fun _ h0 h1 h2 => grid_2a_4 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_2a_3 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_2a_2 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_2a_1 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_2a_0 hn hs hs' h0 h1 h2

end BBKQProductMonotonicity
