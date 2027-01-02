import Conjectures.BBKQProductMonotonicity.OuterData.Logs

/-!
# The outer arc, data part 5
-/

set_option linter.style.longLine false

namespace BBKQProductMonotonicity

open Real Finset

/-- Cell 7b: `n ≥ 120`, `n s ≤ 13/25`. -/
theorem side_7b {n : ℕ} {s : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s) (hs' : n * s ≤ (13 / 25)) :
    OuterBound n (13 / 25) (329 / 625) (351 / 100) 7 s := by
  have hP := log_P13_25
  have hT := log_T7
  have h3 : -log (533 / 1250) ≤ (2131 / 2500) := by
    rw [neg_log_eq (show (533 / 1250) * (1250 / 533) = (1 : ℝ) by norm_num)]
    exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  have hm : ∀ v, 0.12 * (13 / 25) ≤ v → v ≤ 1.0417 * (13 / 25) → RightPiece 120 (13 / 25) (329 / 625) (351 / 100) v :=
    fun v => cell_mid (D := (31181 / 100000)) (V1 := (39943 / 100000)) (V2 := (17807 / 50000)) (V3 := (26599 / 100000))
      (by norm_num) log_n120 hP.1 hP.2 (by norm_num) (by norm_num) h3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fun θ => cell_left (d1 := (3957 / 25000)) (D := (31181 / 100000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) log_n120 hP.1 hP.2
      (le_trans (by norm_num) hT.1) hT.2.1 hT.2.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hn hs hs',
    fun δ => cell_right (D := (31181 / 100000)) (V0 := (17321 / 100000)) (by norm_num) (by norm_num) (by norm_num) log_n120 hP.1 hP.2
      (by norm_num) (by norm_num) (by norm_num) hm ?_ (by norm_num) (by norm_num) (by norm_num) hn hs hs'⟩
  rw [log_mul_const (by norm_num) (by norm_num)]
  have h4 : 2.12 ≤ log (1 / 0.12) := le_log_of_sum (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  linarith only [h4, hP.1]

theorem grid_7b_0 {n : ℕ} {s θ : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (13 / 25)) (hθ0 : 0 < θ) (hθ : (9 / 8) ≤ n * θ) (hθ' : n * θ ≤ (93 / 40)) :
    (329 / 625) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 23) (n0 := 120) (x := (1 / 4)) (d := (3847 / 20000)) (k3 := (9869 / 10000)) (k4 := (8533 / 5000))
    (mm := fun j => ([(277 / 1000), (533 / 1000), (747 / 1000), (723 / 1000)] : List ℝ).getD j 0)
    (S := fun j => ([(17 / 1000), (1729 / 25000), (801 / 5000), (1483 / 5000)] : List ℝ).getD j 0)
    (q := fun j => ([(451 / 100), (41 / 10), (87 / 25), (44 / 25)] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n120 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (9 / 32)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (93 / 160)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (13 / 100)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (9 / 16)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (93 / 80)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (13 / 50)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (27 / 32)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (279 / 160)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (39 / 100)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (9 / 8)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (93 / 40)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (13 / 25)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_7b_1 {n : ℕ} {s θ : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (13 / 25)) (hθ0 : 0 < θ) (hθ : (93 / 40) ≤ n * θ) (hθ' : n * θ ≤ (141 / 40)) :
    (329 / 625) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 28) (n0 := 120) (x := (111 / 500)) (d := (1253 / 5000)) (k3 := (1403 / 1000)) (k4 := (7381 / 2500))
    (mm := fun j => ([(493 / 1000), (429 / 500), (707 / 1000), 0] : List ℝ).getD j 0)
    (S := fun j => ([(1339 / 100000), (5427 / 100000), (1249 / 10000), (2293 / 10000)] : List ℝ).getD j 0)
    (q := fun j => ([(363 / 20), (339 / 25), 4, 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n120 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (10323 / 20000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (15651 / 20000)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (1443 / 12500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (10323 / 10000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (15651 / 10000)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (1443 / 6250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (30969 / 20000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (46953 / 20000)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (4329 / 12500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (1443 / 3125)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_7b_2 {n : ℕ} {s θ : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (13 / 25)) (hθ0 : 0 < θ) (hθ : (141 / 40) ≤ n * θ) (hθ' : n * θ ≤ (189 / 40)) :
    (329 / 625) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 36) (n0 := 120) (x := (83 / 500)) (d := (1103 / 5000)) (k3 := (212 / 125)) (k4 := (37327 / 10000))
    (mm := fun j => ([(69 / 125), (23 / 25), (703 / 1000), 0] : List ℝ).getD j 0)
    (S := fun j => ([(747 / 100000), (3011 / 100000), (6859 / 100000), (621 / 5000)] : List ℝ).getD j 0)
    (q := fun j => ([(4079 / 100), (2811 / 100), (36 / 5), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n120 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (11703 / 20000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (15687 / 20000)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (1079 / 12500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (11703 / 10000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (15687 / 10000)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (1079 / 6250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (35109 / 20000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (47061 / 20000)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (3237 / 12500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (1079 / 3125)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_7b_3 {n : ℕ} {s θ : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (13 / 25)) (hθ0 : 0 < θ) (hθ : (189 / 40) ≤ n * θ) (hθ' : n * θ ≤ (237 / 40)) :
    (329 / 625) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 42) (n0 := 120) (x := (33 / 250)) (d := (833 / 5000)) (k3 := (19223 / 10000)) (k4 := (5369 / 1250))
    (mm := fun j => ([(73 / 125), (237 / 250), (177 / 250), 0] : List ℝ).getD j 0)
    (S := fun j => ([(4719 / 1000000), (1897 / 100000), (4301 / 100000), (1933 / 25000)] : List ℝ).getD j 0)
    (q := fun j => ([(7227 / 100), (4737 / 100), (233 / 20), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n120 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (6237 / 10000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (7821 / 10000)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (429 / 6250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (6237 / 5000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (7821 / 5000)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (429 / 3125)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (18711 / 10000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (23463 / 10000)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (1287 / 6250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (858 / 3125)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_7b_4 {n : ℕ} {s θ : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (13 / 25)) (hθ0 : 0 < θ) (hθ : (237 / 40) ≤ n * θ) (hθ' : n * θ ≤ 7) :
    (329 / 625) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 6) (N := 76) (n0 := 120) (x := (37 / 500)) (d := (883 / 5000)) (k3 := (20891 / 10000)) (k4 := (1923 / 400))
    (mm := fun j => ([(53 / 125), (96 / 125), (967 / 1000), (7 / 8), (51 / 100), 0] : List ℝ).getD j 0)
    (S := fun j => ([(741 / 500000), (1187 / 200000), (1339 / 100000), (597 / 25000), (937 / 25000), (5427 / 100000)] : List ℝ).getD j 0)
    (q := fun j => ([(1213 / 10), (4969 / 50), (6983 / 100), (1603 / 50), (693 / 100), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n120 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (8769 / 20000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (259 / 500)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (481 / 12500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (8769 / 10000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (259 / 250)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (481 / 6250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (26307 / 20000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (777 / 500)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (1443 / 12500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (8769 / 5000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (259 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (481 / 3125)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (8769 / 4000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (259 / 100)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (481 / 2500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (1443 / 6250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

/-- Cell 7b, all angles. -/
theorem cell_7b {n : ℕ} {s : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s) (hs' : n * s ≤ (13 / 25)) :
    OuterBound n (13 / 25) (329 / 625) (351 / 100) (9 / 8) s :=
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  side_7b hn hs hs')
    (by norm_num) fun _ h0 h1 h2 => grid_7b_4 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_7b_3 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_7b_2 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_7b_1 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_7b_0 hn hs hs' h0 h1 h2

/-- Cell 7c: `n ≥ 120`, `n s ≤ 57/100`. -/
theorem side_7c {n : ℕ} {s : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s) (hs' : n * s ≤ (57 / 100)) :
    OuterBound n (57 / 100) (5029 / 10000) (351 / 100) 7 s := by
  have hP := log_P57_100
  have hT := log_T7
  have h3 : -log (4503 / 10000) ≤ (7979 / 10000) := by
    rw [neg_log_eq (show (4503 / 10000) * (10000 / 4503) = (1 : ℝ) by norm_num)]
    exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  have hm : ∀ v, 0.12 * (57 / 100) ≤ v → v ≤ 1.0417 * (57 / 100) → RightPiece 120 (57 / 100) (5029 / 10000) (351 / 100) v :=
    fun v => cell_mid (D := (1823 / 6250)) (V1 := (20021 / 50000)) (V2 := (36551 / 100000)) (V3 := (5573 / 20000))
      (by norm_num) log_n120 hP.1 hP.2 (by norm_num) (by norm_num) h3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fun θ => cell_left (d1 := (14143 / 100000)) (D := (1823 / 6250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) log_n120 hP.1 hP.2
      (le_trans (by norm_num) hT.1) hT.2.1 hT.2.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hn hs hs',
    fun δ => cell_right (D := (1823 / 6250)) (V0 := (459 / 2500)) (by norm_num) (by norm_num) (by norm_num) log_n120 hP.1 hP.2
      (by norm_num) (by norm_num) (by norm_num) hm ?_ (by norm_num) (by norm_num) (by norm_num) hn hs hs'⟩
  rw [log_mul_const (by norm_num) (by norm_num)]
  have h4 : 2.12 ≤ log (1 / 0.12) := le_log_of_sum (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  linarith only [h4, hP.1]

theorem grid_7c_0 {n : ℕ} {s θ : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (57 / 100)) (hθ0 : 0 < θ) (hθ : (13 / 10) ≤ n * θ) (hθ' : n * θ ≤ (5 / 2)) :
    (5029 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 22) (n0 := 120) (x := (1 / 4)) (d := (923 / 5000)) (k3 := (2419 / 2500)) (k4 := (4467 / 2500))
    (mm := fun j => ([(319 / 1000), (121 / 200), (827 / 1000), (147 / 250)] : List ℝ).getD j 0)
    (S := fun j => ([(409 / 20000), (2087 / 25000), (389 / 2000), (227 / 625)] : List ℝ).getD j 0)
    (q := fun j => ([(497 / 100), (219 / 50), (351 / 100), (19 / 20)] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n120 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (13 / 40)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (5 / 8)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (57 / 400)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (13 / 20)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (5 / 4)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (57 / 200)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (39 / 40)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (15 / 8)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (171 / 400)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (13 / 10)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (5 / 2)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (57 / 100)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_7c_1 {n : ℕ} {s θ : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (57 / 100)) (hθ0 : 0 < θ) (hθ : (5 / 2) ≤ n * θ) (hθ' : n * θ ≤ (37 / 10)) :
    (5029 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 28) (n0 := 120) (x := (53 / 250)) (d := (2391 / 10000)) (k3 := (13597 / 10000)) (k4 := (7277 / 2500))
    (mm := fun j => ([(101 / 200), (109 / 125), (703 / 1000), 0] : List ℝ).getD j 0)
    (S := fun j => ([(367 / 25000), (5957 / 100000), (687 / 5000), (253 / 1000)] : List ℝ).getD j 0)
    (q := fun j => ([(1737 / 100), (319 / 25), (359 / 100), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n120 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (53 / 100)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (1961 / 2500)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (3021 / 25000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (53 / 50)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (1961 / 1250)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (3021 / 12500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (159 / 100)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (5883 / 2500)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (9063 / 25000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (3021 / 6250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_7c_2 {n : ℕ} {s θ : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (57 / 100)) (hθ0 : 0 < θ) (hθ : (37 / 10) ≤ n * θ) (hθ' : n * θ ≤ (49 / 10)) :
    (5029 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 35) (n0 := 120) (x := (4 / 25)) (d := (1971 / 10000)) (k3 := (8203 / 5000)) (k4 := (3647 / 1000))
    (mm := fun j => ([(279 / 500), (463 / 500), (88 / 125), 0] : List ℝ).getD j 0)
    (S := fun j => ([(8341 / 1000000), (673 / 20000), (7677 / 100000), (87 / 625)] : List ℝ).getD j 0)
    (q := fun j => ([(933 / 25), (637 / 25), (129 / 20), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n120 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (74 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (98 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (57 / 625)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (148 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (196 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (114 / 625)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (222 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (294 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (171 / 625)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (228 / 625)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_7c_3 {n : ℕ} {s θ : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (57 / 100)) (hθ0 : 0 < θ) (hθ : (49 / 10) ≤ n * θ) (hθ' : n * θ ≤ (61 / 10)) :
    (5029 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 41) (n0 := 120) (x := (16 / 125)) (d := (1531 / 10000)) (k3 := (4649 / 2500)) (k4 := (20907 / 5000))
    (mm := fun j => ([(293 / 500), (19 / 20), (711 / 1000), 0] : List ℝ).getD j 0)
    (S := fun j => ([(5333 / 1000000), (429 / 20000), (4869 / 100000), (1753 / 20000)] : List ℝ).getD j 0)
    (q := fun j => ([(6439 / 100), (4207 / 100), (519 / 50), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n120 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (392 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (488 / 625)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (228 / 3125)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (784 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (976 / 625)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (456 / 3125)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (1176 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (1464 / 625)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (684 / 3125)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (912 / 3125)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_7c_4 {n : ℕ} {s θ : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (57 / 100)) (hθ0 : 0 < θ) (hθ : (61 / 10) ≤ n * θ) (hθ' : n * θ ≤ 7) :
    (5029 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 6) (N := 73) (n0 := 120) (x := (37 / 500)) (d := (3447 / 20000)) (k3 := (19973 / 10000)) (k4 := (46807 / 10000))
    (mm := fun j => ([(109 / 250), (157 / 200), (122 / 125), (7 / 8), (51 / 100), 0] : List ℝ).getD j 0)
    (S := fun j => ([(1781 / 1000000), (3567 / 500000), (161 / 10000), (1437 / 50000), (903 / 20000), (1309 / 20000)] : List ℝ).getD j 0)
    (q := fun j => ([(10673 / 100), (8637 / 100), (1479 / 25), (2663 / 100), (144 / 25), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n120 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (2257 / 5000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (259 / 500)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (2109 / 50000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (2257 / 2500)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (259 / 250)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (2109 / 25000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (6771 / 5000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (777 / 500)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (6327 / 50000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (2257 / 1250)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (259 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (2109 / 12500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (2257 / 1000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (259 / 100)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (2109 / 10000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (6327 / 25000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

/-- Cell 7c, all angles. -/
theorem cell_7c {n : ℕ} {s : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s) (hs' : n * s ≤ (57 / 100)) :
    OuterBound n (57 / 100) (5029 / 10000) (351 / 100) (13 / 10) s :=
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  side_7c hn hs hs')
    (by norm_num) fun _ h0 h1 h2 => grid_7c_4 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_7c_3 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_7c_2 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_7c_1 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_7c_0 hn hs hs' h0 h1 h2

/-- Cell 7d: `n ≥ 120`, `n s ≤ 3/5`. -/
theorem side_7d {n : ℕ} {s : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s) (hs' : n * s ≤ (3 / 5)) :
    OuterBound n (3 / 5) (4873 / 10000) (351 / 100) 7 s := by
  have hP := log_P3_5
  have hT := log_T7
  have h3 : -log (57 / 125) ≤ (7853 / 10000) := by
    rw [neg_log_eq (show (57 / 125) * (125 / 57) = (1 : ℝ) by norm_num)]
    exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  have hm : ∀ v, 0.12 * (3 / 5) ≤ v → v ≤ 1.0417 * (3 / 5) → RightPiece 120 (3 / 5) (4873 / 10000) (351 / 100) v :=
    fun v => cell_mid (D := (2831 / 10000)) (V1 := (252 / 625)) (V2 := (37023 / 100000)) (V3 := (7143 / 25000))
      (by norm_num) log_n120 hP.1 hP.2 (by norm_num) (by norm_num) h3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fun θ => cell_left (d1 := (13467 / 100000)) (D := (2831 / 10000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) log_n120 hP.1 hP.2
      (le_trans (by norm_num) hT.1) hT.2.1 hT.2.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hn hs hs',
    fun δ => cell_right (D := (2831 / 10000)) (V0 := (9479 / 50000)) (by norm_num) (by norm_num) (by norm_num) log_n120 hP.1 hP.2
      (by norm_num) (by norm_num) (by norm_num) hm ?_ (by norm_num) (by norm_num) (by norm_num) hn hs hs'⟩
  rw [log_mul_const (by norm_num) (by norm_num)]
  have h4 : 2.12 ≤ log (1 / 0.12) := le_log_of_sum (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  linarith only [h4, hP.1]

theorem grid_7d_0 {n : ℕ} {s θ : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (3 / 5)) (hθ0 : 0 < θ) (hθ : (57 / 40) ≤ n * θ) (hθ' : n * θ ≤ (21 / 8)) :
    (4873 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 22) (n0 := 120) (x := (1 / 4)) (d := (1001 / 5000)) (k3 := (9651 / 10000)) (k4 := (18469 / 10000))
    (mm := fun j => ([(87 / 250), (653 / 1000), (219 / 250), (239 / 500)] : List ℝ).getD j 0)
    (S := fun j => ([(2267 / 100000), (9277 / 100000), (217 / 1000), (2037 / 5000)] : List ℝ).getD j 0)
    (q := fun j => ([(267 / 50), (459 / 100), (353 / 100), (14 / 25)] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n120 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (57 / 160)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (21 / 32)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (3 / 20)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (57 / 80)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (21 / 16)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (3 / 10)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (171 / 160)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (63 / 32)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (9 / 20)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (57 / 40)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (21 / 8)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (3 / 5)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_7d_1 {n : ℕ} {s θ : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (3 / 5)) (hθ0 : 0 < θ) (hθ : (21 / 8) ≤ n * θ) (hθ' : n * θ ≤ (153 / 40)) :
    (4873 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 28) (n0 := 120) (x := (41 / 200)) (d := (1151 / 5000)) (k3 := (1677 / 1250)) (k4 := (29031 / 10000))
    (mm := fun j => ([(64 / 125), (22 / 25), (88 / 125), 0] : List ℝ).getD j 0)
    (S := fun j => ([(1521 / 100000), (193 / 3125), (713 / 5000), (2629 / 10000)] : List ℝ).getD j 0)
    (q := fun j => ([(1723 / 100), (1253 / 100), (347 / 100), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n120 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (861 / 1600)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (6273 / 8000)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (123 / 1000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (861 / 800)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (6273 / 4000)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (123 / 500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (2583 / 1600)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (18819 / 8000)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (369 / 1000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (123 / 250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_7d_2 {n : ℕ} {s θ : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (3 / 5)) (hθ0 : 0 < θ) (hθ : (153 / 40) ≤ n * θ) (hθ' : n * θ ≤ (201 / 40)) :
    (4873 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 35) (n0 := 120) (x := (39 / 250)) (d := (122 / 625)) (k3 := (3229 / 2000)) (k4 := (18029 / 5000))
    (mm := fun j => ([(561 / 1000), (929 / 1000), (88 / 125), 0] : List ℝ).getD j 0)
    (S := fun j => ([(8787 / 1000000), (1773 / 50000), (8097 / 100000), (147 / 1000)] : List ℝ).getD j 0)
    (q := fun j => ([(3581 / 100), (2433 / 100), (153 / 25), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n120 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (5967 / 10000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (7839 / 10000)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (117 / 1250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (5967 / 5000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (7839 / 5000)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (117 / 625)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (17901 / 10000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (23517 / 10000)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (351 / 1250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (234 / 625)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_7d_3 {n : ℕ} {s θ : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (3 / 5)) (hθ0 : 0 < θ) (hθ : (201 / 40) ≤ n * θ) (hθ' : n * θ ≤ (249 / 40)) :
    (4873 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 40) (n0 := 120) (x := (63 / 500)) (d := (1427 / 10000)) (k3 := (9143 / 5000)) (k4 := (41279 / 10000))
    (mm := fun j => ([(591 / 1000), (953 / 1000), (703 / 1000), 0] : List ℝ).getD j 0)
    (S := fun j => ([(5727 / 1000000), (72 / 3125), (2617 / 50000), (9431 / 100000)] : List ℝ).getD j 0)
    (q := fun j => ([(3049 / 50), (3941 / 100), (236 / 25), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n120 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (12663 / 20000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (15687 / 20000)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (189 / 2500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (12663 / 10000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (15687 / 10000)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (189 / 1250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (37989 / 20000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (47061 / 20000)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (567 / 2500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (189 / 625)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_7d_4 {n : ℕ} {s θ : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (3 / 5)) (hθ0 : 0 < θ) (hθ : (249 / 40) ≤ n * θ) (hθ' : n * θ ≤ 7) :
    (4873 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 6) (N := 72) (n0 := 120) (x := (37 / 500)) (d := (1787 / 10000)) (k3 := (973 / 500)) (k4 := (46153 / 10000))
    (mm := fun j => ([(111 / 250), (199 / 250), (491 / 500), (7 / 8), (51 / 100), 0] : List ℝ).getD j 0)
    (S := fun j => ([(1973 / 1000000), (7907 / 1000000), (357 / 20000), (797 / 25000), (5011 / 100000), (1817 / 25000)] : List ℝ).getD j 0)
    (q := fun j => ([(9991 / 100), (8013 / 100), (2701 / 50), (2401 / 100), (519 / 100), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n120 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (9213 / 20000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (259 / 500)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (111 / 2500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (9213 / 10000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (259 / 250)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (111 / 1250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (27639 / 20000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (777 / 500)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (333 / 2500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (9213 / 5000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (259 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (111 / 625)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (9213 / 4000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (259 / 100)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (111 / 500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (333 / 1250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

/-- Cell 7d, all angles. -/
theorem cell_7d {n : ℕ} {s : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s) (hs' : n * s ≤ (3 / 5)) :
    OuterBound n (3 / 5) (4873 / 10000) (351 / 100) (57 / 40) s :=
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  side_7d hn hs hs')
    (by norm_num) fun _ h0 h1 h2 => grid_7d_4 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_7d_3 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_7d_2 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_7d_1 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_7d_0 hn hs hs' h0 h1 h2

end BBKQProductMonotonicity
