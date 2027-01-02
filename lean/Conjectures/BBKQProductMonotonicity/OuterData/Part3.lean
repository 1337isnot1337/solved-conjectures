import Conjectures.BBKQProductMonotonicity.OuterData.Logs

/-!
# The outer arc, data part 3
-/

set_option linter.style.longLine false

namespace BBKQProductMonotonicity

open Real Finset

/-- Cell 5a: `n ≥ 48`, `n s ≤ 7/10`. -/
theorem side_5a {n : ℕ} {s : ℝ} (hn : (48 : ℝ) ≤ n) (hs : 0 < s) (hs' : n * s ≤ (7 / 10)) :
    OuterBound n (7 / 10) (1271 / 10000) (351 / 100) 7 s := by
  have hP := log_P7_10
  have hT := log_T7
  have h3 : -log (49 / 100) ≤ (3567 / 5000) := by
    rw [neg_log_eq (show (49 / 100) * (100 / 49) = (1 : ℝ) by norm_num)]
    exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  have hm : ∀ v, 0.12 * (7 / 10) ≤ v → v ≤ 1.0417 * (7 / 10) → RightPiece 48 (7 / 10) (1271 / 10000) (351 / 100) v :=
    fun v => cell_mid (D := (57161 / 100000)) (V1 := (20513 / 50000)) (V2 := (1193 / 3125)) (V3 := (30683 / 100000))
      (by norm_num) log_n48 hP.1 hP.2 (by norm_num) (by norm_num) h3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fun θ => cell_left (d1 := (42869 / 100000)) (D := (57161 / 100000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) log_n48 hP.1 hP.2
      (le_trans (by norm_num) hT.1) hT.2.1 hT.2.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hn hs hs',
    fun δ => cell_right (D := (57161 / 100000)) (V0 := (5207 / 25000)) (by norm_num) (by norm_num) (by norm_num) log_n48 hP.1 hP.2
      (by norm_num) (by norm_num) (by norm_num) hm ?_ (by norm_num) (by norm_num) (by norm_num) hn hs hs'⟩
  rw [log_mul_const (by norm_num) (by norm_num)]
  have h4 : 2.12 ≤ log (1 / 0.12) := le_log_of_sum (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  linarith only [h4, hP.1]

theorem grid_5a_0 {n : ℕ} {s θ : ℝ} (hn : (48 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (7 / 10)) (hθ0 : 0 < θ) (hθ : (9 / 10) ≤ n * θ) (hθ' : n * θ ≤ (21 / 10)) :
    (1271 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 13) (n0 := 48) (x := (1 / 4)) (d := (5583 / 20000)) (k3 := (2939 / 5000)) (k4 := (2389 / 2500))
    (mm := fun j => ([(223 / 1000), (217 / 500), (78 / 125), (783 / 1000)] : List ℝ).getD j 0)
    (S := fun j => ([(619 / 20000), (1277 / 10000), (3029 / 10000), (1161 / 2000)] : List ℝ).getD j 0)
    (q := fun j => ([(8 / 5), (147 / 100), (32 / 25), (21 / 20)] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n48 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (9 / 40)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (21 / 40)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (7 / 40)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (9 / 20)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (21 / 20)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (7 / 20)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (27 / 40)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (63 / 40)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (21 / 40)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (9 / 10)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (21 / 10)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (7 / 10)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_5a_1 {n : ℕ} {s θ : ℝ} (hn : (48 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (7 / 10)) (hθ0 : 0 < θ) (hθ : (21 / 10) ≤ n * θ) (hθ' : n * θ ≤ (33 / 10)) :
    (1271 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 20) (n0 := 48) (x := (237 / 1000)) (d := (2327 / 5000)) (k3 := (5199 / 5000)) (k4 := (11091 / 5000))
    (mm := fun j => ([(477 / 1000), (419 / 500), (177 / 250), 0] : List ℝ).getD j 0)
    (S := fun j => ([(1389 / 50000), (1143 / 10000), (337 / 1250), (2563 / 5000)] : List ℝ).getD j 0)
    (q := fun j => ([(819 / 100), (307 / 50), (37 / 20), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n48 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (4977 / 10000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (7821 / 10000)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (1659 / 10000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (4977 / 5000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (7821 / 5000)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (1659 / 5000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (14931 / 10000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (23463 / 10000)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (4977 / 10000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (1659 / 2500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_5a_2 {n : ℕ} {s θ : ℝ} (hn : (48 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (7 / 10)) (hθ0 : 0 < θ) (hθ : (33 / 10) ≤ n * θ) (hθ' : n * θ ≤ (9 / 2)) :
    (1271 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 28) (n0 := 48) (x := (87 / 500)) (d := (4819 / 10000)) (k3 := (27 / 20)) (k4 := (1896 / 625))
    (mm := fun j => ([(543 / 1000), (114 / 125), (353 / 500), 0] : List ℝ).getD j 0)
    (S := fun j => ([(1491 / 100000), (3027 / 50000), (1397 / 10000), (1287 / 5000)] : List ℝ).getD j 0)
    (q := fun j => ([(1977 / 100), (1373 / 100), (89 / 25), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n48 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (2871 / 5000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (783 / 1000)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (609 / 5000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (2871 / 2500)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (783 / 500)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (609 / 2500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (8613 / 5000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (2349 / 1000)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (1827 / 5000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (609 / 1250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_5a_3 {n : ℕ} {s θ : ℝ} (hn : (48 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (7 / 10)) (hθ0 : 0 < θ) (hθ : (9 / 2) ≤ n * θ) (hθ' : n * θ ≤ (57 / 10)) :
    (1271 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 35) (n0 := 48) (x := (137 / 1000)) (d := (18891 / 40000)) (k3 := (1983 / 1250)) (k4 := (2261 / 625))
    (mm := fun j => ([(289 / 500), (943 / 1000), (711 / 1000), 0] : List ℝ).getD j 0)
    (S := fun j => ([(4613 / 500000), (149 / 4000), (8511 / 100000), (1547 / 10000)] : List ℝ).getD j 0)
    (q := fun j => ([(3621 / 100), (2387 / 100), (593 / 100), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n48 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (1233 / 2000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (7809 / 10000)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (959 / 10000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (1233 / 1000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (7809 / 5000)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (959 / 5000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (3699 / 2000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (23427 / 10000)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (2877 / 10000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (959 / 2500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_5a_4 {n : ℕ} {s θ : ℝ} (hn : (48 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (7 / 10)) (hθ0 : 0 < θ) (hθ : (57 / 10) ≤ n * θ) (hθ' : n * θ ≤ (69 / 10)) :
    (1271 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 39) (n0 := 48) (x := (113 / 1000)) (d := (16951 / 40000)) (k3 := (8887 / 5000)) (k4 := (8137 / 2000))
    (mm := fun j => ([(3 / 5), (24 / 25), (713 / 1000), 0] : List ℝ).getD j 0)
    (S := fun j => ([(627 / 100000), (631 / 25000), (5739 / 100000), (259 / 2500)] : List ℝ).getD j 0)
    (q := fun j => ([(5741 / 100), (3651 / 100), (177 / 20), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n48 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (6441 / 10000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (7797 / 10000)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (791 / 10000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (6441 / 5000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (7797 / 5000)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (791 / 5000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (19323 / 10000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (23391 / 10000)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (2373 / 10000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (791 / 2500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_5a_5 {n : ℕ} {s θ : ℝ} (hn : (48 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (7 / 10)) (hθ0 : 0 < θ) (hθ : (69 / 10) ≤ n * θ) (hθ' : n * θ ≤ 7) :
    (1271 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 41) (n0 := 48) (x := (14 / 125)) (d := (4469 / 10000)) (k3 := (8959 / 5000)) (k4 := (21921 / 5000))
    (mm := fun j => ([(349 / 500), (999 / 1000), (88 / 125), 0] : List ℝ).getD j 0)
    (S := fun j => ([(77 / 12500), (2479 / 100000), (1409 / 25000), (1017 / 10000)] : List ℝ).getD j 0)
    (q := fun j => ([(7909 / 100), (161 / 4), (879 / 100), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n48 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (483 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (98 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (49 / 625)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (966 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (196 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (98 / 625)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (1449 / 625)) (by norm_num) (by norm_num) (by norm_num),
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

/-- Cell 5a, all angles. -/
theorem cell_5a {n : ℕ} {s : ℝ} (hn : (48 : ℝ) ≤ n) (hs : 0 < s) (hs' : n * s ≤ (7 / 10)) :
    OuterBound n (7 / 10) (1271 / 10000) (351 / 100) (9 / 10) s :=
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  side_5a hn hs hs')
    (by norm_num) fun _ h0 h1 h2 => grid_5a_5 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_5a_4 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_5a_3 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_5a_2 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_5a_1 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_5a_0 hn hs hs' h0 h1 h2

/-- Cell 5b: `n ≥ 56`, `n s ≤ 4/5`. -/
theorem side_5b {n : ℕ} {s : ℝ} (hn : (56 : ℝ) ≤ n) (hs : 0 < s) (hs' : n * s ≤ (4 / 5)) :
    OuterBound n (4 / 5) (419 / 5000) (351 / 100) 7 s := by
  have hP := log_P4_5
  have hT := log_T7
  have h3 : -log (14 / 25) ≤ (5799 / 10000) := by
    rw [neg_log_eq (show (14 / 25) * (25 / 14) = (1 : ℝ) by norm_num)]
    exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  have hm : ∀ v, 0.12 * (4 / 5) ≤ v → v ≤ 1.0417 * (4 / 5) → RightPiece 56 (4 / 5) (419 / 5000) (351 / 100) v :=
    fun v => cell_mid (D := (55441 / 100000)) (V1 := (4133 / 10000)) (V2 := (3879 / 10000)) (V3 := (32459 / 100000))
      (by norm_num) log_n56 hP.1 hP.2 (by norm_num) (by norm_num) h3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fun θ => cell_left (d1 := (20813 / 50000)) (D := (55441 / 100000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) log_n56 hP.1 hP.2
      (le_trans (by norm_num) hT.1) hT.2.1 hT.2.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hn hs hs',
    fun δ => cell_right (D := (55441 / 100000)) (V0 := (22529 / 100000)) (by norm_num) (by norm_num) (by norm_num) log_n56 hP.1 hP.2
      (by norm_num) (by norm_num) (by norm_num) hm ?_ (by norm_num) (by norm_num) (by norm_num) hn hs hs'⟩
  rw [log_mul_const (by norm_num) (by norm_num)]
  have h4 : 2.12 ≤ log (1 / 0.12) := le_log_of_sum (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  linarith only [h4, hP.1]

theorem grid_5b_0 {n : ℕ} {s θ : ℝ} (hn : (56 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (4 / 5)) (hθ0 : 0 < θ) (hθ : (21 / 20) ≤ n * θ) (hθ' : n * θ ≤ (9 / 4)) :
    (419 / 5000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 12) (n0 := 56) (x := (1 / 4)) (d := (182 / 625)) (k3 := (5233 / 10000)) (k4 := (4873 / 5000))
    (mm := fun j => ([(259 / 1000), (501 / 1000), (177 / 250), (387 / 500)] : List ℝ).getD j 0)
    (S := fun j => ([(2027 / 50000), (1689 / 10000), (2037 / 5000), (7999 / 10000)] : List ℝ).getD j 0)
    (q := fun j => ([(33 / 20), (37 / 25), (123 / 100), (37 / 50)] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n56 ?_ ?_ (by norm_num) (by norm_num)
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

theorem grid_5b_1 {n : ℕ} {s θ : ℝ} (hn : (56 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (4 / 5)) (hθ0 : 0 < θ) (hθ : (9 / 4) ≤ n * θ) (hθ' : n * θ ≤ (69 / 20)) :
    (419 / 5000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 19) (n0 := 56) (x := (227 / 1000)) (d := (18213 / 40000)) (k3 := (2377 / 2500)) (k4 := (20969 / 10000))
    (mm := fun j => ([(61 / 125), (213 / 250), (353 / 500), 0] : List ℝ).getD j 0)
    (S := fun j => ([(667 / 20000), (69 / 500), (657 / 2000), (396 / 625)] : List ℝ).getD j 0)
    (q := fun j => ([(357 / 50), (263 / 50), (151 / 100), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n56 ?_ ?_ (by norm_num) (by norm_num)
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

theorem grid_5b_2 {n : ℕ} {s θ : ℝ} (hn : (56 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (4 / 5)) (hθ0 : 0 < θ) (hθ : (69 / 20) ≤ n * θ) (hθ' : n * θ ≤ (93 / 20)) :
    (419 / 5000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 26) (n0 := 56) (x := (21 / 125)) (d := (2311 / 5000)) (k3 := (3123 / 2500)) (k4 := (14297 / 5000))
    (mm := fun j => ([(547 / 1000), (229 / 250), (71 / 100), 0] : List ℝ).getD j 0)
    (S := fun j => ([(909 / 50000), (7403 / 100000), (859 / 5000), (3191 / 10000)] : List ℝ).getD j 0)
    (q := fun j => ([(329 / 20), (1133 / 100), (293 / 100), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n56 ?_ ?_ (by norm_num) (by norm_num)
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

theorem grid_5b_3 {n : ℕ} {s θ : ℝ} (hn : (56 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (4 / 5)) (hθ0 : 0 < θ) (hθ : (93 / 20) ≤ n * θ) (hθ' : n * θ ≤ (117 / 20)) :
    (419 / 5000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 32) (n0 := 56) (x := (67 / 500)) (d := (2261 / 5000)) (k3 := (3697 / 2500)) (k4 := (34171 / 10000))
    (mm := fun j => ([(583 / 1000), (947 / 1000), (88 / 125), 0] : List ℝ).getD j 0)
    (S := fun j => ([(577 / 50000), (4669 / 100000), (1071 / 10000), (1957 / 10000)] : List ℝ).getD j 0)
    (q := fun j => ([(589 / 20), (96 / 5), (231 / 50), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n56 ?_ ?_ (by norm_num) (by norm_num)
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

theorem grid_5b_4 {n : ℕ} {s θ : ℝ} (hn : (56 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (4 / 5)) (hθ0 : 0 < θ) (hθ : (117 / 20) ≤ n * θ) (hθ' : n * θ ≤ 7) :
    (419 / 5000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 37) (n0 := 56) (x := (14 / 125)) (d := (2171 / 5000)) (k3 := (16583 / 10000)) (k4 := (38517 / 10000))
    (mm := fun j => ([(609 / 1000), (483 / 500), (88 / 125), 0] : List ℝ).getD j 0)
    (S := fun j => ([(161 / 20000), (1623 / 50000), (7403 / 100000), (671 / 5000)] : List ℝ).getD j 0)
    (q := fun j => ([(4607 / 100), (1437 / 50), (669 / 100), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n56 ?_ ?_ (by norm_num) (by norm_num)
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

/-- Cell 5b, all angles. -/
theorem cell_5b {n : ℕ} {s : ℝ} (hn : (56 : ℝ) ≤ n) (hs : 0 < s) (hs' : n * s ≤ (4 / 5)) :
    OuterBound n (4 / 5) (419 / 5000) (351 / 100) (21 / 20) s :=
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  side_5b hn hs hs')
    (by norm_num) fun _ h0 h1 h2 => grid_5b_4 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_5b_3 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_5b_2 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_5b_1 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_5b_0 hn hs hs' h0 h1 h2

/-- Cell 5c: `n ≥ 64`, `n s ≤ 1`. -/
theorem side_5c {n : ℕ} {s : ℝ} (hn : (64 : ℝ) ≤ n) (hs : 0 < s) (hs' : n * s ≤ 1) :
    OuterBound n 1 (567 / 10000) (351 / 100) 7 s := by
  have hP := log_P1_1
  have hT := log_T7
  have h3 : -log (7 / 10) ≤ (3567 / 10000) := by
    rw [neg_log_eq (show (7 / 10) * (10 / 7) = (1 : ℝ) by norm_num)]
    exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  have hm : ∀ v, 0.12 * 1 ≤ v → v ≤ 1.0417 * 1 → RightPiece 64 1 (567 / 10000) (351 / 100) v :=
    fun v => cell_mid (D := (3031 / 6250)) (V1 := (21001 / 50000)) (V2 := (42851 / 100000)) (V3 := (35181 / 100000))
      (by norm_num) log_n64 hP.1 hP.2 (by norm_num) (by norm_num) h3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fun θ => cell_left (d1 := (17739 / 50000)) (D := (3031 / 6250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) log_n64 hP.1 hP.2
      (le_trans (by norm_num) hT.1) hT.2.1 hT.2.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hn hs hs',
    fun δ => cell_right (D := (3031 / 6250)) (V0 := (25503 / 100000)) (by norm_num) (by norm_num) (by norm_num) log_n64 hP.1 hP.2
      (by norm_num) (by norm_num) (by norm_num) hm ?_ (by norm_num) (by norm_num) (by norm_num) hn hs hs'⟩
  rw [log_mul_const (by norm_num) (by norm_num)]
  have h4 : 2.12 ≤ log (1 / 0.12) := le_log_of_sum (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  linarith only [h4, hP.1]

theorem grid_5c_0 {n : ℕ} {s θ : ℝ} (hn : (64 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ 1) (hθ0 : 0 < θ) (hθ : (6 / 5) ≤ n * θ) (hθ' : n * θ ≤ (12 / 5)) :
    (567 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 6) (N := 16) (n0 := 64) (x := (83 / 500)) (d := (2753 / 10000)) (k3 := (3647 / 10000)) (k4 := (4357 / 5000))
    (mm := fun j => ([(197 / 1000), (387 / 1000), (281 / 500), (143 / 200), (839 / 1000), (27 / 40)] : List ℝ).getD j 0)
    (S := fun j => ([(1391 / 50000), (143 / 1250), (2699 / 10000), (2567 / 5000), (4381 / 5000), (14069 / 10000)] : List ℝ).getD j 0)
    (q := fun j => ([(139 / 100), (13 / 10), (117 / 100), (99 / 100), (4 / 5), (8 / 25)] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n64 ?_ ?_ (by norm_num) (by norm_num)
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

theorem grid_5c_1 {n : ℕ} {s θ : ℝ} (hn : (64 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ 1) (hθ0 : 0 < θ) (hθ : (12 / 5) ≤ n * θ) (hθ' : n * θ ≤ (18 / 5)) :
    (567 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 6) (N := 26) (n0 := 64) (x := (29 / 200)) (d := (8291 / 20000)) (k3 := (3851 / 5000)) (k4 := (18703 / 10000))
    (mm := fun j => ([(341 / 1000), (641 / 1000), (108 / 125), (867 / 1000), (123 / 250), 0] : List ℝ).getD j 0)
    (S := fun j => ([(1059 / 50000), (2163 / 25000), (1009 / 5000), (236 / 625), (6307 / 10000), (1973 / 2000)] : List ℝ).getD j 0)
    (q := fun j => ([(549 / 100), (237 / 50), (369 / 100), (199 / 100), (19 / 50), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n64 ?_ ?_ (by norm_num) (by norm_num)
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

theorem grid_5c_2 {n : ℕ} {s θ : ℝ} (hn : (64 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ 1) (hθ0 : 0 < θ) (hθ : (18 / 5) ≤ n * θ) (hθ' : n * θ ≤ (24 / 5)) :
    (567 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 23) (n0 := 64) (x := (163 / 1000)) (d := (16477 / 40000)) (k3 := (10579 / 10000)) (k4 := (12589 / 5000))
    (mm := fun j => ([(553 / 1000), (461 / 500), (707 / 1000), 0] : List ℝ).getD j 0)
    (S := fun j => ([(2681 / 100000), (551 / 5000), (1297 / 5000), (2461 / 5000)] : List ℝ).getD j 0)
    (q := fun j => ([(57 / 5), (771 / 100), (48 / 25), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n64 ?_ ?_ (by norm_num) (by norm_num)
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

theorem grid_5c_3 {n : ℕ} {s θ : ℝ} (hn : (64 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ 1) (hθ0 : 0 < θ) (hθ : (24 / 5) ≤ n * θ) (hθ' : n * θ ≤ 6) :
    (567 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 28) (n0 := 64) (x := (13 / 100)) (d := (3983 / 10000)) (k3 := (1281 / 1000)) (k4 := (15237 / 5000))
    (mm := fun j => ([(73 / 125), (237 / 250), (89 / 125), 0] : List ℝ).getD j 0)
    (S := fun j => ([(17 / 1000), (1729 / 25000), (801 / 5000), (1483 / 5000)] : List ℝ).getD j 0)
    (q := fun j => ([(1003 / 50), (1299 / 100), (79 / 25), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n64 ?_ ?_ (by norm_num) (by norm_num)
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

theorem grid_5c_4 {n : ℕ} {s θ : ℝ} (hn : (64 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ 1) (hθ0 : 0 < θ) (hθ : 6 ≤ n * θ) (hθ' : n * θ ≤ 7) :
    (567 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 32) (n0 := 64) (x := (14 / 125)) (d := (3913 / 10000)) (k3 := (14351 / 10000)) (k4 := (8641 / 2500))
    (mm := fun j => ([(311 / 500), (487 / 500), (88 / 125), 0] : List ℝ).getD j 0)
    (S := fun j => ([(63 / 5000), (5103 / 100000), (1173 / 10000), (2149 / 10000)] : List ℝ).getD j 0)
    (q := fun j => ([(307 / 10), (1859 / 100), (211 / 50), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n64 ?_ ?_ (by norm_num) (by norm_num)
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

/-- Cell 5c, all angles. -/
theorem cell_5c {n : ℕ} {s : ℝ} (hn : (64 : ℝ) ≤ n) (hs : 0 < s) (hs' : n * s ≤ 1) :
    OuterBound n 1 (567 / 10000) (351 / 100) (6 / 5) s :=
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  side_5c hn hs hs')
    (by norm_num) fun _ h0 h1 h2 => grid_5c_4 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_5c_3 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_5c_2 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_5c_1 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_5c_0 hn hs hs' h0 h1 h2

/-- Cell 6a: `n ≥ 80`, `n s ≤ 9/20`. -/
theorem side_6a {n : ℕ} {s : ℝ} (hn : (80 : ℝ) ≤ n) (hs : 0 < s) (hs' : n * s ≤ (9 / 20)) :
    OuterBound n (9 / 20) (2377 / 5000) (351 / 100) 7 s := by
  have hP := log_P9_20
  have hT := log_T7
  have h3 : -log (819 / 2000) ≤ (8929 / 10000) := by
    rw [neg_log_eq (show (819 / 2000) * (2000 / 819) = (1 : ℝ) by norm_num)]
    exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  have hm : ∀ v, 0.12 * (9 / 20) ≤ v → v ≤ 1.0417 * (9 / 20) → RightPiece 80 (9 / 20) (2377 / 5000) (351 / 100) v :=
    fun v => cell_mid (D := (43223 / 100000)) (V1 := (9841 / 25000)) (V2 := (16973 / 50000)) (V3 := (24629 / 100000))
      (by norm_num) log_n80 hP.1 hP.2 (by norm_num) (by norm_num) h3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fun θ => cell_left (d1 := (13677 / 50000)) (D := (43223 / 100000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) log_n80 hP.1 hP.2
      (le_trans (by norm_num) hT.1) hT.2.1 hT.2.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hn hs hs',
    fun δ => cell_right (D := (43223 / 100000)) (V0 := (1971 / 12500)) (by norm_num) (by norm_num) (by norm_num) log_n80 hP.1 hP.2
      (by norm_num) (by norm_num) (by norm_num) hm ?_ (by norm_num) (by norm_num) (by norm_num) hn hs hs'⟩
  rw [log_mul_const (by norm_num) (by norm_num)]
  have h4 : 2.12 ≤ log (1 / 0.12) := le_log_of_sum (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  linarith only [h4, hP.1]

theorem grid_6a_0 {n : ℕ} {s θ : ℝ} (hn : (80 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (9 / 20)) (hθ0 : 0 < θ) (hθ : (4 / 5) ≤ n * θ) (hθ' : n * θ ≤ 2) :
    (2377 / 5000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 21) (n0 := 80) (x := (1 / 4)) (d := (3617 / 20000)) (k3 := (9809 / 10000)) (k4 := (7031 / 5000))
    (mm := fun j => ([(99 / 500), (389 / 1000), (141 / 250), (717 / 1000)] : List ℝ).getD j 0)
    (S := fun j => ([(1271 / 100000), (103 / 2000), (74 / 625), (217 / 1000)] : List ℝ).getD j 0)
    (q := fun j => ([(77 / 25), (293 / 100), (67 / 25), (59 / 25)] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n80 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (1 / 5)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (1 / 2)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (9 / 80)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (2 / 5)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := 1) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (9 / 40)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (3 / 5)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (3 / 2)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (27 / 80)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (4 / 5)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := 2) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (9 / 20)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_6a_1 {n : ℕ} {s θ : ℝ} (hn : (80 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (9 / 20)) (hθ0 : 0 < θ) (hθ : 2 ≤ n * θ) (hθ' : n * θ ≤ (16 / 5)) :
    (2377 / 5000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 29) (n0 := 80) (x := (49 / 200)) (d := (16509 / 40000)) (k3 := (14509 / 10000)) (k4 := (7373 / 2500))
    (mm := fun j => ([(47 / 100), (83 / 100), (88 / 125), 0] : List ℝ).getD j 0)
    (S := fun j => ([(1221 / 100000), (2471 / 50000), (71 / 625), (1039 / 5000)] : List ℝ).getD j 0)
    (q := fun j => ([(1809 / 100), (1393 / 100), (109 / 25), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n80 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (49 / 100)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (98 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (441 / 4000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (49 / 50)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (196 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (441 / 2000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (147 / 100)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (294 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (1323 / 4000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (441 / 1000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_6a_2 {n : ℕ} {s θ : ℝ} (hn : (80 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (9 / 20)) (hθ0 : 0 < θ) (hθ : (16 / 5) ≤ n * θ) (hθ' : n * θ ≤ (22 / 5)) :
    (2377 / 5000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 38) (n0 := 80) (x := (89 / 500)) (d := (3701 / 10000)) (k3 := (17693 / 10000)) (k4 := (19163 / 5000))
    (mm := fun j => ([(539 / 1000), (227 / 250), (353 / 500), 0] : List ℝ).getD j 0)
    (S := fun j => ([(643 / 100000), (2589 / 100000), (184 / 3125), (1063 / 10000)] : List ℝ).getD j 0)
    (q := fun j => ([(2259 / 50), (796 / 25), (423 / 50), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n80 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (356 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (979 / 1250)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (801 / 10000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (712 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (979 / 625)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (801 / 5000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (1068 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (2937 / 1250)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (2403 / 10000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (801 / 2500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_6a_3 {n : ℕ} {s θ : ℝ} (hn : (80 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (9 / 20)) (hθ0 : 0 < θ) (hθ : (22 / 5) ≤ n * θ) (hθ' : n * θ ≤ (28 / 5)) :
    (2377 / 5000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 44) (n0 := 80) (x := (7 / 50)) (d := (1473 / 5000)) (k3 := (4021 / 2000)) (k4 := (5551 / 1250))
    (mm := fun j => ([(577 / 1000), (943 / 1000), (88 / 125), 0] : List ℝ).getD j 0)
    (S := fun j => ([(159 / 40000), (1597 / 100000), (113 / 3125), (811 / 12500)] : List ℝ).getD j 0)
    (q := fun j => ([(335 / 4), (1392 / 25), (137 / 10), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n80 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (77 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (98 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (63 / 1000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (154 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (196 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (63 / 500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (231 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (294 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (189 / 1000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (63 / 250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_6a_4 {n : ℕ} {s θ : ℝ} (hn : (80 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (9 / 20)) (hθ0 : 0 < θ) (hθ : (28 / 5) ≤ n * θ) (hθ' : n * θ ≤ (34 / 5)) :
    (2377 / 5000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 49) (n0 := 80) (x := (23 / 200)) (d := (9159 / 40000)) (k3 := (22047 / 10000)) (k4 := (49083 / 10000))
    (mm := fun j => ([(3 / 5), (24 / 25), (177 / 250), 0] : List ℝ).getD j 0)
    (S := fun j => ([(2681 / 1000000), (269 / 25000), (243 / 10000), (4347 / 100000)] : List ℝ).getD j 0)
    (q := fun j => ([(13427 / 100), (1713 / 20), (1031 / 50), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n80 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (161 / 250)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (391 / 500)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (207 / 4000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (161 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (391 / 250)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (207 / 2000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (483 / 250)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (1173 / 500)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (621 / 4000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (207 / 1000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_6a_5 {n : ℕ} {s θ : ℝ} (hn : (80 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (9 / 20)) (hθ0 : 0 < θ) (hθ : (34 / 5) ≤ n * θ) (hθ' : n * θ ≤ 7) :
    (2377 / 5000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 51) (n0 := 80) (x := (14 / 125)) (d := (1193 / 5000)) (k3 := (22337 / 10000)) (k4 := (13099 / 2500))
    (mm := fun j => ([(69 / 100), (499 / 500), (88 / 125), 0] : List ℝ).getD j 0)
    (S := fun j => ([(2543 / 1000000), (51 / 5000), (72 / 3125), (103 / 2500)] : List ℝ).getD j 0)
    (q := fun j => ([(18721 / 100), (2441 / 25), (2151 / 100), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n80 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (476 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (98 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (63 / 1250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (952 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (196 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (63 / 625)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (1428 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (294 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (189 / 1250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (126 / 625)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

/-- Cell 6a, all angles. -/
theorem cell_6a {n : ℕ} {s : ℝ} (hn : (80 : ℝ) ≤ n) (hs : 0 < s) (hs' : n * s ≤ (9 / 20)) :
    OuterBound n (9 / 20) (2377 / 5000) (351 / 100) (4 / 5) s :=
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  side_6a hn hs hs')
    (by norm_num) fun _ h0 h1 h2 => grid_6a_5 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_6a_4 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_6a_3 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_6a_2 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_6a_1 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_6a_0 hn hs hs' h0 h1 h2

end BBKQProductMonotonicity
