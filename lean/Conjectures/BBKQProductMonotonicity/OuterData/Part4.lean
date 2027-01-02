import Conjectures.BBKQProductMonotonicity.OuterData.Logs

/-!
# The outer arc, data part 4
-/

set_option linter.style.longLine false

namespace BBKQProductMonotonicity

open Real Finset

/-- Cell 6b: `n ≥ 80`, `n s ≤ 3/5`. -/
theorem side_6b {n : ℕ} {s : ℝ} (hn : (80 : ℝ) ≤ n) (hs : 0 < s) (hs' : n * s ≤ (3 / 5)) :
    OuterBound n (3 / 5) (29 / 125) (351 / 100) 7 s := by
  have hP := log_P3_5
  have hT := log_T7
  have h3 : -log (57 / 125) ≤ (7853 / 10000) := by
    rw [neg_log_eq (show (57 / 125) * (125 / 57) = (1 : ℝ) by norm_num)]
    exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  have hm : ∀ v, 0.12 * (3 / 5) ≤ v → v ≤ 1.0417 * (3 / 5) → RightPiece 80 (3 / 5) (29 / 125) (351 / 100) v :=
    fun v => cell_mid (D := (673 / 1250)) (V1 := (252 / 625)) (V2 := (37023 / 100000)) (V3 := (7143 / 25000))
      (by norm_num) log_n80 hP.1 hP.2 (by norm_num) (by norm_num) h3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fun θ => cell_left (d1 := (38997 / 100000)) (D := (673 / 1250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) log_n80 hP.1 hP.2
      (le_trans (by norm_num) hT.1) hT.2.1 hT.2.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hn hs hs',
    fun δ => cell_right (D := (673 / 1250)) (V0 := (9479 / 50000)) (by norm_num) (by norm_num) (by norm_num) log_n80 hP.1 hP.2
      (by norm_num) (by norm_num) (by norm_num) hm ?_ (by norm_num) (by norm_num) (by norm_num) hn hs hs'⟩
  rw [log_mul_const (by norm_num) (by norm_num)]
  have h4 : 2.12 ≤ log (1 / 0.12) := le_log_of_sum (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  linarith only [h4, hP.1]

theorem grid_6b_0 {n : ℕ} {s θ : ℝ} (hn : (80 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (3 / 5)) (hθ0 : 0 < θ) (hθ : (4 / 5) ≤ n * θ) (hθ' : n * θ ≤ 2) :
    (29 / 125) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 14) (n0 := 80) (x := (1 / 4)) (d := (411 / 2000)) (k3 := (1733 / 2500)) (k4 := (10007 / 10000))
    (mm := fun j => ([(99 / 500), (389 / 1000), (141 / 250), (717 / 1000)] : List ℝ).getD j 0)
    (S := fun j => ([(2267 / 100000), (9277 / 100000), (217 / 1000), (2037 / 5000)] : List ℝ).getD j 0)
    (q := fun j => ([(43 / 25), (163 / 100), (73 / 50), (63 / 50)] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n80 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (1 / 5)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (1 / 2)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (3 / 20)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (2 / 5)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := 1) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (3 / 10)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (3 / 5)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (3 / 2)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (9 / 20)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (4 / 5)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := 2) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (3 / 5)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_6b_1 {n : ℕ} {s θ : ℝ} (hn : (80 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (3 / 5)) (hθ0 : 0 < θ) (hθ : 2 ≤ n * θ) (hθ' : n * θ ≤ (16 / 5)) :
    (29 / 125) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 23) (n0 := 80) (x := (49 / 200)) (d := (3779 / 8000)) (k3 := (727 / 625)) (k4 := (12053 / 5000))
    (mm := fun j => ([(47 / 100), (83 / 100), (88 / 125), 0] : List ℝ).getD j 0)
    (S := fun j => ([(2177 / 100000), (8899 / 100000), (1039 / 5000), (3893 / 10000)] : List ℝ).getD j 0)
    (q := fun j => ([(507 / 50), (387 / 50), (119 / 50), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n80 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (49 / 100)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (98 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (147 / 1000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (49 / 50)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (196 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (147 / 500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (147 / 100)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (294 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (441 / 1000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (147 / 250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_6b_2 {n : ℕ} {s θ : ℝ} (hn : (80 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (3 / 5)) (hθ0 : 0 < θ) (hθ : (16 / 5) ≤ n * θ) (hθ' : n * θ ≤ (22 / 5)) :
    (29 / 125) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 31) (n0 := 80) (x := (89 / 500)) (d := (1831 / 4000)) (k3 := (14817 / 10000)) (k4 := (32723 / 10000))
    (mm := fun j => ([(539 / 1000), (227 / 250), (353 / 500), 0] : List ℝ).getD j 0)
    (S := fun j => ([(229 / 20000), (4633 / 100000), (1063 / 10000), (971 / 5000)] : List ℝ).getD j 0)
    (q := fun j => ([(2537 / 100), (1779 / 100), (117 / 25), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n80 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (356 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (979 / 1250)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (267 / 2500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (712 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (979 / 625)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (267 / 1250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (1068 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (2937 / 1250)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (801 / 2500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (267 / 625)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_6b_3 {n : ℕ} {s θ : ℝ} (hn : (80 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (3 / 5)) (hθ0 : 0 < θ) (hθ : (22 / 5) ≤ n * θ) (hθ' : n * θ ≤ (28 / 5)) :
    (29 / 125) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 37) (n0 := 80) (x := (7 / 50)) (d := (831 / 2000)) (k3 := (4307 / 2500)) (k4 := (38737 / 10000))
    (mm := fun j => ([(577 / 1000), (943 / 1000), (88 / 125), 0] : List ℝ).getD j 0)
    (S := fun j => ([(7073 / 1000000), (57 / 2000), (811 / 12500), (1173 / 10000)] : List ℝ).getD j 0)
    (q := fun j => ([(4707 / 100), (156 / 5), (763 / 100), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n80 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (77 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (98 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (21 / 250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (154 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (196 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (21 / 125)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (231 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (294 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (63 / 250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (42 / 125)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_6b_4 {n : ℕ} {s θ : ℝ} (hn : (80 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (3 / 5)) (hθ0 : 0 < θ) (hθ : (28 / 5) ≤ n * θ) (hθ' : n * θ ≤ (34 / 5)) :
    (29 / 125) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 43) (n0 := 80) (x := (23 / 200)) (d := (3089 / 8000)) (k3 := (1917 / 1000)) (k4 := (43381 / 10000))
    (mm := fun j => ([(3 / 5), (24 / 25), (177 / 250), 0] : List ℝ).getD j 0)
    (S := fun j => ([(4769 / 1000000), (1917 / 100000), (4347 / 100000), (1563 / 20000)] : List ℝ).getD j 0)
    (q := fun j => ([(1887 / 25), (4807 / 100), (1153 / 100), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n80 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (161 / 250)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (391 / 500)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (69 / 1000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (161 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (391 / 250)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (69 / 500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (483 / 250)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (1173 / 500)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (207 / 1000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (69 / 250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_6b_5 {n : ℕ} {s θ : ℝ} (hn : (80 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (3 / 5)) (hθ0 : 0 < θ) (hθ : (34 / 5) ≤ n * θ) (hθ' : n * θ ≤ 7) :
    (29 / 125) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 45) (n0 := 80) (x := (14 / 125)) (d := (199 / 500)) (k3 := (973 / 500)) (k4 := (46669 / 10000))
    (mm := fun j => ([(69 / 100), (499 / 500), (88 / 125), 0] : List ℝ).getD j 0)
    (S := fun j => ([(4523 / 1000000), (909 / 50000), (103 / 2500), (7403 / 100000)] : List ℝ).getD j 0)
    (q := fun j => ([(5263 / 50), (2739 / 50), (601 / 50), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n80 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (476 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (98 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (42 / 625)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (952 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (196 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (84 / 625)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (1428 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (294 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (126 / 625)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (168 / 625)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

/-- Cell 6b, all angles. -/
theorem cell_6b {n : ℕ} {s : ℝ} (hn : (80 : ℝ) ≤ n) (hs : 0 < s) (hs' : n * s ≤ (3 / 5)) :
    OuterBound n (3 / 5) (29 / 125) (351 / 100) (4 / 5) s :=
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  side_6b hn hs hs')
    (by norm_num) fun _ h0 h1 h2 => grid_6b_5 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_6b_4 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_6b_3 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_6b_2 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_6b_1 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_6b_0 hn hs hs' h0 h1 h2

/-- Cell 6c: `n ≥ 120`, `n s ≤ 13/25`. -/
theorem side_6c {n : ℕ} {s : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s) (hs' : n * s ≤ (13 / 25)) :
    OuterBound n (13 / 25) (4129 / 10000) (351 / 100) 7 s := by
  have hP := log_P13_25
  have hT := log_T7
  have h3 : -log (533 / 1250) ≤ (2131 / 2500) := by
    rw [neg_log_eq (show (533 / 1250) * (1250 / 533) = (1 : ℝ) by norm_num)]
    exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  have hm : ∀ v, 0.12 * (13 / 25) ≤ v → v ≤ 1.0417 * (13 / 25) → RightPiece 120 (13 / 25) (4129 / 10000) (351 / 100) v :=
    fun v => cell_mid (D := (42531 / 100000)) (V1 := (39943 / 100000)) (V2 := (17807 / 50000)) (V3 := (26599 / 100000))
      (by norm_num) log_n120 hP.1 hP.2 (by norm_num) (by norm_num) h3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fun θ => cell_left (d1 := (13589 / 50000)) (D := (42531 / 100000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) log_n120 hP.1 hP.2
      (le_trans (by norm_num) hT.1) hT.2.1 hT.2.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hn hs hs',
    fun δ => cell_right (D := (42531 / 100000)) (V0 := (17321 / 100000)) (by norm_num) (by norm_num) (by norm_num) log_n120 hP.1 hP.2
      (by norm_num) (by norm_num) (by norm_num) hm ?_ (by norm_num) (by norm_num) (by norm_num) hn hs hs'⟩
  rw [log_mul_const (by norm_num) (by norm_num)]
  have h4 : 2.12 ≤ log (1 / 0.12) := le_log_of_sum (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  linarith only [h4, hP.1]

theorem grid_6c_0 {n : ℕ} {s θ : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (13 / 25)) (hθ0 : 0 < θ) (hθ : (4 / 5) ≤ n * θ) (hθ' : n * θ ≤ 2) :
    (4129 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 17) (n0 := 120) (x := (1 / 4)) (d := (2367 / 20000)) (k3 := (8363 / 10000)) (k4 := (597 / 500))
    (mm := fun j => ([(99 / 500), (389 / 1000), (141 / 250), (717 / 1000)] : List ℝ).getD j 0)
    (S := fun j => ([(17 / 1000), (1729 / 25000), (801 / 5000), (1483 / 5000)] : List ℝ).getD j 0)
    (q := fun j => ([(23 / 10), (109 / 50), (99 / 50), (173 / 100)] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n120 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (1 / 5)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (1 / 2)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (13 / 100)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (2 / 5)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := 1) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (13 / 50)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (3 / 5)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (3 / 2)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (39 / 100)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (4 / 5)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := 2) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (13 / 25)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_6c_1 {n : ℕ} {s θ : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (13 / 25)) (hθ0 : 0 < θ) (hθ : 2 ≤ n * θ) (hθ' : n * θ ≤ (16 / 5)) :
    (4129 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 26) (n0 := 120) (x := (49 / 200)) (d := (7667 / 20000)) (k3 := (13063 / 10000)) (k4 := (26763 / 10000))
    (mm := fun j => ([(47 / 100), (83 / 100), (88 / 125), 0] : List ℝ).getD j 0)
    (S := fun j => ([(51 / 3125), (1659 / 25000), (307 / 2000), (1419 / 5000)] : List ℝ).getD j 0)
    (q := fun j => ([(1353 / 100), (519 / 50), (161 / 50), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n120 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (49 / 100)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (98 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (637 / 5000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (49 / 50)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (196 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (637 / 2500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (147 / 100)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (294 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (1911 / 5000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (637 / 1250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_6c_2 {n : ℕ} {s θ : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (13 / 25)) (hθ0 : 0 < θ) (hθ : (16 / 5) ≤ n * θ) (hθ' : n * θ ≤ (22 / 5)) :
    (4129 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 34) (n0 := 120) (x := (89 / 500)) (d := (859 / 2500)) (k3 := (2031 / 1250)) (k4 := (71 / 20))
    (mm := fun j => ([(539 / 1000), (227 / 250), (353 / 500), 0] : List ℝ).getD j 0)
    (S := fun j => ([(537 / 62500), (3467 / 100000), (7913 / 100000), (359 / 2500)] : List ℝ).getD j 0)
    (q := fun j => ([(3381 / 100), (1189 / 50), (629 / 100), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n120 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (356 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (979 / 1250)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (1157 / 12500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (712 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (979 / 625)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (1157 / 6250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (1068 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (2937 / 1250)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (3471 / 12500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (1157 / 3125)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_6c_3 {n : ℕ} {s θ : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (13 / 25)) (hθ0 : 0 < θ) (hθ : (22 / 5) ≤ n * θ) (hθ' : n * θ ≤ (28 / 5)) :
    (4129 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 41) (n0 := 120) (x := (7 / 50)) (d := (1523 / 5000)) (k3 := (18659 / 10000)) (k4 := (41551 / 10000))
    (mm := fun j => ([(577 / 1000), (943 / 1000), (88 / 125), 0] : List ℝ).getD j 0)
    (S := fun j => ([(531 / 100000), (267 / 12500), (4847 / 100000), (349 / 4000)] : List ℝ).getD j 0)
    (q := fun j => ([(6269 / 100), (4163 / 100), (511 / 50), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n120 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (77 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (98 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (91 / 1250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (154 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (196 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (91 / 625)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (231 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (294 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (273 / 1250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (182 / 625)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_6c_4 {n : ℕ} {s θ : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (13 / 25)) (hθ0 : 0 < θ) (hθ : (28 / 5) ≤ n * θ) (hθ' : n * θ ≤ (34 / 5)) :
    (4129 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 46) (n0 := 120) (x := (23 / 200)) (d := (4967 / 20000)) (k3 := (20601 / 10000)) (k4 := (23107 / 5000))
    (mm := fun j => ([(3 / 5), (24 / 25), (177 / 250), 0] : List ℝ).getD j 0)
    (S := fun j => ([(3581 / 1000000), (719 / 50000), (1627 / 50000), (5833 / 100000)] : List ℝ).getD j 0)
    (q := fun j => ([(10053 / 100), (1602 / 25), (77 / 5), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n120 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (161 / 250)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (391 / 500)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (299 / 5000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (161 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (391 / 250)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (299 / 2500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (483 / 250)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (1173 / 500)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (897 / 5000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (299 / 1250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_6c_5 {n : ℕ} {s θ : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (13 / 25)) (hθ0 : 0 < θ) (hθ : (34 / 5) ≤ n * θ) (hθ' : n * θ ≤ 7) :
    (4129 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 48) (n0 := 120) (x := (14 / 125)) (d := (2591 / 10000)) (k3 := (20891 / 10000)) (k4 := (6189 / 1250))
    (mm := fun j => ([(69 / 100), (499 / 500), (88 / 125), 0] : List ℝ).getD j 0)
    (S := fun j => ([(849 / 250000), (1363 / 100000), (617 / 20000), (5527 / 100000)] : List ℝ).getD j 0)
    (q := fun j => ([(14019 / 100), (7307 / 100), (803 / 50), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n120 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (476 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (98 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (182 / 3125)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (952 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (196 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (364 / 3125)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (1428 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (294 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (546 / 3125)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (728 / 3125)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

/-- Cell 6c, all angles. -/
theorem cell_6c {n : ℕ} {s : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s) (hs' : n * s ≤ (13 / 25)) :
    OuterBound n (13 / 25) (4129 / 10000) (351 / 100) (4 / 5) s :=
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  side_6c hn hs hs')
    (by norm_num) fun _ h0 h1 h2 => grid_6c_5 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_6c_4 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_6c_3 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_6c_2 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_6c_1 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_6c_0 hn hs hs' h0 h1 h2

/-- Cell 6d: `n ≥ 120`, `n s ≤ 3/5`. -/
theorem side_6d {n : ℕ} {s : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s) (hs' : n * s ≤ (3 / 5)) :
    OuterBound n (3 / 5) (1947 / 5000) (351 / 100) 7 s := by
  have hP := log_P3_5
  have hT := log_T7
  have h3 : -log (57 / 125) ≤ (7853 / 10000) := by
    rw [neg_log_eq (show (57 / 125) * (125 / 57) = (1 : ℝ) by norm_num)]
    exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  have hm : ∀ v, 0.12 * (3 / 5) ≤ v → v ≤ 1.0417 * (3 / 5) → RightPiece 120 (3 / 5) (1947 / 5000) (351 / 100) v :=
    fun v => cell_mid (D := (381 / 1000)) (V1 := (252 / 625)) (V2 := (37023 / 100000)) (V3 := (7143 / 25000))
      (by norm_num) log_n120 hP.1 hP.2 (by norm_num) (by norm_num) h3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fun θ => cell_left (d1 := (23257 / 100000)) (D := (381 / 1000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) log_n120 hP.1 hP.2
      (le_trans (by norm_num) hT.1) hT.2.1 hT.2.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hn hs hs',
    fun δ => cell_right (D := (381 / 1000)) (V0 := (9479 / 50000)) (by norm_num) (by norm_num) (by norm_num) log_n120 hP.1 hP.2
      (by norm_num) (by norm_num) (by norm_num) hm ?_ (by norm_num) (by norm_num) (by norm_num) hn hs hs'⟩
  rw [log_mul_const (by norm_num) (by norm_num)]
  have h4 : 2.12 ≤ log (1 / 0.12) := le_log_of_sum (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  linarith only [h4, hP.1]

theorem grid_6d_0 {n : ℕ} {s θ : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (3 / 5)) (hθ0 : 0 < θ) (hθ : (4 / 5) ≤ n * θ) (hθ' : n * θ ≤ 2) :
    (1947 / 5000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 12) (N := 45) (n0 := 120) (x := (83 / 1000)) (d := (3099 / 40000)) (k3 := (1733 / 2500)) (k4 := (10117 / 10000))
    (mm := fun j => ([(33 / 500), (33 / 250), (197 / 1000), (131 / 500), (13 / 40), (387 / 1000), (56 / 125), (253 / 500), (281 / 500), (77 / 125), (667 / 1000), (143 / 200)] : List ℝ).getD j 0)
    (S := fun j => ([(2483 / 1000000), (4977 / 500000), (2249 / 100000), (2011 / 50000), (6331 / 100000), (9201 / 100000), (1267 / 10000), (67 / 400), (2151 / 10000), (2699 / 10000), (1663 / 5000), (4037 / 10000)] : List ℝ).getD j 0)
    (q := fun j => ([(7 / 4), (7 / 4), (43 / 25), (17 / 10), (83 / 50), (81 / 50), (79 / 50), (38 / 25), (73 / 50), (7 / 5), (133 / 100), (63 / 50)] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n120 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (83 / 1250)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (83 / 500)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (249 / 5000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (83 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (83 / 250)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (249 / 2500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (249 / 1250)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (249 / 500)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (747 / 5000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (166 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (83 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (249 / 1250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (83 / 250)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (83 / 100)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (249 / 1000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (249 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (249 / 250)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (747 / 2500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (581 / 1250)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (581 / 500)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (1743 / 5000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (332 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (166 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (249 / 625)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (747 / 1250)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (747 / 500)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (2241 / 5000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (83 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (83 / 50)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (249 / 500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (913 / 1250)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (913 / 500)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (2739 / 5000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (498 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (249 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (747 / 1250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_6d_1 {n : ℕ} {s θ : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (3 / 5)) (hθ0 : 0 < θ) (hθ : 2 ≤ n * θ) (hθ' : n * θ ≤ (16 / 5)) :
    (1947 / 5000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 23) (n0 := 120) (x := (49 / 200)) (d := (12599 / 40000)) (k3 := (727 / 625)) (k4 := (12053 / 5000))
    (mm := fun j => ([(47 / 100), (83 / 100), (88 / 125), 0] : List ℝ).getD j 0)
    (S := fun j => ([(2177 / 100000), (8899 / 100000), (1039 / 5000), (3893 / 10000)] : List ℝ).getD j 0)
    (q := fun j => ([(507 / 50), (387 / 50), (119 / 50), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n120 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (49 / 100)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (98 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (147 / 1000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (49 / 50)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (196 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (147 / 500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (147 / 100)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (294 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (441 / 1000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (147 / 250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_6d_2 {n : ℕ} {s θ : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (3 / 5)) (hθ0 : 0 < θ) (hθ : (16 / 5) ≤ n * θ) (hθ' : n * θ ≤ (22 / 5)) :
    (1947 / 5000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 31) (n0 := 120) (x := (89 / 500)) (d := (6007 / 20000)) (k3 := (14817 / 10000)) (k4 := (32723 / 10000))
    (mm := fun j => ([(539 / 1000), (227 / 250), (353 / 500), 0] : List ℝ).getD j 0)
    (S := fun j => ([(229 / 20000), (4633 / 100000), (1063 / 10000), (971 / 5000)] : List ℝ).getD j 0)
    (q := fun j => ([(2537 / 100), (1779 / 100), (117 / 25), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n120 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (356 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (979 / 1250)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (267 / 2500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (712 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (979 / 625)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (267 / 1250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (1068 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (2937 / 1250)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (801 / 2500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (267 / 625)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_6d_3 {n : ℕ} {s θ : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (3 / 5)) (hθ0 : 0 < θ) (hθ : (22 / 5) ≤ n * θ) (hθ' : n * θ ≤ (28 / 5)) :
    (1947 / 5000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 37) (n0 := 120) (x := (7 / 50)) (d := (2581 / 10000)) (k3 := (4307 / 2500)) (k4 := (38737 / 10000))
    (mm := fun j => ([(577 / 1000), (943 / 1000), (88 / 125), 0] : List ℝ).getD j 0)
    (S := fun j => ([(7073 / 1000000), (57 / 2000), (811 / 12500), (1173 / 10000)] : List ℝ).getD j 0)
    (q := fun j => ([(4707 / 100), (156 / 5), (763 / 100), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n120 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (77 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (98 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (21 / 250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (154 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (196 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (21 / 125)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (231 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (294 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (63 / 250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (42 / 125)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_6d_4 {n : ℕ} {s θ : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (3 / 5)) (hθ0 : 0 < θ) (hθ : (28 / 5) ≤ n * θ) (hθ' : n * θ ≤ (34 / 5)) :
    (1947 / 5000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 43) (n0 := 120) (x := (23 / 200)) (d := (9149 / 40000)) (k3 := (1917 / 1000)) (k4 := (43381 / 10000))
    (mm := fun j => ([(3 / 5), (24 / 25), (177 / 250), 0] : List ℝ).getD j 0)
    (S := fun j => ([(4769 / 1000000), (1917 / 100000), (4347 / 100000), (1563 / 20000)] : List ℝ).getD j 0)
    (q := fun j => ([(1887 / 25), (4807 / 100), (1153 / 100), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n120 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (161 / 250)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (391 / 500)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (69 / 1000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (161 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (391 / 250)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (69 / 500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (483 / 250)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (1173 / 500)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (207 / 1000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (69 / 250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_6d_5 {n : ℕ} {s θ : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (3 / 5)) (hθ0 : 0 < θ) (hθ : (34 / 5) ≤ n * θ) (hθ' : n * θ ≤ 7) :
    (1947 / 5000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 45) (n0 := 120) (x := (14 / 125)) (d := (1203 / 5000)) (k3 := (973 / 500)) (k4 := (46669 / 10000))
    (mm := fun j => ([(69 / 100), (499 / 500), (88 / 125), 0] : List ℝ).getD j 0)
    (S := fun j => ([(4523 / 1000000), (909 / 50000), (103 / 2500), (7403 / 100000)] : List ℝ).getD j 0)
    (q := fun j => ([(5263 / 50), (2739 / 50), (601 / 50), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n120 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (476 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (98 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (42 / 625)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (952 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (196 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (84 / 625)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (1428 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (294 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (126 / 625)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (168 / 625)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

/-- Cell 6d, all angles. -/
theorem cell_6d {n : ℕ} {s : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s) (hs' : n * s ≤ (3 / 5)) :
    OuterBound n (3 / 5) (1947 / 5000) (351 / 100) (4 / 5) s :=
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  side_6d hn hs hs')
    (by norm_num) fun _ h0 h1 h2 => grid_6d_5 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_6d_4 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_6d_3 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_6d_2 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_6d_1 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_6d_0 hn hs hs' h0 h1 h2

/-- Cell 7a: `n ≥ 120`, `n s ≤ 9/20`. -/
theorem side_7a {n : ℕ} {s : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s) (hs' : n * s ≤ (9 / 20)) :
    OuterBound n (9 / 20) (5847 / 10000) (351 / 100) 7 s := by
  have hP := log_P9_20
  have hT := log_T7
  have h3 : -log (819 / 2000) ≤ (8929 / 10000) := by
    rw [neg_log_eq (show (819 / 2000) * (2000 / 819) = (1 : ℝ) by norm_num)]
    exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  have hm : ∀ v, 0.12 * (9 / 20) ≤ v → v ≤ 1.0417 * (9 / 20) → RightPiece 120 (9 / 20) (5847 / 10000) (351 / 100) v :=
    fun v => cell_mid (D := (32293 / 100000)) (V1 := (9841 / 25000)) (V2 := (16973 / 50000)) (V3 := (24629 / 100000))
      (by norm_num) log_n120 hP.1 hP.2 (by norm_num) (by norm_num) h3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fun θ => cell_left (d1 := (2053 / 12500)) (D := (32293 / 100000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) log_n120 hP.1 hP.2
      (le_trans (by norm_num) hT.1) hT.2.1 hT.2.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hn hs hs',
    fun δ => cell_right (D := (32293 / 100000)) (V0 := (1971 / 12500)) (by norm_num) (by norm_num) (by norm_num) log_n120 hP.1 hP.2
      (by norm_num) (by norm_num) (by norm_num) hm ?_ (by norm_num) (by norm_num) (by norm_num) hn hs hs'⟩
  rw [log_mul_const (by norm_num) (by norm_num)]
  have h4 : 2.12 ≤ log (1 / 0.12) := le_log_of_sum (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  linarith only [h4, hP.1]

theorem grid_7a_0 {n : ℕ} {s θ : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (9 / 20)) (hθ0 : 0 < θ) (hθ : (4 / 5) ≤ n * θ) (hθ' : n * θ ≤ (9 / 5)) :
    (5847 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 6) (N := 32) (n0 := 120) (x := (83 / 500)) (d := (793 / 10000)) (k3 := (1751 / 2000)) (k4 := (2827 / 2000))
    (mm := fun j => ([(33 / 250), (131 / 500), (387 / 1000), (253 / 500), (77 / 125), (143 / 200)] : List ℝ).getD j 0)
    (S := fun j => ([(5591 / 1000000), (2249 / 100000), (1277 / 25000), (9201 / 100000), (1463 / 10000), (2151 / 10000)] : List ℝ).getD j 0)
    (q := fun j => ([(311 / 100), (61 / 20), (293 / 100), (139 / 50), (259 / 100), (237 / 100)] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n120 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (83 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (747 / 2500)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (747 / 10000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (166 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (747 / 1250)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (747 / 5000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (249 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (2241 / 2500)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (2241 / 10000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (332 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (747 / 625)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (747 / 2500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (83 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (747 / 500)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (747 / 2000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (498 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (2241 / 1250)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (2241 / 5000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_7a_1 {n : ℕ} {s θ : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (9 / 20)) (hθ0 : 0 < θ) (hθ : (9 / 5) ≤ n * θ) (hθ' : n * θ ≤ 3) :
    (5847 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 28) (n0 := 120) (x := (1 / 4)) (d := (2903 / 10000)) (k3 := (1733 / 1250)) (k4 := (27607 / 10000))
    (mm := fun j => ([(217 / 500), (783 / 1000), (387 / 500), (91 / 1000)] : List ℝ).getD j 0)
    (S := fun j => ([(1271 / 100000), (103 / 2000), (74 / 625), (217 / 1000)] : List ℝ).getD j 0)
    (q := fun j => ([(1481 / 100), (119 / 10), (101 / 20), (3 / 100)] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n120 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (9 / 20)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (3 / 4)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (9 / 80)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (9 / 10)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (3 / 2)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (9 / 40)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (27 / 20)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (9 / 4)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (27 / 80)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (9 / 5)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := 3) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (9 / 20)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_7a_2 {n : ℕ} {s θ : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (9 / 20)) (hθ0 : 0 < θ) (hθ : 3 ≤ n * θ) (hθ' : n * θ ≤ (21 / 5)) :
    (5847 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 37) (n0 := 120) (x := (93 / 500)) (d := (5511 / 20000)) (k3 := (4307 / 2500)) (k4 := (37097 / 10000))
    (mm := fun j => ([(529 / 1000), (449 / 500), (71 / 100), 0] : List ℝ).getD j 0)
    (S := fun j => ([(7023 / 1000000), (2829 / 100000), (161 / 2500), (233 / 2000)] : List ℝ).getD j 0)
    (q := fun j => ([(996 / 25), (57 / 2), (391 / 50), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n120 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (279 / 500)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (1953 / 2500)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (837 / 10000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (279 / 250)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (1953 / 1250)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (837 / 5000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (837 / 500)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (5859 / 2500)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (2511 / 10000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (837 / 2500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_7a_3 {n : ℕ} {s θ : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (9 / 20)) (hθ0 : 0 < θ) (hθ : (21 / 5) ≤ n * θ) (hθ' : n * θ ≤ (27 / 5)) :
    (5847 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 43) (n0 := 120) (x := (29 / 200)) (d := (7787 / 40000)) (k3 := (19741 / 10000)) (k4 := (43543 / 10000))
    (mm := fun j => ([(143 / 250), (469 / 500), (353 / 500), 0] : List ℝ).getD j 0)
    (S := fun j => ([(533 / 125000), (1713 / 100000), (1941 / 50000), (697 / 10000)] : List ℝ).getD j 0)
    (q := fun j => ([(7673 / 100), (1284 / 25), (1283 / 100), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n120 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (609 / 1000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (783 / 1000)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (261 / 4000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (609 / 500)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (783 / 500)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (261 / 2000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (1827 / 1000)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (2349 / 1000)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (783 / 4000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (261 / 1000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_7a_4 {n : ℕ} {s θ : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (9 / 20)) (hθ0 : 0 < θ) (hθ : (27 / 5) ≤ n * θ) (hθ' : n * θ ≤ (33 / 5)) :
    (5847 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 49) (n0 := 120) (x := (59 / 500)) (d := (2761 / 20000)) (k3 := (5437 / 2500)) (k4 := (12093 / 2500))
    (mm := fun j => ([(297 / 500), (239 / 250), (143 / 200), 0] : List ℝ).getD j 0)
    (S := fun j => ([(2823 / 1000000), (1133 / 100000), (16 / 625), (4581 / 100000)] : List ℝ).getD j 0)
    (q := fun j => ([(6249 / 50), (4033 / 50), (499 / 25), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n120 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (1593 / 2500)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (1947 / 2500)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (531 / 10000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (1593 / 1250)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (1947 / 1250)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (531 / 5000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (4779 / 2500)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (5841 / 2500)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (1593 / 10000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (531 / 2500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_7a_5 {n : ℕ} {s θ : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (9 / 20)) (hθ0 : 0 < θ) (hθ : (33 / 5) ≤ n * θ) (hθ' : n * θ ≤ 7) :
    (5847 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 6) (N := 84) (n0 := 120) (x := (37 / 500)) (d := (1923 / 10000)) (k3 := (22337 / 10000)) (k4 := (26481 / 5000))
    (mm := fun j => ([(469 / 1000), (207 / 250), (497 / 500), (7 / 8), (51 / 100), 0] : List ℝ).getD j 0)
    (S := fun j => ([(111 / 100000), (4443 / 1000000), (501 / 50000), (357 / 20000), (2799 / 100000), (2023 / 50000)] : List ℝ).getD j 0)
    (q := fun j => ([(4954 / 25), (1543 / 10), (493 / 5), (4289 / 100), (929 / 100), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n120 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (1221 / 2500)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (259 / 500)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (333 / 10000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (1221 / 1250)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (259 / 250)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (333 / 5000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (3663 / 2500)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (777 / 500)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (999 / 10000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (1221 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (259 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (333 / 2500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (1221 / 500)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (259 / 100)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (333 / 2000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (999 / 5000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

/-- Cell 7a, all angles. -/
theorem cell_7a {n : ℕ} {s : ℝ} (hn : (120 : ℝ) ≤ n) (hs : 0 < s) (hs' : n * s ≤ (9 / 20)) :
    OuterBound n (9 / 20) (5847 / 10000) (351 / 100) (4 / 5) s :=
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  side_7a hn hs hs')
    (by norm_num) fun _ h0 h1 h2 => grid_7a_5 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_7a_4 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_7a_3 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_7a_2 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_7a_1 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_7a_0 hn hs hs' h0 h1 h2

end BBKQProductMonotonicity
