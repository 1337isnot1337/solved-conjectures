import Conjectures.BBKQProductMonotonicity.OuterData.Logs

/-!
# The outer arc, data part 2
-/

set_option linter.style.longLine false

namespace BBKQProductMonotonicity

open Real Finset

/-- Cell 2b: `n ≥ 36`, `n s ≤ 3/10`. -/
theorem side_2b {n : ℕ} {s : ℝ} (hn : (36 : ℝ) ≤ n) (hs : 0 < s) (hs' : n * s ≤ (3 / 10)) :
    OuterBound n (3 / 10) (3649 / 10000) (351 / 100) 6 s := by
  have hP := log_P3_10
  have hT := log_T6
  have h3 : -log (309 / 1000) ≤ (2349 / 2000) := by
    rw [neg_log_eq (show (309 / 1000) * (1000 / 309) = (1 : ℝ) by norm_num)]
    exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  have hm : ∀ v, 0.12 * (3 / 10) ≤ v → v ≤ 1.0417 * (3 / 10) → RightPiece 36 (3 / 10) (3649 / 10000) (351 / 100) v :=
    fun v => cell_mid (D := (463 / 625)) (V1 := (37371 / 100000)) (V2 := (28571 / 100000)) (V3 := (19443 / 100000))
      (by norm_num) log_n36 hP.1 hP.2 (by norm_num) (by norm_num) h3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fun θ => cell_left (d1 := (54517 / 100000)) (D := (463 / 625)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) log_n36 hP.1 hP.2
      (le_trans (by norm_num) hT.1) hT.2.1 hT.2.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hn hs hs',
    fun δ => cell_right (D := (463 / 625)) (V0 := (1197 / 10000)) (by norm_num) (by norm_num) (by norm_num) log_n36 hP.1 hP.2
      (by norm_num) (by norm_num) (by norm_num) hm ?_ (by norm_num) (by norm_num) (by norm_num) hn hs hs'⟩
  rw [log_mul_const (by norm_num) (by norm_num)]
  have h4 : 2.12 ≤ log (1 / 0.12) := le_log_of_sum (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  linarith only [h4, hP.1]

theorem grid_2b_0 {n : ℕ} {s θ : ℝ} (hn : (36 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (3 / 10)) (hθ0 : 0 < θ) (hθ : (4 / 5) ≤ n * θ) (hθ' : n * θ ≤ 2) :
    (3649 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 31) (n0 := 36) (x := (1 / 4)) (d := (12077 / 20000)) (k3 := (1733 / 1250)) (k4 := (5183 / 2500))
    (mm := fun j => ([(99 / 500), (389 / 1000), (141 / 250), (717 / 1000)] : List ℝ).getD j 0)
    (S := fun j => ([(1409 / 250000), (2267 / 100000), (103 / 2000), (9277 / 100000)] : List ℝ).getD j 0)
    (q := fun j => ([(139 / 20), (667 / 100), (617 / 100), (277 / 50)] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n36 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (1 / 5)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (1 / 2)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (3 / 40)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (2 / 5)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := 1) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (3 / 20)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (3 / 5)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (3 / 2)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (9 / 40)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (4 / 5)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := 2) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (3 / 10)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_2b_1 {n : ℕ} {s θ : ℝ} (hn : (36 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (3 / 10)) (hθ0 : 0 < θ) (hθ : 2 ≤ n * θ) (hθ' : n * θ ≤ (16 / 5)) :
    (3649 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 38) (n0 := 36) (x := (49 / 200)) (d := (15977 / 20000)) (k3 := (4641 / 2500)) (k4 := (9333 / 2500))
    (mm := fun j => ([(47 / 100), (83 / 100), (88 / 125), 0] : List ℝ).getD j 0)
    (S := fun j => ([(1353 / 250000), (2177 / 100000), (2471 / 50000), (8899 / 100000)] : List ℝ).getD j 0)
    (q := fun j => ([(4081 / 100), (791 / 25), (501 / 50), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n36 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (49 / 100)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (98 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (147 / 2000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (49 / 50)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (196 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (147 / 1000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (147 / 100)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (294 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (441 / 2000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (147 / 500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_2b_2 {n : ℕ} {s θ : ℝ} (hn : (36 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (3 / 10)) (hθ0 : 0 < θ) (hθ : (16 / 5) ≤ n * θ) (hθ' : n * θ ≤ (22 / 5)) :
    (3649 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 47) (n0 := 36) (x := (89 / 500)) (d := (13617 / 20000)) (k3 := (5437 / 2500)) (k4 := (23167 / 5000))
    (mm := fun j => ([(539 / 1000), (227 / 250), (353 / 500), 0] : List ℝ).getD j 0)
    (S := fun j => ([(571 / 200000), (229 / 20000), (2589 / 100000), (4633 / 100000)] : List ℝ).getD j 0)
    (q := fun j => ([(407 / 4), 72, (77 / 4), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n36 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (356 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (979 / 1250)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (267 / 5000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (712 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (979 / 625)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (267 / 2500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (1068 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (2937 / 1250)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (801 / 5000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (267 / 1250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_2b_3 {n : ℕ} {s θ : ℝ} (hn : (36 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (3 / 10)) (hθ0 : 0 < θ) (hθ : (22 / 5) ≤ n * θ) (hθ' : n * θ ≤ (28 / 5)) :
    (3649 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 54) (n0 := 36) (x := (7 / 50)) (d := (5801 / 10000)) (k3 := (302 / 125)) (k4 := (6557 / 1250))
    (mm := fun j => ([(577 / 1000), (943 / 1000), (88 / 125), 0] : List ℝ).getD j 0)
    (S := fun j => ([(883 / 500000), (7073 / 1000000), (1597 / 100000), (57 / 2000)] : List ℝ).getD j 0)
    (q := fun j => ([(4713 / 25), (3143 / 25), (3103 / 100), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n36 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (77 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (98 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (21 / 500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (154 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (196 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (21 / 250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (231 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (294 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (63 / 500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (21 / 125)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_2b_4 {n : ℕ} {s θ : ℝ} (hn : (36 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (3 / 10)) (hθ0 : 0 < θ) (hθ : (28 / 5) ≤ n * θ) (hθ' : n * θ ≤ 6) :
    (3649 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 57) (n0 := 36) (x := (13 / 100)) (d := (11227 / 20000)) (k3 := (497 / 200)) (k4 := (56783 / 10000))
    (mm := fun j => ([(133 / 200), (993 / 1000), (89 / 125), 0] : List ℝ).getD j 0)
    (S := fun j => ([(761 / 500000), (6097 / 1000000), (43 / 3125), (1227 / 50000)] : List ℝ).getD j 0)
    (q := fun j => ([(5811 / 20), (4043 / 25), (921 / 25), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n36 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (91 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (39 / 50)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (39 / 1000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (182 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (39 / 25)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (39 / 500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (273 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (117 / 50)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (117 / 1000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (39 / 250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

/-- Cell 2b, all angles. -/
theorem cell_2b {n : ℕ} {s : ℝ} (hn : (36 : ℝ) ≤ n) (hs : 0 < s) (hs' : n * s ≤ (3 / 10)) :
    OuterBound n (3 / 10) (3649 / 10000) (351 / 100) (4 / 5) s :=
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  side_2b hn hs hs')
    (by norm_num) fun _ h0 h1 h2 => grid_2b_4 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_2b_3 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_2b_2 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_2b_1 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_2b_0 hn hs hs' h0 h1 h2

/-- Cell 3: `n ≥ 80`, `n s ≤ 3/10`. -/
theorem side_3 {n : ℕ} {s : ℝ} (hn : (80 : ℝ) ≤ n) (hs : 0 < s) (hs' : n * s ≤ (3 / 10)) :
    OuterBound n (3 / 10) (6257 / 10000) (351 / 100) 7 s := by
  have hP := log_P3_10
  have hT := log_T7
  have h3 : -log (309 / 1000) ≤ (2349 / 2000) := by
    rw [neg_log_eq (show (309 / 1000) * (1000 / 309) = (1 : ℝ) by norm_num)]
    exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  have hm : ∀ v, 0.12 * (3 / 10) ≤ v → v ≤ 1.0417 * (3 / 10) → RightPiece 80 (3 / 10) (6257 / 10000) (351 / 100) v :=
    fun v => cell_mid (D := (12 / 25)) (V1 := (37371 / 100000)) (V2 := (28571 / 100000)) (V3 := (19443 / 100000))
      (by norm_num) log_n80 hP.1 hP.2 (by norm_num) (by norm_num) h3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fun θ => cell_left (d1 := (15341 / 50000)) (D := (12 / 25)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) log_n80 hP.1 hP.2
      (le_trans (by norm_num) hT.1) hT.2.1 hT.2.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hn hs hs',
    fun δ => cell_right (D := (12 / 25)) (V0 := (1197 / 10000)) (by norm_num) (by norm_num) (by norm_num) log_n80 hP.1 hP.2
      (by norm_num) (by norm_num) (by norm_num) hm ?_ (by norm_num) (by norm_num) (by norm_num) hn hs hs'⟩
  rw [log_mul_const (by norm_num) (by norm_num)]
  have h4 : 2.12 ≤ log (1 / 0.12) := le_log_of_sum (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  linarith only [h4, hP.1]

theorem grid_3_0 {n : ℕ} {s θ : ℝ} (hn : (80 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (3 / 10)) (hθ0 : 0 < θ) (hθ : (4 / 5) ≤ n * θ) (hθ' : n * θ ≤ 2) :
    (6257 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 31) (n0 := 80) (x := (1 / 4)) (d := (6861 / 20000)) (k3 := (1733 / 1250)) (k4 := (5183 / 2500))
    (mm := fun j => ([(99 / 500), (389 / 1000), (141 / 250), (717 / 1000)] : List ℝ).getD j 0)
    (S := fun j => ([(1409 / 250000), (2267 / 100000), (103 / 2000), (9277 / 100000)] : List ℝ).getD j 0)
    (q := fun j => ([(139 / 20), (667 / 100), (617 / 100), (277 / 50)] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n80 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (1 / 5)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (1 / 2)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (3 / 40)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (2 / 5)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := 1) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (3 / 20)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (3 / 5)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (3 / 2)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (9 / 40)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (4 / 5)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := 2) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (3 / 10)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_3_1 {n : ℕ} {s θ : ℝ} (hn : (80 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (3 / 10)) (hθ0 : 0 < θ) (hθ : 2 ≤ n * θ) (hθ' : n * θ ≤ (16 / 5)) :
    (6257 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 38) (n0 := 80) (x := (49 / 200)) (d := (10761 / 20000)) (k3 := (4641 / 2500)) (k4 := (9333 / 2500))
    (mm := fun j => ([(47 / 100), (83 / 100), (88 / 125), 0] : List ℝ).getD j 0)
    (S := fun j => ([(1353 / 250000), (2177 / 100000), (2471 / 50000), (8899 / 100000)] : List ℝ).getD j 0)
    (q := fun j => ([(4081 / 100), (791 / 25), (501 / 50), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n80 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (49 / 100)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (98 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (147 / 2000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (49 / 50)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (196 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (147 / 1000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (147 / 100)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (294 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (441 / 2000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (147 / 500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_3_2 {n : ℕ} {s θ : ℝ} (hn : (80 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (3 / 10)) (hθ0 : 0 < θ) (hθ : (16 / 5) ≤ n * θ) (hθ' : n * θ ≤ (22 / 5)) :
    (6257 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 47) (n0 := 80) (x := (89 / 500)) (d := (8401 / 20000)) (k3 := (5437 / 2500)) (k4 := (23167 / 5000))
    (mm := fun j => ([(539 / 1000), (227 / 250), (353 / 500), 0] : List ℝ).getD j 0)
    (S := fun j => ([(571 / 200000), (229 / 20000), (2589 / 100000), (4633 / 100000)] : List ℝ).getD j 0)
    (q := fun j => ([(407 / 4), 72, (77 / 4), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n80 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (356 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (979 / 1250)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (267 / 5000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (712 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (979 / 625)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (267 / 2500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (1068 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (2937 / 1250)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (801 / 5000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (267 / 1250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_3_3 {n : ℕ} {s θ : ℝ} (hn : (80 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (3 / 10)) (hθ0 : 0 < θ) (hθ : (22 / 5) ≤ n * θ) (hθ' : n * θ ≤ (28 / 5)) :
    (6257 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 54) (n0 := 80) (x := (7 / 50)) (d := (3193 / 10000)) (k3 := (302 / 125)) (k4 := (6557 / 1250))
    (mm := fun j => ([(577 / 1000), (943 / 1000), (88 / 125), 0] : List ℝ).getD j 0)
    (S := fun j => ([(883 / 500000), (7073 / 1000000), (1597 / 100000), (57 / 2000)] : List ℝ).getD j 0)
    (q := fun j => ([(4713 / 25), (3143 / 25), (3103 / 100), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n80 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (77 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (98 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (21 / 500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (154 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (196 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (21 / 250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (231 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (294 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (63 / 500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (21 / 125)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_3_4 {n : ℕ} {s θ : ℝ} (hn : (80 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (3 / 10)) (hθ0 : 0 < θ) (hθ : (28 / 5) ≤ n * θ) (hθ' : n * θ ≤ (34 / 5)) :
    (6257 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 6) (N := 97) (n0 := 80) (x := (19 / 250)) (d := (1479 / 5000)) (k3 := (26101 / 10000)) (k4 := (57943 / 10000))
    (mm := fun j => ([(103 / 250), (94 / 125), (957 / 1000), (877 / 1000), (103 / 200), 0] : List ℝ).getD j 0)
    (S := fun j => ([(13 / 25000), (2081 / 1000000), (2343 / 500000), (8341 / 1000000), (653 / 50000), (471 / 25000)] : List ℝ).getD j 0)
    (q := fun j => ([(32643 / 100), (13587 / 50), (4886 / 25), (9221 / 100), (203 / 10), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n80 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (266 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (323 / 625)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (57 / 2500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (532 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (646 / 625)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (57 / 1250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (798 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (969 / 625)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (171 / 2500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (1064 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (1292 / 625)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (57 / 625)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (266 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (323 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (57 / 500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (171 / 1250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem grid_3_5 {n : ℕ} {s θ : ℝ} (hn : (80 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (3 / 10)) (hθ0 : 0 < θ) (hθ : (34 / 5) ≤ n * θ) (hθ' : n * θ ≤ 7) :
    (6257 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 6) (N := 100) (n0 := 80) (x := (37 / 500)) (d := (2993 / 10000)) (k3 := (26391 / 10000)) (k4 := (493 / 80))
    (mm := fun j => ([(241 / 500), (211 / 250), (499 / 500), (7 / 8), (51 / 100), 0] : List ℝ).getD j 0)
    (S := fun j => ([(493 / 1000000), (1973 / 1000000), (4443 / 1000000), (7907 / 1000000), (619 / 50000), (357 / 20000)] : List ℝ).getD j 0)
    (q := fun j => ([(11781 / 25), (9026 / 25), (22417 / 100), (4841 / 50), 21, 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n80 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (629 / 1250)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (259 / 500)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (111 / 5000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (629 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (259 / 250)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (111 / 2500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (1887 / 1250)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (777 / 500)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (333 / 5000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (1258 / 625)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (259 / 125)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (111 / 1250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (629 / 250)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (259 / 100)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (111 / 1000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (333 / 2500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

/-- Cell 3, all angles. -/
theorem cell_3 {n : ℕ} {s : ℝ} (hn : (80 : ℝ) ≤ n) (hs : 0 < s) (hs' : n * s ≤ (3 / 10)) :
    OuterBound n (3 / 10) (6257 / 10000) (351 / 100) (4 / 5) s :=
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  side_3 hn hs hs')
    (by norm_num) fun _ h0 h1 h2 => grid_3_5 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_3_4 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_3_3 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_3_2 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_3_1 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_3_0 hn hs hs' h0 h1 h2

/-- Cell 4: `n ≥ 36`, `n s ≤ 3/5`. -/
theorem side_4 {n : ℕ} {s : ℝ} (hn : (36 : ℝ) ≤ n) (hs : 0 < s) (hs' : n * s ≤ (3 / 5)) :
    OuterBound n (3 / 5) (1651 / 10000) (351 / 100) 6 s := by
  have hP := log_P3_5
  have hT := log_T6
  have h3 : -log (57 / 125) ≤ (7853 / 10000) := by
    rw [neg_log_eq (show (57 / 125) * (125 / 57) = (1 : ℝ) by norm_num)]
    exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  have hm : ∀ v, 0.12 * (3 / 5) ≤ v → v ≤ 1.0417 * (3 / 5) → RightPiece 36 (3 / 5) (1651 / 10000) (351 / 100) v :=
    fun v => cell_mid (D := (60529 / 100000)) (V1 := (252 / 625)) (V2 := (37023 / 100000)) (V3 := (7143 / 25000))
      (by norm_num) log_n36 hP.1 hP.2 (by norm_num) (by norm_num) h3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fun θ => cell_left (d1 := (8771 / 20000)) (D := (60529 / 100000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) log_n36 hP.1 hP.2
      (le_trans (by norm_num) hT.1) hT.2.1 hT.2.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hn hs hs',
    fun δ => cell_right (D := (60529 / 100000)) (V0 := (9479 / 50000)) (by norm_num) (by norm_num) (by norm_num) log_n36 hP.1 hP.2
      (by norm_num) (by norm_num) (by norm_num) hm ?_ (by norm_num) (by norm_num) (by norm_num) hn hs hs'⟩
  rw [log_mul_const (by norm_num) (by norm_num)]
  have h4 : 2.12 ≤ log (1 / 0.12) := le_log_of_sum (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  linarith only [h4, hP.1]

theorem grid_4_0 {n : ℕ} {s θ : ℝ} (hn : (36 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (3 / 5)) (hθ0 : 0 < θ) (hθ : (4 / 5) ≤ n * θ) (hθ' : n * θ ≤ 2) :
    (1651 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 14) (n0 := 36) (x := (1 / 4)) (d := (681 / 2500)) (k3 := (1733 / 2500)) (k4 := (10007 / 10000))
    (mm := fun j => ([(99 / 500), (389 / 1000), (141 / 250), (717 / 1000)] : List ℝ).getD j 0)
    (S := fun j => ([(2267 / 100000), (9277 / 100000), (217 / 1000), (2037 / 5000)] : List ℝ).getD j 0)
    (q := fun j => ([(43 / 25), (163 / 100), (73 / 50), (63 / 50)] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n36 ?_ ?_ (by norm_num) (by norm_num)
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

theorem grid_4_1 {n : ℕ} {s θ : ℝ} (hn : (36 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (3 / 5)) (hθ0 : 0 < θ) (hθ : 2 ≤ n * θ) (hθ' : n * θ ≤ (16 / 5)) :
    (1651 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 23) (n0 := 36) (x := (49 / 200)) (d := (21571 / 40000)) (k3 := (727 / 625)) (k4 := (12053 / 5000))
    (mm := fun j => ([(47 / 100), (83 / 100), (88 / 125), 0] : List ℝ).getD j 0)
    (S := fun j => ([(2177 / 100000), (8899 / 100000), (1039 / 5000), (3893 / 10000)] : List ℝ).getD j 0)
    (q := fun j => ([(507 / 50), (387 / 50), (119 / 50), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n36 ?_ ?_ (by norm_num) (by norm_num)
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

theorem grid_4_2 {n : ℕ} {s θ : ℝ} (hn : (36 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (3 / 5)) (hθ0 : 0 < θ) (hθ : (16 / 5) ≤ n * θ) (hθ' : n * θ ≤ (22 / 5)) :
    (1651 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 31) (n0 := 36) (x := (89 / 500)) (d := (10493 / 20000)) (k3 := (14817 / 10000)) (k4 := (32723 / 10000))
    (mm := fun j => ([(539 / 1000), (227 / 250), (353 / 500), 0] : List ℝ).getD j 0)
    (S := fun j => ([(229 / 20000), (4633 / 100000), (1063 / 10000), (971 / 5000)] : List ℝ).getD j 0)
    (q := fun j => ([(2537 / 100), (1779 / 100), (117 / 25), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n36 ?_ ?_ (by norm_num) (by norm_num)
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

theorem grid_4_3 {n : ℕ} {s θ : ℝ} (hn : (36 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (3 / 5)) (hθ0 : 0 < θ) (hθ : (22 / 5) ≤ n * θ) (hθ' : n * θ ≤ (28 / 5)) :
    (1651 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 37) (n0 := 36) (x := (7 / 50)) (d := (603 / 1250)) (k3 := (4307 / 2500)) (k4 := (38737 / 10000))
    (mm := fun j => ([(577 / 1000), (943 / 1000), (88 / 125), 0] : List ℝ).getD j 0)
    (S := fun j => ([(7073 / 1000000), (57 / 2000), (811 / 12500), (1173 / 10000)] : List ℝ).getD j 0)
    (q := fun j => ([(4707 / 100), (156 / 5), (763 / 100), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n36 ?_ ?_ (by norm_num) (by norm_num)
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

theorem grid_4_4 {n : ℕ} {s θ : ℝ} (hn : (36 : ℝ) ≤ n) (hs : 0 < s)
    (hs' : n * s ≤ (3 / 5)) (hθ0 : 0 < θ) (hθ : (28 / 5) ≤ n * θ) (hθ' : n * θ ≤ 6) :
    (1651 / 10000) * n + 1 / 2 * log n + (351 / 100) + 2 * log (0.6 * θ / s) ≤ ∑ i ∈ range n, ell s θ (zz i) := by
  refine cell_grid (m := 4) (N := 41) (n0 := 36) (x := (13 / 100)) (d := (10023 / 20000)) (k3 := (8959 / 5000)) (k4 := (10747 / 2500))
    (mm := fun j => ([(133 / 200), (993 / 1000), (89 / 125), 0] : List ℝ).getD j 0)
    (S := fun j => ([(6097 / 1000000), (1227 / 50000), (5577 / 100000), (503 / 5000)] : List ℝ).getD j 0)
    (q := fun j => ([(7253 / 100), (2009 / 50), (227 / 25), 0] : List ℝ).getD j 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_ log_n36 ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) hn hs hs' hθ0 hθ hθ'
  · intro j hj
    rw [mem_range] at hj
    interval_cases j
    · exact ⟨by norm_num, le_sin_of (x := (91 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (39 / 50)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (39 / 500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (182 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (39 / 25)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (39 / 250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, le_sin_of (x := (273 / 125)) (by norm_num) (by norm_num) (by norm_num),
        le_sin_of (x := (117 / 50)) (by norm_num) (by norm_num) (by norm_num),
        sinh_sq_of (x := (117 / 500)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
    · exact ⟨by norm_num, sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sin_nonneg_of_nonneg_of_le_pi (by norm_num) (le_trans (by norm_num) pi_gt_d4.le),
        sinh_sq_of (x := (39 / 125)) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        by norm_num, by norm_num⟩
  · norm_num [prod_range_succ]
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  · exact log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

/-- Cell 4, all angles. -/
theorem cell_4 {n : ℕ} {s : ℝ} (hn : (36 : ℝ) ≤ n) (hs : 0 < s) (hs' : n * s ≤ (3 / 5)) :
    OuterBound n (3 / 5) (1651 / 10000) (351 / 100) (4 / 5) s :=
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  OuterBound.extend (
  side_4 hn hs hs')
    (by norm_num) fun _ h0 h1 h2 => grid_4_4 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_4_3 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_4_2 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_4_1 hn hs hs' h0 h1 h2)
    (by norm_num) fun _ h0 h1 h2 => grid_4_0 hn hs hs' h0 h1 h2

end BBKQProductMonotonicity
