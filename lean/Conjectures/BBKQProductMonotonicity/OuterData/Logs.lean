import Conjectures.BBKQProductMonotonicity.OuterCell

/-!
# Bounds for logarithms used by the outer arc
-/

set_option linter.style.longLine false

namespace BBKQProductMonotonicity

open Real Finset

theorem log_n36 : log 36 ≤ (8959 / 2500) :=
  log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem log_P1_10 : (921 / 400) ≤ -log (1 / 10) ∧ -log (1 / 10) ≤ (11513 / 5000) := by
  rw [neg_log_eq (show (1 / 10) * 10 = (1 : ℝ) by norm_num)]
  exact ⟨le_log_of_sum (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]),
    log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])⟩

theorem log_T6 : (1553 / 625) ≤ log (2 * 6) ∧ log (2 * 6) ≤ (497 / 200) ∧ log (0.6 * 6) ≤ (1281 / 1000) := by
  refine ⟨le_log_of_sum (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]),
    log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]),
    log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])⟩

theorem log_P3_20 : (18971 / 10000) ≤ -log (3 / 20) ∧ -log (3 / 20) ≤ (4743 / 2500) := by
  rw [neg_log_eq (show (3 / 20) * (20 / 3) = (1 : ℝ) by norm_num)]
  exact ⟨le_log_of_sum (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]),
    log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])⟩

theorem log_P1_5 : (8047 / 5000) ≤ -log (1 / 5) ∧ -log (1 / 5) ≤ (3219 / 2000) := by
  rw [neg_log_eq (show (1 / 5) * 5 = (1 : ℝ) by norm_num)]
  exact ⟨le_log_of_sum (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]),
    log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])⟩

theorem log_P3_10 : (12039 / 10000) ≤ -log (3 / 10) ∧ -log (3 / 10) ≤ (301 / 250) := by
  rw [neg_log_eq (show (3 / 10) * (10 / 3) = (1 : ℝ) by norm_num)]
  exact ⟨le_log_of_sum (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]),
    log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])⟩

theorem log_n80 : log 80 ≤ (43831 / 10000) :=
  log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem log_T7 : (2639 / 1000) ≤ log (2 * 7) ∧ log (2 * 7) ≤ (26391 / 10000) ∧ log (0.6 * 7) ≤ (14351 / 10000) := by
  refine ⟨le_log_of_sum (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]),
    log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]),
    log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])⟩

theorem log_P3_5 : (1277 / 2500) ≤ -log (3 / 5) ∧ -log (3 / 5) ≤ (5109 / 10000) := by
  rw [neg_log_eq (show (3 / 5) * (5 / 3) = (1 : ℝ) by norm_num)]
  exact ⟨le_log_of_sum (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]),
    log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])⟩

theorem log_n48 : log 48 ≤ (38713 / 10000) :=
  log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem log_P7_10 : (1783 / 5000) ≤ -log (7 / 10) ∧ -log (7 / 10) ≤ (3567 / 10000) := by
  rw [neg_log_eq (show (7 / 10) * (10 / 7) = (1 : ℝ) by norm_num)]
  exact ⟨le_log_of_sum (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]),
    log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])⟩

theorem log_n56 : log 56 ≤ (5033 / 1250) :=
  log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem log_P4_5 : (2231 / 10000) ≤ -log (4 / 5) ∧ -log (4 / 5) ≤ (279 / 1250) := by
  rw [neg_log_eq (show (4 / 5) * (5 / 4) = (1 : ℝ) by norm_num)]
  exact ⟨le_log_of_sum (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]),
    log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])⟩

theorem log_n64 : log 64 ≤ (41599 / 10000) :=
  log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem log_P1_1 : 0 ≤ -log (1 : ℝ) ∧ -log (1 : ℝ) ≤ 0 := by simp

theorem log_P9_20 : (499 / 625) ≤ -log (9 / 20) ∧ -log (9 / 20) ≤ (3993 / 5000) := by
  rw [neg_log_eq (show (9 / 20) * (20 / 9) = (1 : ℝ) by norm_num)]
  exact ⟨le_log_of_sum (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]),
    log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])⟩

theorem log_n120 : log 120 ≤ (23943 / 5000) :=
  log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])

theorem log_P13_25 : (6539 / 10000) ≤ -log (13 / 25) ∧ -log (13 / 25) ≤ (327 / 500) := by
  rw [neg_log_eq (show (13 / 25) * (25 / 13) = (1 : ℝ) by norm_num)]
  exact ⟨le_log_of_sum (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]),
    log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])⟩

theorem log_P57_100 : (5621 / 10000) ≤ -log (57 / 100) ∧ -log (57 / 100) ≤ (2811 / 5000) := by
  rw [neg_log_eq (show (57 / 100) * (100 / 57) = (1 : ℝ) by norm_num)]
  exact ⟨le_log_of_sum (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]),
    log_le_of_sum (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])⟩

end BBKQProductMonotonicity
