import Conjectures.BBKQProductMonotonicity.OuterCombine
import Conjectures.BBKQProductMonotonicity.OuterData.Part1
import Conjectures.BBKQProductMonotonicity.OuterData.Part2
import Conjectures.BBKQProductMonotonicity.OuterData.Part3
import Conjectures.BBKQProductMonotonicity.OuterData.Part4
import Conjectures.BBKQProductMonotonicity.OuterData.Part5
import Conjectures.BBKQProductMonotonicity.OuterData.Part6

/-!
# The outer arc for all factors, data

The bounds for the factors `z i + B` are subtracted from the bounds of the cells.
-/

set_option linter.style.longLine false

namespace BBKQProductMonotonicity

open Real Finset

/-- Cell 1a. -/
theorem far_1a {A B : ℕ} {s : ℝ} (hA : (36 : ℝ) ≤ A) (hs : 0 < s)
    (hP : A * s ≤ (1 / 10)) (hw : (3 / 5) ≤ B * s) :
    Far A B (15349 / 200000) (351 / 100) (4 / 5) s := by
  have hA0 : (0 : ℝ) < A := by linarith
  refine far_of_cell (w0 := (3 / 5)) (E1 := (10000000 / 33201169)) (E3 := (1250000 / 45746641)) (m1 := 1) (m3 := 1)
    (by exact_mod_cast hA0) hs (by norm_num) (cell_1a hA hs hP) (by norm_num) hw
    (exp_neg_le_of_sum (Q := (33201169 / 10000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))
    (exp_neg_le_of_sum (Q := (45746641 / 1250000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))
    (meanExp_le_one (by positivity)) (meanExp_le_one (by positivity)) (by norm_num)

/-- Cell 1b. -/
theorem far_1b {A B : ℕ} {s : ℝ} (hA : (36 : ℝ) ≤ A) (hs : 0 < s)
    (hP : A * s ≤ (3 / 20)) (hp : (1 / 10) ≤ A * s) (hw : (3 / 5) ≤ B * s) :
    Far A B (76711 / 1000000) (351 / 100) (4 / 5) s := by
  have hA0 : (0 : ℝ) < A := by linarith
  refine far_of_cell (w0 := (3 / 5)) (E1 := (10000000 / 33201169)) (E3 := (1250000 / 45746641)) (m1 := (906347 / 1000000)) (m3 := (751981 / 1000000))
    (by exact_mod_cast hA0) hs (by norm_num) (cell_1b hA hs hP) (by norm_num) hw
    (exp_neg_le_of_sum (Q := (33201169 / 10000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))
    (exp_neg_le_of_sum (Q := (45746641 / 1250000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))
    (meanExp_le (p := (1 / 10)) (by norm_num) hp (le_trans (b := (2500000 / 3053507)) (by norm_num)
      (le_exp_neg_of_sum (Q := (3053507 / 2500000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))))
    (meanExp_le (p := (3 / 10)) (by norm_num) (by linarith) (le_trans (b := (10000000 / 18221189)) (by norm_num)
      (le_exp_neg_of_sum (Q := (18221189 / 10000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))))
    (by norm_num)

/-- Cell 2a. -/
theorem far_2a {A B : ℕ} {s : ℝ} (hA : (36 : ℝ) ≤ A) (hs : 0 < s)
    (hP : A * s ≤ (1 / 5)) (hp : (3 / 20) ≤ A * s) (hw : (3 / 5) ≤ B * s) :
    Far A B (28379 / 1000000) (351 / 100) (4 / 5) s := by
  have hA0 : (0 : ℝ) < A := by linarith
  refine far_of_cell (w0 := (3 / 5)) (E1 := (10000000 / 33201169)) (E3 := (1250000 / 45746641)) (m1 := (43197 / 50000)) (m3 := (82421 / 125000))
    (by exact_mod_cast hA0) hs (by norm_num) (cell_2a hA hs hP) (by norm_num) hw
    (exp_neg_le_of_sum (Q := (33201169 / 10000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))
    (exp_neg_le_of_sum (Q := (45746641 / 1250000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))
    (meanExp_le (p := (3 / 20)) (by norm_num) hp (le_trans (b := (10000000 / 13498589)) (by norm_num)
      (le_exp_neg_of_sum (Q := (13498589 / 10000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))))
    (meanExp_le (p := (9 / 20)) (by norm_num) (by linarith) (le_trans (b := (156250 / 384313)) (by norm_num)
      (le_exp_neg_of_sum (Q := (384313 / 156250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))))
    (by norm_num)

/-- Cell 2b. -/
theorem far_2b {A B : ℕ} {s : ℝ} (hA : (36 : ℝ) ≤ A) (hs : 0 < s)
    (hP : A * s ≤ (3 / 10)) (hp : (1 / 5) ≤ A * s) (hw : (4 / 5) ≤ B * s) :
    Far A B (28449 / 1000000) (351 / 100) (4 / 5) s := by
  have hA0 : (0 : ℝ) < A := by linarith
  refine far_of_cell (w0 := (4 / 5)) (E1 := (2500000 / 12382581)) (E3 := (156250 / 18977029)) (m1 := (4121 / 5000)) (m3 := (582339 / 1000000))
    (by exact_mod_cast hA0) hs (by norm_num) (cell_2b hA hs hP) (by norm_num) hw
    (exp_neg_le_of_sum (Q := (12382581 / 2500000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))
    (exp_neg_le_of_sum (Q := (18977029 / 156250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))
    (meanExp_le (p := (1 / 5)) (by norm_num) hp (le_trans (b := (10000000 / 14918247)) (by norm_num)
      (le_exp_neg_of_sum (Q := (14918247 / 10000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))))
    (meanExp_le (p := (3 / 5)) (by norm_num) (by linarith) (le_trans (b := (1000000 / 3320117)) (by norm_num)
      (le_exp_neg_of_sum (Q := (3320117 / 1000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))))
    (by norm_num)

/-- Cell 3. -/
theorem far_3 {A B : ℕ} {s : ℝ} (hA : (80 : ℝ) ≤ A) (hs : 0 < s)
    (hP : A * s ≤ (3 / 10)) (hp : (3 / 20) ≤ A * s) (hw : (3 / 5) ≤ B * s) :
    Far A B (91579 / 1000000) (351 / 100) (4 / 5) s := by
  have hA0 : (0 : ℝ) < A := by linarith
  refine far_of_cell (w0 := (3 / 5)) (E1 := (10000000 / 33201169)) (E3 := (1250000 / 45746641)) (m1 := (43197 / 50000)) (m3 := (82421 / 125000))
    (by exact_mod_cast hA0) hs (by norm_num) (cell_3 hA hs hP) (by norm_num) hw
    (exp_neg_le_of_sum (Q := (33201169 / 10000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))
    (exp_neg_le_of_sum (Q := (45746641 / 1250000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))
    (meanExp_le (p := (3 / 20)) (by norm_num) hp (le_trans (b := (10000000 / 13498589)) (by norm_num)
      (le_exp_neg_of_sum (Q := (13498589 / 10000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))))
    (meanExp_le (p := (9 / 20)) (by norm_num) (by linarith) (le_trans (b := (156250 / 384313)) (by norm_num)
      (le_exp_neg_of_sum (Q := (384313 / 156250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))))
    (by norm_num)

/-- Cell 4. -/
theorem far_4 {A B : ℕ} {s : ℝ} (hA : (36 : ℝ) ≤ A) (hs : 0 < s)
    (hP : A * s ≤ (3 / 5)) (hp : (3 / 10) ≤ A * s) (hw : (6 / 5) ≤ B * s) :
    Far A B (7099 / 250000) (351 / 100) (4 / 5) s := by
  have hA0 : (0 : ℝ) < A := by linarith
  refine far_of_cell (w0 := (6 / 5)) (E1 := (2000000 / 22046347)) (E3 := (5000000 / 6590661087)) (m1 := (751981 / 1000000)) (m3 := (463723 / 1000000))
    (by exact_mod_cast hA0) hs (by norm_num) (cell_4 hA hs hP) (by norm_num) hw
    (exp_neg_le_of_sum (Q := (22046347 / 2000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))
    (exp_neg_le_of_sum (Q := (6590661087 / 5000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))
    (meanExp_le (p := (3 / 10)) (by norm_num) hp (le_trans (b := (10000000 / 18221189)) (by norm_num)
      (le_exp_neg_of_sum (Q := (18221189 / 10000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))))
    (meanExp_le (p := (9 / 10)) (by norm_num) (by linarith) (le_trans (b := (400000 / 2419859)) (by norm_num)
      (le_exp_neg_of_sum (Q := (2419859 / 400000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))))
    (by norm_num)

/-- Cell 5a. -/
theorem far_5a {A B : ℕ} {s : ℝ} (hA : (48 : ℝ) ≤ A) (hs : 0 < s)
    (hP : A * s ≤ (7 / 10)) (hp : (3 / 5) ≤ A * s) (hw : (6 / 5) ≤ B * s) :
    Far A B (10643 / 500000) (351 / 100) (9 / 10) s := by
  have hA0 : (0 : ℝ) < A := by linarith
  refine far_of_cell (w0 := (6 / 5)) (E1 := (2000000 / 22046347)) (E3 := (5000000 / 6590661087)) (m1 := (582339 / 1000000)) (m3 := (67547 / 250000))
    (by exact_mod_cast hA0) hs (by norm_num) (cell_5a hA hs hP) (by norm_num) hw
    (exp_neg_le_of_sum (Q := (22046347 / 2000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))
    (exp_neg_le_of_sum (Q := (6590661087 / 5000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))
    (meanExp_le (p := (3 / 5)) (by norm_num) hp (le_trans (b := (1000000 / 3320117)) (by norm_num)
      (le_exp_neg_of_sum (Q := (3320117 / 1000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))))
    (meanExp_le (p := (9 / 5)) (by norm_num) (by linarith) (le_trans (b := (5000000 / 182991173)) (by norm_num)
      (le_exp_neg_of_sum (Q := (182991173 / 5000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))))
    (by norm_num)

/-- Cell 5b. -/
theorem far_5b {A B : ℕ} {s : ℝ} (hA : (56 : ℝ) ≤ A) (hs : 0 < s)
    (hP : A * s ≤ (4 / 5)) (hp : (7 / 10) ≤ A * s) (hw : (7 / 5) ≤ B * s) :
    Far A B (18307 / 1000000) (351 / 100) (21 / 20) s := by
  have hA0 : (0 : ℝ) < A := by linarith
  refine far_of_cell (w0 := (7 / 5)) (E1 := (10000000 / 164446211)) (E3 := (5000000 / 21177723063)) (m1 := (269073 / 500000)) (m3 := (5 / 21))
    (by exact_mod_cast hA0) hs (by norm_num) (cell_5b hA hs hP) (by norm_num) hw
    (exp_neg_le_of_sum (Q := (164446211 / 10000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))
    (exp_neg_le_of_sum (Q := (21177723063 / 5000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))
    (meanExp_le (p := (7 / 10)) (by norm_num) hp (le_trans (b := (1250 / 5069)) (by norm_num)
      (le_exp_neg_of_sum (Q := (5069 / 1250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))))
    (meanExp_le (p := (21 / 10)) (by norm_num) (by linarith) (le_trans (by norm_num) (exp_pos _).le))
    (by norm_num)

/-- Cell 5c. -/
theorem far_5c {A B : ℕ} {s : ℝ} (hA : (64 : ℝ) ≤ A) (hs : 0 < s)
    (hP : A * s ≤ 1) (hp : (4 / 5) ≤ A * s) (hw : (8 / 5) ≤ B * s) :
    Far A B (8011 / 500000) (351 / 100) (6 / 5) s := by
  have hA0 : (0 : ℝ) < A := by linarith
  refine far_of_cell (w0 := (8 / 5)) (E1 := (10000000 / 245323587)) (E3 := (5000000 / 65839980981)) (m1 := (99763 / 200000)) (m3 := (5 / 24))
    (by exact_mod_cast hA0) hs (by norm_num) (cell_5c hA hs hP) (by norm_num) hw
    (exp_neg_le_of_sum (Q := (245323587 / 10000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))
    (exp_neg_le_of_sum (Q := (65839980981 / 5000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))
    (meanExp_le (p := (4 / 5)) (by norm_num) hp (le_trans (b := (400000 / 1981213)) (by norm_num)
      (le_exp_neg_of_sum (Q := (1981213 / 400000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))))
    (meanExp_le (p := (12 / 5)) (by norm_num) (by linarith) (le_trans (by norm_num) (exp_pos _).le))
    (by norm_num)

/-- Cell 6a. -/
theorem far_6a {A B : ℕ} {s : ℝ} (hA : (80 : ℝ) ≤ A) (hs : 0 < s)
    (hP : A * s ≤ (9 / 20)) (hp : (3 / 10) ≤ A * s) (hw : (3 / 5) ≤ B * s) :
    Far A B (2557 / 200000) (351 / 100) (4 / 5) s := by
  have hA0 : (0 : ℝ) < A := by linarith
  refine far_of_cell (w0 := (3 / 5)) (E1 := (10000000 / 33201169)) (E3 := (1250000 / 45746641)) (m1 := (751981 / 1000000)) (m3 := (463723 / 1000000))
    (by exact_mod_cast hA0) hs (by norm_num) (cell_6a hA hs hP) (by norm_num) hw
    (exp_neg_le_of_sum (Q := (33201169 / 10000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))
    (exp_neg_le_of_sum (Q := (45746641 / 1250000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))
    (meanExp_le (p := (3 / 10)) (by norm_num) hp (le_trans (b := (10000000 / 18221189)) (by norm_num)
      (le_exp_neg_of_sum (Q := (18221189 / 10000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))))
    (meanExp_le (p := (9 / 10)) (by norm_num) (by linarith) (le_trans (b := (400000 / 2419859)) (by norm_num)
      (le_exp_neg_of_sum (Q := (2419859 / 400000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))))
    (by norm_num)

/-- Cell 6b. -/
theorem far_6b {A B : ℕ} {s : ℝ} (hA : (80 : ℝ) ≤ A) (hs : 0 < s)
    (hP : A * s ≤ (3 / 5)) (hp : (9 / 20) ≤ A * s) (hw : (9 / 10) ≤ B * s) :
    Far A B (6413 / 500000) (351 / 100) (4 / 5) s := by
  have hA0 : (0 : ℝ) < A := by linarith
  refine far_of_cell (w0 := (9 / 10)) (E1 := (5000000 / 30248237)) (E3 := (10000000 / 2210905241)) (m1 := (82421 / 125000)) (m3 := (8637 / 25000))
    (by exact_mod_cast hA0) hs (by norm_num) (cell_6b hA hs hP) (by norm_num) hw
    (exp_neg_le_of_sum (Q := (30248237 / 5000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))
    (exp_neg_le_of_sum (Q := (2210905241 / 10000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))
    (meanExp_le (p := (9 / 20)) (by norm_num) hp (le_trans (b := (156250 / 384313)) (by norm_num)
      (le_exp_neg_of_sum (Q := (384313 / 156250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))))
    (meanExp_le (p := (27 / 20)) (by norm_num) (by linarith) (le_trans (b := (5000000 / 74398659)) (by norm_num)
      (le_exp_neg_of_sum (Q := (74398659 / 5000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))))
    (by norm_num)

/-- Cell 6c. -/
theorem far_6c {A B : ℕ} {s : ℝ} (hA : (120 : ℝ) ≤ A) (hs : 0 < s)
    (hP : A * s ≤ (13 / 25)) (hp : (9 / 20) ≤ A * s) (hw : (3 / 5) ≤ B * s) :
    Far A B (8529 / 1000000) (351 / 100) (4 / 5) s := by
  have hA0 : (0 : ℝ) < A := by linarith
  refine far_of_cell (w0 := (3 / 5)) (E1 := (10000000 / 33201169)) (E3 := (1250000 / 45746641)) (m1 := (82421 / 125000)) (m3 := (8637 / 25000))
    (by exact_mod_cast hA0) hs (by norm_num) (cell_6c hA hs hP) (by norm_num) hw
    (exp_neg_le_of_sum (Q := (33201169 / 10000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))
    (exp_neg_le_of_sum (Q := (45746641 / 1250000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))
    (meanExp_le (p := (9 / 20)) (by norm_num) hp (le_trans (b := (156250 / 384313)) (by norm_num)
      (le_exp_neg_of_sum (Q := (384313 / 156250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))))
    (meanExp_le (p := (27 / 20)) (by norm_num) (by linarith) (le_trans (b := (5000000 / 74398659)) (by norm_num)
      (le_exp_neg_of_sum (Q := (74398659 / 5000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))))
    (by norm_num)

/-- Cell 6d. -/
theorem far_6d {A B : ℕ} {s : ℝ} (hA : (120 : ℝ) ≤ A) (hs : 0 < s)
    (hP : A * s ≤ (3 / 5)) (hp : (13 / 25) ≤ A * s) (hw : (3 / 5) ≤ B * s) :
    Far A B (1709 / 200000) (351 / 100) (4 / 5) s := by
  have hA0 : (0 : ℝ) < A := by linarith
  refine far_of_cell (w0 := (3 / 5)) (E1 := (10000000 / 33201169)) (E3 := (1250000 / 45746641)) (m1 := (621679 / 1000000)) (m3 := (7659 / 25000))
    (by exact_mod_cast hA0) hs (by norm_num) (cell_6d hA hs hP) (by norm_num) hw
    (exp_neg_le_of_sum (Q := (33201169 / 10000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))
    (exp_neg_le_of_sum (Q := (45746641 / 1250000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))
    (meanExp_le (p := (13 / 25)) (by norm_num) hp (le_trans (b := (10000000 / 28292171)) (by norm_num)
      (le_exp_neg_of_sum (Q := (28292171 / 10000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))))
    (meanExp_le (p := (39 / 25)) (by norm_num) (by linarith) (le_trans (b := (10000000 / 226463797)) (by norm_num)
      (le_exp_neg_of_sum (Q := (226463797 / 10000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))))
    (by norm_num)

/-- Cell 7a. -/
theorem far_7a {A B : ℕ} {s : ℝ} (hA : (120 : ℝ) ≤ A) (hs : 0 < s)
    (hP : A * s ≤ (9 / 20)) (hp : (3 / 10) ≤ A * s) (hw : (3 / 5) ≤ B * s) :
    Far A B (24417 / 200000) (351 / 100) (4 / 5) s := by
  have hA0 : (0 : ℝ) < A := by linarith
  refine far_of_cell (w0 := (3 / 5)) (E1 := (10000000 / 33201169)) (E3 := (1250000 / 45746641)) (m1 := (751981 / 1000000)) (m3 := (463723 / 1000000))
    (by exact_mod_cast hA0) hs (by norm_num) (cell_7a hA hs hP) (by norm_num) hw
    (exp_neg_le_of_sum (Q := (33201169 / 10000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))
    (exp_neg_le_of_sum (Q := (45746641 / 1250000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))
    (meanExp_le (p := (3 / 10)) (by norm_num) hp (le_trans (b := (10000000 / 18221189)) (by norm_num)
      (le_exp_neg_of_sum (Q := (18221189 / 10000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))))
    (meanExp_le (p := (9 / 10)) (by norm_num) (by linarith) (le_trans (b := (400000 / 2419859)) (by norm_num)
      (le_exp_neg_of_sum (Q := (2419859 / 400000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))))
    (by norm_num)

/-- Cell 7b. -/
theorem far_7b {A B : ℕ} {s : ℝ} (hA : (120 : ℝ) ≤ A) (hs : 0 < s)
    (hP : A * s ≤ (13 / 25)) (hp : (9 / 20) ≤ A * s) (hw : (3 / 5) ≤ B * s) :
    Far A B (122029 / 1000000) (351 / 100) (9 / 8) s := by
  have hA0 : (0 : ℝ) < A := by linarith
  refine far_of_cell (w0 := (3 / 5)) (E1 := (10000000 / 33201169)) (E3 := (1250000 / 45746641)) (m1 := (82421 / 125000)) (m3 := (8637 / 25000))
    (by exact_mod_cast hA0) hs (by norm_num) (cell_7b hA hs hP) (by norm_num) hw
    (exp_neg_le_of_sum (Q := (33201169 / 10000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))
    (exp_neg_le_of_sum (Q := (45746641 / 1250000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))
    (meanExp_le (p := (9 / 20)) (by norm_num) hp (le_trans (b := (156250 / 384313)) (by norm_num)
      (le_exp_neg_of_sum (Q := (384313 / 156250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))))
    (meanExp_le (p := (27 / 20)) (by norm_num) (by linarith) (le_trans (b := (5000000 / 74398659)) (by norm_num)
      (le_exp_neg_of_sum (Q := (74398659 / 5000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))))
    (by norm_num)

/-- Cell 7c. -/
theorem far_7c {A B : ℕ} {s : ℝ} (hA : (120 : ℝ) ≤ A) (hs : 0 < s)
    (hP : A * s ≤ (57 / 100)) (hp : (13 / 25) ≤ A * s) (hw : (3 / 5) ≤ B * s) :
    Far A B (24409 / 200000) (351 / 100) (13 / 10) s := by
  have hA0 : (0 : ℝ) < A := by linarith
  refine far_of_cell (w0 := (3 / 5)) (E1 := (10000000 / 33201169)) (E3 := (1250000 / 45746641)) (m1 := (621679 / 1000000)) (m3 := (7659 / 25000))
    (by exact_mod_cast hA0) hs (by norm_num) (cell_7c hA hs hP) (by norm_num) hw
    (exp_neg_le_of_sum (Q := (33201169 / 10000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))
    (exp_neg_le_of_sum (Q := (45746641 / 1250000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))
    (meanExp_le (p := (13 / 25)) (by norm_num) hp (le_trans (b := (10000000 / 28292171)) (by norm_num)
      (le_exp_neg_of_sum (Q := (28292171 / 10000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))))
    (meanExp_le (p := (39 / 25)) (by norm_num) (by linarith) (le_trans (b := (10000000 / 226463797)) (by norm_num)
      (le_exp_neg_of_sum (Q := (226463797 / 10000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))))
    (by norm_num)

/-- Cell 7d. -/
theorem far_7d {A B : ℕ} {s : ℝ} (hA : (120 : ℝ) ≤ A) (hs : 0 < s)
    (hP : A * s ≤ (3 / 5)) (hp : (57 / 100) ≤ A * s) (hw : (3 / 5) ≤ B * s) :
    Far A B (122011 / 1000000) (351 / 100) (57 / 40) s := by
  have hA0 : (0 : ℝ) < A := by linarith
  refine far_of_cell (w0 := (3 / 5)) (E1 := (10000000 / 33201169)) (E3 := (1250000 / 45746641)) (m1 := (11933 / 20000)) (m3 := (282833 / 1000000))
    (by exact_mod_cast hA0) hs (by norm_num) (cell_7d hA hs hP) (by norm_num) hw
    (exp_neg_le_of_sum (Q := (33201169 / 10000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))
    (exp_neg_le_of_sum (Q := (45746641 / 1250000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))
    (meanExp_le (p := (57 / 100)) (by norm_num) hp (le_trans (b := (2500000 / 7816921)) (by norm_num)
      (le_exp_neg_of_sum (Q := (7816921 / 2500000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))))
    (meanExp_le (p := (171 / 100)) (by norm_num) (by linarith) (le_trans (b := (10000000 / 305694151)) (by norm_num)
      (le_exp_neg_of_sum (Q := (305694151 / 10000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))))
    (by norm_num)

/-- Cell 8a. -/
theorem far_8a {A B : ℕ} {s : ℝ} (hA : (120 : ℝ) ≤ A) (hs : 0 < s)
    (hP : A * s ≤ (7 / 10)) (hp : (3 / 5) ≤ A * s) (hw : (3 / 5) ≤ B * s) :
    Far A B (4297 / 500000) (351 / 100) (9 / 10) s := by
  have hA0 : (0 : ℝ) < A := by linarith
  refine far_of_cell (w0 := (3 / 5)) (E1 := (10000000 / 33201169)) (E3 := (1250000 / 45746641)) (m1 := (582339 / 1000000)) (m3 := (67547 / 250000))
    (by exact_mod_cast hA0) hs (by norm_num) (cell_8a hA hs hP) (by norm_num) hw
    (exp_neg_le_of_sum (Q := (33201169 / 10000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))
    (exp_neg_le_of_sum (Q := (45746641 / 1250000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))
    (meanExp_le (p := (3 / 5)) (by norm_num) hp (le_trans (b := (1000000 / 3320117)) (by norm_num)
      (le_exp_neg_of_sum (Q := (3320117 / 1000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))))
    (meanExp_le (p := (9 / 5)) (by norm_num) (by linarith) (le_trans (b := (5000000 / 182991173)) (by norm_num)
      (le_exp_neg_of_sum (Q := (182991173 / 5000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))))
    (by norm_num)

/-- Cell 8b. -/
theorem far_8b {A B : ℕ} {s : ℝ} (hA : (120 : ℝ) ≤ A) (hs : 0 < s)
    (hP : A * s ≤ (4 / 5)) (hp : (7 / 10) ≤ A * s) (hw : (7 / 10) ≤ B * s) :
    Far A B (339 / 40000) (351 / 100) (21 / 20) s := by
  have hA0 : (0 : ℝ) < A := by linarith
  refine far_of_cell (w0 := (7 / 10)) (E1 := (10000000 / 40551999)) (E3 := (2500000 / 166694839)) (m1 := (269073 / 500000)) (m3 := (5 / 21))
    (by exact_mod_cast hA0) hs (by norm_num) (cell_8b hA hs hP) (by norm_num) hw
    (exp_neg_le_of_sum (Q := (40551999 / 10000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))
    (exp_neg_le_of_sum (Q := (166694839 / 2500000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))
    (meanExp_le (p := (7 / 10)) (by norm_num) hp (le_trans (b := (1250 / 5069)) (by norm_num)
      (le_exp_neg_of_sum (Q := (5069 / 1250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))))
    (meanExp_le (p := (21 / 10)) (by norm_num) (by linarith) (le_trans (by norm_num) (exp_pos _).le))
    (by norm_num)

/-- Cell 8c. -/
theorem far_8c {A B : ℕ} {s : ℝ} (hA : (120 : ℝ) ≤ A) (hs : 0 < s)
    (hP : A * s ≤ 1) (hp : (4 / 5) ≤ A * s) (hw : (4 / 5) ≤ B * s) :
    Far A B (4289 / 500000) (351 / 100) (6 / 5) s := by
  have hA0 : (0 : ℝ) < A := by linarith
  refine far_of_cell (w0 := (4 / 5)) (E1 := (2500000 / 12382581)) (E3 := (156250 / 18977029)) (m1 := (99763 / 200000)) (m3 := (5 / 24))
    (by exact_mod_cast hA0) hs (by norm_num) (cell_8c hA hs hP) (by norm_num) hw
    (exp_neg_le_of_sum (Q := (12382581 / 2500000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))
    (exp_neg_le_of_sum (Q := (18977029 / 156250)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))
    (meanExp_le (p := (4 / 5)) (by norm_num) hp (le_trans (b := (400000 / 1981213)) (by norm_num)
      (le_exp_neg_of_sum (Q := (1981213 / 400000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))))
    (meanExp_le (p := (12 / 5)) (by norm_num) (by linarith) (le_trans (by norm_num) (exp_pos _).le))
    (by norm_num)

end BBKQProductMonotonicity
