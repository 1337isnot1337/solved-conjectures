import Conjectures.BBKQProductMonotonicity.LocalDamping
import Conjectures.BBKQProductMonotonicity.RestIntegral

/-!
# The horizontal segment

For `σ < 0.6 / B` the line `σ` is joined to the line `0.6 / B` at the height `1.5 / B`.
-/

namespace BBKQProductMonotonicity

open Real Finset

theorem exp_segment : exp (2 * 0.33) ≤ 1.9349 := by
  have := exp_bound' (x := 2 * 0.33) (by norm_num) (by norm_num) (n := 6) (by norm_num)
  norm_num [sum_range_succ, Nat.factorial] at this ⊢
  linarith

theorem segment_cell {v r m S0 S1 : ℝ} (hv : 0 < v) (hm : 0 ≤ m)
    (h1 : m ≤ v * 2.5 - (v * 2.5) ^ 3 / 6 + (v * 2.5) ^ 5 / 120 - (v * 2.5) ^ 7 / 5040)
    (h2 : sinh v ^ 2 ≤ S1) (hS0 : 0 < S0) (h3 : S0 ≤ sinh r ^ 2)
    (h : 1.9349 * (1 + 1 / S0) ≤ 1 + m ^ 2 / S1) : 0.33 ≤ ell 1 2.5 v - ell 1 2.5 r := by
  refine ell_sub_of (X := m ^ 2 / S1) (Y := 1 / S0) ?_ (quot_le_one_div hS0 h3) ?_
  · rw [mul_one]
    have hS := sinh_pos_iff.2 hv
    exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hm (h1.trans (seven_le_sin (by positivity))) 2)
      (by positivity) h2
  · refine le_trans (mul_le_mul_of_nonneg_right exp_segment (by positivity)) h

/-- One factor on the segment. -/
theorem segment_factor {y : ℝ} (hy : 0 < y) (hy' : y ≤ 1.042) :
    0.33 ≤ ell 1 2.5 (0.6 * y) - ell 1 2.5 (0.6 * (y + 1)) := by
  have hmono : ∀ a b : ℝ, 0 ≤ a → a ≤ y → y ≤ b → b ≤ 1.042 →
      0.33 ≤ ell 1 2.5 (0.6 * b) - ell 1 2.5 (0.6 * (a + 1)) →
      0.33 ≤ ell 1 2.5 (0.6 * y) - ell 1 2.5 (0.6 * (y + 1)) := by
    intro a b ha h1 h2 h3 h4
    have hπ := pi_gt_d2
    have h5 := ell_anti (σ := 1) (θ := 2.5) (z := 0.6 * y) (w := 0.6 * b) one_pos (by norm_num)
      (by positivity) (by linarith) (by linarith)
    have h6 := ell_anti (σ := 1) (θ := 2.5) (z := 0.6 * (a + 1)) (w := 0.6 * (y + 1)) one_pos
      (by norm_num) (by positivity) (by linarith) (by linarith)
    linarith
  rcases le_total y 0.15 with h | h
  · refine hmono 0 0.15 le_rfl hy.le h (by norm_num) ?_
    exact segment_cell (m := 0.2231) (S1 := 0.00813) (S0 := 0.4053) (by norm_num) (by norm_num)
      (by norm_num) (sinh_sq_bounds (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
      (le_sinh_sq_of (by norm_num) (by norm_num)) (by norm_num)
  rcases le_total y 0.3 with h' | h'
  · refine hmono 0.15 0.3 (by norm_num) h h' (by norm_num) ?_
    exact segment_cell (m := 0.4349) (S1 := 0.03276) (S0 := 0.5565) (by norm_num) (by norm_num)
      (by norm_num) (sinh_sq_bounds (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
      (le_sinh_sq_of (by norm_num) (by norm_num)) (by norm_num)
  rcases le_total y 0.55 with h | h
  · refine hmono 0.3 0.55 (by norm_num) h' h (by norm_num) ?_
    exact segment_cell (m := 0.7345) (S1 := 0.11296) (S0 := 0.742) (by norm_num) (by norm_num)
      (by norm_num) (sinh_sq_bounds (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
      (le_sinh_sq_of (by norm_num) (by norm_num)) (by norm_num)
  rcases le_total y 0.8 with h' | h'
  · refine hmono 0.55 0.8 (by norm_num) h h' (by norm_num) ?_
    exact segment_cell (m := 0.9319) (S1 := 0.24871) (S0 := 1.144) (by norm_num) (by norm_num)
      (by norm_num) (sinh_sq_bounds (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
      (le_sinh_sq_of (by norm_num) (by norm_num)) (by norm_num)
  · refine hmono 0.8 1.042 (by norm_num) h' hy' le_rfl ?_
    exact segment_cell (m := 0.9997) (S1 := 0.4447) (S0 := 1.69) (by norm_num) (by norm_num)
      (by norm_num) (sinh_sq_bounds (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
      (le_sinh_sq_of (by norm_num) (by norm_num)) (by norm_num)

theorem zz_le {A i : ℕ} (hA : 36 ≤ A) (hi : i ∈ range A) : zz i ≤ 1.0417 * A := by
  have h1 : (i : ℝ) + 1 ≤ A := by exact_mod_cast mem_range.1 hi
  have h2 : (36 : ℝ) ≤ A := by exact_mod_cast hA
  rw [zz]
  linarith

/-- The damping on the segment. -/
theorem segment_gain {A B : ℕ} (hA : 36 ≤ A) (hAB : A ≤ B) {x : ℝ} (hx : 0 < x)
    (hx' : x ≤ 0.6 / B) : 0.33 * A ≤ gain A B x (1.5 / B) := by
  have hA' : (36 : ℝ) ≤ A := by exact_mod_cast hA
  have hAB' : (A : ℝ) ≤ B := by exact_mod_cast hAB
  have hB0 : (0 : ℝ) < B := by linarith
  have h1 : ∀ i ∈ range A, (0.33 : ℝ) ≤ ell x (1.5 / B) (zz i) - ell x (1.5 / B) (zz i + B) := by
    intro i hi
    have hz := zz_pos i
    have hzB : zz i / B ≤ 1.042 := by
      rw [div_le_iff₀ hB0]
      linarith [zz_le hA hi]
    refine le_trans ?_ (ell_sub_mono hx hx' (by positivity) hz (by linarith) ?_)
    · have h2 := segment_factor (y := zz i / B) (by positivity) hzB
      rw [ell_eq (σ := 0.6 / B) (by positivity), ell_eq (σ := 0.6 / B) (r := zz i + B) (by positivity)]
      have e1 : (1.5 : ℝ) / B / (0.6 / B) = 2.5 := by field_simp; norm_num
      have e2 : zz i * (0.6 / B) = 0.6 * (zz i / B) := by ring
      have e3 : (zz i + B) * (0.6 / B) = 0.6 * (zz i / B + 1) := by field_simp
      rwa [e1, e2, e3]
    · have e : (zz i + B) * (1.5 / B) = 1.5 * (zz i / B + 1) := by field_simp
      rw [e]
      have := pi_gt_d2
      linarith
  have := sum_le_sum h1
  rw [sum_const, card_range, nsmul_eq_mul] at this
  rw [gain]
  linarith

/-- **The integral over the segment.** -/
theorem segment_le {A B : ℕ} (hA : 36 ≤ A) (hAB : A ≤ B) {σ t : ℝ} (hσ : 0 < σ)
    (hσ' : σ ≤ 0.6 / B) (ht : dphi A B σ = t) :
    ∫ x in σ..(0.6 / B), ‖F A B t (x + (1.5 / B : ℝ) * Complex.I)‖ ≤
      Er A B σ * exp (-(t * σ)) * (exp (0.06 * (A + B + 4) / B * A - 0.33 * A) * (0.6 / B)) := by
  have hA' : (36 : ℝ) ≤ A := by exact_mod_cast hA
  have hAB' : (A : ℝ) ≤ B := by exact_mod_cast hAB
  have hB0 : (0 : ℝ) < B := by linarith
  have hE := Er_pos A B hσ
  set K := Er A B σ * exp (-(t * σ)) * exp (0.06 * (A + B + 4) / B * A - 0.33 * A) with hK
  have hK0 : 0 < K := by positivity
  have h1 : ∀ x ∈ Set.uIoc σ (0.6 / B),
      ‖‖F A B t (x + (1.5 / B : ℝ) * Complex.I)‖‖ ≤ K := by
    intro x hx
    rw [Set.uIoc_of_le hσ'] at hx
    have hx0 := hσ.trans hx.1
    rw [norm_norm, norm_F A B hx0]
    have h2 := Er_le A B hσ hx.1.le ht
    have h3 := segment_gain hA hAB hx0 hx.2
    have h4 : A * B * (A + B + 4) / 6 * (x - σ) ^ 2 ≤ 0.06 * (A + B + 4) / B * A := by
      have h5 : (x - σ) ^ 2 ≤ (0.6 / B) ^ 2 :=
        pow_le_pow_left₀ (by linarith [hx.1]) (by linarith [hx.2]) 2
      calc A * B * (A + B + 4) / 6 * (x - σ) ^ 2 ≤ A * B * (A + B + 4) / 6 * (0.6 / B) ^ 2 := by
            gcongr
        _ = _ := by field_simp; ring
    calc Er A B x * exp (-(t * x)) * exp (-gain A B x (1.5 / B)) ≤
        Er A B σ * exp (-(t * σ)) * exp (0.06 * (A + B + 4) / B * A) * exp (-(0.33 * A)) := by
          refine mul_le_mul (h2.trans ?_) (exp_le_exp.2 (neg_le_neg h3)) (exp_pos _).le
            (by positivity)
          gcongr
      _ = K := by rw [hK, sub_eq_add_neg, exp_add]; ring
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const h1
  refine (le_abs_self _).trans (h2.trans ?_)
  rw [abs_of_nonneg (by linarith), ← mul_assoc, ← hK]
  exact mul_le_mul_of_nonneg_left (by linarith) hK0.le

end BBKQProductMonotonicity
