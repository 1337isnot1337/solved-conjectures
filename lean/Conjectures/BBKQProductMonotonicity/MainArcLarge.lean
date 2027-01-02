import Conjectures.BBKQProductMonotonicity.MainArc

/-!
# The main arc for `1 / A < σ`
-/

namespace BBKQProductMonotonicity

open Real Finset

theorem gain_le_three (A B : ℕ) {σ θ : ℝ} (hσ : 0 < σ) :
    gain A B σ θ ≤ 1.1 * ((θ / σ) ^ 2 / σ) := by
  have h1 : ∀ i ∈ range A, ell σ θ (zz i) - ell σ θ (zz i + B) ≤
      0.88 * (θ / σ) ^ 2 * exp (-(0.8 * σ * zz i)) := fun i _ => by
    have hx := mul_pos (zz_pos i) hσ
    have h3 := ell_le_sq (θ := θ) hσ (zz_pos i)
    have h4 := mul_le_mul_of_nonneg_left (sq_div_sinh_sq_le hx)
      (show 0 ≤ 1 / 2 * (θ / σ) ^ 2 by positivity)
    have e : 0.8 * (zz i * σ) = 0.8 * σ * zz i := by ring
    rw [e] at h4
    linarith [ell_nonneg σ θ (zz i + B)]
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum]
  have h2 := mul_le_mul_of_nonneg_left (sum_exp_zz_le A (c := 0.8 * σ) (by positivity))
    (show 0 ≤ 0.88 * (θ / σ) ^ 2 by positivity)
  refine h2.trans (le_of_eq ?_)
  field_simp
  ring

theorem abs_psi_le_three (A B : ℕ) {σ θ : ℝ} (hσ : 0 < σ) (hθ : 0 ≤ θ) :
    |psi A B σ θ| ≤ 4 / 3 * ((θ / σ) ^ 3 / σ) := by
  refine (abs_psi_le_of_sum (K := 4 / σ ^ 4) hσ hθ fun τ _ _ => ?_).trans (le_of_eq (by field_simp))
  have h1 : ∀ i ∈ range A, |deficit σ (zz i) τ - deficit σ (zz i + B) τ| ≤
      2 * (τ ^ 2 / σ ^ 3) * exp (-(0.5 * σ * zz i)) := fun i _ => by
    have key : ∀ r, zz i ≤ r → 0 ≤ deficit σ r τ ∧
        deficit σ r τ ≤ 2 * (τ ^ 2 / σ ^ 3) * exp (-(0.5 * σ * zz i)) := by
      intro r hr
      have hr0 := (zz_pos i).trans_le hr
      refine ⟨deficit_nonneg hσ hr0 τ, (deficit_le hσ hr0 τ).trans ?_⟩
      have h2 : gthree (r * σ) ≤ 2 * exp (-(0.5 * σ * zz i)) := by
        refine (gthree_le_exp (mul_pos hr0 hσ)).trans ?_
        have : 0.5 * σ * zz i ≤ 0.5 * (r * σ) := by nlinarith
        have := exp_le_exp.2 (neg_le_neg this)
        linarith
      calc _ ≤ τ ^ 2 / σ ^ 3 * (2 * exp (-(0.5 * σ * zz i))) := by gcongr
        _ = _ := by ring
    have k1 := key _ le_rfl
    have k2 := key (zz i + B) (by simp)
    rw [abs_le]
    constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_exp_zz_le A (c := 0.5 * σ) (by positivity))
    (by positivity)).trans (le_of_eq ?_)
  field_simp
  ring

/-- The damping is at least that of the first `n` factors, up to a small error from the factors
with `(z i + B) θ > π`. -/
theorem gain_ge_of {A B n : ℕ} (hnA : n ≤ A) {σ η κ c X q : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1 / 80)
    (hη : 0 < η) (hX : 0 < X) (hX' : X * η ≤ π) (hq : exp (-(2 * X)) ≤ q) (hq1 : q < 1)
    (hc : 1 ≤ c * (1 - q) ^ 2) (hc0 : 0 ≤ c)
    (h : ∀ i < n, κ ≤ ell σ (η * σ) (zz i) - ell σ (η * σ) (zz i + B)) :
    n * κ - 2 * c * (q / (2 * σ * (1 - 1 / 80))) ≤ gain A B σ (η * σ) := by
  have h1 : ∀ i ∈ range A, (if i < n then κ else 0) - 2 * c *
      (if X ≤ (5 / 2 + B) * σ + i * σ then exp (-(2 * ((5 / 2 + B) * σ + i * σ))) else 0) ≤
      ell σ (η * σ) (zz i) - ell σ (η * σ) (zz i + B) := by
    intro i _
    have hz := zz_pos i
    have e : (5 / 2 + B) * σ + i * σ = (zz i + B) * σ := by rw [zz]; ring
    rw [e]
    have hp : 0 ≤ 2 * c * (if X ≤ (zz i + B) * σ then exp (-(2 * ((zz i + B) * σ))) else 0) := by
      split_ifs
      · positivity
      · simp
    by_cases hi : i < n
    · rw [ite_eq_left hi]
      linarith [h i hi]
    rw [ite_eq_right hi]
    by_cases hf : (zz i + B) * (η * σ) ≤ π
    · have := ell_anti (z := zz i) (w := zz i + B) hσ (by positivity) hz (by simp) hf
      linarith
    · have hXr : X ≤ (zz i + B) * σ := by
        refine le_of_mul_le_mul_right (hX'.trans ?_) hη
        linarith [not_le.1 hf]
      rw [ite_eq_left hXr]
      set r := (zz i + B) * σ with hr
      have hr0 : 0 < r := hX.trans_le hXr
      have hS := sinh_pos_iff.2 hr0
      have h2 : ell σ (η * σ) (zz i + B) ≤ 1 / 2 * (1 / sinh r ^ 2) := by
        refine ell_le.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
        exact div_le_div_of_nonneg_right (sin_sq_le_one _) (sq_nonneg _)
      have h3 : 1 / sinh r ^ 2 ≤ 4 * c * exp (-(2 * r)) := by
        have h4 : exp (-(2 * r)) ≤ q := (exp_le_exp.2 (by linarith)).trans hq
        have e1 : sinh r = exp r * (1 - exp (-(2 * r))) / 2 := by
          rw [sinh_eq, mul_sub, ← exp_add, mul_one, show r + -(2 * r) = -r by ring]
        have e2 : exp r ^ 2 * exp (-(2 * r)) = 1 := by
          rw [← exp_nat_mul, ← exp_add]; norm_num
        have h5 : (1 - q) ^ 2 ≤ (1 - exp (-(2 * r))) ^ 2 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 2
        rw [div_le_iff₀ (by positivity)]
        have e3 : 4 * c * exp (-(2 * r)) * sinh r ^ 2 =
            c * (1 - exp (-(2 * r))) ^ 2 * (exp r ^ 2 * exp (-(2 * r))) := by rw [e1]; ring
        rw [e3, e2, mul_one]
        exact hc.trans (mul_le_mul_of_nonneg_left h5 hc0)
      linarith [ell_nonneg σ (η * σ) (zz i)]
  have h2 := sum_le_sum h1
  rw [sum_sub_distrib, ← mul_sum, ← gain] at h2
  have h3 : ∑ i ∈ range A, (if i < n then κ else 0) = n * κ := by
    rw [← sum_filter]
    have : (range A).filter (· < n) = range n := by ext i; simp; omega
    rw [this, sum_const, card_range, nsmul_eq_mul]
  have h4 := sum_exp_tail_le A (X := X) hσ ((5 / 2 + B) * σ)
  have h5 : exp (-(2 * max X ((5 / 2 + B) * σ))) / (1 - exp (-(2 * σ))) ≤
      q / (2 * σ * (1 - 1 / 80)) := by
    have h6 : 2 * σ * (1 - 1 / 80) ≤ 1 - exp (-(2 * σ)) := by
      have := exp_neg_le_quad (x := 2 * σ) (by positivity)
      nlinarith
    refine div_le_div₀ ((exp_pos _).le.trans hq) (le_trans (exp_le_exp.2 ?_) hq)
      (mul_pos (by positivity) (by norm_num)) h6
    linarith [le_max_left X ((5 / 2 + B) * σ)]
  rw [h3] at h2
  have := mul_le_mul_of_nonneg_left (h4.trans h5) (show 0 ≤ 2 * c by positivity)
  linarith

theorem exp_neg_two_mul_le {x r q : ℝ} (h : exp (-x) ≤ r) (hr : r ^ 2 ≤ q) :
    exp (-(2 * x)) ≤ q := by
  have e : exp (-(2 * x)) = exp (-x) ^ 2 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  rw [e]
  exact (pow_le_pow_left₀ (exp_pos _).le h 2).trans hr

theorem gain_ge_three {A B n : ℕ} (hnA : n ≤ A) {σ θ : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1 / 80)
    (hn : (80 : ℝ) ≤ n) (hn1 : n * σ ≤ 1) (hn2 : 1 - σ ≤ n * σ) (hB : 1 ≤ B * σ) (hθ : 0 < θ) :
    (θ ≤ σ → 0.1165 * ((θ / σ) ^ 2 / σ) ≤ gain A B σ θ) ∧
      (σ ≤ θ → θ ≤ 1.5 * σ → 0.08 / σ ≤ gain A B σ θ) := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hz : ∀ i < n, zz i * σ ≤ 1.042 := fun i hi => by
    have h1 : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
    have h2 : zz i ≤ 1.0417 * n := by rw [zz]; linarith
    have := mul_le_mul_of_nonneg_right h2 hσ.le
    linarith
  have hB' : 1 / σ ≤ B := by rwa [div_le_iff₀ hσ]
  have hnσ : 79 / 80 / σ ≤ n := by rw [div_le_iff₀ hσ]; linarith
  set η := θ / σ with hη
  have hη0 : 0 < η := by positivity
  have e : η * σ = θ := by rw [hη]; field_simp
  rw [← e]
  have hπ := pi_gt_d4
  constructor
  · intro h1
    have hη1 : η ≤ 1 := le_of_mul_le_mul_right (by rwa [one_mul]) hσ
    have hq0 : exp (-(2 * 3.1415)) ≤ 0.00187 := exp_neg_two_mul_le (r := 0.04323)
      (exp_neg_le_of_sum (Q := 1 / 0.04323) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [sum_range_succ, Nat.factorial])) (by norm_num)
    have hq : exp (-(2 * (3.1415 / η))) ≤ 0.00187 * η ^ 2 := by
      set u := 1 / η with hu
      have hu1 : 1 ≤ u := by rwa [hu, one_le_div hη0]
      have e1 : 3.1415 / η = 3.1415 * u := by rw [hu]; ring
      have h2 : u ^ 2 ≤ exp (2 * 3.1415 * (u - 1)) := by
        have h3 : u ≤ exp (3.1415 * (u - 1)) := by
          linarith [add_one_le_exp (3.1415 * (u - 1))]
        refine (pow_le_pow_left₀ (by linarith) h3 2).trans (le_of_eq ?_)
        rw [← exp_nat_mul]; congr 1; push_cast; ring
      have h4 : exp (-(2 * (3.1415 / η))) * exp (2 * 3.1415 * (u - 1)) = exp (-(2 * 3.1415)) := by
        rw [← exp_add, e1]; congr 1; ring
      have h5 := mul_le_mul_of_nonneg_left h2 (exp_pos (-(2 * (3.1415 / η)))).le
      have e2 : u ^ 2 * η ^ 2 = 1 := by rw [hu]; field_simp
      calc exp (-(2 * (3.1415 / η))) = exp (-(2 * (3.1415 / η))) * u ^ 2 * η ^ 2 := by
            rw [mul_assoc, e2, mul_one]
        _ ≤ 0.00187 * η ^ 2 := by gcongr; linarith
    have hη2 : η ^ 2 ≤ 1 := by nlinarith
    have h6 := gain_ge_of (B := B) (κ := 0.12 * η ^ 2) (c := 1.0038) (X := 3.1415 / η) hnA hσ hσ' hη0
      (by positivity) (by rw [div_mul_cancel₀ _ hη0.ne']; linarith) hq (by linarith)
      (by nlinarith [sq_nonneg η]) (by norm_num) fun i hi =>
        ell_sub_ge hσ le_rfl hη0.le hη1 (zz_pos i) (hz i hi) (.inl rfl) (by linarith)
    refine le_trans ?_ h6
    have h7 := mul_le_mul_of_nonneg_right hnσ (show 0 ≤ 0.12 * η ^ 2 by positivity)
    have e3 : 79 / 80 / σ * (0.12 * η ^ 2) - 2 * 1.0038 * (0.00187 * η ^ 2 / (2 * σ * (1 - 1 / 80))) =
        (79 / 80 * 0.12 - 1.0038 * 0.00187 / (1 - 1 / 80)) * (η ^ 2 / σ) := by
      field_simp
    have h8 : 0.1165 * (η ^ 2 / σ) ≤
        (79 / 80 * 0.12 - 1.0038 * 0.00187 / (1 - 1 / 80)) * (η ^ 2 / σ) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    linarith
  · intro h1 h2
    have hη1 : 1 ≤ η := le_of_mul_le_mul_right (by rwa [one_mul]) hσ
    have hη2 : η ≤ 1.5 := le_of_mul_le_mul_right h2 hσ
    have hq0 : exp (-(2 * 2.0943)) ≤ 0.01518 := exp_neg_le_of_sum (Q := 1 / 0.01518) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
    have h6 := gain_ge_of (B := B) (κ := 0.1) (c := 1.0311) (X := 2.0943) hnA hσ hσ' hη0
      (by norm_num) (by nlinarith) hq0 (by norm_num) (by norm_num) (by norm_num) fun i hi =>
        ell_sub_ge_big hσ le_rfl hη1 hη2 (zz_pos i) (hz i hi) (.inl rfl) (by linarith)
    refine le_trans ?_ h6
    have h7 := mul_le_mul_of_nonneg_right hnσ (show (0 : ℝ) ≤ 0.1 by norm_num)
    have e3 : 79 / 80 / σ * 0.1 - 2 * 1.0311 * (0.01518 / (2 * σ * (1 - 1 / 80))) =
        (79 / 80 * 0.1 - 1.0311 * 0.01518 / (1 - 1 / 80)) / σ := by
      field_simp
    have h8 : 0.08 / σ ≤ (79 / 80 * 0.1 - 1.0311 * 0.01518 / (1 - 1 / 80)) / σ :=
      div_le_div_of_nonneg_right (by norm_num) hσ.le
    linarith

theorem gauss_numbers_two (Y : ℝ) (hY : 2.19 ≤ Y) :
    0.0415 ≤ (1 - 15 * 0.1492 ^ 2 / (16 * 1.1 ^ 3)) *
      (∫ x in (0 : ℝ)..2.19, exp (-(1.1 * x ^ 2))) -
        ∫ x in (2.19 : ℝ)..Y, exp (-(0.1165 * x ^ 2)) := by
  have h1 : exp (-5.2757) ≤ 0.00513 := exp_neg_le_of_sum (Q := 1 / 0.00513) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  have h2 : exp (-0.55874) ≤ 0.57193 := exp_neg_le_of_sum (Q := 1 / 0.57193) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
  have h3 := gauss_ge (a := 1.1) (X := 2.19) (by norm_num) (by norm_num)
  have h4 := gauss_tail_le (d := 0.1165) (X := 2.19) (Y := Y) (by norm_num) (by norm_num) hY
  have h5 : 1.6899 ≤ √(π / 1.1) := by
    refine le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ (by norm_num)]
    have := pi_gt_d4
    norm_num at this ⊢
    linarith
  have e1 : exp (-(1.1 * 2.19 ^ 2)) ≤ 0.00513 := (exp_le_exp.2 (by norm_num)).trans h1
  have e2 : exp (-(0.1165 * 2.19 ^ 2)) ≤ 0.57193 := (exp_le_exp.2 (by norm_num)).trans h2
  have h6 : exp (-(1.1 * 2.19 ^ 2)) / (2 * 1.1 * 2.19) ≤ 0.00513 / (2 * 1.1 * 2.19) :=
    div_le_div_of_nonneg_right e1 (by norm_num)
  have h7 := h4.trans (mul_le_mul_of_nonneg_right e2 (by norm_num))
  norm_num at h3 h5 h6 h7 ⊢
  linarith

theorem sqrt_mul_exp_le_three {y : ℝ} (hy : 80 ≤ y) : √y * exp (-(0.08 * y)) ≤ 0.0149 := by
  have h3 : exp (-6.4) ≤ 0.001663 := by
    have h := exp_neg_two_mul_le (x := 3.2) (r := 0.04077) (q := 0.001663)
      (exp_neg_le_of_sum (Q := 1 / 0.04077) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [sum_range_succ, Nat.factorial])) (by norm_num)
    norm_num at h ⊢
    exact h
  have h1 : √y ≤ 8.945 + (y - 80) / 17 := by
    rw [sqrt_le_left (by linarith)]
    nlinarith [sq_nonneg (y - 80)]
  have h2 : exp (-(0.08 * y)) ≤ 0.001663 / (1 + 0.08 * (y - 80)) := by
    have e : exp (-(0.08 * y)) = exp (-6.4) * exp (-(0.08 * (y - 80))) := by
      rw [← exp_add]; congr 1; ring
    have h4 : exp (-(0.08 * (y - 80))) ≤ 1 / (1 + 0.08 * (y - 80)) := by
      rw [exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by linarith) (by linarith [add_one_le_exp (0.08 * (y - 80))])
    rw [e]
    calc _ ≤ 0.001663 * (1 / (1 + 0.08 * (y - 80))) := mul_le_mul h3 h4 (exp_pos _).le (by norm_num)
      _ = _ := by ring
  refine (mul_le_mul h1 h2 (exp_pos _).le (by linarith)).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
  linarith

/-- **The main arc for `A σ ≥ 1`.** -/
theorem main_arc_large {A B n : ℕ} (hnA : n ≤ A) {σ : ℝ} (hσ : 0 < σ)
    (hσ' : σ ≤ 1 / 80) (hn : (80 : ℝ) ≤ n) (hn1 : n * σ ≤ 1) (hn2 : 1 - σ ≤ n * σ)
    (hB : 1 ≤ B * σ) :
    0.034 * (σ * √σ) ≤ ∫ θ in (0 : ℝ)..(1.5 * σ), exp (-gain A B σ θ) * cos (psi A B σ θ) := by
  have hsσ : 0 < √σ := sqrt_pos.2 hσ
  have hsq : √σ ^ 2 = σ := sq_sqrt hσ.le
  have hs1 : √σ ≤ 0.1119 := by
    rw [sqrt_le_left (by norm_num)]; norm_num; linarith
  set l := σ * √σ with hl
  have hl0 : 0 < l := by positivity
  have hdiv : ∀ x, l * x / σ = √σ * x := fun x => by rw [hl]; field_simp
  have hg := fun θ (hθ : 0 < θ) => gain_ge_three (B := B) hnA hσ hσ' hn hn1 hn2 hB hθ
  refine le_trans ?_ (main_arc_ge (D := gain A B σ) (ψ := psi A B σ) (l := l) (μ := σ) (a := 1.1)
    (b := 0.1492) (d := 0.1165) (X := 2.19) (L := 0.08 / σ) (continuous_gain A B hσ)
    (continuous_psi A B hσ) hl0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_)
  · have e1 : σ / l = 1 / √σ := by rw [hl]; field_simp
    have h2 := gauss_numbers_two (σ / l) (by
      rw [e1, le_div_iff₀ hsσ]; linarith)
    have h3 := mul_le_mul_of_nonneg_left h2 hl0.le
    have h80 : 80 ≤ 1 / σ := by rw [le_div_iff₀ hσ]; linarith
    have h4 := mul_le_mul_of_nonneg_left (sqrt_mul_exp_le_three h80) hl0.le
    have h5 : l * √(1 / σ) = σ := by
      rw [hl, sqrt_div zero_le_one, sqrt_one]; field_simp
    have e2 : 0.08 * (1 / σ) = 0.08 / σ := by ring
    rw [← mul_assoc, h5, e2] at h4
    linarith
  · rw [hl]
    nlinarith
  · intro x hx hx'
    constructor
    · refine (gain_le_three A B hσ).trans (le_of_eq ?_)
      rw [hdiv, mul_pow, hsq]; field_simp
    · refine (abs_psi_le_three A B hσ (by positivity)).trans ?_
      have e1 : (√σ * x) ^ 3 / σ = √σ * x ^ 3 := by
        rw [mul_pow, pow_succ, hsq]; field_simp
      rw [hdiv, e1]
      have : 0 ≤ x ^ 3 := by positivity
      nlinarith
  · intro x hx hx'
    rcases hx.eq_or_lt with rfl | hx0
    · simp [gain, ell]
    have h2 := (hg (l * x) (by positivity)).1 hx'
    rw [hdiv, mul_pow, hsq] at h2
    have : σ * x ^ 2 / σ = x ^ 2 := by field_simp
    rwa [this] at h2
  · intro θ k1 k2
    exact (hg θ (hσ.trans_le k1)).2 k1 k2

end BBKQProductMonotonicity
