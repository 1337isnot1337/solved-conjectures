import Conjectures.BBKQProductMonotonicity.Damping

/-!
# The lower bound for the damping of one factor

`ell_sub_ge` is the lower bound for `D` near the saddle point (it replaces the integrals `Q`,
`𝒟₁`, `𝒟₂` of the written proof): each factor with `z μ ≤ 1.042` contributes at least `0.12 η²` for
`η ≤ 1` and at least `0.1` for `1 ≤ η ≤ 1.5`, where `θ = η μ`.
-/

namespace BBKQProductMonotonicity

open Real

theorem exp_le_cubic {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 0.25) :
    exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 4 := by
  have h := exp_bound' hx (by linarith) (n := 4) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have : x ^ 4 ≤ 0.25 * x ^ 3 := by nlinarith [pow_nonneg hx 3]
  nlinarith [pow_nonneg hx 3]

theorem ell_sub_of {c η v r X Y : ℝ} (hX : X ≤ sin (v * η) ^ 2 / sinh (v * 1) ^ 2)
    (hY : sin (r * η) ^ 2 / sinh (r * 1) ^ 2 ≤ Y) (h : exp (2 * c) * (1 + Y) ≤ 1 + X) :
    c ≤ ell 1 η v - ell 1 η r := by
  have h0 : 0 ≤ sin (r * η) ^ 2 / sinh (r * 1) ^ 2 := by positivity
  have h1 : log (1 + Y) + 2 * c ≤ log (1 + X) := by
    rw [← log_exp (2 * c), ← log_mul (by linarith) (exp_pos _).ne', mul_comm]
    exact log_le_log (mul_pos (exp_pos _) (by linarith)) h
  have h2 : log (1 + sin (r * η) ^ 2 / sinh (r * 1) ^ 2) ≤ log (1 + Y) :=
    log_le_log (by linarith) (by linarith)
  have h3 : log (1 + X) ≤ log (1 + sin (v * η) ^ 2 / sinh (v * 1) ^ 2) :=
    log_le_log (lt_of_lt_of_le (mul_pos (exp_pos _) (by linarith)) h) (by linarith)
  rw [ell, ell]
  linarith

theorem le_ell_of {c η v X : ℝ} (hX : X ≤ sin (v * η) ^ 2 / sinh (v * 1) ^ 2)
    (h : exp (2 * c) ≤ 1 + X) : c ≤ ell 1 η v := by
  have h1 : 2 * c ≤ log (1 + X) := by
    rw [← log_exp (2 * c)]
    exact log_le_log (exp_pos _) h
  have h3 : log (1 + X) ≤ log (1 + sin (v * η) ^ 2 / sinh (v * 1) ^ 2) :=
    log_le_log (lt_of_lt_of_le (exp_pos _) h) (by linarith)
  rw [ell]
  linarith

theorem sinh_sq_bounds {v S : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 2.1)
    (h : (v + v ^ 3 / 6 + v ^ 5 / 120 + v ^ 7 / 5040 + v ^ 9 / 362880 + 9 * v ^ 11 / 39916800) ^ 2 ≤ S) :
    sinh v ^ 2 ≤ S :=
  (pow_le_pow_left₀ (sinh_nonneg_iff.2 hv) (sinh_le_poly hv hv') 2).trans h

theorem le_sinh_sq_of {v S : ℝ} (hv : 0 ≤ v)
    (h : S ≤ (v + v ^ 3 / 6 + v ^ 5 / 120 + v ^ 7 / 5040) ^ 2) : S ≤ sinh v ^ 2 :=
  h.trans (pow_le_pow_left₀ (by positivity) (poly_le_sinh hv) 2)

/-- Lower bound for `sin² (v η) / sinh² v` in terms of `p = η²`. -/
theorem quot_ge {v η S : ℝ} (hv : 0 < v) (hS : sinh v ^ 2 ≤ S) :
    (v ^ 2 * η ^ 2 - (v ^ 2 * η ^ 2) ^ 2 / 3) / S ≤ sin (v * η) ^ 2 / sinh (v * 1) ^ 2 := by
  rw [mul_one]
  refine div_le_div₀ (sq_nonneg _) ?_ (pow_pos (sinh_pos_iff.2 hv) 2) hS
  refine le_trans (le_of_eq ?_) (sin_sq_ge (v * η))
  ring

theorem quot_le {r η S : ℝ} (hS0 : 0 < S) (hS : S ≤ sinh r ^ 2) :
    sin (r * η) ^ 2 / sinh (r * 1) ^ 2 ≤
      (r ^ 2 * η ^ 2 - (r ^ 2 * η ^ 2) ^ 2 / 3 + 2 * (r ^ 2 * η ^ 2) ^ 3 / 45) / S := by
  rw [mul_one]
  have h := sin_sq_le' (r * η)
  have e : (r * η) ^ 2 - (r * η) ^ 4 / 3 + 2 * (r * η) ^ 6 / 45 =
      r ^ 2 * η ^ 2 - (r ^ 2 * η ^ 2) ^ 2 / 3 + 2 * (r ^ 2 * η ^ 2) ^ 3 / 45 := by ring
  rw [e] at h
  exact div_le_div₀ ((sq_nonneg _).trans h) h hS0 hS

/-! ### Cells for `η ≤ 1`

In each cell the claim is a polynomial inequality in `p = η²`, proved by its Bernstein form. -/

theorem cell_one {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    0.12 * η ^ 2 ≤ ell 1 η (1 / 4) - ell 1 η (1) := by
  have hS1 : sinh (1 / 4) ^ 2 ≤ 639 / 10000 := sinh_sq_bounds (by norm_num) (by norm_num) (by norm_num)
  have hS0 : 1381 / 1000 ≤ sinh (1) ^ 2 := le_sinh_sq_of (by norm_num) (by norm_num)
  have hp : 0 ≤ η ^ 2 := sq_nonneg η
  have hp1 : η ^ 2 ≤ 1 := by nlinarith
  refine ell_sub_of (quot_ge (by norm_num) hS1) (quot_le (by norm_num) hS0) ?_
  generalize η ^ 2 = p at hp hp1 ⊢
  have h2 := exp_le_cubic (x := 2 * (0.12 * p)) (by positivity) (by linarith)
  have key : ∀ q : ℝ, 0 ≤ q → 0 ≤ p * (308371 / 22061475 * p ^ 0 * q ^ 5 + 2337528299 / 26473770000 * p ^ 1 * q ^ 4 + 35547949043 / 165461062500 * p ^ 2 * q ^ 3 + 27714992611 / 110307375000 * p ^ 3 * q ^ 2 + 23360089679 / 165461062500 * p ^ 4 * q ^ 1 + 20081508947 / 661844250000 * p ^ 5 * q ^ 0) :=
    fun q hq => by positivity
  have h3 := key (1 - p) (by linarith)
  refine (mul_le_mul_of_nonneg_right h2 (by nlinarith [mul_nonneg hp hp])).trans ?_
  nlinarith

theorem cell_two {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    0.12 * η ^ 2 ≤ ell 1 η (13 / 20) - ell 1 η (5 / 4) := by
  have hS1 : sinh (13 / 20) ^ 2 ≤ 971 / 2000 := sinh_sq_bounds (by norm_num) (by norm_num) (by norm_num)
  have hS0 : 1283 / 500 ≤ sinh (5 / 4) ^ 2 := le_sinh_sq_of (by norm_num) (by norm_num)
  have hp : 0 ≤ η ^ 2 := sq_nonneg η
  have hp1 : η ^ 2 ≤ 1 := by nlinarith
  refine ell_sub_of (quot_ge (by norm_num) hS1) (quot_le (by norm_num) hS0) ?_
  generalize η ^ 2 = p at hp hp1 ⊢
  have h2 := exp_le_cubic (x := 2 * (0.12 * p)) (by positivity) (by linarith)
  have key : ∀ q : ℝ, 0 ≤ q → 0 ≤ p * (2655093 / 124579300 * p ^ 0 * q ^ 5 + 6289275089 / 49831720000 * p ^ 1 * q ^ 4 + 25183927955149 / 89697096000000 * p ^ 2 * q ^ 3 + 2883604230333 / 9966344000000 * p ^ 3 * q ^ 2 + 4001722759199 / 29899032000000 * p ^ 4 * q ^ 1 + 1807147928299 / 89697096000000 * p ^ 5 * q ^ 0) :=
    fun q hq => by positivity
  have h3 := key (1 - p) (by linarith)
  refine (mul_le_mul_of_nonneg_right h2 (by nlinarith [mul_nonneg hp hp])).trans ?_
  nlinarith

theorem cell_three {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    0.12 * η ^ 2 ≤ ell 1 η (9 / 10) - ell 1 η (33 / 20) := by
  have hS1 : sinh (9 / 10) ^ 2 ≤ 5269 / 5000 := sinh_sq_bounds (by norm_num) (by norm_num) (by norm_num)
  have hS0 : 3143 / 500 ≤ sinh (33 / 20) ^ 2 := le_sinh_sq_of (by norm_num) (by norm_num)
  have hp : 0 ≤ η ^ 2 := sq_nonneg η
  have hp1 : η ^ 2 ≤ 1 := by nlinarith
  refine ell_sub_of (quot_ge (by norm_num) hS1) (quot_le (by norm_num) hS0) ?_
  generalize η ^ 2 = p at hp hp1 ⊢
  have h2 := exp_le_cubic (x := 2 * (0.12 * p)) (by positivity) (by linarith)
  have key : ∀ q : ℝ, 0 ≤ q → 0 ≤ p * (158221167 / 1656046700 * p ^ 0 * q ^ 5 + 31944876081 / 60219880000 * p ^ 1 * q ^ 4 + 146022751920459 / 132483736000000 * p ^ 2 * q ^ 3 + 139737693625203 / 132483736000000 * p ^ 3 * q ^ 2 + 1471728870367683 / 3312093400000000 * p ^ 4 * q ^ 1 + 4667408463980109 / 82802335000000000 * p ^ 5 * q ^ 0) :=
    fun q hq => by positivity
  have h3 := key (1 - p) (by linarith)
  refine (mul_le_mul_of_nonneg_right h2 (by nlinarith [mul_nonneg hp hp])).trans ?_
  nlinarith

theorem cell_four {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    0.12 * η ^ 2 ≤ ell 1 η (521 / 500) - ell 1 η (19 / 10) := by
  have hS1 : sinh (521 / 500) ^ 2 ≤ 15403 / 10000 := sinh_sq_bounds (by norm_num) (by norm_num) (by norm_num)
  have hS0 : 5337 / 500 ≤ sinh (19 / 10) ^ 2 := le_sinh_sq_of (by norm_num) (by norm_num)
  have hp : 0 ≤ η ^ 2 := sq_nonneg η
  have hp1 : η ^ 2 ≤ 1 := by nlinarith
  refine ell_sub_of (quot_ge (by norm_num) hS1) (quot_le (by norm_num) hS0) ?_
  generalize η ^ 2 = p at hp hp1 ⊢
  have h2 := exp_le_cubic (x := 2 * (0.12 * p)) (by positivity) (by linarith)
  have key : ∀ q : ℝ, 0 ≤ q → 0 ≤ p * (260385376 / 2055145275 * p ^ 0 * q ^ 5 + 1041003827638403 / 1541358956250000 * p ^ 1 * q ^ 4 + 3059097425036843 / 2312038434375000 * p ^ 2 * q ^ 3 + 36851288469041 / 32111644921875 * p ^ 3 * q ^ 2 + 300285571079693 / 770679478125000 * p ^ 4 * q ^ 1 + 1826196800223631 / 115601921718750000 * p ^ 5 * q ^ 0) :=
    fun q hq => by positivity
  have h3 := key (1 - p) (by linarith)
  refine (mul_le_mul_of_nonneg_right h2 (by nlinarith [mul_nonneg hp hp])).trans ?_
  nlinarith

theorem ell_ge_end {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) : 0.124 * η ^ 2 ≤ ell 1 η 1.042 := by
  have hS1 : sinh 1.042 ^ 2 ≤ 15403 / 10000 := sinh_sq_bounds (by norm_num) (by norm_num) (by norm_num)
  have hp : 0 ≤ η ^ 2 := sq_nonneg η
  have hp1 : η ^ 2 ≤ 1 := by nlinarith
  refine le_ell_of (quot_ge (by norm_num) hS1) ?_
  generalize η ^ 2 = p at hp hp1 ⊢
  have h2 := exp_le_cubic (x := 2 * (0.124 * p)) (by positivity) (by linarith)
  have key : ∀ q : ℝ, 0 ≤ q → 0 ≤ p * (879712 / 1925375 * p ^ 0 * q ^ 2 + 181352013719 / 288806250000 * p ^ 1 * q ^ 1 + 241469619319 / 1444031250000 * p ^ 2 * q ^ 0) :=
    fun q hq => by positivity
  have h3 := key (1 - p) (by linarith)
  refine h2.trans ?_
  nlinarith
/-! ### Cells for `1 ≤ η ≤ 1.5` -/

theorem quot_ge_of_le {v η η0 s S : ℝ} (hv : 0 < v) (hv' : v ≤ 1.042) (h0 : 0 ≤ η0) (h1 : η0 ≤ η)
    (h2 : η ≤ 1.5) (hs0 : 0 ≤ s)
    (hs : s ≤ v * η0 - (v * η0) ^ 3 / 6 + (v * η0) ^ 5 / 120 - (v * η0) ^ 7 / 5040)
    (hS : sinh v ^ 2 ≤ S) : s ^ 2 / S ≤ sin (v * η) ^ 2 / sinh (v * 1) ^ 2 := by
  have h3 : s ≤ sin (v * η) := by
    refine (hs.trans (seven_le_sin (by positivity))).trans ?_
    refine sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ (mul_le_mul_of_nonneg_left h1 hv.le)
    · have : 0 ≤ v * η0 := by positivity
      linarith [pi_pos]
    · have : v * η ≤ 1.042 * 1.5 := mul_le_mul hv' h2 (h0.trans h1) (by norm_num)
      linarith [pi_gt_d2]
  rw [mul_one]
  exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hs0 h3 2) (pow_pos (sinh_pos_iff.2 hv) 2) hS

theorem quot_le_one_div {r η S : ℝ} (hS0 : 0 < S) (hS : S ≤ sinh r ^ 2) :
    sin (r * η) ^ 2 / sinh (r * 1) ^ 2 ≤ 1 / S := by
  rw [mul_one]
  exact div_le_div₀ zero_le_one (sin_sq_le_one _) hS0 hS

theorem quot_one_le {η η1 s : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ η1) (h2 : η1 ≤ 1.25)
    (hs : η1 - η1 ^ 3 / 6 + η1 ^ 5 / 120 ≤ s) :
    sin (1 * η) ^ 2 / sinh (1 * 1) ^ 2 ≤ s ^ 2 / (138 / 100) := by
  have h3 : sin η ≤ s := by
    refine (sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ h1).trans ((sin_le_five (h0.trans h1)).trans hs)
    · linarith [pi_pos]
    · linarith [pi_gt_three]
  have h4 := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_gt_three])
  have h5 : (138 / 100 : ℝ) ≤ sinh 1 ^ 2 := le_sinh_sq_of (by norm_num) (by norm_num)
  rw [one_mul, mul_one]
  exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ h4 h3 2) (by norm_num) h5

theorem exp_fifth : exp (2 * 0.1) ≤ 1.222 := by
  have := exp_le_cubic (x := 2 * 0.1) (by norm_num) (by norm_num)
  norm_num at this ⊢
  linarith

theorem cell_big {η v1 r0 S0 S1 s : ℝ} (hη : 1 ≤ η) (hη' : η ≤ 1.5) (hv : 0 < v1) (hv' : v1 ≤ 1.042)
    (hs0 : 0 ≤ s) (hs : s ≤ v1 * 1 - (v1 * 1) ^ 3 / 6 + (v1 * 1) ^ 5 / 120 - (v1 * 1) ^ 7 / 5040)
    (hS1 : sinh v1 ^ 2 ≤ S1) (hS0 : 0 < S0) (hS0' : S0 ≤ sinh r0 ^ 2)
    (h : 1.222 * (1 + 1 / S0) ≤ 1 + s ^ 2 / S1) : 0.1 ≤ ell 1 η v1 - ell 1 η r0 :=
  ell_sub_of (quot_ge_of_le hv hv' zero_le_one hη hη' hs0 hs hS1) (quot_le_one_div hS0 hS0')
    ((mul_le_mul_of_nonneg_right exp_fifth (by positivity)).trans h)

theorem cell_big_one {η : ℝ} (hη : 1 ≤ η) (hη' : η ≤ 1.5) :
    0.1 ≤ ell 1 η (1 / 4) - ell 1 η 1 := by
  have hS1 : sinh (1 / 4) ^ 2 ≤ 639 / 10000 := sinh_sq_bounds (by norm_num) (by norm_num) (by norm_num)
  rcases le_total η 1.1 with h | h
  · refine ell_sub_of (quot_ge_of_le (η0 := 1) (s := 0.2474) (by norm_num) (by norm_num) (by norm_num)
      hη hη' (by norm_num) (by norm_num) hS1)
      (quot_one_le (η1 := 1.1) (s := 0.8917) (by linarith) h (by norm_num) (by norm_num)) ?_
    exact (mul_le_mul_of_nonneg_right exp_fifth (by positivity)).trans (by norm_num)
  rcases le_total η 1.25 with h' | h'
  · refine ell_sub_of (quot_ge_of_le (η0 := 1.1) (s := 0.2715) (by norm_num) (by norm_num)
      (by norm_num) h hη' (by norm_num) (by norm_num) hS1)
      (quot_one_le (η1 := 1.25) (s := 0.95) (by linarith) h' (by norm_num) (by norm_num)) ?_
    exact (mul_le_mul_of_nonneg_right exp_fifth (by positivity)).trans (by norm_num)
  · refine ell_sub_of (quot_ge_of_le (η0 := 1.25) (s := 0.307) (by norm_num) (by norm_num)
      (by norm_num) h' hη' (by norm_num) (by norm_num) hS1)
      (quot_le_one_div (S := 138 / 100) (by norm_num) (le_sinh_sq_of (by norm_num) (by norm_num))) ?_
    exact (mul_le_mul_of_nonneg_right exp_fifth (by positivity)).trans (by norm_num)

/-! ### The bound for `σ = 1` -/

/-- `ell` decreases, in the form used for the cells. -/
theorem ell_cell {η v r v1 r0 : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1.5) (hv : 0 < v) (hv1 : v ≤ v1)
    (hv1' : v1 ≤ 1.042) (hr0 : 0 < r0) (hr : r0 ≤ r) (hrη : r * η ≤ π) :
    ell 1 η v1 - ell 1 η r0 ≤ ell 1 η v - ell 1 η r := by
  have h1 := ell_anti one_pos hη hv hv1 (by
    have : v1 * η ≤ 1.042 * 1.5 := mul_le_mul hv1' hη' hη (by norm_num)
    linarith [pi_gt_three])
  have h2 := ell_anti one_pos hη hr0 hr hrη
  linarith

/-- The part beyond the first zero of the sine: `1 / sinh² r` is small for `r ≥ π / η`. -/
theorem one_div_sinh_sq_le {r η : ℝ} (hη : 0 < η) (hr : 0 < r) (h : π < r * η) (h3 : 3.14 ≤ r) :
    1 / sinh r ^ 2 ≤ 0.0078 * η ^ 2 := by
  have hS := poly_le_sinh hr.le
  have h1 : 3.64 * r ≤ sinh r := by
    refine le_trans ?_ hS
    have h4 : 3.14 ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by norm_num) h3 2
    have h5 : 3.14 ^ 4 ≤ r ^ 4 := pow_le_pow_left₀ (by norm_num) h3 4
    have h6 : 3.14 ^ 6 ≤ r ^ 6 := pow_le_pow_left₀ (by norm_num) h3 6
    have : 3.64 ≤ 1 + r ^ 2 / 6 + r ^ 4 / 120 + r ^ 6 / 5040 := by norm_num at h4 h5 h6 ⊢; linarith
    nlinarith
  have h2 : 3.14 ≤ r * η := by linarith [pi_gt_d2]
  have h7 : 3.64 * 3.14 ≤ sinh r * η := by nlinarith
  have hS0 := sinh_pos_iff.2 hr
  rw [div_le_iff₀ (pow_pos hS0 2)]
  have h8 : (3.64 * 3.14) ^ 2 ≤ (sinh r * η) ^ 2 := pow_le_pow_left₀ (by norm_num) h7 2
  norm_num at h8 ⊢
  nlinarith

theorem ell_le_of_far {r η : ℝ} : ell 1 η r ≤ 1 / 2 * (1 / sinh r ^ 2) := by
  refine ell_le.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [mul_one]
  exact div_le_div_of_nonneg_right (sin_sq_le_one _) (sq_nonneg _)

theorem ell_one_sub_ge {η v r : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1) (hv : 0 < v) (hv' : v ≤ 1.042)
    (hr : v + 1 ≤ r) : 0.12 * η ^ 2 ≤ ell 1 η v - ell 1 η r := by
  rcases le_or_gt (r * η) π with h | h
  · rcases le_total v (1 / 4) with h1 | h1
    · exact (cell_one hη hη').trans
        (ell_cell hη (by linarith) hv h1 (by norm_num) (by norm_num) (by linarith) h)
    rcases le_total v (13 / 20) with h2 | h2
    · exact (cell_two hη hη').trans
        (ell_cell hη (by linarith) hv h2 (by norm_num) (by norm_num) (by linarith) h)
    rcases le_total v (9 / 10) with h3 | h3
    · exact (cell_three hη hη').trans
        (ell_cell hη (by linarith) hv h3 (by norm_num) (by norm_num) (by linarith) h)
    · exact (cell_four hη hη').trans
        (ell_cell hη (by linarith) hv (by linarith) (by norm_num) (by norm_num) (by linarith) h)
  · have hr0 : 0 < r := by linarith
    have hη0 : 0 < η := by
      rcases hη.eq_or_lt with rfl | h1
      · rw [mul_zero] at h
        linarith [pi_pos]
      · exact h1
    have h3 : 3.14 ≤ r := by nlinarith [pi_gt_d2]
    have h4 := one_div_sinh_sq_le hη0 hr0 h h3
    have h5 := ell_le_of_far (r := r) (η := η)
    have h6 := ell_ge_end hη hη'
    have h7 := ell_anti one_pos hη hv hv' (by linarith [pi_gt_three])
    nlinarith [sq_nonneg η]

theorem ell_one_sub_ge_big {η v r : ℝ} (hη : 1 ≤ η) (hη' : η ≤ 1.5) (hv : 0 < v) (hv' : v ≤ 1.042)
    (hr : v + 1 ≤ r) : 0.1 ≤ ell 1 η v - ell 1 η r := by
  have hη0 : 0 ≤ η := by linarith
  rcases le_or_gt (r * η) π with h | h
  · rcases le_total v (1 / 4) with h1 | h1
    · exact (cell_big_one hη hη').trans
        (ell_cell hη0 hη' hv h1 (by norm_num) (by norm_num) (by linarith) h)
    rcases le_total v 0.7 with h2 | h2
    · refine (cell_big (r0 := 1.25) (S0 := 2.56) (S1 := 0.5756) (s := 0.6442) hη hη' (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
        (sinh_sq_bounds (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
        (le_sinh_sq_of (by norm_num) (by norm_num)) (by norm_num)).trans
        (ell_cell hη0 hη' hv h2 (by norm_num) (by norm_num) (by linarith) h)
    · refine (cell_big (r0 := 1.7) (S0 := 6.9) (S1 := 1.5512) (s := 0.863) hη hη' (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
        (sinh_sq_bounds (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
        (le_sinh_sq_of (by norm_num) (by norm_num)) (by norm_num)).trans
        (ell_cell hη0 hη' hv hv' (by norm_num) (by norm_num) (by linarith) h)
  · have h3 : 2.09 ≤ r := by nlinarith [pi_gt_d2]
    have h4 := cell_big (η := η) (v1 := 1.042) (r0 := 2.09) (S0 := 15) (S1 := 1.5512) (s := 0.863)
      hη hη' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (sinh_sq_bounds (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
      (le_sinh_sq_of (by norm_num) (by norm_num)) (by norm_num)
    have h7 := ell_anti one_pos hη0 hv hv' (by linarith [pi_gt_three])
    refine le_trans ?_ (sub_le_sub_right h7 _)
    refine ell_sub_of (quot_ge_of_le (η0 := 1) (s := 0.863) (S := 1.5512) (by norm_num) (by norm_num)
      (by norm_num) hη hη' (by norm_num) (by norm_num)
      (sinh_sq_bounds (by norm_num) (by norm_num) (by norm_num)))
      (quot_le_one_div (S := 15) (by norm_num) ?_)
      ((mul_le_mul_of_nonneg_right exp_fifth (by norm_num)).trans (by norm_num))
    exact (le_sinh_sq_of (v := 2.09) (by norm_num) (by norm_num)).trans
      (pow_le_pow_left₀ (sinh_nonneg_iff.2 (by norm_num)) (sinh_le_sinh.2 h3) 2)

/-! ### The general bound -/

theorem ell_sub_eq {σ μ η z w : ℝ} (hσ : 0 < σ) (hσμ : σ ≤ μ) (hη : 0 ≤ η) (hη' : η ≤ 1.5)
    (hz : 0 < z) (hz' : z * μ ≤ 1.042) (h : σ = μ ∨ w = z + 1 / μ) (hw : z + 1 / μ ≤ w) :
    ell 1 η (z * μ) - ell 1 η (w * μ) ≤ ell σ (η * μ) z - ell σ (η * μ) w := by
  have hμ := hσ.trans_le hσμ
  have e : ∀ r, ell μ (η * μ) r = ell 1 η (r * μ) := fun r => by
    rw [ell_eq hμ, mul_div_cancel_right₀ _ hμ.ne']
  rw [← e, ← e]
  rcases h with rfl | rfl
  · exact le_rfl
  · refine ell_sub_mono hσ hσμ (by positivity) hz (le_add_of_nonneg_right (by positivity)) ?_
    have h1 : (z + 1 / μ) * (η * μ) = (z * μ + 1) * η := by field_simp
    rw [h1]
    have : (z * μ + 1) * η ≤ 2.042 * 1.5 :=
      mul_le_mul (by linarith) hη' hη (by norm_num)
    linarith [pi_gt_d2]

theorem add_one_le_mul {μ z w : ℝ} (hμ : 0 < μ) (hw : z + 1 / μ ≤ w) : z * μ + 1 ≤ w * μ := by
  have := mul_le_mul_of_nonneg_right hw hμ.le
  rwa [add_mul, one_div, inv_mul_cancel₀ hμ.ne'] at this

/-- **The lower bound for one factor**, for `θ = η μ` with `η ≤ 1`. -/
theorem ell_sub_ge {σ μ η z w : ℝ} (hσ : 0 < σ) (hσμ : σ ≤ μ) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hz : 0 < z) (hz' : z * μ ≤ 1.042) (h : σ = μ ∨ w = z + 1 / μ) (hw : z + 1 / μ ≤ w) :
    0.12 * η ^ 2 ≤ ell σ (η * μ) z - ell σ (η * μ) w :=
  (ell_one_sub_ge hη hη' (mul_pos hz (hσ.trans_le hσμ)) hz' (add_one_le_mul (hσ.trans_le hσμ) hw)).trans
    (ell_sub_eq hσ hσμ hη (by linarith) hz hz' h hw)

/-- **The lower bound for one factor**, for `θ = η μ` with `1 ≤ η ≤ 1.5`. -/
theorem ell_sub_ge_big {σ μ η z w : ℝ} (hσ : 0 < σ) (hσμ : σ ≤ μ) (hη : 1 ≤ η) (hη' : η ≤ 1.5)
    (hz : 0 < z) (hz' : z * μ ≤ 1.042) (h : σ = μ ∨ w = z + 1 / μ) (hw : z + 1 / μ ≤ w) :
    0.1 ≤ ell σ (η * μ) z - ell σ (η * μ) w :=
  (ell_one_sub_ge_big hη hη' (mul_pos hz (hσ.trans_le hσμ)) hz'
    (add_one_le_mul (hσ.trans_le hσμ) hw)).trans
    (ell_sub_eq hσ hσμ (by linarith) hη' hz hz' h hw)

end BBKQProductMonotonicity
