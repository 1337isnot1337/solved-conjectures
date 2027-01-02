import Conjectures.BBKQProductMonotonicity.Hyperbolic

/-!
# The damping of one factor

For one hyperbolic sine, `ell σ θ r = log |sinh (r (σ + i θ))| - log (sinh (r σ))`. In the
written proof this is `d_η`. This file computes its derivative in `r` and proves the monotonicity
statements of Section 5 (Lemma 5.1) and a quadratic upper bound (Lemma 5.4).
-/

namespace BBKQProductMonotonicity

open Real

/-- The function `d_η` of the written proof, in the variables `σ`, `θ`, `r`. -/
noncomputable def ell (σ θ r : ℝ) : ℝ := 1 / 2 * log (1 + sin (r * θ) ^ 2 / sinh (r * σ) ^ 2)

/-- `-r` times the derivative of `ell σ θ` at `r`, where `y = r θ` and `v = r σ`. -/
noncomputable def decay (y v : ℝ) : ℝ :=
  sin y * (sin y * (v * cosh v / sinh v) - y * cos y) / (sinh v ^ 2 + sin y ^ 2)

theorem ell_nonneg (σ θ r : ℝ) : 0 ≤ ell σ θ r :=
  mul_nonneg (by norm_num) (log_nonneg (by have : 0 ≤ sin (r * θ) ^ 2 / sinh (r * σ) ^ 2 := by positivity
                                           linarith))

theorem ell_eq {σ θ r : ℝ} (hσ : 0 < σ) : ell σ θ r = ell 1 (θ / σ) (r * σ) := by
  rw [ell, ell, mul_one]
  congr 5
  field_simp

theorem hasDerivAt_ell {σ θ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) :
    HasDerivAt (ell σ θ) (-(decay (r * θ) (r * σ) / r)) r := by
  have hS : 0 < sinh (r * σ) := sinh_pos_iff.2 (mul_pos hr hσ)
  have h1 : HasDerivAt (fun r => sinh (r * σ) ^ 2) (2 * sinh (r * σ) * (cosh (r * σ) * σ)) r := by
    exact ((hasDerivAt_mul_const σ).sinh.pow 2).congr_deriv (by simp)
  have h2 : HasDerivAt (fun r => sin (r * θ) ^ 2) (2 * sin (r * θ) * (cos (r * θ) * θ)) r := by
    exact ((hasDerivAt_mul_const θ).sin.pow 2).congr_deriv (by simp)
  have h3 := (((h2.div h1 (by positivity)).const_add 1).log
    (by have : 0 ≤ sin (r * θ) ^ 2 / sinh (r * σ) ^ 2 := by positivity
        simp only [Pi.div_apply]
        linarith)).const_mul (1 / 2)
  refine h3.congr_deriv ?_
  simp only [Pi.div_apply]
  rw [decay]
  have h4 : sinh (r * σ) ^ 2 + sin (r * θ) ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-! ### Two functions of `v coth v - 1` -/

theorem hasDerivAt_mul_coth {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun v => v * cosh v / sinh v) ((sinh v * cosh v - v) / sinh v ^ 2) v := by
  have hS : sinh v ≠ 0 := (sinh_pos_iff.2 hv).ne'
  refine (((hasDerivAt_id v).mul (hasDerivAt_cosh v)).div (hasDerivAt_sinh v) hS).congr_deriv ?_
  change ((1 * cosh v + v * sinh v) * sinh v - v * cosh v * cosh v) / sinh v ^ 2 = _
  congr 1
  linear_combination (-v) * cosh_sq v

theorem mul_coth_sub_le {v w : ℝ} (hv : 0 < v) (hvw : v ≤ w) :
    w * cosh w / sinh w - v * cosh v / sinh v ≤ (sinh w ^ 2 - sinh v ^ 2) / 3 := by
  have hm : MonotoneOn (fun v => sinh v ^ 2 / 3 - v * cosh v / sinh v) (Set.Ioi 0) := by
    have hd : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun v => sinh v ^ 2 / 3 - v * cosh v / sinh v)
        (2 * sinh x * cosh x / 3 - (sinh x * cosh x - x) / sinh x ^ 2) x := fun x hx => by
      refine HasDerivAt.sub ?_ (hasDerivAt_mul_coth hx)
      exact (((hasDerivAt_sinh x).pow 2).div_const 3).congr_deriv (by simp)
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx => ?_
    rw [interior_Ioi] at hx
    rw [(hd x hx).deriv, sub_nonneg, div_le_div_iff₀ (pow_pos (sinh_pos_iff.2 hx) 2) three_pos]
    have h1 := four_sinh_le (show 0 ≤ 2 * x from mul_nonneg two_pos.le (le_of_lt hx))
    rw [sinh_two_mul, cosh_two_mul, cosh_sq] at h1
    nlinarith
  have := hm hv (hv.trans_le hvw) hvw
  simp only at this
  linarith

theorem mul_coth_sub_mul_le {v w : ℝ} (hv : 0 < v) (hvw : v ≤ w) :
    (w * cosh w / sinh w - 1) * sinh v ^ 2 ≤ (v * cosh v / sinh v - 1) * sinh w ^ 2 := by
  have hm : AntitoneOn (fun v => (v * cosh v / sinh v - 1) / sinh v ^ 2) (Set.Ioi 0) := by
    have hd : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun v => (v * cosh v / sinh v - 1) / sinh v ^ 2)
        (((sinh x * cosh x - x) / sinh x ^ 2 * sinh x ^ 2 - (x * cosh x / sinh x - 1) *
          (2 * sinh x * cosh x)) / (sinh x ^ 2) ^ 2) x := fun x hx => by
      have hS : sinh x ^ 2 ≠ 0 := (pow_pos (sinh_pos_iff.2 hx) 2).ne'
      refine ((hasDerivAt_mul_coth hx).sub_const 1).div ?_ hS
      exact ((hasDerivAt_sinh x).pow 2).congr_deriv (by simp)
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx => ?_
    rw [interior_Ioi] at hx
    have hS := sinh_pos_iff.2 hx
    rw [(hd x hx).deriv]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    have h1 := three_sinh_le (show 0 ≤ 2 * x from mul_nonneg two_pos.le (le_of_lt hx))
    rw [sinh_two_mul, cosh_two_mul, cosh_sq] at h1
    have h2 : (sinh x * cosh x - x) / sinh x ^ 2 * sinh x ^ 2 - (x * cosh x / sinh x - 1) *
        (2 * sinh x * cosh x) = 3 * (sinh x * cosh x) - x - 2 * x * cosh x ^ 2 := by
      field_simp
      ring
    rw [h2, cosh_sq]
    nlinarith
  have := hm hv (hv.trans_le hvw) hvw
  simp only at this
  rwa [div_le_div_iff₀ (pow_pos (sinh_pos_iff.2 (hv.trans_le hvw)) 2)
    (pow_pos (sinh_pos_iff.2 hv) 2)] at this

theorem one_le_mul_coth {v : ℝ} (hv : 0 < v) : 1 ≤ v * cosh v / sinh v := by
  rw [le_div_iff₀ (sinh_pos_iff.2 hv), one_mul]
  exact sinh_le_mul_cosh hv.le

/-! ### Properties of `decay` -/

theorem decay_nonneg {y v : ℝ} (hy : 0 ≤ y) (hy' : y ≤ π) (hv : 0 < v) : 0 ≤ decay y v := by
  have h1 := sin_nonneg_of_nonneg_of_le_pi hy hy'
  have h2 := sin_cube_le hy hy'
  have h3 := one_le_mul_coth hv
  refine div_nonneg (mul_nonneg h1 ?_) (by positivity)
  nlinarith [pow_nonneg h1 3]

/-- The main step of Lemma 5.1. -/
theorem decay_anti {y v w : ℝ} (hy : 0 ≤ y) (hy' : y ≤ π) (hv : 0 < v) (hvw : v ≤ w) :
    decay y w ≤ decay y v := by
  have h1 := sin_nonneg_of_nonneg_of_le_pi hy hy'
  have h2 := sin_cube_le hy hy'
  have h3 := mul_coth_sub_le hv hvw
  have h4 := mul_coth_sub_mul_le hv hvw
  have hSv := sinh_pos_iff.2 hv
  have hSw := sinh_pos_iff.2 (hv.trans_le hvw)
  have h5 : sinh v ^ 2 ≤ sinh w ^ 2 := pow_le_pow_left₀ hSv.le (sinh_le_sinh.2 hvw) 2
  rw [decay, decay, div_le_div_iff₀ (by positivity) (by positivity)]
  set C := v * cosh v / sinh v
  set D := w * cosh w / sinh w
  set s := sin y
  have h6 : 0 ≤ (s - y * cos y - s ^ 3 / 3) * (sinh w ^ 2 - sinh v ^ 2) :=
    mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h5)
  have h7 : 0 ≤ s ^ 3 * ((sinh w ^ 2 - sinh v ^ 2) / 3 - (D - C)) :=
    mul_nonneg (pow_nonneg h1 3) (sub_nonneg.2 h3)
  have h8 : 0 ≤ s * ((C - 1) * sinh w ^ 2 - (D - 1) * sinh v ^ 2) :=
    mul_nonneg h1 (sub_nonneg.2 h4)
  have h9 : 0 ≤ s * (s * (C - 1) * sinh w ^ 2 - s * (D - 1) * sinh v ^ 2 +
      (s - y * cos y) * (sinh w ^ 2 - sinh v ^ 2) + s ^ 3 * (C - D)) :=
    mul_nonneg h1 (by nlinarith)
  nlinarith

theorem decay_le {y v : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 0.6) (hv : 0 < v) :
    decay y v ≤ 0.345 * y ^ 2 := by
  have h1 := sin_nonneg_of_nonneg_of_le_pi hy (by linarith [pi_gt_three])
  have h2 := sin_sub_le hy hy'
  have hSv := sinh_pos_iff.2 hv
  have h3 : v * cosh v / sinh v ≤ 1 + v ^ 2 / 3 := (div_le_iff₀ hSv).2 (mul_cosh_le hv.le)
  have h4 : v ^ 2 ≤ sinh v ^ 2 := pow_le_pow_left₀ hv.le (self_le_sinh_iff.2 hv.le) 2
  have h5 : sin y ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ h1 (sin_le hy) 2
  rw [decay, div_le_iff₀ (by positivity)]
  have h6 : sin y * (v * cosh v / sinh v) - y * cos y ≤
      sin y * (sinh v ^ 2 / 3) + 0.345 * y ^ 2 * sin y := by
    nlinarith
  calc _ ≤ sin y * (sin y * (sinh v ^ 2 / 3) + 0.345 * y ^ 2 * sin y) :=
        mul_le_mul_of_nonneg_left h6 h1
    _ = sin y ^ 2 * (sinh v ^ 2 / 3) + 0.345 * y ^ 2 * sin y ^ 2 := by ring
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right h5 (sq_nonneg (sinh v))]

/-! ### Consequences for `ell` -/

/-- `ell` decreases in `r` as long as `r θ ≤ π`. -/
theorem ell_anti {σ θ z w : ℝ} (hσ : 0 < σ) (hθ : 0 ≤ θ) (hz : 0 < z) (hzw : z ≤ w)
    (hw : w * θ ≤ π) : ell σ θ w ≤ ell σ θ z := by
  have hpos : ∀ x ∈ Set.Icc z w, 0 < x := fun x hx => hz.trans_le hx.1
  have hm : AntitoneOn (ell σ θ) (Set.Icc z w) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc z w)
      (fun x hx => (hasDerivAt_ell hσ (hpos x hx)).continuousAt.continuousWithinAt)
      (fun x hx => (hasDerivAt_ell hσ
        (hpos x (interior_subset hx))).differentiableAt.differentiableWithinAt) fun x hx => ?_
    have hx' := interior_subset hx
    have h0 := hpos x hx'
    rw [(hasDerivAt_ell hσ h0).deriv, neg_nonpos]
    exact div_nonneg (decay_nonneg (by positivity)
      ((mul_le_mul_of_nonneg_right hx'.2 hθ).trans hw) (by positivity)) h0.le
  exact hm (Set.left_mem_Icc.2 hzw) (Set.right_mem_Icc.2 hzw) hzw

/-- **Lemma 5.1** for one factor: the difference decreases in `σ`. -/
theorem ell_sub_mono {σ μ θ z w : ℝ} (hσ : 0 < σ) (hσμ : σ ≤ μ) (hθ : 0 ≤ θ) (hz : 0 < z)
    (hzw : z ≤ w) (hw : w * θ ≤ π) :
    ell μ θ z - ell μ θ w ≤ ell σ θ z - ell σ θ w := by
  have hpos : ∀ x ∈ Set.Icc z w, 0 < x := fun x hx => hz.trans_le hx.1
  have hμ := hσ.trans_le hσμ
  have hd : ∀ x ∈ Set.Icc z w, HasDerivAt (fun x => ell σ θ x - ell μ θ x)
      (-(decay (x * θ) (x * σ) / x) - -(decay (x * θ) (x * μ) / x)) x := fun x hx =>
    (hasDerivAt_ell hσ (hpos x hx)).sub (hasDerivAt_ell hμ (hpos x hx))
  have hm : AntitoneOn (fun x => ell σ θ x - ell μ θ x) (Set.Icc z w) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc z w)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx => ?_
    have hx' := interior_subset hx
    have h0 := hpos x hx'
    rw [(hd x hx').deriv]
    have := div_le_div_of_nonneg_right (decay_anti (y := x * θ) (v := x * σ) (w := x * μ)
      (by positivity) ((mul_le_mul_of_nonneg_right hx'.2 hθ).trans hw) (by positivity)
      (mul_le_mul_of_nonneg_left hσμ h0.le)) h0.le
    linarith
  have := hm (Set.left_mem_Icc.2 hzw) (Set.right_mem_Icc.2 hzw) hzw
  simp only at this
  linarith

/-- The upper bound of Lemma 5.4 (ii) for one factor. -/
theorem ell_sub_le {σ θ z w : ℝ} (hσ : 0 < σ) (hθ : 0 ≤ θ) (hz : 0 < z) (hzw : z ≤ w)
    (hw : w * θ ≤ 0.6) : ell σ θ z - ell σ θ w ≤ 0.1725 * θ ^ 2 * (w ^ 2 - z ^ 2) := by
  have hpos : ∀ x ∈ Set.Icc z w, 0 < x := fun x hx => hz.trans_le hx.1
  have hd : ∀ x ∈ Set.Icc z w, HasDerivAt (fun x => ell σ θ x + 0.1725 * θ ^ 2 * x ^ 2)
      (-(decay (x * θ) (x * σ) / x) + 0.1725 * θ ^ 2 * (2 * x)) x := fun x hx =>
    (hasDerivAt_ell hσ (hpos x hx)).add (by simpa using (hasDerivAt_pow 2 x).const_mul _)
  have hm : MonotoneOn (fun x => ell σ θ x + 0.1725 * θ ^ 2 * x ^ 2) (Set.Icc z w) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc z w)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx => ?_
    have hx' := interior_subset hx
    have h0 := hpos x hx'
    rw [(hd x hx').deriv]
    have h1 := decay_le (y := x * θ) (v := x * σ) (by positivity)
      ((mul_le_mul_of_nonneg_right hx'.2 hθ).trans hw) (by positivity)
    have h2 : decay (x * θ) (x * σ) / x ≤ 0.345 * θ ^ 2 * x := by
      rw [div_le_iff₀ h0]
      linarith
    linarith
  have := hm (Set.left_mem_Icc.2 hzw) (Set.right_mem_Icc.2 hzw) hzw
  simp only at this
  linarith

/-- The upper bound of Lemma 5.4 (i) for one factor. -/
theorem ell_le {σ θ r : ℝ} : ell σ θ r ≤ 1 / 2 * (sin (r * θ) ^ 2 / sinh (r * σ) ^ 2) := by
  have h0 : 0 ≤ sin (r * θ) ^ 2 / sinh (r * σ) ^ 2 := by positivity
  have := log_le_sub_one_of_pos (show 0 < 1 + sin (r * θ) ^ 2 / sinh (r * σ) ^ 2 by linarith)
  rw [ell]
  linarith

end BBKQProductMonotonicity
