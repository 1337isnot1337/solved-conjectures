import Conjectures.BBKQProductMonotonicity.FactorSums

/-!
# The function `log coth`

`Lc v = log coth v` is the largest value of `ell` for `v = r σ`. This module has its elementary
bounds, the lower bound `ell ≥ sin² (r θ) Lc (r σ)`, and the bounds for sums over the factors.
-/

namespace BBKQProductMonotonicity

open Real Finset

/-- `log coth v`. -/
noncomputable def Lc (v : ℝ) : ℝ := log (cosh v / sinh v)

theorem Lc_eq {v : ℝ} (hv : 0 < v) : Lc v = 1 / 2 * log (1 + 1 / sinh v ^ 2) := by
  have hS := sinh_pos_iff.2 hv
  have h1 : 1 + 1 / sinh v ^ 2 = (cosh v / sinh v) ^ 2 := by
    rw [div_pow, cosh_sq]; field_simp
  rw [h1, log_pow, Lc]; push_cast; ring

theorem Lc_pos {v : ℝ} (hv : 0 < v) : 0 < Lc v := by
  have hS := sinh_pos_iff.2 hv
  rw [Lc_eq hv]
  have : 0 < log (1 + 1 / sinh v ^ 2) := by
    have h : 0 < 1 / sinh v ^ 2 := by positivity
    exact log_pos (by linarith)
  positivity

theorem Lc_anti {v w : ℝ} (hv : 0 < v) (h : v ≤ w) : Lc w ≤ Lc v := by
  have hS := sinh_pos_iff.2 hv
  have hw := hv.trans_le h
  rw [Lc_eq hv, Lc_eq hw]
  have h1 : sinh v ≤ sinh w := sinh_le_sinh.2 h
  have h2 : 1 / sinh w ^ 2 ≤ 1 / sinh v ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hS.le h1 2)
  have h3 : 0 < 1 / sinh w ^ 2 := by have := sinh_pos_iff.2 hw; positivity
  have := log_le_log (by linarith) (add_le_add_right h2 1)
  linarith

theorem ell_le_Lc {σ r θ : ℝ} (hv : 0 < r * σ) : ell σ θ r ≤ Lc (r * σ) := by
  have hS := sinh_pos_iff.2 hv
  rw [Lc_eq hv, ell]
  have h1 : sin (r * θ) ^ 2 / sinh (r * σ) ^ 2 ≤ 1 / sinh (r * σ) ^ 2 :=
    div_le_div_of_nonneg_right (sin_sq_le_one _) (by positivity)
  have h2 : 0 ≤ sin (r * θ) ^ 2 / sinh (r * σ) ^ 2 := by positivity
  have := log_le_log (by linarith) (add_le_add_right h1 1)
  linarith

/-- The chord of the concave function `t ↦ log (1 + c t)`. -/
theorem mul_log_le {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t * log (1 + c) ≤ log (1 + c * t) := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (x := 1 + c) (y := 1)
    (show 0 < 1 + c by linarith) (show (0 : ℝ) < 1 by norm_num) ht (sub_nonneg.2 ht') (by ring)
  simp only [smul_eq_mul, log_one, mul_zero, add_zero] at h
  calc _ ≤ _ := h
    _ = _ := by ring_nf

theorem sin_sq_mul_Lc_le {σ r θ : ℝ} (hv : 0 < r * σ) :
    sin (r * θ) ^ 2 * Lc (r * σ) ≤ ell σ θ r := by
  have hS := sinh_pos_iff.2 hv
  have h := mul_log_le (c := 1 / sinh (r * σ) ^ 2) (by positivity) (sq_nonneg (sin (r * θ)))
    (sin_sq_le_one _)
  rw [Lc_eq hv, ell]
  have e : 1 / sinh (r * σ) ^ 2 * sin (r * θ) ^ 2 = sin (r * θ) ^ 2 / sinh (r * σ) ^ 2 := by ring
  rw [e] at h
  linarith

theorem hasDerivAt_Lc {v : ℝ} (hv : 0 < v) : HasDerivAt Lc (-(1 / (sinh v * cosh v))) v := by
  have hS := sinh_pos_iff.2 hv
  have hC := cosh_pos v
  refine (((hasDerivAt_cosh v).div (hasDerivAt_sinh v) hS.ne').log
    (div_pos hC hS).ne').congr_deriv ?_
  have := cosh_sq v
  simp only [Pi.div_apply]
  field_simp
  linarith

/-- A lower bound near `0`. -/
theorem le_Lc {v : ℝ} (hv : 0 < v) (hv' : v ≤ 1.05) : -log v + v ^ 2 / 4 ≤ Lc v := by
  have hS := sinh_pos_iff.2 hv
  have h1 : exp (v ^ 2 / 4) * sinh v ≤ v * cosh v := by
    have h2 := le_mul_cosh hv.le
    have h3 : exp (v ^ 2 / 4) ≤ 1 + v ^ 2 / 3 - v ^ 4 / 45 := by
      have hp : v ^ 2 ≤ 1.1025 := by nlinarith
      have h4 := exp_le_cubic' (x := v ^ 2 / 4) (by positivity) (by linarith)
      refine h4.trans ?_
      rw [show v ^ 4 = (v ^ 2) ^ 2 by ring]
      have h0 : 0 ≤ v ^ 2 := sq_nonneg v
      generalize v ^ 2 = p at *
      nlinarith [mul_nonneg h0 (sub_nonneg.2 hp), mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 hp)]
    exact (mul_le_mul_of_nonneg_right h3 hS.le).trans h2
  have h5 : exp (v ^ 2 / 4) / v ≤ cosh v / sinh v := by
    rw [div_le_div_iff₀ hv hS]; linarith
  have h6 := log_le_log (by positivity) h5
  rw [log_div (exp_pos _).ne' hv.ne', log_exp] at h6
  rw [Lc]; linarith

theorem Lc_le {v : ℝ} (hv : 0 < v) : Lc v ≤ -log v + v ^ 2 / 3 := by
  have hS := sinh_pos_iff.2 hv
  have h1 : cosh v / sinh v ≤ (1 + v ^ 2 / 3) / v := by
    rw [div_le_div_iff₀ hS hv]; linarith [mul_cosh_le hv.le]
  have h2 := log_le_log (div_pos (cosh_pos v) hS) h1
  rw [log_div (by positivity) hv.ne'] at h2
  have h3 := log_le_sub_one_of_pos (show 0 < 1 + v ^ 2 / 3 by positivity)
  rw [Lc]; linarith

/-- `Lc v + log v / 2` decreases on `(0, 1.0417]`. -/
theorem Lc_scale {v w : ℝ} (hv : 0 < v) (h : v ≤ w) (hw : w ≤ 1.0417) :
    Lc w + 1 / 2 * log (w / v) ≤ Lc v := by
  have hw0 := hv.trans_le h
  have key : AntitoneOn (fun x => Lc x + 1 / 2 * log x) (Set.Icc v w) := by
    have hd : ∀ x, 0 < x → HasDerivAt (fun x => Lc x + 1 / 2 * log x)
        (-(1 / (sinh x * cosh x)) + 1 / 2 * x⁻¹) x := fun x hx =>
      (hasDerivAt_Lc hx).add ((hasDerivAt_log hx.ne').const_mul _)
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x hx => (hd x (hv.trans_le hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => ?_) (fun x hx => ?_)
    · rw [interior_Icc] at hx
      exact (hd x (hv.trans hx.1)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hx
      have hx0 := hv.trans hx.1
      rw [(hd x hx0).deriv]
      have hS := sinh_pos_iff.2 hx0
      have hC := cosh_pos x
      have hx1 : x ≤ 1.0417 := hx.2.le.trans hw
      have h1 : sinh x * cosh x ≤ 2 * x := by
        have h2 := mul_cosh_le hx0.le
        have h3 := sinh_sq_le hx0.le (by linarith)
        have hp : x ^ 2 ≤ 1.0852 := by nlinarith
        have h4 : x * (sinh x * cosh x) ≤ x * (2 * x) := by
          have : x * (sinh x * cosh x) ≤ (1 + x ^ 2 / 3) * sinh x ^ 2 := by nlinarith
          refine this.trans ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_)
          have h0 : 0 < x ^ 2 := by positivity
          rw [show x * (2 * x) = x ^ 2 * 2 by ring,
            show x ^ 4 = (x ^ 2) ^ 2 by ring]
          clear h2 h3 this
          generalize x ^ 2 = p at *
          nlinarith [mul_nonneg h0.le (sub_nonneg.2 hp),
            mul_nonneg (mul_nonneg h0.le h0.le) (sub_nonneg.2 hp),
            mul_nonneg (mul_nonneg (mul_nonneg h0.le h0.le) h0.le) (sub_nonneg.2 hp)]
        exact le_of_mul_le_mul_left h4 hx0
      have h5 : 1 / (2 * x) ≤ 1 / (sinh x * cosh x) :=
        one_div_le_one_div_of_le (by positivity) h1
      have h6 : 1 / (2 * x) = 1 / 2 * x⁻¹ := by field_simp
      linarith
  have h1 := key (Set.left_mem_Icc.2 h) (Set.right_mem_Icc.2 h) h
  simp only at h1
  rw [log_div hw0.ne' hv.ne']
  linarith

/-- An upper bound with exponentials, good for `v ≥ 0.6`. -/
theorem Lc_le_exp {v : ℝ} (hv : 0.6 ≤ v) :
    Lc v ≤ 2 * exp (-(2 * v)) + 0.76 * exp (-(6 * v)) := by
  set q := exp (-(2 * v)) with hq
  have hq0 : 0 < q := exp_pos _
  have hq1 : q ≤ 0.302 := by
    have h1 : q ≤ exp (-1.2) := exp_le_exp.2 (by linarith)
    have h2 : 3.3125 ≤ exp 1.2 := by
      have := sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1.2 by norm_num) 7
      simp only [sum_range_succ, sum_range_zero, Nat.factorial] at this
      norm_num at this ⊢
      linarith
    rw [exp_neg] at h1
    exact (h1.trans (inv_anti₀ (by norm_num) h2)).trans (by norm_num)
  have e1 : exp (-(6 * v)) = q ^ 3 := by rw [hq, ← exp_nat_mul]; ring_nf
  have hv0 : 0 < v := by linarith
  have hS := sinh_pos_iff.2 hv0
  have e2 : cosh v / sinh v = (1 + q) / (1 - q) := by
    have h3 : exp (-v) = q * exp v := by rw [hq, ← exp_add]; ring_nf
    have h4 := exp_pos v
    have h5 : 0 < 1 - q := by linarith
    rw [cosh_eq, sinh_eq, h3, div_div_div_cancel_right₀ two_ne_zero,
      show exp v + q * exp v = (1 + q) * exp v by ring,
      show exp v - q * exp v = (1 - q) * exp v by ring, mul_div_mul_right _ _ h4.ne']
  rw [Lc, e1, e2]
  rw [log_le_iff_le_exp (by apply div_pos <;> linarith), div_le_iff₀ (by linarith)]
  have h6 := sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 * q + 0.76 * q ^ 3 by positivity) 5
  simp only [sum_range_succ, sum_range_zero, Nat.factorial] at h6
  have h7 : 1 + q ≤ (1 + 2 * q + 2 * q ^ 2 + 2.0933 * q ^ 3 + 2.1866 * q ^ 4 + 1.52 * q ^ 5) * (1 - q) := by
    have h8 : 0 ≤ q ^ 3 * (0.0933 + 0.0933 * q - 0.6666 * q ^ 2 - 1.52 * q ^ 3) := by
      refine mul_nonneg (by positivity) ?_
      have h9 : 0 ≤ q * (0.302 - q) := mul_nonneg hq0.le (by linarith)
      have h10 : 0 ≤ q ^ 2 * (0.302 - q) := mul_nonneg (sq_nonneg q) (by linarith)
      linarith
    linarith
  refine h7.trans (mul_le_mul_of_nonneg_right (le_trans ?_ h6) (by linarith))
  norm_num
  have h9 : 0 ≤ q ^ 5 := by positivity
  have h10 : 0 ≤ q ^ 6 := by positivity
  have h11 : 0 ≤ q ^ 7 := by positivity
  have h12 : 0 ≤ q ^ 8 := by positivity
  have h13 : 0 ≤ q ^ 9 := by positivity
  have h14 : 0 ≤ q ^ 10 := by positivity
  have h15 : 0 ≤ q ^ 12 := by positivity
  ring_nf
  nlinarith [pow_pos hq0 3, pow_pos hq0 4]

/-! ### Sums of `Lc` -/

/-- The mean of `e^(-2 x)` on `[0, P]`. -/
noncomputable def meanExp (x : ℝ) : ℝ := (1 - exp (-(2 * x))) / (2 * x)

theorem meanExp_anti {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : meanExp y ≤ meanExp x := by
  have hy := hx.trans_le h
  have h1 := convexOn_exp.2 (x := 0) (y := -(2 * y)) (Set.mem_univ _) (Set.mem_univ _)
    (show 0 ≤ 1 - x / y by rw [sub_nonneg, div_le_one hy]; exact h) (show 0 ≤ x / y by positivity)
    (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at h1
  have e : x / y * -(2 * y) = -(2 * x) := by field_simp
  rw [e] at h1
  rw [meanExp, meanExp, div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : x / y * (1 - exp (-(2 * y))) ≤ 1 - exp (-(2 * x)) := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hy.le
  rw [← mul_assoc, mul_div_cancel₀ _ hy.ne'] at h3
  nlinarith

theorem sum_exp_le_meanExp (n : ℕ) {c s : ℝ} (hc : 0 < c) (hs : 0 < s) (hn : 0 < n) :
    ∑ i ∈ range n, exp (-(2 * c * (zz i * s))) ≤ n * meanExp (c * (n * s)) := by
  have hcs : 0 < c * s := by positivity
  have hq : exp (-(2 * (c * s))) < 1 := by rw [← exp_zero]; exact exp_lt_exp.2 (by linarith)
  have h1 : ∀ i ∈ range n, exp (-(2 * c * (zz i * s))) ≤ exp (-(c * s)) * exp (-(2 * (c * s))) ^ i := by
    intro i _
    rw [← exp_nat_mul, ← exp_add, zz]
    exact exp_le_exp.2 (by nlinarith)
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum, geom_sum_eq hq.ne, ← exp_nat_mul, meanExp]
  have h2 : c * s ≤ sinh (c * s) := self_le_sinh_iff.2 hcs.le
  have h3 : exp (-(c * s)) * ((exp ((n : ℝ) * -(2 * (c * s))) - 1) / (exp (-(2 * (c * s))) - 1)) =
      (1 - exp (-(2 * (c * (n * s))))) / (2 * sinh (c * s)) := by
    have h4 : 2 * sinh (c * s) * exp (-(c * s)) = 1 - exp (-(2 * (c * s))) := by
      rw [sinh_eq, mul_div_cancel₀ _ two_ne_zero, sub_mul, ← exp_add, ← exp_add]
      simp; ring_nf
    have h5 := sinh_pos_iff.2 hcs
    have h6 : exp ((n : ℝ) * -(2 * (c * s))) = exp (-(2 * (c * (n * s)))) := by ring_nf
    rw [h6, ← neg_div_neg_eq, neg_sub, neg_sub, ← h4, ← mul_div_assoc,
      div_eq_div_iff (by positivity) (by positivity)]
    ring
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h7 : 0 ≤ 1 - exp (-(2 * (c * (n * s)))) := by
    rw [sub_nonneg, ← exp_zero]; exact exp_le_exp.2 (by nlinarith [mul_pos hcs hn'])
  rw [h3, show (n : ℝ) * ((1 - exp (-(2 * (c * (n * s))))) / (2 * (c * (n * s)))) =
    (1 - exp (-(2 * (c * (n * s))))) / (2 * (c * s)) by field_simp]
  exact div_le_div_of_nonneg_left h7 (by positivity) (by linarith)

/-- The bound for the sum over the numerators. -/
theorem sum_Lc_le {n : ℕ} {w s w0 P : ℝ} (hn : 0 < n) (hs : 0 < s) (hw0 : 0.6 ≤ w0) (hw : w0 ≤ w)
    (hP : 0 < P) (hP' : P ≤ n * s) :
    ∑ i ∈ range n, Lc (w + zz i * s) ≤
      n * (2 * exp (-(2 * w0)) * meanExp P + 0.76 * exp (-(6 * w0)) * meanExp (3 * P)) := by
  have h1 : ∀ i ∈ range n, Lc (w + zz i * s) ≤
      2 * exp (-(2 * w0)) * exp (-(2 * 1 * (zz i * s))) +
        0.76 * exp (-(6 * w0)) * exp (-(2 * 3 * (zz i * s))) := by
    intro i _
    have hz : 0 < zz i * s := mul_pos (zz_pos i) hs
    have e1 : exp (-(2 * (w0 + zz i * s))) = exp (-(2 * w0)) * exp (-(2 * 1 * (zz i * s))) := by
      rw [← exp_add]; ring_nf
    have e2 : exp (-(6 * (w0 + zz i * s))) = exp (-(6 * w0)) * exp (-(2 * 3 * (zz i * s))) := by
      rw [← exp_add]; ring_nf
    refine (Lc_anti (by linarith) (add_le_add_left hw _)).trans ((Lc_le_exp (by linarith)).trans
      (le_of_eq ?_))
    rw [e1, e2]
    ring
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have h2 := sum_exp_le_meanExp n one_pos hs hn
  have h3 := sum_exp_le_meanExp n three_pos hs hn
  have h4 := meanExp_anti hP (show P ≤ 1 * (n * s) by linarith)
  have h5 := meanExp_anti (show 0 < 3 * P by positivity) (show 3 * P ≤ 3 * (n * s) by linarith)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h6 := h2.trans (mul_le_mul_of_nonneg_left h4 hn'.le)
  have h7 := h3.trans (mul_le_mul_of_nonneg_left h5 hn'.le)
  have h8 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 2 * exp (-(2 * w0)) by positivity)
  have h9 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ 0.76 * exp (-(6 * w0)) by positivity)
  exact (add_le_add h8 h9).trans (le_of_eq (by ring))

/-- Stirling's formula in the form needed here. -/
theorem sum_log_zz_le (n : ℕ) : ∑ i ∈ range n, log (zz i) ≤
    (n + 2) * log (n + 2) - n - 2 * log 2 + 1 / 16 - 1 / (8 * (n + 2)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ]
    have hm : (0 : ℝ) < n + 2 := by positivity
    have hm1 : (0 : ℝ) < n + 3 := by positivity
    have h1 : log (zz n) ≤ 1 / 2 * (log (n + 2) + log (n + 3)) + 1 / (8 * ((n + 2) * (n + 3))) := by
      have h2 : log (zz n) = 1 / 2 * log (zz n ^ 2) := by rw [log_pow]; push_cast; ring
      have h3 : zz n ^ 2 = (n + 2) * (n + 3) * (1 + 1 / (4 * ((n + 2) * (n + 3)))) := by
        rw [zz]; field_simp; ring
      have h4 := log_le_sub_one_of_pos
        (show (0 : ℝ) < 1 + 1 / (4 * ((n + 2) * (n + 3))) by positivity)
      rw [h2, h3, log_mul (by positivity) (by positivity), log_mul hm.ne' hm1.ne']
      have : 1 / (8 * (((n : ℝ) + 2) * (n + 3))) = 1 / 2 * (1 / (4 * ((n + 2) * (n + 3)))) := by
        field_simp; ring
      rw [this]; linarith
    have h5 : 1 ≤ ((n : ℝ) + 2 + 1 / 2) * (log (n + 3) - log (n + 2)) := by
      have h6 := le_log_one_add_of_nonneg (show (0 : ℝ) ≤ 1 / (n + 2) by positivity)
      have h7 : (1 : ℝ) + 1 / (n + 2) = (n + 3) / (n + 2) := by field_simp; ring
      rw [h7, log_div hm1.ne' hm.ne'] at h6
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h6 (by positivity))
      field_simp; ring
    have h8 : 1 / (8 * (((n : ℝ) + 2) * (n + 3))) = 1 / (8 * (n + 2)) - 1 / (8 * (n + 3)) := by
      field_simp; ring
    push_cast
    rw [show (n : ℝ) + 1 + 2 = n + 3 by ring]
    linarith

theorem sum_zz_sq_ge (n : ℕ) : (n : ℝ) ^ 3 / 3 ≤ ∑ i ∈ range n, zz i ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, zz]
    push_cast
    have : (0 : ℝ) ≤ n := by positivity
    nlinarith

/-- The lower bound for the full sum. -/
theorem le_sum_Lc {n : ℕ} {P : ℝ} (hn : 36 ≤ n) (hP : 0 < P) (hP' : P ≤ 1) :
    n * (1 - log P + P ^ 2 / 12) - 2 * log n - 0.8 ≤ ∑ i ∈ range n, Lc (zz i * (P / n)) := by
  have hn' : (36 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h1 : ∀ i ∈ range n, -log (zz i) - log P + log n + 1 / 4 * (P / n) ^ 2 * zz i ^ 2 ≤
      Lc (zz i * (P / n)) := by
    intro i hi
    have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast mem_range.1 hi
    have hz := zz_pos i
    have h2 := le_Lc (v := zz i * (P / n)) (by positivity) (by
      rw [← mul_div_assoc, div_le_iff₀ hn0, zz]
      nlinarith)
    rw [log_mul hz.ne' (by positivity), log_div hP.ne' hn0.ne'] at h2
    calc _ = -(log (zz i) + (log P - log n)) + (zz i * (P / n)) ^ 2 / 4 := by ring
      _ ≤ _ := h2
  refine le_trans ?_ (sum_le_sum h1)
  simp only [sum_add_distrib, sum_sub_distrib, sum_neg_distrib, ← mul_sum, sum_const, card_range,
    nsmul_eq_mul]
  have h3 := sum_log_zz_le n
  have h4 := mul_le_mul_of_nonneg_left (sum_zz_sq_ge n) (show 0 ≤ 1 / 4 * (P / n) ^ 2 by positivity)
  have h5 : 1 / 4 * (P / n) ^ 2 * ((n : ℝ) ^ 3 / 3) = n * (P ^ 2 / 12) := by field_simp; ring
  have h6 : log ((n : ℝ) + 2) ≤ log n + 2 / n := by
    have h7 : (n : ℝ) + 2 = n * (1 + 2 / n) := by field_simp
    rw [h7, log_mul hn0.ne' (by positivity)]
    linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 2 / n by positivity)]
  have h8 : ((n : ℝ) + 2) * log (n + 2) ≤ (n + 2) * (log n + 2 / n) :=
    mul_le_mul_of_nonneg_left h6 (by positivity)
  have h9 : ((n : ℝ) + 2) * (log n + 2 / n) = n * log n + 2 * log n + 2 + 4 / n := by
    field_simp; ring
  have h10 : 4 / (n : ℝ) ≤ 4 / 36 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn'
  have h11 := log_two_gt_d9
  have h12 : 0 ≤ 1 / (8 * ((n : ℝ) + 2)) := by positivity
  rw [h5] at h4
  linarith

end BBKQProductMonotonicity
