import Conjectures.BBKQProductMonotonicity.SineProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Inequalities for hyperbolic and trigonometric functions

Elementary one-variable inequalities for the saddle-point estimate. All of them follow by
comparing derivatives.
-/

namespace BBKQProductMonotonicity

open Real

theorem nonneg_of_hasDerivAt {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (h0 : 0 ≤ f 0)
    (h : ∀ x, 0 ≤ x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x :=
  le_of_hasDerivAt (f := fun _ => 0) (f' := fun _ => 0) (fun x => hasDerivAt_const x 0) hf h0 h hx

theorem sinh_le_mul_cosh {x : ℝ} (hx : 0 ≤ x) : sinh x ≤ x * cosh x := by
  have := nonneg_of_hasDerivAt (f := fun x => x * cosh x - sinh x) (f' := fun x => x * sinh x)
    (fun x => (((hasDerivAt_id x).mul (hasDerivAt_cosh x)).sub (hasDerivAt_sinh x)).congr_deriv (by
      change 1 * cosh x + x * sinh x - cosh x = _
      ring)) (by simp) (fun x hx => mul_nonneg hx (sinh_nonneg_iff.2 hx)) hx
  linarith

theorem one_add_le_cosh {x : ℝ} (hx : 0 ≤ x) : 1 + x ^ 2 / 2 ≤ cosh x := by
  have := nonneg_of_hasDerivAt (f := fun x => cosh x - (1 + 1 / 2 * x ^ (1 + 1)))
    (fun x => (hasDerivAt_cosh x).sub ((hasDerivAt_poly _ _ _).const_add 1)) (by simp)
    (fun x hx => by
      have := self_le_sinh_iff.2 hx
      norm_num
      linarith) hx
  norm_num at this
  linarith

theorem cube_le_sinh {x : ℝ} (hx : 0 ≤ x) : x + x ^ 3 / 6 ≤ sinh x := by
  have := nonneg_of_hasDerivAt (f := fun x => sinh x - (x + 1 / 6 * x ^ (2 + 1)))
    (fun x => (hasDerivAt_sinh x).sub ((hasDerivAt_id x).add (hasDerivAt_poly _ _ _))) (by simp)
    (fun x hx => by
      have := one_add_le_cosh hx
      norm_num
      linarith) hx
  norm_num at this
  linarith

/-- `v² (1 + v²/3) ≤ sinh² v`. -/
theorem le_sinh_sq {x : ℝ} (hx : 0 ≤ x) : x ^ 2 * (1 + x ^ 2 / 3) ≤ sinh x ^ 2 := by
  have h1 := cube_le_sinh hx
  have h2 : 0 ≤ x + x ^ 3 / 6 := by positivity
  nlinarith [pow_nonneg hx 6]

/-- `v coth v ≤ 1 + v²/3`. -/
theorem mul_cosh_le {x : ℝ} (hx : 0 ≤ x) : x * cosh x ≤ (1 + x ^ 2 / 3) * sinh x := by
  have := nonneg_of_hasDerivAt (f := fun x => (1 + 1 / 3 * x ^ (1 + 1)) * sinh x - x * cosh x)
    (fun x => (((hasDerivAt_poly _ _ _).const_add 1).mul (hasDerivAt_sinh x)).sub
      ((hasDerivAt_id x).mul (hasDerivAt_cosh x))) (by simp)
    (fun x hx => by
      have h1 := mul_nonneg hx (sub_nonneg.2 (sinh_le_mul_cosh hx))
      norm_num
      nlinarith) hx
  norm_num at this
  linarith

/-- `1 + v²/3 - v⁴/45 ≤ v coth v`. -/
theorem le_mul_cosh {x : ℝ} (hx : 0 ≤ x) :
    (1 + x ^ 2 / 3 - x ^ 4 / 45) * sinh x ≤ x * cosh x := by
  have key : ∀ x : ℝ, 0 ≤ x → 0 ≤ (1 + 4 / 15 * x ^ (1 + 1)) * sinh x -
      (x + -1 / 15 * x ^ (2 + 1)) * cosh x := fun x hx =>
    nonneg_of_hasDerivAt (f := fun x => (1 + 4 / 15 * x ^ (1 + 1)) * sinh x -
      (x + -1 / 15 * x ^ (2 + 1)) * cosh x)
      (fun x => (((hasDerivAt_poly _ _ _).const_add 1).mul (hasDerivAt_sinh x)).sub
        (((hasDerivAt_id x).add (hasDerivAt_poly _ _ _)).mul (hasDerivAt_cosh x))) (by simp)
      (fun x hx => by
        have h1 := mul_nonneg hx (sub_nonneg.2 (sinh_le_mul_cosh hx))
        have h2 := mul_nonneg (pow_nonneg hx 3) (sinh_nonneg_iff.2 hx)
        norm_num
        nlinarith) hx
  have := nonneg_of_hasDerivAt
    (f := fun x => x * cosh x - (1 + 1 / 3 * x ^ (1 + 1) + -1 / 45 * x ^ (3 + 1)) * sinh x)
    (fun x => ((hasDerivAt_id x).mul (hasDerivAt_cosh x)).sub
      ((((hasDerivAt_poly _ _ _).const_add 1).add (hasDerivAt_poly _ _ _)).mul
        (hasDerivAt_sinh x))) (by simp)
    (fun x hx => by
      have h1 := mul_nonneg hx (key x hx)
      norm_num at h1 ⊢
      nlinarith) hx
  norm_num at this
  linarith

/-- `3 sinh r ≤ r cosh r + 2 r`. -/
theorem three_sinh_le {x : ℝ} (hx : 0 ≤ x) : 3 * sinh x ≤ x * cosh x + 2 * x := by
  have key : ∀ x : ℝ, 0 ≤ x → 0 ≤ x * sinh x - 2 * cosh x + 2 := fun x hx =>
    nonneg_of_hasDerivAt (f := fun x => x * sinh x - 2 * cosh x + 2)
      (fun x => (((hasDerivAt_id x).mul (hasDerivAt_sinh x)).sub
        ((hasDerivAt_cosh x).const_mul 2)).add_const 2) (by norm_num)
      (fun x hx => by
        have := sinh_le_mul_cosh hx
        simp only [one_mul, id]
        linarith) hx
  have := nonneg_of_hasDerivAt (f := fun x => x * cosh x + 2 * x - 3 * sinh x)
    (fun x => (((hasDerivAt_id x).mul (hasDerivAt_cosh x)).add
      ((hasDerivAt_id x).const_mul 2)).sub ((hasDerivAt_sinh x).const_mul 3)) (by simp)
    (fun x hx => by
      have := key x hx
      simp only [one_mul, id, mul_one]
      linarith) hx
  linarith

/-- `4 sinh r ≤ 3 r + sinh r cosh r`. -/
theorem four_sinh_le {x : ℝ} (hx : 0 ≤ x) : 4 * sinh x ≤ 3 * x + sinh x * cosh x := by
  have := nonneg_of_hasDerivAt (f := fun x => 3 * x + sinh x * cosh x - 4 * sinh x)
    (fun x => (((hasDerivAt_id x).const_mul 3).add
      ((hasDerivAt_sinh x).mul (hasDerivAt_cosh x))).sub ((hasDerivAt_sinh x).const_mul 4))
    (by simp)
    (fun x hx => by
      have h1 := cosh_sq x
      have h2 := one_le_cosh x
      simp only [mul_one]
      nlinarith) hx
  linarith

/-! ### Taylor polynomials with remainder -/

/-- The Taylor polynomials of `cosh` and `sinh`. -/
noncomputable def coshT : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, x => coshT n x + x ^ (2 * n) / (2 * n).factorial

/-- The Taylor polynomials of `sinh`. -/
noncomputable def sinhT : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, x => sinhT n x + x ^ (2 * n + 1) / (2 * n + 1).factorial

theorem hasDerivAt_sinhT (n : ℕ) (x : ℝ) : HasDerivAt (sinhT n) (coshT n x) x := by
  induction n with
  | zero => exact hasDerivAt_const x 0
  | succ n ih =>
    refine ih.add ?_
    convert (hasDerivAt_pow (2 * n + 1) x).div_const ((2 * n + 1).factorial : ℝ) using 1
    rw [Nat.factorial_succ, Nat.add_sub_cancel]
    push_cast
    field_simp

theorem hasDerivAt_coshT (n : ℕ) (x : ℝ) : HasDerivAt (coshT (n + 1)) (sinhT n x) x := by
  induction n with
  | zero =>
    convert hasDerivAt_const x (1 : ℝ) using 1
    · ext y
      simp [coshT]
    · rfl
  | succ n ih =>
    refine ih.add ?_
    convert (hasDerivAt_pow (2 * (n + 1)) x).div_const ((2 * (n + 1)).factorial : ℝ) using 1
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Nat.factorial_succ (2 * n + 1), Nat.add_sub_cancel]
    push_cast
    field_simp

theorem coshT_zero (n : ℕ) : coshT (n + 1) 0 = 1 := by
  induction n with
  | zero => simp [coshT]
  | succ n ih => rw [coshT, ih]; simp

theorem sinhT_zero (n : ℕ) : sinhT n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sinhT, ih]; simp

/-- Lower bounds by Taylor polynomials. -/
theorem sinhT_le (n : ℕ) : ∀ x : ℝ, 0 ≤ x → sinhT n x ≤ sinh x ∧ coshT (n + 1) x ≤ cosh x := by
  induction n with
  | zero =>
    intro x hx
    exact ⟨sinh_nonneg_iff.2 hx, by simp [coshT]⟩
  | succ n ih =>
    have h1 : ∀ x : ℝ, 0 ≤ x → sinhT (n + 1) x ≤ sinh x := fun x hx =>
      le_of_hasDerivAt (hasDerivAt_sinhT (n + 1)) hasDerivAt_sinh (by simp [sinhT_zero])
        (fun x hx => (ih x hx).2) hx
    exact fun x hx => ⟨h1 x hx, le_of_hasDerivAt (hasDerivAt_coshT (n + 1)) hasDerivAt_cosh
      (by simp [coshT_zero]) h1 hx⟩

theorem le_of_hasDerivAt_Icc {f g f' g' : ℝ → ℝ} {V : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hg : ∀ x, HasDerivAt g (g' x) x) (h0 : f 0 ≤ g 0) (h : ∀ x, 0 ≤ x → x ≤ V → f' x ≤ g' x)
    {x : ℝ} (hx : 0 ≤ x) (hxV : x ≤ V) : f x ≤ g x := by
  have hm : MonotoneOn (fun x => g x - f x) (Set.Icc 0 V) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 V)
      (fun x _ => ((hg x).sub (hf x)).continuousAt.continuousWithinAt)
      (fun x _ => ((hg x).sub (hf x)).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    have hd : deriv (fun x => g x - f x) x = g' x - f' x := ((hg x).sub (hf x)).deriv
    rw [hd]
    exact sub_nonneg.2 (h x hx.1.le hx.2.le)
  have := hm (Set.mem_Icc.2 ⟨le_rfl, hx.trans hxV⟩) (Set.mem_Icc.2 ⟨hx, hxV⟩) hx
  simp only at this
  linarith

/-- Upper bounds by Taylor polynomials with a remainder, for `x ≤ V` and `cosh V ≤ K`. -/
theorem le_sinhT {V K : ℝ} (hK : cosh V ≤ K) (n : ℕ) : ∀ x : ℝ, 0 ≤ x → x ≤ V →
    cosh x ≤ coshT n x + K * (x ^ (2 * n) / (2 * n).factorial) ∧
      sinh x ≤ sinhT n x + K * (x ^ (2 * n + 1) / (2 * n + 1).factorial) := by
  have hpow : ∀ (k : ℕ) (x : ℝ), HasDerivAt (fun x : ℝ => K * (x ^ (k + 1) / (k + 1).factorial))
      (K * (x ^ k / k.factorial)) x := fun k x => by
    convert ((hasDerivAt_pow (k + 1) x).div_const ((k + 1).factorial : ℝ)).const_mul K using 1
    rw [Nat.factorial_succ, Nat.add_sub_cancel]
    push_cast
    field_simp
  have hS : ∀ n, (∀ x : ℝ, 0 ≤ x → x ≤ V →
      cosh x ≤ coshT n x + K * (x ^ (2 * n) / (2 * n).factorial)) → ∀ x : ℝ, 0 ≤ x → x ≤ V →
      sinh x ≤ sinhT n x + K * (x ^ (2 * n + 1) / (2 * n + 1).factorial) := fun n h x hx hxV =>
    le_of_hasDerivAt_Icc hasDerivAt_sinh (fun x => (hasDerivAt_sinhT n x).add (hpow (2 * n) x))
      (by simp [sinhT_zero]) h hx hxV
  have hC : ∀ x : ℝ, 0 ≤ x → x ≤ V →
      cosh x ≤ coshT n x + K * (x ^ (2 * n) / (2 * n).factorial) := by
    induction n with
    | zero =>
      intro x hx hxV
      have : cosh x ≤ cosh V := cosh_le_cosh.2 (by rwa [abs_of_nonneg hx, abs_of_nonneg (hx.trans hxV)])
      simpa [coshT] using this.trans hK
    | succ n ih =>
      intro x hx hxV
      exact le_of_hasDerivAt_Icc hasDerivAt_cosh
        (fun x => (hasDerivAt_coshT n x).add (hpow (2 * n + 1) x))
        (by simp [coshT_zero]) (hS n ih) hx hxV
  exact fun x hx hxV => ⟨hC x hx hxV, hS n hC x hx hxV⟩

theorem cosh_le_nine {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2.1) : cosh x ≤ 9 := by
  have h1 : cosh x ≤ exp x := by
    rw [cosh_eq]
    have : exp (-x) ≤ exp x := exp_le_exp.2 (by linarith)
    linarith
  have h2 : exp x ≤ exp 1 ^ 2 * exp 0.1 := by
    rw [← exp_nat_mul, ← exp_add]
    exact exp_le_exp.2 (by norm_num; linarith)
  have h3 := exp_one_lt_d9
  have h4 : exp 0.1 ≤ 1 / (1 - 0.1) := exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
  have h5 := exp_pos 1
  have h6 : exp 1 ^ 2 ≤ 7.39 := by nlinarith
  nlinarith [exp_pos 0.1]

/-- Explicit bounds for `sinh` on `[0, 2.1]`. -/
theorem sinh_le_poly {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2.1) :
    sinh x ≤ x + x ^ 3 / 6 + x ^ 5 / 120 + x ^ 7 / 5040 + x ^ 9 / 362880 + 9 * x ^ 11 / 39916800 := by
  have := (le_sinhT (cosh_le_nine (show (0 : ℝ) ≤ 2.1 by norm_num) le_rfl) 5 x hx hx').2
  norm_num [sinhT, Nat.factorial] at this
  linarith

theorem poly_le_sinh {x : ℝ} (hx : 0 ≤ x) :
    x + x ^ 3 / 6 + x ^ 5 / 120 + x ^ 7 / 5040 ≤ sinh x := by
  have := (sinhT_le 4 x hx).1
  norm_num [sinhT, Nat.factorial] at this
  linarith

/-- `sinh² v ≤ v² (1 + v²/3 + 4 v⁴/45)` for `v ≤ 2.1`. -/
theorem sinh_sq_le {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2.1) :
    sinh x ^ 2 ≤ x ^ 2 * (1 + x ^ 2 / 3 + 4 * x ^ 4 / 45) := by
  have h1 := sinh_le_poly hx hx'
  have hp : x ^ 2 ≤ 4.41 := by nlinarith
  have h2 : sinh x ≤ x * (1 + x ^ 2 / 6 + 0.0094 * x ^ 4) := by
    refine h1.trans ?_
    have h3 : x ^ 4 ≤ 4.41 * x ^ 2 := by nlinarith [sq_nonneg x]
    have h4 : x ^ 6 ≤ 4.41 ^ 2 * x ^ 2 := by nlinarith [sq_nonneg x]
    have h5 : 0 ≤ x ^ 5 * (0.0094 - 1 / 120 - x ^ 2 / 5040 - x ^ 4 / 362880 - 9 * x ^ 6 / 39916800) := by
      refine mul_nonneg (by positivity) ?_
      nlinarith
    nlinarith
  have h3 : 0 ≤ sinh x := sinh_nonneg_iff.2 hx
  have h4 : sinh x ^ 2 ≤ (x * (1 + x ^ 2 / 6 + 0.0094 * x ^ 4)) ^ 2 := pow_le_pow_left₀ h3 h2 2
  refine h4.trans ?_
  have h5 : (1 + x ^ 2 / 6 + 0.0094 * x ^ 4) ^ 2 ≤ 1 + x ^ 2 / 3 + 4 * x ^ 4 / 45 := by
    have h6 : 0 ≤ x ^ 4 * (4 / 45 - 1 / 36 - 0.0188 - 0.0094 / 3 * x ^ 2 - 0.0094 ^ 2 * x ^ 4) := by
      refine mul_nonneg (by positivity) ?_
      have : x ^ 4 ≤ 4.41 * 4.41 := by nlinarith [sq_nonneg x]
      nlinarith
    nlinarith
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left h5 (sq_nonneg x)

/-! ### Trigonometric bounds -/

theorem sin_sq_ge (x : ℝ) : x ^ 2 - x ^ 4 / 3 ≤ sin x ^ 2 := by
  wlog hx : 0 ≤ x with H
  · have := H (-x) (by linarith)
    simpa only [sin_neg, neg_sq, (show Even 4 by decide).neg_pow, (show Even 6 by decide).neg_pow]
      using this
  have h1 := cos_le_four (show 0 ≤ 2 * x by linarith)
  have h2 := cos_two_mul x
  have h3 := sin_sq_add_cos_sq x
  nlinarith

theorem sin_sq_le' (x : ℝ) : sin x ^ 2 ≤ x ^ 2 - x ^ 4 / 3 + 2 * x ^ 6 / 45 := by
  wlog hx : 0 ≤ x with H
  · have := H (-x) (by linarith)
    simpa only [sin_neg, neg_sq, (show Even 4 by decide).neg_pow, (show Even 6 by decide).neg_pow]
      using this
  have h1 := six_le_cos (show 0 ≤ 2 * x by linarith)
  have h2 := cos_two_mul x
  have h3 := sin_sq_add_cos_sq x
  nlinarith

/-- `sin³ y / 3 ≤ sin y - y cos y` on `[0, π]`. -/
theorem sin_cube_le {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π) : sin x ^ 3 / 3 ≤ sin x - x * cos x := by
  refine le_of_hasDerivAt_Icc (V := π) (f := fun x => sin x ^ 3 / 3)
    (f' := fun x => sin x ^ 2 * cos x) (g := fun x => sin x - x * cos x)
    (g' := fun x => x * sin x) (fun x => ?_) (fun x => ?_) (by simp) (fun x h0 h1 => ?_) hx hx'
  · convert ((hasDerivAt_sin x).pow 3).div_const 3 using 1
    norm_num
    ring
  · refine ((hasDerivAt_sin x).sub ((hasDerivAt_id x).mul (hasDerivAt_cos x))).congr_deriv ?_
    change cos x - (1 * cos x + x * -sin x) = _
    ring
  · have h2 := sin_nonneg_of_nonneg_of_le_pi h0 h1
    have h3 := sin_le h0
    have h4 := cos_le_one x
    nlinarith [mul_le_mul_of_nonneg_left h3 h2, mul_le_mul_of_nonneg_left h4 (sq_nonneg (sin x))]

/-- `sin y - y cos y ≤ 0.345 y² sin y` for `0 ≤ y ≤ 0.6`. -/
theorem sin_sub_le {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 0.6) :
    sin x - x * cos x ≤ 0.345 * x ^ 2 * sin x := by
  have h1 := sin_le_five hx
  have h2 := six_le_cos hx
  have hp : x ^ 2 ≤ 0.36 := by nlinarith
  have h3 : 0 ≤ 1 - 0.345 * x ^ 2 := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h1 h3
  have h5 := mul_le_mul_of_nonneg_left h2 hx
  have h6 : 0 ≤ x ^ 3 * (0.0116 - 0.0243 * x ^ 2 + 0.00287 * x ^ 4 - x ^ 4 / 720) := by
    refine mul_nonneg (by positivity) ?_
    nlinarith [sq_nonneg (x ^ 2)]
  nlinarith [pow_nonneg hx 5, pow_nonneg hx 3]

end BBKQProductMonotonicity
