import Conjectures.ErdosTuranConjugacyClassOrders.Perron
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Moving the contour

The smoothed sum `∑ (Λ(n) - 1) (1 - n / X)^+` is `O(X / (log X)^4)`.
-/

open Filter Topology MeasureTheory Set
open scoped ArithmeticFunction.vonMangoldt

namespace ErdosTuranConjugacyClassOrders

lemma wt_pow (y : ℝ) : wt y ^ 5 = (1 + |y|) ^ (1 / 16 : ℝ) := by
  rw [wt, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

lemma perronG_differentiableAt {X : ℝ} (hX : 0 < X) {s : ℂ} (hs : s ∈ zetaO) :
    DifferentiableAt ℂ (perronG X) s := by
  have h0 : 0 < s.re := lt_trans (by norm_num) hs.1
  have hXc : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hX.ne'
  have h1 : s * (s + 1) ≠ 0 := by
    refine mul_ne_zero ?_ ?_ <;>
    · intro h
      have := congrArg Complex.re h
      simp at this
      linarith
  unfold perronG rieszM
  exact ((zetaH_differentiableAt hs).mul
    (DifferentiableAt.const_cpow (by fun_prop) (Or.inl hXc))).mul
      ((differentiableAt_const _).div (by fun_prop) h1)

lemma perronG_le {C X : ℝ} (hX : 0 < X) {s : ℂ} (hs : s ∈ zetaO)
    (h : ‖zetaH s‖ ≤ C * wt s.im ^ 5) :
    ‖perronG X s‖ ≤ 8 * C * X ^ s.re * (1 + |s.im|) ^ (-(31 / 16) : ℝ) := by
  rw [perronG, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX]
  have h1 := norm_rieszM_le hs.1.le
  calc ‖zetaH s‖ * X ^ s.re * ‖rieszM s‖ ≤
        C * wt s.im ^ 5 * X ^ s.re * (8 * (1 + |s.im|) ^ (-2 : ℝ)) := by
        gcongr
        exact mul_nonneg ((norm_nonneg _).trans h) (by positivity)
    _ = 8 * C * X ^ s.re * ((1 + |s.im|) ^ (1 / 16 : ℝ) * (1 + |s.im|) ^ (-2 : ℝ)) := by
        rw [wt_pow]; ring
    _ = _ := by rw [← Real.rpow_add (by positivity)]; norm_num

lemma weight_split (y : ℝ) : (1 + |y|) ^ (-(31 / 16) : ℝ) =
    (1 + |y|) ^ (-(5 / 4) : ℝ) * (1 + |y|) ^ (-(11 / 16) : ℝ) := by
  rw [← Real.rpow_add (by positivity)]; norm_num

lemma weight_far {u y : ℝ} (hu : 1 ≤ u) (hy : u ^ 8 ≤ |y|) :
    (1 + |y|) ^ (-(11 / 16) : ℝ) ≤ 1 / u ^ 4 := by
  have h0 : 0 < u ^ 8 := by positivity
  calc (1 + |y|) ^ (-(11 / 16) : ℝ) ≤ (u ^ 8) ^ (-(11 / 16) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos h0 (by linarith) (by norm_num)
    _ ≤ (u ^ 8) ^ (-(1 / 2) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hu) (by norm_num)
    _ = 1 / u ^ 4 := by
        rw [show u ^ 8 = (u ^ 4) ^ (2 : ℝ) by rw [Real.rpow_two]; ring,
          ← Real.rpow_mul (by positivity), show (2 : ℝ) * -(1 / 2) = -1 by norm_num,
          Real.rpow_neg_one, one_div]

lemma weight_le_one {y r : ℝ} (hr : 0 ≤ r) : (1 + |y|) ^ (-r) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg y]) (by linarith)

/-- The saving on the shifted line. -/
lemma left_saving {c u : ℝ} (hc : 0 < c) (hu : 1 ≤ u) :
    Real.exp (-(u * (c / wt (u ^ 8) ^ 5))) ≤ Nat.factorial 8 * 256 / c ^ 8 * (1 / u ^ 4) := by
  have hu0 : 0 < u := by linarith
  have h1 : wt (u ^ 8) ^ 5 ≤ 2 * u ^ (1 / 2 : ℝ) := by
    rw [wt_pow, abs_of_nonneg (by positivity)]
    calc (1 + u ^ 8) ^ (1 / 16 : ℝ) ≤ (2 * u ^ 8) ^ (1 / 16 : ℝ) := by
          gcongr; linarith [one_le_pow₀ (n := 8) hu]
      _ = 2 ^ (1 / 16 : ℝ) * u ^ (1 / 2 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast u 8,
            ← Real.rpow_mul hu0.le]
          norm_num
      _ ≤ _ := by
          gcongr
          conv_rhs => rw [← Real.rpow_one 2]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hw : 0 < wt (u ^ 8) ^ 5 := pow_pos (one_pos.trans_le (one_le_wt _)) 5
  set v := c * u ^ (1 / 2 : ℝ) / 2 with hv
  have hv0 : 0 < v := by positivity
  have hsq : u ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) = u := by
    rw [← Real.rpow_add hu0]; norm_num
  have h2 : v ≤ u * (c / wt (u ^ 8) ^ 5) := by
    rw [← mul_div_assoc, le_div_iff₀ hw]
    calc v * wt (u ^ 8) ^ 5 ≤ v * (2 * u ^ (1 / 2 : ℝ)) := by gcongr
      _ = c * (u ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ)) := by rw [hv]; ring
      _ = u * c := by rw [hsq, mul_comm]
  have h3 := Real.pow_div_factorial_le_exp v hv0.le 8
  have h4 : v ^ 8 = c ^ 8 * u ^ 4 / 256 := by
    calc v ^ 8 = c ^ 8 * (u ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ)) ^ 4 / 256 := by rw [hv]; ring
      _ = _ := by rw [hsq]
  calc Real.exp (-(u * (c / wt (u ^ 8) ^ 5))) ≤ Real.exp (-v) := Real.exp_le_exp.2 (by linarith)
    _ = (Real.exp v)⁻¹ := Real.exp_neg v
    _ ≤ (v ^ 8 / Nat.factorial 8)⁻¹ := by gcongr
    _ = _ := by rw [h4]; field_simp

section
variable {c C X : ℝ}

/-- The integral over the shifted segment and the horizontal sides. -/
lemma segment_le (hc : 0 < c) (hc1 : c ≤ 1 / 320) (hC : 0 < C)
    (H : ∀ s : ℂ, 1 - c / wt s.im ^ 5 ≤ s.re → s.re ≤ 2 →
      s ∈ zetaO ∧ ‖zetaH s‖ ≤ C * wt s.im ^ 5) (hX : Real.exp 1 ≤ X) :
    ‖∫ y in (-(Real.log X ^ 8))..(Real.log X ^ 8),
        perronG X ((1 + 1 / Real.log X : ℝ) + y * Complex.I)‖ ≤
      8 * C * X * (1 / Real.log X ^ 4) *
        (4 * Real.exp 1 + (∫ y : ℝ, (1 + |y|) ^ (-(5 / 4) : ℝ)) *
          (Nat.factorial 8 * 256 / c ^ 8)) := by
  have hX0 : 0 < X := (Real.exp_pos 1).trans_le hX
  have hu : 1 ≤ Real.log X := (Real.le_log_iff_exp_le hX0).2 hX
  set u := Real.log X with hudef
  have hu0 : 0 < u := by linarith
  set T := u ^ 8 with hT
  have hT0 : 0 < T := by positivity
  have hw := one_le_pow₀ (n := 5) (one_le_wt T)
  have hw0 : 0 < wt T ^ 5 := by linarith
  set δ := c / wt T ^ 5 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 320 := (div_le_self hc.le hw).trans hc1
  have hu1 : 1 / u ≤ 1 := (div_le_one hu0).2 hu
  have hu2 : 0 < 1 / u := by positivity
  have hreg : ∀ s : ℂ, 1 - δ ≤ s.re → s.re ≤ 1 + 1 / u → |s.im| ≤ T →
      s ∈ zetaO ∧ ‖perronG X s‖ ≤ 8 * C * X ^ s.re * (1 + |s.im|) ^ (-(31 / 16) : ℝ) :=
    fun s h1 h2 h3 => by
      have h4 : c / wt T ^ 5 ≤ c / wt s.im ^ 5 := by
        have := one_le_wt s.im
        have h5 : wt s.im ≤ wt T := by
          unfold wt
          rw [abs_of_pos hT0]
          gcongr
        gcongr
      obtain ⟨h6, h7⟩ := H s (by linarith) (by linarith)
      exact ⟨h6, perronG_le hX0 h6 h7⟩
  have hXpow : ∀ a : ℝ, a ≤ 1 + 1 / u → X ^ a ≤ Real.exp 1 * X := fun a ha => by
    have hX1 : 1 ≤ X := (Real.one_le_exp zero_le_one).trans hX
    refine (Real.rpow_le_rpow_of_exponent_le hX1 ha).trans (le_of_eq ?_)
    rw [Real.rpow_def_of_pos hX0, ← hudef, mul_add, mul_one, mul_one_div_cancel hu0.ne',
      Real.exp_add, hudef, Real.exp_log hX0, mul_comm]
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (perronG X)
    ⟨1 - δ, -T⟩ ⟨1 + 1 / u, T⟩ fun s hs => by
      have h1 : s.re ∈ uIcc (1 - δ) (1 + 1 / u) := hs.1
      have h2 : s.im ∈ uIcc (-T) T := hs.2
      rw [uIcc_of_le (by linarith)] at h1 h2
      exact (perronG_differentiableAt hX0
        (hreg s h1.1 h1.2 (abs_le.2 h2)).1).differentiableWithinAt
  simp only at hrect
  have hhor : ∀ t : ℝ, |t| = T →
      ‖∫ x in (1 - δ)..(1 + 1 / u), perronG X (x + t * Complex.I)‖ ≤
        8 * C * (Real.exp 1 * X) * (1 / u ^ 4) * 2 := fun t ht => by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => ?_)).trans
      (mul_le_mul_of_nonneg_left (b := |1 + 1 / u - (1 - δ)|) (c := 2) ?_ (by positivity))
    · rw [uIoc_of_le (by linarith)] at hx
      have h1 := (hreg (x + t * Complex.I) (by simpa using hx.1.le) (by simpa using hx.2)
        (by simp [ht])).2
      refine h1.trans ?_
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
        Complex.mul_im, zero_add]
      rw [weight_split]
      have h2 := weight_far (y := t) hu ht.ge
      have h3 : (1 + |t|) ^ (-(5 / 4) : ℝ) ≤ 1 := weight_le_one (by norm_num)
      have h4 := hXpow x hx.2
      calc 8 * C * X ^ x * ((1 + |t|) ^ (-(5 / 4) : ℝ) * (1 + |t|) ^ (-(11 / 16) : ℝ)) ≤
            8 * C * (Real.exp 1 * X) * (1 * (1 / u ^ 4)) := by gcongr
        _ = _ := by ring
    · rw [abs_of_nonneg (by linarith)]; linarith
  have hW : Integrable fun y : ℝ => (1 + |y|) ^ (-(5 / 4) : ℝ) := int_weight (by norm_num)
  have hleft : ‖∫ y in (-T)..T, perronG X ((1 - δ : ℝ) + y * Complex.I)‖ ≤
      8 * C * X * (Nat.factorial 8 * 256 / c ^ 8 * (1 / u ^ 4)) *
        ∫ y : ℝ, (1 + |y|) ^ (-(5 / 4) : ℝ) := by
    have hX2 : X ^ (1 - δ) ≤ X * (Nat.factorial 8 * 256 / c ^ 8 * (1 / u ^ 4)) := by
      rw [Real.rpow_def_of_pos hX0, ← hudef, mul_sub, mul_one, sub_eq_add_neg, Real.exp_add,
        hudef, Real.exp_log hX0, ← hudef]
      gcongr
      exact left_saving hc hu
    rw [← integral_const_mul]
    refine (intervalIntegral.norm_integral_le_of_norm_le (by linarith)
      (Eventually.of_forall fun y hy => ?_) (hW.const_mul
        (8 * C * X * (Nat.factorial 8 * 256 / c ^ 8 * (1 / u ^ 4)))).intervalIntegrable).trans ?_
    · have h1 := (hreg ((1 - δ : ℝ) + y * Complex.I) (by simp)
        (by rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re]; linarith)
        (by simpa using abs_le.2 ⟨hy.1.le, hy.2⟩)).2
      refine h1.trans ?_
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
        Complex.mul_im, zero_add]
      rw [weight_split]
      have h3 : (1 + |y|) ^ (-(11 / 16) : ℝ) ≤ 1 := weight_le_one (by norm_num)
      calc 8 * C * X ^ (1 - δ) * ((1 + |y|) ^ (-(5 / 4) : ℝ) * (1 + |y|) ^ (-(11 / 16) : ℝ)) ≤
            8 * C * (X * (Nat.factorial 8 * 256 / c ^ 8 * (1 / u ^ 4))) *
              ((1 + |y|) ^ (-(5 / 4) : ℝ) * 1) := by gcongr
        _ = _ := by ring
    · rw [intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_le_integral (hW.const_mul _) (Eventually.of_forall fun y => by positivity)
  have h1 := hhor (-T) (by rw [abs_neg, abs_of_pos hT0])
  have h2 := hhor T (abs_of_pos hT0)
  set A := ∫ x in (1 - δ)..(1 + 1 / u), perronG X (x + (-T : ℝ) * Complex.I)
  set B := ∫ x in (1 - δ)..(1 + 1 / u), perronG X (x + T * Complex.I)
  set J0 := ∫ y in (-T)..T, perronG X ((1 + 1 / u : ℝ) + y * Complex.I)
  set J1 := ∫ y in (-T)..T, perronG X ((1 - δ : ℝ) + y * Complex.I)
  have h3 : J0 = J1 + Complex.I * (A - B) := by
    have h4 : A - B + Complex.I * J0 - Complex.I * J1 = 0 := hrect
    linear_combination (-Complex.I) * h4 + (J0 - J1) * Complex.I_mul_I
  have h5 : ‖J0‖ ≤ ‖J1‖ + (‖A‖ + ‖B‖) := by
    rw [h3]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul]
    gcongr
    exact norm_sub_le _ _
  refine h5.trans ((add_le_add hleft (add_le_add h1 h2)).trans (le_of_eq ?_))
  ring

/-- The part of the integral at height more than `(log X)^8`. -/
lemma tail_le (hc : 0 < c) (hC : 0 < C)
    (H : ∀ s : ℂ, 1 - c / wt s.im ^ 5 ≤ s.re → s.re ≤ 2 →
      s ∈ zetaO ∧ ‖zetaH s‖ ≤ C * wt s.im ^ 5) (hX : Real.exp 1 ≤ X) :
    Integrable (fun y : ℝ => perronG X ((1 + 1 / Real.log X : ℝ) + y * Complex.I)) ∧
    ‖∫ y in (Ioc (-(Real.log X ^ 8)) (Real.log X ^ 8))ᶜ,
        perronG X ((1 + 1 / Real.log X : ℝ) + y * Complex.I)‖ ≤
      8 * C * (Real.exp 1 * X) * (1 / Real.log X ^ 4) *
        ∫ y : ℝ, (1 + |y|) ^ (-(5 / 4) : ℝ) := by
  have hX0 : 0 < X := (Real.exp_pos 1).trans_le hX
  have hu : 1 ≤ Real.log X := (Real.le_log_iff_exp_le hX0).2 hX
  set u := Real.log X with hudef
  have hu0 : 0 < u := by linarith
  have hu1 : 1 / u ≤ 1 := (div_le_one hu0).2 hu
  have hu2 : 0 < 1 / u := by positivity
  have hXpow : X ^ (1 + 1 / u) = Real.exp 1 * X := by
    rw [Real.rpow_def_of_pos hX0, ← hudef, mul_add, mul_one, mul_one_div_cancel hu0.ne',
      Real.exp_add, hudef, Real.exp_log hX0, mul_comm]
  have hW : Integrable fun y : ℝ => (1 + |y|) ^ (-(5 / 4) : ℝ) := int_weight (by norm_num)
  have hreg : ∀ y : ℝ, ((1 + 1 / u : ℝ) + y * Complex.I : ℂ) ∈ zetaO ∧
      ‖perronG X ((1 + 1 / u : ℝ) + y * Complex.I)‖ ≤ 8 * C * (Real.exp 1 * X) *
        ((1 + |y|) ^ (-(5 / 4) : ℝ) * (1 + |y|) ^ (-(11 / 16) : ℝ)) := fun y => by
    have hw := one_le_pow₀ (n := 5) (one_le_wt y)
    have h3 : 0 < c / wt y ^ 5 := by positivity
    have e1 : ((1 + 1 / u : ℝ) + y * Complex.I : ℂ).re = 1 + 1 / u := by simp
    have e2 : ((1 + 1 / u : ℝ) + y * Complex.I : ℂ).im = y := by simp
    obtain ⟨h6, h7⟩ := H ((1 + 1 / u : ℝ) + y * Complex.I) (by rw [e1, e2]; linarith)
      (by rw [e1]; linarith)
    have := perronG_le hX0 h6 h7
    rw [e1, e2, hXpow, weight_split] at this
    exact ⟨h6, this⟩
  have hcont : Continuous fun y : ℝ => perronG X ((1 + 1 / u : ℝ) + y * Complex.I) :=
    continuous_iff_continuousAt.2 fun y =>
      ContinuousAt.comp (f := fun y : ℝ => ((1 + 1 / u : ℝ) + y * Complex.I : ℂ))
        (perronG_differentiableAt hX0 (hreg y).1).continuousAt (by fun_prop)
  have hint : Integrable (fun y : ℝ => perronG X ((1 + 1 / u : ℝ) + y * Complex.I)) := by
    refine (hW.const_mul (8 * C * (Real.exp 1 * X))).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun y => (hreg y).2.trans ?_)
    have h3 : (1 + |y|) ^ (-(11 / 16) : ℝ) ≤ 1 := weight_le_one (by norm_num)
    gcongr
    exact mul_le_of_le_one_right (by positivity) h3
  refine ⟨hint, ?_⟩
  rw [← integral_const_mul]
  refine (norm_integral_le_of_norm_le (hW.const_mul
    (8 * C * (Real.exp 1 * X) * (1 / u ^ 4))).integrableOn
    ((ae_restrict_iff' measurableSet_Ioc.compl).2 (Eventually.of_forall fun y hy => ?_))).trans
    (setIntegral_le_integral (hW.const_mul _) (Eventually.of_forall fun y => by positivity))
  have h4 : u ^ 8 ≤ |y| := by
    by_contra h
    exact hy ⟨(abs_lt.1 (not_le.1 h)).1, (abs_lt.1 (not_le.1 h)).2.le⟩
  have h5 := weight_far hu h4
  refine (hreg y).2.trans ?_
  calc 8 * C * (Real.exp 1 * X) * ((1 + |y|) ^ (-(5 / 4) : ℝ) * (1 + |y|) ^ (-(11 / 16) : ℝ)) ≤
        8 * C * (Real.exp 1 * X) * ((1 + |y|) ^ (-(5 / 4) : ℝ) * (1 / u ^ 4)) := by gcongr
    _ = _ := by ring

end

/-- The smoothed sum of `Λ(n) - 1` is `O(X / (log X)^4)`. -/
theorem smooth_sum_le : ∃ K : ℝ, 0 < K ∧ ∀ X : ℝ, Real.exp 1 ≤ X →
    |∑' n : ℕ, (Λ n - 1) * rieszK (n / X)| ≤ K * X / Real.log X ^ 4 := by
  obtain ⟨c, hc, hc1, C, hC, H⟩ := zetaH_region
  set M := ∫ y : ℝ, (1 + |y|) ^ (-(5 / 4) : ℝ)
  have hM : 0 ≤ M := integral_nonneg fun y => by positivity
  refine ⟨8 * C * (4 * Real.exp 1 + M * (Nat.factorial 8 * 256 / c ^ 8)) +
    8 * C * Real.exp 1 * M, by positivity, fun X hX => ?_⟩
  have hX0 : 0 < X := (Real.exp_pos 1).trans_le hX
  have hu : 1 ≤ Real.log X := (Real.le_log_iff_exp_le hX0).2 hX
  have h1 := segment_le hc hc1 hC H hX
  obtain ⟨h2, h3⟩ := tail_le hc hC H hX
  have h4 := perron_zetaH (σ := 1 + 1 / Real.log X) (X := X)
    (by have : 0 < 1 / Real.log X := by positivity
        linarith) hX0
  have hT : 0 < Real.log X ^ 8 := by positivity
  rw [← integral_add_compl measurableSet_Ioc h2, ← intervalIntegral.integral_of_le
    (by linarith : -(Real.log X ^ 8) ≤ Real.log X ^ 8)] at h4
  set S := ∑' n : ℕ, (Λ n - 1) * rieszK (n / X)
  have h5 : ‖(2 * Real.pi * (S : ℂ) : ℂ)‖ = 2 * Real.pi * |S| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    congr 1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    norm_num
  have h6 : |S| ≤ 2 * Real.pi * |S| := by
    nlinarith [Real.two_le_pi, abs_nonneg S]
  refine h6.trans ?_
  rw [← h5, ← h4]
  refine (norm_add_le _ _).trans ((add_le_add h1 h3).trans (le_of_eq ?_))
  ring

end ErdosTuranConjugacyClassOrders
