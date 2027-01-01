import Conjectures.ErdosReddyRational.MittagLeffler
import Conjectures.ErdosReddyRational.Construction
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The asymptotic of the oscillating factor

The Laplace transform of `t ↦ E γ (i ^ γ t ^ γ)` is inverted along the line `Re s = 2`; after
subtracting the pole at `s = i` the line is moved to the imaginary axis, and the Riemann–Lebesgue
lemma gives `E γ (i ^ γ t ^ γ) = e ^ (i t) / γ + o(1)`.
-/

open Complex Set MeasureTheory Filter Metric
open scoped Real Topology FourierTransform

namespace ErdosReddyRational

section Transform

variable {γ : ℝ}

/-- `i ^ γ`. -/
noncomputable def lam (γ : ℝ) : ℂ := cexp (γ * (π / 2) * I)

lemma norm_lam (γ : ℝ) : ‖lam γ‖ = 1 := by
  rw [lam, show (γ : ℂ) * (π / 2) * I = ((γ * (π / 2) : ℝ) : ℂ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I]

/-- The transform with the pole at `i` removed. -/
noncomputable def resolvent (γ : ℝ) (s : ℂ) : ℂ :=
  s ^ ((γ : ℂ) - 1) / (s ^ (γ : ℂ) - lam γ) - (γ : ℂ)⁻¹ / (s - I) - (1 - (γ : ℂ)⁻¹) / (s + 1)

lemma I_cpow_eq_lam (γ : ℝ) : I ^ (γ : ℂ) = lam γ := by
  rw [cpow_def_of_ne_zero I_ne_zero, log_I, lam]
  ring_nf

lemma eq_I_of_cpow_eq (hγ : 0 < γ) {s : ℂ} (hs : s ≠ 0) (harg : γ * |s.arg - π / 2| < 2 * π)
    (h : s ^ (γ : ℂ) = lam γ) : s = I := by
  rw [cpow_def_of_ne_zero hs, lam, exp_eq_exp_iff_exists_int] at h
  obtain ⟨n, hn⟩ := h
  have hre := congrArg re hn
  have him := congrArg im hn
  simp [mul_re, mul_im, log_re, log_im] at hre him
  have h2 : ‖s‖ = 1 := by
    rcases hre with (h1 | h1 | h1) | h1
    · exact absurd h1 hs
    · exact h1
    · linarith [norm_nonneg s]
    · exact absurd h1 hγ.ne'
  have h3 : γ * (s.arg - π / 2) = n * (2 * π) := by linear_combination him
  have h4 : |(n : ℝ)| < 1 := by
    have h5 : |(n : ℝ)| * (2 * π) < 1 * (2 * π) := by
      rw [one_mul, ← abs_of_pos Real.two_pi_pos, ← abs_mul, ← h3, abs_mul, abs_of_pos hγ,
        abs_of_pos Real.two_pi_pos]
      exact harg
    exact lt_of_mul_lt_mul_right h5 Real.two_pi_pos.le
  have h6 : n = 0 := by
    have : |n| < 1 := by exact_mod_cast h4
    exact Int.abs_lt_one_iff.1 this
  rw [h6, Int.cast_zero, zero_mul, mul_eq_zero, sub_eq_zero] at h3
  have h7 := norm_mul_exp_arg_mul_I s
  rw [h2, h3.resolve_left hγ.ne', ofReal_one, one_mul] at h7
  rw [← h7]
  push_cast
  exact exp_pi_div_two_mul_I

lemma cpow_ne_lam (hγ : 0 < γ) (hγ2 : γ < 2) {s : ℂ} (hs : 0 ≤ s.re) (hsI : s ≠ I) :
    s ^ (γ : ℂ) - lam γ ≠ 0 := by
  rcases eq_or_ne s 0 with rfl | hs0
  · rw [zero_cpow (ofReal_ne_zero.2 hγ.ne'), zero_sub, neg_ne_zero]
    exact exp_ne_zero _
  intro h
  refine hsI (eq_I_of_cpow_eq hγ hs0 ?_ (sub_eq_zero.1 h))
  have h1 := abs_le.1 (abs_arg_le_pi_div_two_iff.2 hs)
  have h2 : |s.arg - π / 2| ≤ π := by
    rw [abs_le]; constructor <;> linarith [Real.pi_pos]
  calc γ * |s.arg - π / 2| ≤ γ * π := mul_le_mul_of_nonneg_left h2 hγ.le
    _ < 2 * π := by nlinarith [Real.pi_pos]

/-- The bound near the origin and near the removed pole. -/
lemma exists_resolvent_near (hγ : 0 < γ) (hγ2 : γ < 2) {Y : ℝ} (hY : 0 ≤ Y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 0 ≤ s.re → s ≠ 0 → s ≠ I → ‖s‖ ≤ Y →
      ‖resolvent γ s‖ ≤ C * (1 + ‖s‖ ^ (γ - 1)) := by
  set φ : ℂ → ℂ := fun s => s ^ (γ : ℂ) - lam γ with hφ
  set N : ℂ → ℂ := fun s => γ * s ^ ((γ : ℂ) - 1) - dslope φ I s with hN
  have hslit : ∀ s ∈ ball I (3 / 4), s ∈ slitPlane := by
    intro s hs
    refine Or.inr (ne_of_gt ?_)
    rw [mem_ball, dist_eq_norm] at hs
    have h := (abs_im_le_norm (s - I)).trans_lt hs
    rw [sub_im, I_im, abs_lt] at h
    linarith
  have hφd : DifferentiableOn ℂ φ (ball I (3 / 4)) := fun s hs =>
    ((differentiableAt_id.cpow_const (hslit s hs)).sub_const _).differentiableWithinAt
  have hbI : ball I (3 / 4) ∈ 𝓝 I := isOpen_ball.mem_nhds (mem_ball_self (by norm_num))
  have hDd : DifferentiableOn ℂ (dslope φ I) (ball I (3 / 4)) :=
    (differentiableOn_dslope hbI).2 hφd
  have hNd : DifferentiableOn ℂ N (ball I (3 / 4)) := fun s hs =>
    (((differentiableAt_id.cpow_const (hslit s hs)).const_mul _).differentiableWithinAt).sub
      (hDd s hs)
  have hsub : closedBall I (1 / 2) ⊆ ball I (3 / 4) := closedBall_subset_ball (by norm_num)
  have hφI : φ I = 0 := by simp only [hφ, I_cpow_eq_lam, sub_self]
  have hderiv : deriv φ I = γ * I ^ ((γ : ℂ) - 1) := by
    have h : HasDerivAt φ ((γ : ℂ) * I ^ ((γ : ℂ) - 1) * 1) I :=
      ((hasDerivAt_id I).cpow_const (c := (γ : ℂ)) (hslit I (mem_ball_self
        (by norm_num)))).sub_const (lam γ)
    rw [h.deriv, mul_one]
  have hDne : ∀ s ∈ closedBall I (1 / 2), dslope φ I s ≠ 0 := by
    intro s hs
    rcases eq_or_ne s I with rfl | hsI
    · rw [dslope_same, hderiv]
      exact mul_ne_zero (ofReal_ne_zero.2 hγ.ne') (cpow_ne_zero_iff.2 (Or.inl I_ne_zero))
    rw [dslope_of_ne _ hsI, slope_def_field, hφI, sub_zero]
    refine div_ne_zero (fun h => hsI ?_) (sub_ne_zero.2 hsI)
    have him : 0 < s.im := by
      rw [mem_closedBall, dist_eq_norm] at hs
      have h := (abs_im_le_norm (s - I)).trans hs
      rw [sub_im, I_im, abs_le] at h
      linarith
    have hs0 : s ≠ 0 := fun h0 => by simp [h0] at him
    refine eq_I_of_cpow_eq hγ hs0 ?_ (sub_eq_zero.1 h)
    have h1 : 0 ≤ s.arg := arg_nonneg_iff.2 him.le
    have h2 : s.arg ≤ π := arg_le_pi s
    have h3 : |s.arg - π / 2| ≤ π / 2 := by
      rw [abs_le]; constructor <;> linarith
    calc γ * |s.arg - π / 2| ≤ γ * (π / 2) := mul_le_mul_of_nonneg_left h3 hγ.le
      _ < 2 * π := by nlinarith [Real.pi_pos]
  have hcont : ContinuousOn (fun s => dslope N I s / (γ * dslope φ I s))
      (closedBall I (1 / 2)) := by
    refine ContinuousOn.div ?_ (continuousOn_const.mul (hDd.continuousOn.mono hsub))
      fun s hs => mul_ne_zero (ofReal_ne_zero.2 hγ.ne') (hDne s hs)
    exact (continuousOn_dslope (closedBall_mem_nhds I (by norm_num))).2
      ⟨hNd.continuousOn.mono hsub, hNd.differentiableAt hbI⟩
  obtain ⟨B, hB⟩ := (isCompact_closedBall I (1 / 2)).exists_bound_of_continuousOn hcont
  set K : Set ℂ := (closedBall 0 Y ∩ {s | 0 ≤ s.re}) \ ball I (1 / 2) with hK
  have hKc : IsCompact K :=
    ((isCompact_closedBall 0 Y).inter_right (isClosed_le continuous_const
      continuous_re)).diff isOpen_ball
  have h0K : (0 : ℂ) ∈ K := by
    refine ⟨⟨mem_closedBall_self hY, le_refl (0 : ℝ)⟩, ?_⟩
    rw [mem_ball, dist_zero_left, norm_I]
    norm_num
  have hφc : ContinuousOn (fun s => ‖φ s‖) K := by
    refine fun s hs => (ContinuousAt.continuousWithinAt ?_)
    exact ((continuousAt_cpow_const_of_re_pos (Or.inl hs.1.2) (by simpa using hγ)).sub
      continuousAt_const).norm
  obtain ⟨s0, hs0, hmin⟩ := hKc.exists_isMinOn ⟨0, h0K⟩ hφc
  have hc : 0 < ‖φ s0‖ := by
    refine norm_pos_iff.2 (cpow_ne_lam hγ hγ2 hs0.1.2 fun h => hs0.2 ?_)
    rw [h]
    exact mem_ball_self (by norm_num)
  set c := ‖φ s0‖ with hcdef
  set D := |1 - γ⁻¹| with hD
  set Cf := max B 0 + c⁻¹ + 2 / γ + D with hCf
  have hC0 : 0 ≤ Cf := by
    have := le_max_right B 0
    positivity
  refine ⟨Cf, hC0, fun s hs hs0' hsI hsY => ?_⟩
  have hx : 0 ≤ ‖s‖ ^ (γ - 1) := Real.rpow_nonneg (norm_nonneg _) _
  have hs1 : s + 1 ≠ 0 := fun h => by
    have := congrArg re h
    simp at this
    linarith
  have h3 : ‖(1 - (γ : ℂ)⁻¹) / (s + 1)‖ ≤ D := by
    have h4 : 1 ≤ ‖s + 1‖ := by
      refine le_trans ?_ (re_le_norm _)
      simpa using hs
    have h5 : ‖1 - (γ : ℂ)⁻¹‖ = D := by
      rw [hD, ← Real.norm_eq_abs, ← Complex.norm_real]
      push_cast; rfl
    rw [norm_div, h5]
    exact div_le_self (abs_nonneg _) h4
  have hmain : ‖s ^ ((γ : ℂ) - 1) / (s ^ (γ : ℂ) - lam γ) - (γ : ℂ)⁻¹ / (s - I)‖
      ≤ (max B 0 + c⁻¹ + 2 / γ) * (1 + ‖s‖ ^ (γ - 1)) := by
    have hge : max B 0 + c⁻¹ * ‖s‖ ^ (γ - 1) + 2 / γ
        ≤ (max B 0 + c⁻¹ + 2 / γ) * (1 + ‖s‖ ^ (γ - 1)) := by
      have h1 : 0 ≤ max B 0 := le_max_right _ _
      have h2 : 0 ≤ c⁻¹ := (inv_pos.2 hc).le
      have h4 : 0 ≤ 2 / γ := by positivity
      nlinarith [mul_nonneg h1 hx, mul_nonneg h4 hx]
    refine le_trans ?_ hge
    by_cases hball : s ∈ closedBall I (1 / 2)
    · have e : s ^ ((γ : ℂ) - 1) / (s ^ (γ : ℂ) - lam γ) - (γ : ℂ)⁻¹ / (s - I)
          = dslope N I s / (γ * dslope φ I s) := by
        have hNI : N I = 0 := by simp only [hN, dslope_same, hderiv, sub_self]
        have h1 : s - I ≠ 0 := sub_ne_zero.2 hsI
        have h2 : s ^ (γ : ℂ) - lam γ ≠ 0 := cpow_ne_lam hγ hγ2 hs hsI
        have h3 : (γ : ℂ) ≠ 0 := ofReal_ne_zero.2 hγ.ne'
        rw [dslope_of_ne _ hsI, slope_def_field, hNI, sub_zero]
        simp only [hN]
        rw [dslope_of_ne _ hsI, slope_def_field, hφI, sub_zero]
        simp only [hφ]
        field_simp
      rw [e]
      have h1 := (hB s hball).trans (le_max_left B 0)
      have h2 : 0 ≤ c⁻¹ * ‖s‖ ^ (γ - 1) := mul_nonneg (inv_pos.2 hc).le hx
      have h4 : 0 ≤ 2 / γ := by positivity
      linarith
    · have hsK : s ∈ K := ⟨⟨by simpa using hsY, hs⟩, fun h => hball (ball_subset_closedBall h)⟩
      have h1 : c ≤ ‖s ^ (γ : ℂ) - lam γ‖ := hmin hsK
      have h2 : 1 / 2 ≤ ‖s - I‖ := by
        rw [mem_closedBall, dist_eq_norm, not_le] at hball
        exact hball.le
      have h4 : ‖s ^ ((γ : ℂ) - 1) / (s ^ (γ : ℂ) - lam γ)‖ ≤ c⁻¹ * ‖s‖ ^ (γ - 1) := by
        rw [norm_div, show (γ : ℂ) - 1 = ((γ - 1 : ℝ) : ℂ) by push_cast; rfl, norm_cpow_real,
          inv_mul_eq_div]
        exact div_le_div_of_nonneg_left hx hc h1
      have h5 : ‖(γ : ℂ)⁻¹ / (s - I)‖ ≤ 2 / γ := by
        rw [norm_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg hγ.le]
        refine (div_le_div_of_nonneg_left (by positivity) (by norm_num) h2).trans (le_of_eq ?_)
        ring
      have h6 := le_max_right B 0
      refine (norm_sub_le _ _).trans ?_
      linarith
  refine (norm_sub_le _ _).trans ((add_le_add hmain h3).trans ?_)
  have : 0 ≤ D * ‖s‖ ^ (γ - 1) := mul_nonneg (abs_nonneg _) hx
  rw [hCf]
  linarith

/-- The decay far from the origin. -/
lemma exists_resolvent_far (hγ : 0 < γ) : ∃ C Y : ℝ, 0 ≤ C ∧ 3 ≤ Y ∧ ∀ s : ℂ, Y ≤ ‖s‖ →
    ‖resolvent γ s‖ ≤ C * ‖s‖ ^ (-min 2 (1 + γ)) := by
  set p := min 2 (1 + γ) with hp
  set D := |1 - γ⁻¹| with hD
  set Y := max 3 ((2 : ℝ) ^ γ⁻¹) with hY
  refine ⟨2 + 2 / γ + 2 * D, Y, by positivity, le_max_left _ _, fun s hs => ?_⟩
  have h3 : 3 ≤ ‖s‖ := le_trans (le_max_left _ _) hs
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h3
    norm_num at h3
  set r := ‖s‖ with hr
  have hr0 : 0 < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  have h2 : 2 ≤ r ^ γ := by
    have h := Real.rpow_le_rpow (by positivity) (le_trans (le_max_right _ _) hs) hγ.le
    rwa [Real.rpow_inv_rpow (by norm_num) hγ.ne'] at h
  have hn : ‖s ^ (γ : ℂ)‖ = r ^ γ := norm_cpow_real _ _
  have hφ : r ^ γ / 2 ≤ ‖s ^ (γ : ℂ) - lam γ‖ := by
    have h := norm_sub_norm_le (s ^ (γ : ℂ)) (lam γ)
    rw [hn, norm_lam] at h
    linarith
  have hφ0 : s ^ (γ : ℂ) - lam γ ≠ 0 :=
    norm_pos_iff.1 (lt_of_lt_of_le (div_pos (by linarith) two_pos) hφ)
  have hsI : r / 2 ≤ ‖s - I‖ := by
    have h := norm_sub_norm_le s I
    rw [norm_I] at h
    linarith
  have hs1 : r / 2 ≤ ‖s + 1‖ := by
    have h := norm_sub_norm_le s (-1)
    rw [norm_neg, norm_one, sub_neg_eq_add] at h
    linarith
  have hsI0 : s - I ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) hsI)
  have hs10 : s + 1 ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) hs1)
  have e : resolvent γ s = lam γ / (s * (s ^ (γ : ℂ) - lam γ))
      - (γ : ℂ)⁻¹ * (I / (s * (s - I))) - (1 - (γ : ℂ)⁻¹) * (-1 / (s * (s + 1))) := by
    have h1 : (γ : ℂ) ≠ 0 := ofReal_ne_zero.2 hγ.ne'
    rw [resolvent, cpow_sub _ _ hs0, cpow_one]
    field_simp
    ring
  have hp2 : r ^ (-(2 : ℝ)) ≤ r ^ (-p) :=
    Real.rpow_le_rpow_of_exponent_le hr1 (neg_le_neg (min_le_left _ _))
  have hpg : r ^ (-(1 + γ)) ≤ r ^ (-p) :=
    Real.rpow_le_rpow_of_exponent_le hr1 (neg_le_neg (min_le_right _ _))
  have e2 : r ^ (-(2 : ℝ)) = (r ^ 2)⁻¹ := by rw [Real.rpow_neg hr0.le, Real.rpow_two]
  have eg : r ^ (-(1 + γ)) = (r * r ^ γ)⁻¹ := by
    rw [Real.rpow_neg hr0.le, Real.rpow_add hr0, Real.rpow_one]
  have t1 : ‖lam γ / (s * (s ^ (γ : ℂ) - lam γ))‖ ≤ 2 * r ^ (-p) := by
    rw [norm_div, norm_lam, norm_mul, ← hr]
    have h : r * (r ^ γ / 2) ≤ r * ‖s ^ (γ : ℂ) - lam γ‖ := mul_le_mul_of_nonneg_left hφ hr0.le
    refine (one_div_le_one_div_of_le (by positivity) h).trans
      (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hpg two_pos.le))
    rw [eg]
    field_simp
  have tq : ∀ (a w : ℂ), ‖a‖ = 1 → r / 2 ≤ ‖w‖ → ‖a / (s * w)‖ ≤ 2 * r ^ (-p) := by
    intro a w ha hw
    rw [norm_div, ha, norm_mul, ← hr]
    have h : r * (r / 2) ≤ r * ‖w‖ := mul_le_mul_of_nonneg_left hw hr0.le
    refine (one_div_le_one_div_of_le (by positivity) h).trans
      (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hp2 two_pos.le))
    rw [e2]
    field_simp
  have n1 : ‖(γ : ℂ)⁻¹‖ = γ⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hγ.le]
  have n2 : ‖1 - (γ : ℂ)⁻¹‖ = D := by
    rw [hD, ← Real.norm_eq_abs, ← Complex.norm_real]
    push_cast; rfl
  have t2 : ‖(γ : ℂ)⁻¹ * (I / (s * (s - I)))‖ ≤ γ⁻¹ * (2 * r ^ (-p)) := by
    rw [norm_mul, n1]
    exact mul_le_mul_of_nonneg_left (tq _ _ norm_I hsI) (inv_nonneg.2 hγ.le)
  have t3 : ‖(1 - (γ : ℂ)⁻¹) * (-1 / (s * (s + 1)))‖ ≤ D * (2 * r ^ (-p)) := by
    rw [norm_mul, n2]
    exact mul_le_mul_of_nonneg_left (tq _ _ (by simp) hs1) (abs_nonneg _)
  rw [e]
  refine (norm_sub_le _ _).trans (le_trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add t1 t2)) t3) (le_of_eq ?_))
  ring

/-- An integrable bound for the resolvent on the lines `Re s = σ`, `0 ≤ σ ≤ 2`. -/
lemma exists_resolvent_bound (hγ : 0 < γ) (hγ2 : γ < 2) :
    ∃ g : ℝ → ℝ, Integrable g ∧ Tendsto g (cocompact ℝ) (𝓝 0) ∧
      ∀ σ ∈ Icc (0 : ℝ) 2, ∀ y : ℝ, y ≠ 0 → y ≠ 1 → ‖resolvent γ (σ + y * I)‖ ≤ g y := by
  obtain ⟨C2, Y, hC2, hY, hfar⟩ := exists_resolvent_far hγ
  obtain ⟨C1, hC1, hnear⟩ := exists_resolvent_near hγ hγ2 (le_trans (by norm_num) hY)
  set p := min 2 (1 + γ) with hp
  have hp1 : 1 < p := lt_min one_lt_two (by linarith)
  have hp0 : 0 < p := by linarith
  set g1 : ℝ → ℝ := (Icc (-Y) Y).indicator fun y => C1 * (1 + Y ^ (γ - 1) + |y| ^ (γ - 1))
    with hg1
  set g2 : ℝ → ℝ := fun y => C2 * 2 ^ p * (1 + ‖y‖) ^ (-p) with hg2
  have hY0 : 0 ≤ Y := le_trans (by norm_num) hY
  have hpow : IntegrableOn (fun y : ℝ => |y| ^ (γ - 1)) (Icc (-Y) Y) := by
    have h1 : IntervalIntegrable (fun y : ℝ => |y| ^ (γ - 1)) volume 0 Y := by
      refine (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := Y) (r := γ - 1)
        (by linarith)).congr fun y hy => ?_
      rw [uIoc_of_le hY0] at hy
      show y ^ (γ - 1) = |y| ^ (γ - 1)
      rw [abs_of_pos hy.1]
    have h2 : IntervalIntegrable (fun y : ℝ => |y| ^ (γ - 1)) volume (-Y) 0 := by
      have := ((IntervalIntegrable.iff_comp_neg (by simp)).1 h1).symm
      simpa only [abs_neg, neg_zero] using this
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).1 (h2.trans h1)
  have hi1 : Integrable g1 := by
    rw [hg1, integrable_indicator_iff measurableSet_Icc]
    exact ((integrableOn_const (measure_Icc_lt_top.ne)).add hpow).const_mul C1
  have hi2 : Integrable g2 := by
    refine (integrable_one_add_norm (E := ℝ) (μ := volume) (r := p) ?_).const_mul _
    simpa using hp1
  have hg10 : ∀ y, 0 ≤ g1 y := fun y => indicator_nonneg (fun y _ => by
    have h1 := Real.rpow_nonneg hY0 (γ - 1)
    have h2 := Real.rpow_nonneg (abs_nonneg y) (γ - 1)
    positivity) y
  have hg20 : ∀ y, 0 ≤ g2 y := fun y => by
    simp only [hg2]; positivity
  refine ⟨g1 + g2, hi1.add hi2, ?_, fun σ hσ y hy0 hy1 => ?_⟩
  · have h1 : Tendsto g1 (cocompact ℝ) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(isCompact_Icc (a := -Y) (b := Y)).compl_mem_cocompact] with y hy
      rw [hg1, indicator_of_notMem hy]
    have h2 : Tendsto g2 (cocompact ℝ) (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop hp0).comp
        (tendsto_atTop_add_const_left _ 1 (tendsto_norm_cocompact_atTop (E := ℝ)))
      simpa [hg2, Function.comp_def] using h.const_mul (C2 * 2 ^ p)
    show Tendsto (fun y => g1 y + g2 y) (cocompact ℝ) (𝓝 0)
    simpa only [add_zero] using h1.add h2
  · set s : ℂ := σ + y * I with hs
    have hsre : s.re = σ := by simp [hs]
    have hsim : s.im = y := by simp [hs]
    have hs0 : s ≠ 0 := fun h => hy0 (by rw [← hsim, h, zero_im])
    have hsI : s ≠ I := fun h => hy1 (by rw [← hsim, h, I_im])
    have hys : |y| ≤ ‖s‖ := hsim ▸ abs_im_le_norm s
    have hy' : 0 < |y| := abs_pos.2 hy0
    show _ ≤ g1 y + g2 y
    rcases le_or_gt ‖s‖ Y with h | h
    · refine le_add_of_le_of_nonneg ?_ (hg20 y)
      rw [hg1, indicator_of_mem (show y ∈ Icc (-Y) Y from abs_le.1 (hys.trans h))]
      refine (hnear s (hsre ▸ hσ.1) hs0 hsI h).trans (mul_le_mul_of_nonneg_left ?_ hC1)
      have h1 := Real.rpow_nonneg hY0 (γ - 1)
      have h2 := Real.rpow_nonneg (abs_nonneg y) (γ - 1)
      rcases le_total 1 γ with hg | hg
      · have := Real.rpow_le_rpow (norm_nonneg s) h (show 0 ≤ γ - 1 by linarith)
        linarith
      · have := Real.rpow_le_rpow_of_nonpos hy' hys (show γ - 1 ≤ 0 by linarith)
        linarith
    · refine le_add_of_nonneg_of_le (hg10 y) ?_
      have hy2 : 1 ≤ |y| := by
        have h1 := norm_le_abs_re_add_abs_im s
        rw [hsre, hsim, abs_of_nonneg hσ.1] at h1
        linarith [hσ.2]
      refine (hfar s h.le).trans ?_
      have h1 : ‖s‖ ^ (-p) ≤ |y| ^ (-p) := Real.rpow_le_rpow_of_nonpos hy' hys (by linarith)
      have h2 : |y| ^ (-p) ≤ 2 ^ p * (1 + |y|) ^ (-p) := by
        have h3 : (2 * |y|) ^ (-p) ≤ (1 + |y|) ^ (-p) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
        rw [Real.mul_rpow two_pos.le (abs_nonneg _), Real.rpow_neg two_pos.le] at h3
        rwa [inv_mul_le_iff₀ (by positivity)] at h3
      simp only [hg2, Real.norm_eq_abs]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (h1.trans h2) hC2

end Transform

end ErdosReddyRational
