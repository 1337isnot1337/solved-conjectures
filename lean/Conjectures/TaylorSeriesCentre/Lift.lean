import Conjectures.TaylorSeriesCentre.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The lift of a disc automorphism to the real line

`lift w` is a real analytic function with `φ_w(e^{is}) = e^{i lift w s}`. We compute its first
two derivatives and the strength of the quadratic phase in Lemma 1.
-/

namespace TaylorSeriesCentre

open Complex Filter Topology ComplexConjugate

noncomputable section

/-- The rotated point `w e^{-is}`. -/
def rot (w : ℂ) (s : ℝ) : ℂ := w * exp (-(I * s))

/-- The lift `Φ` of `φ_w`. -/
def lift (w : ℂ) (s : ℝ) : ℝ := s + 2 * (log (1 - rot w s)).im

/-- The first derivative of `lift w`. -/
def lift' (w : ℂ) (s : ℝ) : ℝ := ((1 + rot w s) / (1 - rot w s)).re

/-- The second derivative of `lift w`. -/
def lift'' (w : ℂ) (s : ℝ) : ℝ := (-(2 * I * rot w s) / (1 - rot w s) ^ 2).re

lemma norm_rot (w : ℂ) (s : ℝ) : ‖rot w s‖ = ‖w‖ := by
  have : ‖exp (-(I * (s : ℂ)))‖ = 1 := by
    rw [show -(I * (s : ℂ)) = ((-s : ℝ) : ℂ) * I by push_cast; ring]
    exact norm_exp_ofReal_mul_I _
  rw [rot, norm_mul, this, mul_one]

lemma one_sub_rot_re_pos {w : ℂ} (hw : w ∈ disc) (s : ℝ) : 0 < (1 - rot w s).re := by
  have h1 := re_le_norm (rot w s)
  rw [norm_rot] at h1
  have := mem_disc.1 hw
  simp only [sub_re, one_re]; linarith

lemma one_sub_rot_ne {w : ℂ} (hw : w ∈ disc) (s : ℝ) : 1 - rot w s ≠ 0 := by
  intro h
  have := one_sub_rot_re_pos hw s
  rw [h] at this; simp at this

lemma hasDerivAt_rot (w : ℂ) (s : ℝ) : HasDerivAt (rot w) (-(I * rot w s)) s := by
  have h1 : HasDerivAt (fun x : ℝ => -(I * (x : ℂ))) (-I) s := by
    simpa using ((ofRealCLM.hasDerivAt (x := s)).const_mul I).fun_neg
  have h2 := h1.cexp.const_mul w
  refine h2.congr_deriv ?_
  rw [rot]; ring

lemma hasDerivAt_lift {w : ℂ} (hw : w ∈ disc) (s : ℝ) :
    HasDerivAt (lift w) (lift' w s) s := by
  have h0 := one_sub_rot_ne hw s
  have h1 : HasDerivAt (fun x => log (1 - rot w x)) ((I * rot w s) / (1 - rot w s)) s := by
    have := ((hasDerivAt_rot w s).const_sub 1).clog_real (Or.inl (one_sub_rot_re_pos hw s))
    simpa using this
  have h2 : HasDerivAt (fun x => (log (1 - rot w x)).im) ((I * rot w s) / (1 - rot w s)).im s :=
    imCLM.hasFDerivAt.comp_hasDerivAt s h1
  refine ((hasDerivAt_id' s).add (h2.const_mul 2)).congr_deriv ?_
  have e : (1 + rot w s) / (1 - rot w s) = 1 + 2 * (rot w s / (1 - rot w s)) := by
    field_simp; ring
  rw [lift', e, mul_div_assoc]
  simp

lemma hasDerivAt_lift' {w : ℂ} (hw : w ∈ disc) (s : ℝ) :
    HasDerivAt (lift' w) (lift'' w s) s := by
  have h0 := one_sub_rot_ne hw s
  have h1 := ((hasDerivAt_rot w s).const_add 1).fun_div ((hasDerivAt_rot w s).const_sub 1) h0
  have h2 : HasDerivAt (lift' w) _ s := reCLM.hasFDerivAt.comp_hasDerivAt s h1
  refine h2.congr_deriv ?_
  rw [lift'', reCLM_apply]
  congr 2
  ring

lemma exp_lift {w : ℂ} (hw : w ∈ disc) (s : ℝ) :
    exp (I * lift w s) = mob w (exp (I * s)) := by
  have h0 := one_sub_rot_ne hw s
  set u := 1 - rot w s with hu
  have hz : exp (I * (s : ℂ)) ≠ 0 := exp_ne_zero _
  have hinv : exp (-(I * (s : ℂ))) = (exp (I * (s : ℂ)))⁻¹ := exp_neg _
  have hconj : conj (exp (I * (s : ℂ))) = (exp (I * (s : ℂ)))⁻¹ := by
    rw [← exp_conj, ← exp_neg]; congr 1; simp
  have e1 : exp (I * (s : ℂ)) - w = exp (I * (s : ℂ)) * u := by
    rw [hu, rot, hinv]; field_simp
  have e2 : 1 - conj w * exp (I * (s : ℂ)) = conj u := by
    rw [hu, rot, map_sub, map_mul, hinv, map_inv₀, hconj, inv_inv, map_one]
  have hcu : conj u ≠ 0 := (map_ne_zero _).2 h0
  have e3 : u / conj u = exp (2 * (log u).im * I) := by
    have h1 : u = exp (log u) := (exp_log h0).symm
    have h2 : conj u = exp (conj (log u)) := by rw [exp_conj, exp_log h0]
    rw [h2]; nth_rw 1 [h1]
    rw [← exp_sub]
    congr 1
    rw [sub_conj]; push_cast; ring
  rw [mob, e1, e2, mul_div_assoc, e3, ← exp_add, lift]
  congr 1
  push_cast; ring

lemma lift_add_two_pi (w : ℂ) (s : ℝ) (k : ℤ) :
    lift w (s + 2 * Real.pi * k) = lift w s + 2 * Real.pi * k := by
  have : rot w (s + 2 * Real.pi * k) = rot w s := by
    rw [rot, rot]
    congr 1
    have h : -(I * ((s + 2 * Real.pi * k : ℝ) : ℂ)) = -(I * s) + ((-k : ℤ) : ℂ) * (2 * Real.pi * I) := by
      push_cast; ring
    rw [h, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  rw [lift, lift, this]; ring

/-! ### Bounds -/

lemma lift'_eq {w : ℂ} (s : ℝ) :
    lift' w s = (1 - ‖w‖ ^ 2) / ‖1 - rot w s‖ ^ 2 := by
  rw [lift', div_re, ← normSq_eq_norm_sq (1 - rot w s), ← norm_rot w s, ← normSq_eq_norm_sq,
    ← add_div, normSq_apply (rot w s)]
  congr 1
  simp; ring

lemma lift''_eq {w : ℂ} (hw : w ∈ disc) (s : ℝ) :
    lift'' w s = 2 * (rot w s).im * (1 - ‖w‖ ^ 2) / ‖1 - rot w s‖ ^ 4 := by
  have h0 := one_sub_rot_ne hw s
  have h1 : (‖1 - rot w s‖ : ℂ) ≠ 0 := by simpa using h0
  have e : -(2 * I * rot w s) / (1 - rot w s) ^ 2 =
      -(2 * I * rot w s) * conj (1 - rot w s) ^ 2 / ((‖1 - rot w s‖ ^ 4 : ℝ) : ℂ) := by
    have h2 : ((‖1 - rot w s‖ ^ 4 : ℝ) : ℂ) = (1 - rot w s) ^ 2 * conj (1 - rot w s) ^ 2 := by
      rw [← mul_pow, mul_conj, normSq_eq_norm_sq]; push_cast; ring
    have h3 : conj (1 - rot w s) ≠ 0 := (map_ne_zero _).2 h0
    rw [h2]; field_simp
  rw [lift'', e, div_ofReal_re, ← norm_rot w s, ← normSq_eq_norm_sq, normSq_apply]
  congr 1
  simp [pow_two]; ring

lemma norm_one_sub_rot_bounds {w : ℂ} {r : ℝ} (hw : ‖w‖ ≤ r) (s : ℝ) :
    1 - r ≤ ‖1 - rot w s‖ ∧ ‖1 - rot w s‖ ≤ 1 + r := by
  constructor
  · have := norm_sub_norm_le (1 : ℂ) (rot w s)
    rw [norm_rot, norm_one] at this; linarith
  · have := norm_sub_le (1 : ℂ) (rot w s)
    rw [norm_rot, norm_one] at this; linarith

lemma lift'_bounds {w : ℂ} {r : ℝ} (hr : r < 1) (hw : ‖w‖ ≤ r) (s : ℝ) :
    (1 - r ^ 2) / 4 ≤ lift' w s ∧ lift' w s ≤ 1 / (1 - r) ^ 2 := by
  obtain ⟨h1, h2⟩ := norm_one_sub_rot_bounds hw s
  have h0 := norm_nonneg w
  have hr0 : 0 ≤ r := h0.trans hw
  have hw2 : ‖w‖ ^ 2 ≤ r ^ 2 := by gcongr
  have hr2 : r ^ 2 < 1 := by nlinarith
  have hpos : 0 < ‖1 - rot w s‖ := by linarith
  rw [lift'_eq]
  constructor
  · apply div_le_div₀ (by linarith) (by linarith) (by positivity)
    nlinarith
  · apply div_le_div₀ zero_le_one (by nlinarith) (by nlinarith)
    gcongr

lemma lift''_bound {w : ℂ} {r : ℝ} (hr : r < 1) (hw : ‖w‖ ≤ r) (s : ℝ) :
    |lift'' w s| ≤ 2 / (1 - r) ^ 4 := by
  obtain ⟨h1, -⟩ := norm_one_sub_rot_bounds hw s
  have hwd : w ∈ disc := lt_of_le_of_lt hw hr
  have h0 := norm_nonneg w
  have him : |(rot w s).im| ≤ 1 := (abs_im_le_norm _).trans (by rw [norm_rot]; linarith)
  have hpos : 0 < 1 - r := by linarith
  have h3 : |1 - ‖w‖ ^ 2| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  rw [lift''_eq hwd, abs_div, abs_mul, abs_mul, abs_two, abs_of_nonneg (a := ‖1 - rot w s‖ ^ 4)
    (by positivity)]
  apply div_le_div₀ (by norm_num) _ (by positivity) (by gcongr)
  nlinarith [abs_nonneg (rot w s).im, abs_nonneg (1 - ‖w‖ ^ 2),
    mul_le_mul him h3 (abs_nonneg _) zero_le_one]

/-! ### The point that is mapped to `ζ` -/

/-- A real number `s₀` with `φ_w(e^{is₀}) = e^{iα}`. -/
def base (α : ℝ) (w : ℂ) : ℝ := lift (-w) α

lemma exp_lift_base {w : ℂ} (hw : w ∈ disc) (α : ℝ) :
    exp (I * lift w (base α w)) = exp (I * α) := by
  have h1 : ‖exp (I * (α : ℂ))‖ ≤ 1 := by rw [mul_comm, norm_exp_ofReal_mul_I]
  rw [exp_lift hw, base, exp_lift (neg_mem_disc hw), mob_mob_neg hw h1]

/-- The strength `c_ζ(w)` of the quadratic phase. -/
def chirpRate (ζ w : ℂ) : ℝ := ((ζ - w) / (ζ + w)).im

lemma lift''_base {w : ℂ} (hw : w ∈ disc) (α : ℝ) :
    lift'' w (base α w) = -(chirpRate (exp (I * α)) w * lift' w (base α w) ^ 2) := by
  set s := base α w
  set q := rot w s with hq
  have h0 : 1 - q ≠ 0 := one_sub_rot_ne hw s
  have hcq : conj (1 - q) ≠ 0 := (map_ne_zero _).2 h0
  set z := exp (I * (s : ℂ)) with hz
  have hz0 : z ≠ 0 := exp_ne_zero _
  have hw1 : w = z * q := by
    rw [hq, rot, exp_neg, ← hz]; field_simp
  have hzz : conj z * z = 1 := by
    rw [hz, ← exp_conj, ← exp_add]
    simp
  have hζ : exp (I * (α : ℂ)) = z * (1 - q) / conj (1 - q) := by
    rw [← exp_lift_base hw α, exp_lift hw, mob, ← hz]
    congr 1
    · nth_rw 1 [hw1]; ring
    · rw [hw1, map_mul, map_sub, map_one]
      linear_combination -(conj q) * hzz
  have hn : ‖q‖ = ‖w‖ := norm_rot w s
  have hw' := mem_disc.1 hw
  have hpos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hqq : q * conj q = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_conj, normSq_eq_norm_sq, hn]
  have hD : (1 : ℂ) - ((‖w‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    rw [← ofReal_one, ← ofReal_sub]; exact_mod_cast hpos.ne'
  have hrate : chirpRate (exp (I * α)) w = -(2 * q.im) / (1 - ‖w‖ ^ 2) := by
    have e1 : exp (I * (α : ℂ)) - w = z * (1 - 2 * q + ((‖w‖ ^ 2 : ℝ) : ℂ)) / conj (1 - q) := by
      rw [hζ, eq_div_iff hcq, sub_mul, div_mul_cancel₀ _ hcq, ← hqq, map_sub, map_one]
      nth_rw 1 [hw1]; ring
    have e2 : exp (I * (α : ℂ)) + w = z * (1 - ((‖w‖ ^ 2 : ℝ) : ℂ)) / conj (1 - q) := by
      rw [hζ, eq_div_iff hcq, add_mul, div_mul_cancel₀ _ hcq, ← hqq, map_sub, map_one]
      nth_rw 1 [hw1]; ring
    rw [chirpRate, e1, e2, div_div_div_cancel_right₀ hcq, mul_div_mul_left _ _ hz0,
      ← ofReal_one, ← ofReal_sub, div_ofReal_im]
    congr 1
    simp only [add_im, ofReal_im]
    simp
  have hne : ‖1 - q‖ ≠ 0 := by simpa using h0
  rw [hrate, lift''_eq hw, lift'_eq, ← hq]
  field_simp

lemma continuousAt_lift'' {w : ℂ} (hw : w ∈ disc) (s : ℝ) :
    ContinuousAt (fun x : ℂ × ℝ => lift'' x.1 x.2) (w, s) := by
  have h0 := one_sub_rot_ne hw s
  have hr : Continuous fun x : ℂ × ℝ => rot x.1 x.2 := by unfold rot; fun_prop
  unfold lift''
  refine continuous_re.continuousAt.comp ?_
  exact ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using h0)

lemma continuousAt_lift' {w : ℂ} (hw : w ∈ disc) (s : ℝ) :
    ContinuousAt (fun x : ℂ × ℝ => lift' x.1 x.2) (w, s) := by
  have h0 := one_sub_rot_ne hw s
  have hr : Continuous fun x : ℂ × ℝ => rot x.1 x.2 := by unfold rot; fun_prop
  unfold lift'
  refine continuous_re.continuousAt.comp ?_
  exact ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using h0)

lemma continuousAt_base {w : ℂ} (hw : w ∈ disc) (α : ℝ) : ContinuousAt (base α) w := by
  have h0 := one_sub_rot_re_pos (neg_mem_disc hw) α
  unfold base lift
  have hr : Continuous fun x : ℂ => 1 - rot (-x) α := by unfold rot; fun_prop
  have := (hr.continuousAt (x := w)).clog (Or.inl h0)
  exact continuousAt_const.add (continuousAt_const.mul (continuous_im.continuousAt.comp this))

end

end TaylorSeriesCentre
