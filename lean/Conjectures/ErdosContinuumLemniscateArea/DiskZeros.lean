import Conjectures.ErdosContinuumLemniscateArea.Blaschke
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Zeros of the real part of a mean of logarithms

For `‖a j‖ ≤ 1` put `logMean a w = -(1/n) ∑ log (1 - a j * w)`. On a circle of radius `r ≤ 1/3` the
number of zeros of its real part is at most `2 n`. It is also bounded by a constant times
`log (1/η)`, if the real part has absolute value at least `η` somewhere on the circle.
-/

open Set Metric Filter Topology
open scoped ComplexConjugate

namespace ErdosContinuumLemniscateArea

noncomputable section

variable {n : ℕ} {a : Fin n → ℂ} {r : ℝ}

/-- The mean of the logarithms. -/
def logMean (a : Fin n → ℂ) (w : ℂ) : ℂ := -(∑ j, Complex.log (1 - a j * w)) / n

lemma logMean_zero (a : Fin n → ℂ) : logMean a 0 = 0 := by simp [logMean]

lemma one_sub_mem (ha : ∀ j, ‖a j‖ ≤ 1) {w : ℂ} (hw : ‖w‖ < 1) (j : Fin n) :
    1 - a j * w ∈ Complex.slitPlane := by
  rw [sub_eq_add_neg]
  refine Complex.mem_slitPlane_of_norm_lt_one ?_
  rw [norm_neg, norm_mul]
  nlinarith [ha j, norm_nonneg (a j), norm_nonneg w]

lemma differentiableOn_logMean (ha : ∀ j, ‖a j‖ ≤ 1) :
    DifferentiableOn ℂ (logMean a) (ball 0 1) := by
  intro w hw
  refine DifferentiableWithinAt.div_const (DifferentiableWithinAt.neg
    (DifferentiableWithinAt.fun_sum fun j _ => ?_)) _
  exact DifferentiableWithinAt.clog (by fun_prop) (one_sub_mem ha (mem_ball_zero_iff.1 hw) j)

lemma norm_logMean_le (ha : ∀ j, ‖a j‖ ≤ 1) {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) : ‖logMean a w‖ ≤ 1 := by
  rw [logMean, norm_div, norm_neg, Complex.norm_natCast]
  refine div_le_one_of_le₀ ((norm_sum_le _ _).trans ?_) (Nat.cast_nonneg n)
  calc _ ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
        have h1 : ‖-(a j * w)‖ ≤ 1 / 2 := by
          rw [norm_neg, norm_mul]
          nlinarith [ha j, norm_nonneg (a j), norm_nonneg w]
        have h2 := Complex.norm_log_one_add_half_le_self h1
        rw [← sub_eq_add_neg] at h2
        linarith
    _ = n := by simp

lemma logMean_conj (ha : ∀ j, ‖a j‖ ≤ 1) {w : ℂ} (hw : ‖w‖ < 1) :
    logMean a (conj w) = conj (logMean (fun j => conj (a j)) w) := by
  rw [logMean, logMean, map_div₀, map_neg, map_sum, Complex.conj_natCast]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Complex.log_conj _ (Complex.slitPlane_arg_ne_pi
    (one_sub_mem (a := fun j => conj (a j)) (fun j => by rw [Complex.norm_conj]; exact ha j) hw j))]
  simp

/-- The product of the factors in terms of the mean. -/
lemma prod_norm_eq (hn : 0 < n) (ha : ∀ j, ‖a j‖ ≤ 1) {w : ℂ} (hw : ‖w‖ < 1) :
    ∏ j, ‖1 - a j * w‖ = Real.exp (-(n * (logMean a w).re)) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : (logMean a w).re = -(∑ j, Real.log ‖1 - a j * w‖) / n := by
    rw [logMean, Complex.div_natCast_re, Complex.neg_re, Complex.re_sum]
    simp only [Complex.log_re]
  rw [h1, mul_div_cancel₀ _ hn', neg_neg, Real.exp_sum]
  refine Finset.prod_congr rfl fun j _ => (Real.exp_log (norm_pos_iff.2 ?_)).symm
  exact Complex.slitPlane_ne_zero (one_sub_mem ha hw j)

/-- **The first bound for the zeros.** They are roots of a polynomial of degree at most `2 n`. -/
theorem card_zeros_le_degree (hn : 0 < n) (ha : ∀ j, ‖a j‖ ≤ 1) (hr : 0 < r) (hr1 : r < 1) {w₀ : ℂ}
    (hw₀ : ‖w₀‖ = r) (h₀ : (logMean a w₀).re ≠ 0) (s : Finset ℂ)
    (hs : ∀ w ∈ s, ‖w‖ = r ∧ (logMean a w).re = 0) : s.card ≤ 2 * n := by
  classical
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  set P : Polynomial ℂ := (∏ j, (1 - Polynomial.C (a j) * Polynomial.X)) *
    (∏ j, (Polynomial.X - Polynomial.C (conj (a j) * (r : ℂ) ^ 2))) - Polynomial.X ^ n with hP
  have hev : ∀ w : ℂ, ‖w‖ = r → P.eval w =
      w ^ n * ((Real.exp (-(n * (logMean a w).re)) ^ 2 : ℝ) - 1) := by
    intro w hw
    have hw1 : w * conj w = (r : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]; push_cast; ring
    have h1 : ∏ j, (w - conj (a j) * (r : ℂ) ^ 2) = w ^ n * ∏ j, conj (1 - a j * w) := by
      rw [← Fin.prod_const n w, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← hw1]; simp; ring
    rw [hP]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_one,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
    rw [h1, ← prod_norm_eq hn ha (by rw [hw]; exact hr1), ← map_prod, mul_left_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, norm_prod]
    ring
  have hP0 : P ≠ 0 := by
    intro h0
    have h1 := hev w₀ hw₀
    rw [h0, Polynomial.eval_zero, eq_comm, mul_eq_zero] at h1
    rcases h1 with h1 | h1
    · have := pow_eq_zero_iff hn.ne' |>.1 h1
      rw [this, norm_zero] at hw₀; exact hr.ne hw₀
    · rw [sub_eq_zero, ← Complex.ofReal_one, Complex.ofReal_inj, ← Real.exp_nat_mul,
        Real.exp_eq_one_iff] at h1
      exact h₀ (by
        push_cast at h1
        have : (n : ℝ) * (logMean a w₀).re = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_left hn')
  have hdeg : P.natDegree ≤ 2 * n := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by rw [Polynomial.natDegree_X_pow]; omega))
    refine Polynomial.natDegree_mul_le.trans ?_
    have h1 : (∏ j, (1 - Polynomial.C (a j) * Polynomial.X)).natDegree ≤ n := by
      refine (Polynomial.natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans
        (by simp : ∑ _j : Fin n, 1 ≤ n))
      compute_degree
    have h2 : (∏ j, (Polynomial.X - Polynomial.C (conj (a j) * (r : ℂ) ^ 2))).natDegree ≤ n := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _,
        Finset.sum_congr rfl fun j _ => Polynomial.natDegree_X_sub_C _]
      simp
    omega
  have hsub : s ⊆ P.roots.toFinset := fun w hw => by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def, hev w (hs w hw).1,
      (hs w hw).2]
    simp
  exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' P).trans hdeg))

/-! ### The second bound -/

/-- A holomorphic map of the unit disc into a strip. -/
def strip (ζ : ℂ) : ℂ := (Complex.log (1 + ζ) - Complex.log (1 - ζ)) / 32

lemma differentiableOn_strip : DifferentiableOn ℂ strip (ball 0 1) := by
  intro ζ hζ
  rw [mem_ball_zero_iff] at hζ
  refine DifferentiableWithinAt.div_const (DifferentiableWithinAt.sub ?_ ?_) _
  · exact DifferentiableWithinAt.clog (by fun_prop) (Complex.mem_slitPlane_of_norm_lt_one hζ)
  · exact DifferentiableWithinAt.clog (by fun_prop) (by
      rw [sub_eq_add_neg]; exact Complex.mem_slitPlane_of_norm_lt_one (by rwa [norm_neg]))

lemma abs_im_strip_le (ζ : ℂ) : |(strip ζ).im| ≤ 1 / 4 := by
  have h1 := Complex.abs_arg_le_pi (1 + ζ)
  have h2 := Complex.abs_arg_le_pi (1 - ζ)
  have h3 : (strip ζ).im = (Complex.arg (1 + ζ) - Complex.arg (1 - ζ)) / 32 := by
    rw [strip, show (32 : ℂ) = ((32 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im, Complex.sub_im,
      Complex.log_im, Complex.log_im]
  rw [abs_le] at *
  rw [h3]
  have h4 := Real.pi_le_four
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The point of the real diameter that `strip` maps to `x`. -/
def preStrip (x : ℝ) : ℝ := 1 - 2 / (Real.exp (32 * x) + 1)

lemma preStrip_neg (x : ℝ) : preStrip (-x) = -preStrip x := by
  have h := Real.exp_pos (32 * x)
  rw [preStrip, preStrip, mul_neg, Real.exp_neg]
  field_simp
  ring

lemma abs_preStrip_le {x : ℝ} (hx : |x| ≤ Real.pi) : |preStrip x| ≤ preStrip Real.pi := by
  have hmono : ∀ {x y : ℝ}, x ≤ y → preStrip x ≤ preStrip y := fun {x y} h => by
    unfold preStrip; gcongr
  rw [abs_le] at hx ⊢
  exact ⟨by rw [← preStrip_neg]; exact hmono hx.1, hmono hx.2⟩

lemma preStrip_lt_one (x : ℝ) : preStrip x < 1 := by
  rw [preStrip, sub_lt_self_iff]; positivity

lemma preStrip_pi_pos : 0 < preStrip Real.pi := by
  rw [preStrip, sub_pos, div_lt_one (by positivity)]
  linarith [Real.add_one_lt_exp (show 32 * Real.pi ≠ 0 by positivity), Real.two_le_pi]

lemma strip_preStrip (x : ℝ) : strip (preStrip x) = x := by
  have h := Real.exp_pos (32 * x)
  have h1 : 0 < 2 * Real.exp (32 * x) / (Real.exp (32 * x) + 1) := by positivity
  have h2 : 0 < 2 / (Real.exp (32 * x) + 1) := by positivity
  have h3 : 1 + preStrip x = 2 * Real.exp (32 * x) / (Real.exp (32 * x) + 1) := by
    rw [preStrip]; field_simp; ring
  have h4 : 1 - preStrip x = 2 / (Real.exp (32 * x) + 1) := by rw [preStrip]; ring
  rw [strip, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_sub, h3, h4,
    ← Complex.ofReal_log h1.le, ← Complex.ofReal_log h2.le, ← Complex.ofReal_sub,
    ← Real.log_div h1.ne' h2.ne', show 2 * Real.exp (32 * x) / (Real.exp (32 * x) + 1) /
      (2 / (Real.exp (32 * x) + 1)) = Real.exp (32 * x) by field_simp, Real.log_exp]
  push_cast; ring

/-- The constant in the second bound. -/
def zeroRatio : ℝ := preStrip Real.pi / ((1 + preStrip Real.pi) / 2)

lemma zeroRatio_pos : 0 < zeroRatio := by
  have := preStrip_pi_pos
  unfold zeroRatio; positivity

lemma zeroRatio_lt_one : zeroRatio < 1 := by
  have := preStrip_pi_pos
  rw [zeroRatio, div_lt_one (by positivity)]
  linarith [preStrip_lt_one Real.pi]

lemma norm_turn_le {w₀ : ℂ} (h₀ : ‖w₀‖ ≤ 1 / 3) {x : ℂ} (hx : |x.im| ≤ 1 / 4) :
    ‖w₀ * Complex.exp (x * Complex.I)‖ ≤ 1 / 2 := by
  have h1 : Real.exp (1 / 4) ≤ 3 / 2 := by
    have h2 := Real.add_one_le_exp (-(1 / 4) : ℝ)
    rw [Real.exp_neg] at h2
    have h3 : Real.exp (1 / 4) * (Real.exp (1 / 4))⁻¹ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'
    nlinarith [Real.exp_pos (1 / 4)]
  rw [norm_mul, Complex.norm_exp, Complex.mul_I_re]
  calc ‖w₀‖ * Real.exp (-x.im) ≤ 1 / 3 * (3 / 2) := by
        gcongr
        exact (Real.exp_le_exp.2 (by linarith [abs_le.1 hx])).trans h1
    _ = 1 / 2 := by norm_num

/-- **The second bound for the zeros.** -/
theorem le_pow_card_zeros (ha : ∀ j, ‖a j‖ ≤ 1) (hr1 : r ≤ 1 / 3) {w₀ : ℂ}
    (hw₀ : ‖w₀‖ = r) (hr : 0 < r) (s : Finset ℂ)
    (hs : ∀ w ∈ s, ‖w‖ = r ∧ (logMean a w).re = 0) :
    |(logMean a w₀).re| ≤ zeroRatio ^ s.card := by
  classical
  set σ := preStrip Real.pi with hσ
  have hσ0 : 0 < σ := preStrip_pi_pos
  have hσ1 : σ < 1 := preStrip_lt_one _
  set l := (1 + σ) / 2 with hl
  have hl0 : 0 < l := by rw [hl]; positivity
  have hl1 : l < 1 := by rw [hl]; linarith
  have hw0 : w₀ ≠ 0 := norm_pos_iff.1 (by rw [hw₀]; exact hr)
  set b : Fin n → ℂ := fun j => conj (a j) with hb
  have hbn : ∀ j, ‖b j‖ ≤ 1 := fun j => by rw [hb]; simp only; rw [Complex.norm_conj]; exact ha j
  set φ : ℂ → ℂ := fun ζ => strip (l * ζ) with hφ
  set g : ℂ → ℂ := fun ζ => (logMean a (w₀ * Complex.exp (φ ζ * Complex.I)) +
    logMean b (conj w₀ * Complex.exp (-φ ζ * Complex.I))) / 2 with hg
  have hφi : ∀ ζ, |(φ ζ).im| ≤ 1 / 4 := fun ζ => (abs_im_strip_le _)
  have hA : ∀ ζ, ‖w₀ * Complex.exp (φ ζ * Complex.I)‖ ≤ 1 / 2 := fun ζ =>
    norm_turn_le (by rw [hw₀]; exact hr1) (hφi ζ)
  have hB : ∀ ζ, ‖conj w₀ * Complex.exp (-φ ζ * Complex.I)‖ ≤ 1 / 2 := fun ζ =>
    norm_turn_le (by rw [Complex.norm_conj, hw₀]; exact hr1) (by
      rw [Complex.neg_im, abs_neg]; exact hφi ζ)
  have hφd : DifferentiableOn ℂ φ (ball 0 (1 / l)) := by
    refine differentiableOn_strip.comp (by fun_prop) fun ζ hζ => ?_
    rw [mem_ball_zero_iff, lt_div_iff₀ hl0] at hζ
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl0.le, mul_comm]
    exact hζ
  have hgd : DifferentiableOn ℂ g (ball 0 (1 / l)) := by
    refine DifferentiableOn.div_const (DifferentiableOn.add ?_ ?_) _
    · exact (differentiableOn_logMean ha).comp (by fun_prop) fun ζ _ =>
        mem_ball_zero_iff.2 ((hA ζ).trans_lt (by norm_num))
    · exact (differentiableOn_logMean hbn).comp (by fun_prop) fun ζ _ =>
        mem_ball_zero_iff.2 ((hB ζ).trans_lt (by norm_num))
  -- values at the points of the real diameter
  have hval : ∀ x : ℝ, g ((preStrip x / l : ℝ) : ℂ) =
      ((logMean a (w₀ * Complex.exp (x * Complex.I))).re : ℂ) := by
    intro x
    have h1 : φ ((preStrip x / l : ℝ) : ℂ) = x := by
      rw [hφ]; simp only
      rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hl0.ne', strip_preStrip]
    have h2 : conj w₀ * Complex.exp (-(x : ℂ) * Complex.I) =
        conj (w₀ * Complex.exp (x * Complex.I)) := by
      rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
      congr 2; ring
    have h3 : ‖w₀ * Complex.exp (x * Complex.I)‖ < 1 := by
      rw [← h1]; exact (hA _).trans_lt (by norm_num)
    rw [hg]; simp only
    rw [h1, h2, logMean_conj hbn h3, Complex.re_eq_add_conj]
    simp [hb]
  set pt : ℂ → ℂ := fun w => ((preStrip (Complex.arg (w / w₀)) / l : ℝ) : ℂ) with hpt
  have hturn : ∀ w, ‖w‖ = r → w₀ * Complex.exp (Complex.arg (w / w₀) * Complex.I) = w := by
    intro w hw
    have h1 := Complex.norm_mul_exp_arg_mul_I (w / w₀)
    rw [norm_div, hw, hw₀, div_self hr.ne', Complex.ofReal_one, one_mul] at h1
    rw [h1, mul_div_cancel₀ _ hw0]
  have hinj : InjOn pt s := by
    intro w hw w' hw' h
    have h1 : preStrip (Complex.arg (w / w₀)) = preStrip (Complex.arg (w' / w₀)) := by
      have := Complex.ofReal_injective h
      rwa [div_left_inj' hl0.ne'] at this
    have h2 := strip_preStrip (Complex.arg (w / w₀))
    rw [h1, strip_preStrip] at h2
    rw [← hturn w (hs w hw).1, ← h2, hturn w' (hs w' hw').1]
  have hmain := norm_zero_le_pow (R₀ := 1 / l) (ρ := zeroRatio)
    (by rw [lt_div_iff₀ hl0, one_mul]; exact hl1) hgd zeroRatio_lt_one (s.image pt)
    (fun z hz => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
      refine ⟨?_, ?_⟩
      · rw [hpt]; simp only
        rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hl0, zeroRatio]
        gcongr
        exact abs_preStrip_le (Complex.abs_arg_le_pi _)
      · rw [hpt]; simp only
        rw [hval, hturn w (hs w hw).1, (hs w hw).2, Complex.ofReal_zero])
    (fun ζ _ => by
      rw [hg]; simp only
      rw [norm_div, Complex.norm_ofNat, div_le_one two_pos]
      exact (norm_add_le _ _).trans (by
        linarith [norm_logMean_le ha (hA ζ), norm_logMean_le hbn (hB ζ)]))
  rw [Finset.card_image_of_injOn hinj] at hmain
  have h0 : preStrip 0 = 0 := by rw [preStrip]; norm_num
  have := hval 0
  rw [h0, zero_div, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at this
  rwa [this, Complex.norm_real, Real.norm_eq_abs] at hmain

end

end ErdosContinuumLemniscateArea
