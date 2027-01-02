import Conjectures.RelayInitialSlope.Linear
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# The biased binary divergence inequality

Binary distributions are indexed by their bias, the mean of a sign. This file proves inequality (8) of
the written proof.
-/

open Finset

namespace RelayInitialSlope

/-- Divergence in nats between binary laws of biases `r` and `v`. -/
noncomputable def db (r v : ℝ) : ℝ :=
  (1 + r) / 2 * Real.log ((1 + r) / (1 + v)) + (1 - r) / 2 * Real.log ((1 - r) / (1 - v))

/-- The area hyperbolic tangent. -/
noncomputable def ath (v : ℝ) : ℝ := (Real.log (1 + v) - Real.log (1 - v)) / 2

lemma db_neg (r v : ℝ) : db (-r) (-v) = db r v := by
  unfold db; simp only [← sub_eq_add_neg, sub_neg_eq_add]; ring

lemma ath_neg (v : ℝ) : ath (-v) = -ath v := by
  unfold ath; simp only [← sub_eq_add_neg, sub_neg_eq_add]; ring

lemma log_div_term {a b : ℝ} (hb : b ≠ 0) :
    a * Real.log (a / b) = a * Real.log a - a * Real.log b := by
  by_cases h : a = 0
  · simp [h]
  · rw [Real.log_div h hb]; ring

lemma db_eq {r v : ℝ} (hv : |v| < 1) :
    db r v = ((1 + r) * Real.log (1 + r) + (1 - r) * Real.log (1 - r) -
      (1 + r) * Real.log (1 + v) - (1 - r) * Real.log (1 - v)) / 2 := by
  rw [abs_lt] at hv
  unfold db
  have h1 := log_div_term (a := 1 + r) (b := 1 + v) (by linarith)
  have h2 := log_div_term (a := 1 - r) (b := 1 - v) (by linarith)
  linear_combination h1 / 2 + h2 / 2

lemma db_bregman {r v : ℝ} (hv : |v| < 1) : db r v = db r 0 - db v 0 - (r - v) * ath v := by
  rw [db_eq hv, db_eq (by simp), db_eq (by simp)]
  unfold ath
  simp only [add_zero, sub_zero, Real.log_one]; ring

lemma hasDerivAt_ath {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : HasDerivAt ath (1 / (1 - x ^ 2)) x := by
  have a1 : (1 + x) ≠ 0 := by linarith
  have a2 : (1 - x) ≠ 0 := by linarith
  have a3 : 1 - x ^ 2 ≠ 0 := by
    have : 1 - x ^ 2 = (1 + x) * (1 - x) := by ring
    rw [this]; exact mul_ne_zero a1 a2
  have h2 := ((hasDerivAt_id x).const_add 1).log a1
  have h3 := ((hasDerivAt_id x).const_sub 1).log a2
  refine ((h2.sub h3).div_const 2).congr_deriv ?_
  simp only [id]; field_simp; ring

lemma ath_sub_ge {v x : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ x) (h2 : x < 1) :
    (x - v) / (1 - v ^ 2) ≤ ath x - ath v := by
  have hd : ∀ t ∈ Set.Ico v 1, HasDerivAt (fun t => ath t - (t - v) / (1 - v ^ 2))
      (1 / (1 - t ^ 2) - 1 / (1 - v ^ 2)) t := fun t ht =>
    (hasDerivAt_ath (h0.trans ht.1) ht.2).sub (((hasDerivAt_id t).sub_const v).div_const _)
  have hm : MonotoneOn (fun t => ath t - (t - v) / (1 - v ^ 2)) (Set.Ico v 1) :=
    monotoneOn_of_deriv_nonneg (convex_Ico v 1)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht => by
        have ht' := interior_subset ht
        rw [(hd t ht').deriv, sub_nonneg]
        exact one_div_le_one_div_of_le (by nlinarith [ht'.1, ht'.2]) (by nlinarith [ht'.1, ht'.2])
  have := hm ⟨le_rfl, h1.trans_lt h2⟩ ⟨h1, h2⟩ h1
  simp only [sub_self, zero_div, sub_zero] at this
  linarith

lemma continuous_db (v : ℝ) (hv : |v| < 1) : Continuous fun r => db r v := by
  have h1 : Continuous fun r : ℝ => (1 + r) * Real.log (1 + r) :=
    Real.continuous_mul_log.comp (continuous_const.add continuous_id)
  have h2 : Continuous fun r : ℝ => (1 - r) * Real.log (1 - r) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
  simp only [db_eq hv]
  fun_prop

/-- The curvature bound above the reference bias. -/
lemma db_ge_sq {v x : ℝ} (h0 : 0 ≤ v) (hv : v < 1) (h1 : v ≤ x) (h2 : x ≤ 1) :
    (x - v) ^ 2 / (2 * (1 - v ^ 2)) ≤ db x v := by
  have hv' : |v| < 1 := by rwa [abs_of_nonneg h0]
  have v2 : 0 < 1 - v ^ 2 := by nlinarith
  have hd : ∀ t ∈ Set.Ico v 1, HasDerivAt (fun t => db t v - (t - v) ^ 2 / (2 * (1 - v ^ 2)))
      (ath t - ath v - (t - v) / (1 - v ^ 2)) t := fun t ht => by
    have a1 : (1 + t) ≠ 0 := by linarith [ht.1]
    have a2 : (1 - t) ≠ 0 := by linarith [ht.2]
    have e1 := ((hasDerivAt_id t).const_add 1).mul (((hasDerivAt_id t).const_add 1).log a1)
    have e2 := ((hasDerivAt_id t).const_sub 1).mul (((hasDerivAt_id t).const_sub 1).log a2)
    have e3 := ((hasDerivAt_id t).const_add 1).mul_const (Real.log (1 + v))
    have e4 := ((hasDerivAt_id t).const_sub 1).mul_const (Real.log (1 - v))
    have e5 := (((hasDerivAt_id t).sub_const v).pow 2).div_const (2 * (1 - v ^ 2))
    have e := ((((e1.add e2).sub e3).sub e4).div_const 2).sub e5
    refine (e.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    · simp only [id, ath]
      field_simp; ring
    · simp only [db_eq hv', id, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]
  have hm : MonotoneOn (fun t => db t v - (t - v) ^ 2 / (2 * (1 - v ^ 2))) (Set.Icc v 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc v 1)
      (((continuous_db v hv').sub (by fun_prop)).continuousOn)
      (fun t ht => (hd t (by rw [interior_Icc] at ht; exact ⟨ht.1.le, ht.2⟩)).differentiableAt.differentiableWithinAt)
      fun t ht => by
        rw [interior_Icc] at ht
        rw [(hd t ⟨ht.1.le, ht.2⟩).deriv, sub_nonneg]
        exact ath_sub_ge h0 ht.1.le ht.2
  have := hm ⟨le_rfl, hv.le⟩ ⟨h1, h2⟩ h1
  have e0 : db v v = 0 := by rw [db_bregman hv']; ring
  simp only [e0, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div] at this
  linarith

lemma ath_le {v : ℝ} (h0 : 0 ≤ v) (hv : v < 1) : ath v ≤ v / (1 - v ^ 2) := by
  have a1 : 0 < 1 + v := by linarith
  have a2 : 0 < 1 - v := by linarith
  have z1 : 1 ≤ (1 + v) / (1 - v) := by rw [le_div_iff₀ a2]; linarith
  have h := Real.self_le_sinh_iff.2 (Real.log_nonneg z1)
  rw [Real.sinh_log (by positivity), Real.log_div a1.ne' a2.ne'] at h
  have e : ((1 + v) / (1 - v) - ((1 + v) / (1 - v))⁻¹) / 2 = 2 * (v / (1 - v ^ 2)) := by
    have : 1 - v ^ 2 = (1 + v) * (1 - v) := by ring
    rw [this]; field_simp; ring
  unfold ath; linarith

lemma ath_nonneg {v : ℝ} (h0 : 0 ≤ v) (hv : v < 1) : 0 ≤ ath v := by
  have := Real.log_le_log (by linarith : 0 < 1 - v) (by linarith : 1 - v ≤ 1 + v)
  unfold ath; linarith

lemma db_zero_mono {x y : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ y) (h2 : y ≤ 1) : db x 0 ≤ db y 0 := by
  rcases h1.eq_or_lt with rfl | h1
  · exact le_rfl
  have hx : x < 1 := h1.trans_le h2
  have h3 := db_ge_sq h0 hx h1.le h2
  rw [db_bregman (by rwa [abs_of_nonneg h0])] at h3
  have h4 : 0 ≤ (y - x) ^ 2 / (2 * (1 - x ^ 2)) :=
    div_nonneg (sq_nonneg _) (by nlinarith)
  have h5 := mul_nonneg (sub_nonneg.2 h1.le) (ath_nonneg h0 hx)
  linarith

lemma db_zero_abs (x : ℝ) : db |x| 0 = db x 0 := by
  rcases abs_choice x with h | h
  · rw [h]
  · rw [h]; simpa using db_neg x 0

lemma db_key {ρ r t : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (ht : 0 ≤ t) (htr : t ≤ r) (hr : r ≤ 1) :
    (1 - ρ ^ 2) * (db r 0 - db t 0) ≤ db r (ρ * t) := by
  have t1 : t ≤ 1 := htr.trans hr
  have v0 : 0 ≤ ρ * t := mul_nonneg h0 ht
  have vt : ρ * t ≤ t := mul_le_of_le_one_left ht h1.le
  have v1 : ρ * t < 1 := by nlinarith
  have hv' : |ρ * t| < 1 := by rwa [abs_of_nonneg v0]
  have a1 := db_ge_sq v0 v1 (vt.trans htr) hr
  have a2 := db_ge_sq v0 v1 vt t1
  have a3 := ath_le v0 v1
  set v := ρ * t with hv
  have v2 : 0 < 1 - v ^ 2 := by nlinarith
  rw [db_bregman hv'] at a1 a2 ⊢
  have ρ2 : 0 ≤ 1 - ρ ^ 2 := by nlinarith
  have b1 := mul_le_mul_of_nonneg_left a1 (sq_nonneg ρ)
  have b2 := mul_le_mul_of_nonneg_left a2 ρ2
  have b3 := mul_le_mul_of_nonneg_left a3 (mul_nonneg ρ2 (sub_nonneg.2 htr))
  have e : ρ ^ 2 * ((r - v) ^ 2 / (2 * (1 - v ^ 2))) + (1 - ρ ^ 2) * ((t - v) ^ 2 / (2 * (1 - v ^ 2)))
      - (1 - ρ ^ 2) * (r - t) * (v / (1 - v ^ 2)) =
      (ρ * r - t) ^ 2 / (2 * (1 - v ^ 2)) := by
    field_simp; rw [hv]; ring
  have e' : 0 ≤ (ρ * r - t) ^ 2 / (2 * (1 - v ^ 2)) := by positivity
  nlinarith

lemma db_nonneg {r v : ℝ} (hr : |r| ≤ 1) (hv : |v| < 1) : 0 ≤ db r v := by
  have hr' := abs_le.1 hr
  have hv' := abs_lt.1 hv
  have h1 := breg_nonneg (u := (1 + r) / 2) (w := (1 + v) / 2) (by linarith) (by linarith)
  have h2 := breg_nonneg (u := (1 - r) / 2) (w := (1 - v) / 2) (by linarith) (by linarith)
  unfold breg at h1 h2
  rw [div_div_div_cancel_right₀ two_ne_zero] at h1 h2
  unfold db; linarith

/-- **Inequality (8).** -/
theorem bias_inequality {ρ r t : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (ht : |t| ≤ 1) (hr : |r| ≤ 1) :
    (1 - ρ ^ 2) * (db r 0 - db t 0) ≤ db r (ρ * t) := by
  have hv : |ρ * t| < 1 := by rw [abs_mul, abs_of_nonneg h0]; nlinarith [abs_nonneg t]
  have ρ2 : 0 ≤ 1 - ρ ^ 2 := by nlinarith
  rcases le_total |r| |t| with h | h
  · refine le_trans (mul_nonpos_of_nonneg_of_nonpos ρ2 ?_) (db_nonneg hr hv)
    have := db_zero_mono (abs_nonneg r) h ht
    rw [db_zero_abs, db_zero_abs] at this; linarith
  have h2 := db_key h0 h1 (abs_nonneg t) h hr
  rw [db_zero_abs, db_zero_abs] at h2
  refine h2.trans ?_
  -- equal signs give the smallest right side
  have h3 : ρ * |t| = |ρ * t| := by rw [abs_mul, abs_of_nonneg h0]
  rw [h3]
  have h4 : ∀ r v : ℝ, |v| < 1 → db |r| |v| ≤ db r v := by
    intro r v hv
    have key : ∀ r v : ℝ, 0 ≤ r → |v| < 1 → db r |v| ≤ db r v := by
      intro r v hr hv
      rcases le_total 0 v with h5 | h5
      · rw [abs_of_nonneg h5]
      · rw [abs_of_nonpos h5] at hv ⊢
        rw [db_bregman (v := v) (by rwa [abs_of_nonpos h5]),
          db_bregman (v := -v) (by rwa [abs_of_nonneg (neg_nonneg.2 h5)]), ath_neg]
        have h6 := ath_nonneg (neg_nonneg.2 h5) hv
        rw [ath_neg] at h6
        have h7 : db (-v) 0 = db v 0 := by simpa using db_neg v 0
        rw [h7]
        nlinarith
    rcases le_total 0 r with h5 | h5
    · rw [abs_of_nonneg h5]; exact key r v h5 hv
    · rw [abs_of_nonpos h5, ← db_neg r v, ← abs_neg v]
      exact key (-r) (-v) (neg_nonneg.2 h5) (by rwa [abs_neg])
  exact h4 r _ hv

end RelayInitialSlope
