module

public import Conjectures.PereiraPloskerTrumping.Smoothing
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # Completely monotone functions and Laplace transforms -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace PereiraPloskerTrumping

/-- Complete monotonicity on `(1, ∞)`: smooth, with derivatives of alternating sign. -/
def CompletelyMonotone (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f (Ioi 1) ∧
    ∀ n : ℕ, ∀ s ∈ Ioi (1 : ℝ), 0 ≤ (-1) ^ n * iteratedDerivWithin n f (Ioi 1) s

/-- The moments `∫ t^n e^{-ut} F(t) dt`. -/
noncomputable def lap (F : ℝ → ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), t ^ n * Real.exp (-(u * t)) * F t

lemma gamma_integrable (n : ℕ) {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun t : ℝ => t ^ n * Real.exp (-(u * t))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n : ℝ)) (p := 1) (b := u)
    (by have : (0 : ℝ) ≤ n := by positivity
        linarith) zero_lt_one hu
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  dsimp only
  rw [Real.rpow_natCast, Real.rpow_one, neg_mul]

lemma gamma_integral (n : ℕ) {u : ℝ} (hu : 0 < u) :
    ∫ t in Ioi (0 : ℝ), t ^ n * Real.exp (-(u * t)) = n.factorial / u ^ (n + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (r := u) (by positivity) hu
  rw [Real.Gamma_nat_eq_factorial] at h
  rw [← setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_), h]
  · rw [show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
      one_div, inv_pow, div_eq_mul_inv, mul_comm]
  · rw [add_sub_cancel_right, Real.rpow_natCast]

variable {F : ℝ → ℝ} {C : ℝ}

lemma lap_integrable (hF : Measurable F) (hC : ∀ t, |F t| ≤ C) (n : ℕ) {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun t : ℝ => t ^ n * Real.exp (-(u * t)) * F t) (Ioi 0) := by
  refine Integrable.mono' ((gamma_integrable n hu).mul_const C)
    (by fun_prop) ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_))
  have ht : 0 < t := ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (hC t) (by positivity)

lemma lap_hasDerivAt (hF : Measurable F) (hC : ∀ t, |F t| ≤ C) (n : ℕ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (lap F n) (-lap F (n + 1) u) u := by
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun v t => t ^ n * Real.exp (-(v * t)) * F t)
    (F' := fun v t => -(t ^ (n + 1) * Real.exp (-(v * t)) * F t))
    (bound := fun t => t ^ (n + 1) * Real.exp (-(u / 2 * t)) * C) (x₀ := u) (s := Ioi (u / 2))
    (Ioi_mem_nhds (by linarith)) (Eventually.of_forall fun v => by fun_prop)
    (lap_integrable hF hC n hu) (by fun_prop) ?_ ((gamma_integrable (n + 1) (half_pos hu)).mul_const C)
    ?_).2
  · unfold lap; rwa [integral_neg] at h
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht v hv => ?_)
    have ht : 0 < t := ht
    have hv : u / 2 < v := hv
    rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul ?_ (hC t) (abs_nonneg _) (by positivity)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    nlinarith
  · refine Eventually.of_forall fun t v _ => ?_
    have h1 : HasDerivAt (fun v : ℝ => -(v * t)) (-t) v := by
      have h := ((hasDerivAt_id v).mul_const t).neg
      rw [one_mul] at h
      exact h
    have h2 := ((h1.exp).const_mul (t ^ n)).mul_const (F t)
    refine h2.congr_deriv ?_
    ring

lemma iteratedDeriv_lap (hF : Measurable F) (hC : ∀ t, |F t| ≤ C) {f : ℝ → ℝ}
    (hf : ∀ s ∈ Ioi (1 : ℝ), f s = lap F 0 (s - 1)) (n : ℕ) :
    ∀ s ∈ Ioi (1 : ℝ), iteratedDerivWithin n f (Ioi 1) s = (-1) ^ n * lap F n (s - 1) := by
  induction n with
  | zero => intro s hs; simpa using hf s hs
  | succ n ih =>
    intro s hs
    rw [iteratedDerivWithin_succ, derivWithin_congr ih (ih s hs)]
    have h1 := (lap_hasDerivAt hF hC n (sub_pos.2 hs)).comp_sub_const s 1
    rw [((h1.const_mul ((-1) ^ n)).hasDerivWithinAt).derivWithin (uniqueDiffOn_Ioi 1 s hs)]
    ring

lemma contDiffOn_lap (hF : Measurable F) (hC : ∀ t, |F t| ≤ C) {f : ℝ → ℝ}
    (hf : ∀ s ∈ Ioi (1 : ℝ), f s = lap F 0 (s - 1)) : ContDiffOn ℝ ∞ f (Ioi 1) := by
  refine contDiffOn_of_differentiableOn_deriv fun n _ s hs => ?_
  have h1 := (lap_hasDerivAt hF hC n (sub_pos.2 hs)).comp_sub_const s 1
  exact ((h1.const_mul ((-1) ^ n)).differentiableAt.differentiableWithinAt).congr
    (iteratedDeriv_lap hF hC hf n) (iteratedDeriv_lap hF hC hf n s hs)

/-- Laplace transforms of bounded nonnegative functions are completely monotone. -/
lemma completelyMonotone_lap (hF : Measurable F) (hC : ∀ t, |F t| ≤ C) (h0 : ∀ t, 0 ≤ F t)
    {f : ℝ → ℝ} (hf : ∀ s ∈ Ioi (1 : ℝ), f s = lap F 0 (s - 1)) : CompletelyMonotone f := by
  refine ⟨contDiffOn_lap hF hC hf, fun n s hs => ?_⟩
  rw [iteratedDeriv_lap hF hC hf n s hs, ← mul_assoc, ← mul_pow]
  simp only [mul_neg, mul_one, neg_neg, one_pow, one_mul]
  refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
  have ht : 0 < t := ht
  have := h0 t
  positivity

/-- A bounded continuous function with completely monotone Laplace transform is nonnegative. -/
lemma nonneg_of_completelyMonotone (hF : Continuous F) (hC : ∀ t, |F t| ≤ C) {f : ℝ → ℝ}
    (hf : ∀ s ∈ Ioi (1 : ℝ), f s = lap F 0 (s - 1)) (hcm : CompletelyMonotone f) {t₀ : ℝ}
    (ht₀ : 0 < t₀) : 0 ≤ F t₀ := by
  by_contra hneg
  push Not at hneg
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hm : ∀ n, ∀ u > 0, 0 ≤ lap F n u := by
    intro n u hu
    have h := hcm.2 n (1 + u) (by simp only [mem_Ioi]; linarith)
    rw [iteratedDeriv_lap hF.measurable hC hf n _ (by simp only [mem_Ioi]; linarith),
      ← mul_assoc, ← mul_pow] at h
    simpa using h
  set c := -F t₀ / 2 with hc
  have hc0 : 0 < c := by linarith
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
    ((hF.tendsto t₀).eventually (gt_mem_nhds (show F t₀ < -c by linarith)))
  set K := (C + c) / r ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  have hle : ∀ t, F t ≤ -c + K * (t - t₀) ^ 2 := by
    intro t
    by_cases h : dist t t₀ < r
    · have := hball h; nlinarith [sq_nonneg (t - t₀)]
    · push Not at h
      rw [Real.dist_eq] at h
      have h1 : r ^ 2 ≤ (t - t₀) ^ 2 := by rw [← sq_abs (t - t₀)]; gcongr
      have h2 : C + c ≤ K * (t - t₀) ^ 2 := by
        rw [hK, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith [(abs_le.1 (hC t)).2]
  obtain ⟨n, hn⟩ := exists_nat_gt (K * t₀ ^ 2 / c)
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  set u := ((n : ℝ) + 1) / t₀ with hu
  have hu0 : 0 < u := by positivity
  have hut : u * t₀ = n + 1 := by rw [hu]; field_simp
  set G := (n.factorial : ℝ) / u ^ (n + 1) with hG
  have hG0 : 0 < G := by positivity
  have i0 := gamma_integrable n hu0
  have i1 := gamma_integrable (n + 1) hu0
  have i2 := gamma_integrable (n + 2) hu0
  have e1 : ((n + 1).factorial : ℝ) / u ^ (n + 1 + 1) = G * t₀ := by
    rw [hG, Nat.factorial_succ, pow_succ u (n + 1)]; push_cast; rw [← hut]; field_simp
  have e2 : ((n + 2).factorial : ℝ) / u ^ (n + 2 + 1) = G * t₀ ^ 2 * ((n + 2) / (n + 1)) := by
    rw [hG, Nat.factorial_succ, Nat.factorial_succ, show n + 2 + 1 = (n + 1) + 2 by ring,
      pow_add u (n + 1) 2]
    have h1 : t₀ ^ 2 * u ^ 2 = (n + 1) ^ 2 := by rw [← hut]; ring
    push_cast
    rw [div_eq_iff (by positivity)]
    have : (n.factorial : ℝ) / u ^ (n + 1) * t₀ ^ 2 * ((n + 2) / (n + 1)) * (u ^ (n + 1) * u ^ 2) =
        n.factorial * (t₀ ^ 2 * u ^ 2) * ((n + 2) / (n + 1)) := by field_simp
    rw [this, h1]; field_simp; ring
  have key : lap F n u ≤ ∫ t in Ioi (0 : ℝ),
      ((-c + K * t₀ ^ 2) * (t ^ n * Real.exp (-(u * t))) +
        (-2 * K * t₀) * (t ^ (n + 1) * Real.exp (-(u * t))) +
        K * (t ^ (n + 2) * Real.exp (-(u * t)))) := by
    refine setIntegral_mono_on (lap_integrable hF.measurable hC n hu0)
      (((i0.const_mul _).add (i1.const_mul _)).add (i2.const_mul _)) measurableSet_Ioi fun t ht => ?_
    have ht : 0 < t := ht
    have := mul_le_mul_of_nonneg_left (hle t) (show 0 ≤ t ^ n * Real.exp (-(u * t)) by positivity)
    refine this.trans_eq ?_
    ring
  have i01 : IntegrableOn (fun t : ℝ => (-c + K * t₀ ^ 2) * (t ^ n * Real.exp (-(u * t))) +
      (-2 * K * t₀) * (t ^ (n + 1) * Real.exp (-(u * t)))) (Ioi 0) :=
    (i0.const_mul _).add (i1.const_mul _)
  rw [integral_add i01 (i2.const_mul _),
    integral_add (i0.const_mul _) (i1.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, gamma_integral n hu0, gamma_integral (n + 1) hu0,
    gamma_integral (n + 2) hu0, e1, e2, ← hG] at key
  have h1 := (hm n u hu0).trans key
  have h2 : (-c + K * t₀ ^ 2) * G + -2 * K * t₀ * (G * t₀) +
      K * (G * t₀ ^ 2 * ((n + 2) / (n + 1))) = G * (K * t₀ ^ 2 / (n + 1) - c) := by
    field_simp; ring
  rw [h2] at h1
  have h3 := nonneg_of_mul_nonneg_right h1 hG0
  rw [div_lt_iff₀ hc0] at hn
  have h4 : K * t₀ ^ 2 / (n + 1) < c := by rw [div_lt_iff₀ hn1]; nlinarith
  linarith

end PereiraPloskerTrumping
