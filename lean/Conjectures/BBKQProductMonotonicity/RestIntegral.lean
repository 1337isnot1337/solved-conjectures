import Conjectures.BBKQProductMonotonicity.Contour

/-!
# The integral over the outer arc
-/

namespace BBKQProductMonotonicity

open Real Finset

/-- An upper bound for an integral by an antiderivative of a larger function. -/
theorem integral_le_of_deriv {f g G : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f MeasureTheory.volume a b) (hG : ∀ x ∈ Set.Icc a b, HasDerivAt G (g x) x)
    (hg : ContinuousOn g (Set.Icc a b)) (h : ∀ x ∈ Set.Ioo a b, f x ≤ g x) :
    ∫ x in a..b, f x ≤ G b - G a := by
  have hgi : IntervalIntegrable g MeasureTheory.volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [Set.uIcc_of_le hab]
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hG x (by
    rwa [Set.uIcc_of_le hab] at hx)) hgi]
  exact intervalIntegral.integral_mono_on_of_le_Ioo hab hf hgi h

theorem integral_inv_sq_le {f : ℝ → ℝ} {a b K : ℝ} (ha : 0 < a) (hab : a ≤ b) (hK : 0 ≤ K)
    (hf : IntervalIntegrable f MeasureTheory.volume a b) (h : ∀ x ∈ Set.Ioo a b, f x ≤ K / x ^ 2) :
    ∫ x in a..b, f x ≤ K / a := by
  have hpos : ∀ x ∈ Set.Icc a b, 0 < x := fun x hx => ha.trans_le hx.1
  refine (integral_le_of_deriv (g := fun x => K / x ^ 2) (G := fun x => -(K / x)) hab hf
    (fun x hx => ?_) (continuousOn_const.div (by fun_prop) fun x hx => (pow_pos (hpos x hx) 2).ne')
    h).trans ?_
  · have h1 := ((hasDerivAt_inv (hpos x hx).ne').const_mul K).neg
    refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)).congr_deriv ?_
    · simp [div_eq_mul_inv]
    · rw [div_eq_mul_inv]; ring
  · have : 0 ≤ K / b := by have := ha.trans_le hab; positivity
    linarith

theorem continuous_gain (A B : ℕ) {s : ℝ} (hs : 0 < s) : Continuous (gain A B s) := by
  have h : ∀ r : ℝ, 0 < r → Continuous fun θ => ell s θ r := fun r hr =>
    continuous_iff_continuousAt.2 fun θ => (hasDerivAt_ell_theta hs hr θ).continuousAt
  exact continuous_finsetSum _ fun i _ => (h _ (zz_pos i)).sub (h _ (zzB_pos B i))

/-- **The integral over the outer arc.** -/
theorem rest_le {A B n : ℕ} {γ e1 e2 c s μ : ℝ} (hn : (36 : ℝ) ≤ n) (hs : 0 < s) (hc : 0 < c)
    (hc' : c ≤ π / 2) (hμ : 0 < μ)
    (h1 : ∀ θ, c ≤ θ → θ ≤ π / 2 → γ * A + 1 / 2 * log n + e1 + 2 * log (θ / μ) ≤ gain A B s θ)
    (h2 : ∀ δ, 0 < δ → δ ≤ π / 2 →
      γ * A + 1 / 2 * log n + e2 + room' n s δ ≤ gain A B s (π - δ)) :
    ∫ θ in c..π, exp (γ * A) * exp (-gain A B s θ) ≤
      (exp (-e1) * μ ^ 2 / c + exp (-e2) * (10 / 3 * s)) / √n := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hsq : exp (-(1 / 2 * log n)) = 1 / √n := by
    rw [exp_neg, sqrt_eq_rpow, rpow_def_of_pos hn0, mul_comm (log _), one_div (exp _)]
  have hcont : Continuous fun θ => exp (γ * A) * exp (-gain A B s θ) :=
    continuous_const.mul (continuous_exp.comp (continuous_gain A B hs).neg)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable c (π / 2))
    (hcont.intervalIntegrable _ _)]
  have hleft : ∫ θ in c..(π / 2), exp (γ * A) * exp (-gain A B s θ) ≤
      (exp (-e1) * μ ^ 2 / √n) / c := by
    refine integral_inv_sq_le hc hc' (by positivity) (hcont.intervalIntegrable _ _) fun θ hθ => ?_
    have hθ0 : 0 < θ := hc.trans hθ.1
    have h3 := h1 θ hθ.1.le hθ.2.le
    calc exp (γ * A) * exp (-gain A B s θ) ≤ exp (-(1 / 2 * log n) + -e1 + -(2 * log (θ / μ))) := by
          rw [← exp_add]; exact exp_le_exp.2 (by linarith)
      _ = _ := by
          rw [exp_add, exp_add, hsq, exp_neg (2 * log (θ / μ)), two_mul, exp_add,
            exp_log (by positivity)]
          field_simp
  have hright : ∫ θ in (π / 2)..π, exp (γ * A) * exp (-gain A B s θ) ≤
      exp (-e2) * (10 / 3 * s) / √n := by
    have e : ∫ θ in (π / 2)..π, exp (γ * A) * exp (-gain A B s θ) =
        ∫ δ in (0 : ℝ)..(π / 2), exp (γ * A) * exp (-gain A B s (π - δ)) := by
      rw [intervalIntegral.integral_comp_sub_left
        (fun θ => exp (γ * A) * exp (-gain A B s θ)) π]
      congr 1 <;> ring
    have hcont' : Continuous fun δ => exp (γ * A) * exp (-gain A B s (π - δ)) :=
      hcont.comp (continuous_const.sub continuous_id)
    set K := exp (-e2) * (n * s / 3) / √n with hK
    have hK0 : 0 < K := by positivity
    have h3 : ∀ δ, 0 < δ → δ ≤ π / 2 → exp (γ * A) * exp (-gain A B s (π - δ)) ≤
        K * exp (-max 0 (2 * log (n * δ / 5))) := fun δ hδ hδ' => by
      have h4 := h2 δ hδ hδ'
      rw [room'] at h4
      calc exp (γ * A) * exp (-gain A B s (π - δ)) ≤
          exp (-(1 / 2 * log n) + -e2 + -log (3 / (n * s)) + -max 0 (2 * log (n * δ / 5))) := by
            rw [← exp_add]; exact exp_le_exp.2 (by linarith)
        _ = _ := by
            rw [exp_add, exp_add, exp_add, hsq, exp_neg (log _), exp_log (by positivity), hK]
            field_simp
    have hmid : (0 : ℝ) < 5 / n := by positivity
    have hmid' : 5 / n ≤ π / 2 := by
      rw [div_le_iff₀ hn0]
      have := pi_gt_three
      nlinarith
    rw [e, ← intervalIntegral.integral_add_adjacent_intervals (hcont'.intervalIntegrable 0 (5 / n))
      (hcont'.intervalIntegrable _ _)]
    have h5 : ∫ δ in (0 : ℝ)..(5 / n), exp (γ * A) * exp (-gain A B s (π - δ)) ≤ K * (5 / n) := by
      refine (integral_le_of_deriv (g := fun _ => K) (G := fun x => K * x) hmid.le
        (hcont'.intervalIntegrable _ _) (fun x _ => by simpa using (hasDerivAt_id x).const_mul K)
        continuousOn_const fun δ hδ => ?_).trans (le_of_eq (by ring))
      refine (h3 δ hδ.1 (hδ.2.le.trans hmid')).trans ?_
      have : exp (-max 0 (2 * log (n * δ / 5))) ≤ 1 := by
        rw [exp_le_one_iff, neg_nonpos]; exact le_max_left _ _
      nlinarith
    have h6 : ∫ δ in (5 / n : ℝ)..(π / 2), exp (γ * A) * exp (-gain A B s (π - δ)) ≤
        (K * (25 / n ^ 2)) / (5 / n) := by
      refine integral_inv_sq_le hmid hmid' (by positivity) (hcont'.intervalIntegrable _ _)
        fun δ hδ => ?_
      have hδ0 : 0 < δ := hmid.trans hδ.1
      refine (h3 δ hδ0 hδ.2.le).trans ?_
      have : exp (-max 0 (2 * log (n * δ / 5))) ≤ 25 / n ^ 2 / δ ^ 2 := by
        refine (exp_le_exp.2 (neg_le_neg (le_max_right _ _))).trans (le_of_eq ?_)
        rw [exp_neg, two_mul, exp_add, exp_log (by positivity)]
        field_simp
        norm_num
      calc K * exp (-max 0 (2 * log (n * δ / 5))) ≤ K * (25 / n ^ 2 / δ ^ 2) := by gcongr
        _ = _ := by ring
    refine (add_le_add h5 h6).trans (le_of_eq ?_)
    rw [hK]
    field_simp
    norm_num
  refine (add_le_add hleft hright).trans (le_of_eq ?_)
  ring

end BBKQProductMonotonicity
