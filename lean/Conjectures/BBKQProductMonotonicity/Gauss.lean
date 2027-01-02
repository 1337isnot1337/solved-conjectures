import Conjectures.BBKQProductMonotonicity.RestIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Gaussian integrals on intervals

`main_arc_ge` bounds the integral of `e^(-D) cos ψ` from below when `D` is between two multiples of
`x²` and `ψ` is at most a multiple of `x³`.
-/

namespace BBKQProductMonotonicity

open Real

theorem gauss_continuous (a : ℝ) : Continuous fun x : ℝ => exp (-(a * x ^ 2)) := by fun_prop

theorem hasDerivAt_gauss (a x : ℝ) :
    HasDerivAt (fun x : ℝ => exp (-(a * x ^ 2))) (-(2 * a * x) * exp (-(a * x ^ 2))) x := by
  have h1 : HasDerivAt (fun x : ℝ => -(a * x ^ 2)) (-(a * (2 * x))) x := by
    simpa using ((hasDerivAt_pow 2 x).const_mul a).fun_neg
  exact h1.exp.congr_deriv (by ring)

/-- The tail of a Gaussian integral, by a convergent of the continued fraction. -/
theorem gauss_tail_le {d X Y : ℝ} (hd : 0 < d) (hX : 0 < X) (hXY : X ≤ Y) :
    ∫ x in X..Y, exp (-(d * x ^ 2)) ≤ exp (-(d * X ^ 2)) *
      (((2 * d * X ^ 2) ^ 2 + 9 * (2 * d * X ^ 2) + 8) /
        (2 * d * X * ((2 * d * X ^ 2) ^ 2 + 10 * (2 * d * X ^ 2) + 15))) := by
  set m := 2 * d with hm
  have hm0 : 0 < m := by positivity
  set R : ℝ → ℝ := fun x => ((m * x ^ 2) ^ 2 + 9 * (m * x ^ 2) + 8) /
        (m * x * ((m * x ^ 2) ^ 2 + 10 * (m * x ^ 2) + 15)) with hR
  have hpos : ∀ x ∈ Set.Icc X Y, 0 < x := fun x hx => hX.trans_le hx.1
  have hR' : ∀ x, 0 < x → HasDerivAt R (m * x * R x - 1 -
      120 / (m * x ^ 2 * ((m * x ^ 2) ^ 2 + 10 * (m * x ^ 2) + 15) ^ 2)) x := by
    intro x hx
    have hw : HasDerivAt (fun x : ℝ => m * x ^ 2) (m * (2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_mul m
    have hw2 : HasDerivAt (fun x : ℝ => (m * x ^ 2) ^ 2) (2 * (m * x ^ 2) * (m * (2 * x))) x := by
      simpa using hw.fun_pow 2
    have hN := (hw2.add (hw.const_mul 9)).add_const 8
    have hmx : HasDerivAt (fun x : ℝ => m * x) m x := by
      simpa using (hasDerivAt_id x).const_mul m
    have hD := hmx.mul ((hw2.add (hw.const_mul 10)).add_const 15)
    have hne : m * x * ((m * x ^ 2) ^ 2 + 10 * (m * x ^ 2) + 15) ≠ 0 := by positivity
    refine (hN.div hD hne).congr_deriv ?_
    simp only [hR, Pi.add_apply, Pi.mul_apply]
    field_simp
    ring
  have h1 := integral_le_of_deriv (f := fun x => exp (-(d * x ^ 2)))
    (g := fun x => exp (-(d * x ^ 2)) *
      (1 + 120 / (m * x ^ 2 * ((m * x ^ 2) ^ 2 + 10 * (m * x ^ 2) + 15) ^ 2)))
    (G := fun x => -(exp (-(d * x ^ 2)) * R x)) hXY
    ((gauss_continuous d).intervalIntegrable _ _)
    (fun x hx => (((hasDerivAt_gauss d x).mul (hR' x (hpos x hx))).neg).congr_deriv (by
      rw [hm]; ring))
    ((gauss_continuous d).continuousOn.mul (continuousOn_const.add
      (continuousOn_const.div (by fun_prop) fun x hx => by
        have := hpos x hx
        positivity)))
    (fun x hx => by
      have := hpos x (Set.Ioo_subset_Icc_self hx)
      refine le_mul_of_one_le_right (exp_pos _).le ?_
      have : 0 ≤ 120 / (m * x ^ 2 * ((m * x ^ 2) ^ 2 + 10 * (m * x ^ 2) + 15) ^ 2) := by positivity
      linarith)
  have h2 : 0 ≤ exp (-(d * Y ^ 2)) * R Y := by
    have := hX.trans_le hXY
    positivity
  linarith

/-- The central part. -/
theorem gauss_center_ge {a b X : ℝ} (ha : 0 < a) (hX : 0 < X) :
    (1 - 15 * b ^ 2 / (16 * a ^ 3)) * (∫ x in (0 : ℝ)..X, exp (-(a * x ^ 2))) ≤
      ∫ x in (0 : ℝ)..X, exp (-(a * x ^ 2)) * (1 - b ^ 2 * x ^ 6 / 2) := by
  have hg := gauss_continuous a
  have h1 := integral_le_of_deriv (a := 0) (b := X)
    (f := fun x => exp (-(a * x ^ 2)) * (x ^ 6 - 15 / (8 * a ^ 3)))
    (g := fun x => exp (-(a * x ^ 2)) * (x ^ 6 - 15 / (8 * a ^ 3)))
    (G := fun x => -(exp (-(a * x ^ 2)) *
      (x ^ 5 / (2 * a) + 5 * x ^ 3 / (4 * a ^ 2) + 15 * x / (8 * a ^ 3)))) hX.le
    ((hg.mul (by fun_prop)).intervalIntegrable _ _)
    (fun x _ => by
      have h2 : HasDerivAt (fun x : ℝ => x ^ 5 / (2 * a) + 5 * x ^ 3 / (4 * a ^ 2) +
          15 * x / (8 * a ^ 3)) (5 * x ^ 4 / (2 * a) + 5 * (3 * x ^ 2) / (4 * a ^ 2) +
          15 / (8 * a ^ 3)) x := by
        have e1 : HasDerivAt (fun x : ℝ => x ^ 5) (5 * x ^ 4) x := by simpa using hasDerivAt_pow 5 x
        have e2 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
        have e3 : HasDerivAt (fun x : ℝ => 15 * x) 15 x := by
          simpa using (hasDerivAt_id x).const_mul (15 : ℝ)
        exact ((e1.div_const _).add ((e2.const_mul 5).div_const _)).add (e3.div_const _)
      refine ((hasDerivAt_gauss a x).mul h2).neg.congr_deriv ?_
      field_simp
      ring)
    (hg.mul (by fun_prop)).continuousOn (fun _ _ => le_rfl)
  have h2 : 0 ≤ exp (-(a * X ^ 2)) *
      (X ^ 5 / (2 * a) + 5 * X ^ 3 / (4 * a ^ 2) + 15 * X / (8 * a ^ 3)) := by positivity
  norm_num at h1
  have e : ∀ x : ℝ, exp (-(a * x ^ 2)) * (1 - b ^ 2 * x ^ 6 / 2) =
      (1 - 15 * b ^ 2 / (16 * a ^ 3)) * exp (-(a * x ^ 2)) -
        b ^ 2 / 2 * (exp (-(a * x ^ 2)) * (x ^ 6 - 15 / (8 * a ^ 3))) := fun x => by
    field_simp; ring
  simp_rw [e]
  have hi1 : Continuous fun x => (1 - 15 * b ^ 2 / (16 * a ^ 3)) * exp (-(a * x ^ 2)) := by fun_prop
  have hi2 : Continuous fun x =>
      b ^ 2 / 2 * (exp (-(a * x ^ 2)) * (x ^ 6 - 15 / (8 * a ^ 3))) := by fun_prop
  rw [intervalIntegral.integral_sub (hi1.intervalIntegrable _ _) (hi2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have h3 : ∫ x in (0 : ℝ)..X, exp (-(a * x ^ 2)) * (x ^ 6 - 15 / (8 * a ^ 3)) ≤ 0 := by linarith
  have := mul_nonneg (show 0 ≤ b ^ 2 / 2 by positivity) (neg_nonneg.2 h3)
  linarith

theorem gauss_ge {a X : ℝ} (ha : 0 < a) (hX : 0 < X) :
    √(π / a) / 2 - exp (-(a * X ^ 2)) / (2 * a * X) ≤ ∫ x in (0 : ℝ)..X, exp (-(a * x ^ 2)) := by
  have hg := gauss_continuous a
  have h1 : ∀ Y, X ≤ Y → ∫ x in (0 : ℝ)..Y, exp (-(a * x ^ 2)) ≤
      (∫ x in (0 : ℝ)..X, exp (-(a * x ^ 2))) + exp (-(a * X ^ 2)) / (2 * a * X) := by
    intro Y hY
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 X)
      (hg.intervalIntegrable X Y)]
    have h2 := integral_le_of_deriv (f := fun x => exp (-(a * x ^ 2)))
      (g := fun x => x / X * exp (-(a * x ^ 2))) (G := fun x => -(exp (-(a * x ^ 2)) / (2 * a * X)))
      hY (hg.intervalIntegrable _ _)
      (fun x _ => ((hasDerivAt_gauss a x).div_const _).neg.congr_deriv (by field_simp))
      (by fun_prop) (fun x hx => by
        refine le_mul_of_one_le_left (exp_pos _).le ?_
        rw [one_le_div hX]
        exact hx.1.le)
    have h3 : 0 ≤ exp (-(a * Y ^ 2)) / (2 * a * X) := by positivity
    linarith
  have hint : MeasureTheory.IntegrableOn (fun x : ℝ => exp (-(a * x ^ 2))) (Set.Ioi 0) := by
    simpa [neg_mul] using (integrable_exp_neg_mul_sq ha).integrableOn
  have h2 := MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hint Filter.tendsto_id
  have h3 : ∫ x in Set.Ioi (0 : ℝ), exp (-(a * x ^ 2)) = √(π / a) / 2 := by
    rw [← integral_gaussian_Ioi a]; simp [neg_mul]
  rw [h3] at h2
  have := le_of_tendsto h2 (Filter.eventually_atTop.2 ⟨X, h1⟩)
  linarith

/-- **The integral over the main arc**, with `θ = l x`. -/
theorem main_arc_ge {D ψ : ℝ → ℝ} {l μ a b d X L : ℝ} (hD : Continuous D) (hψ : Continuous ψ)
    (hl : 0 < l) (hX : 0 < X) (ha : 0 < a) (hb : 0 ≤ b) (hbX : b * X ^ 3 ≤ 1.57)
    (hXμ : X * l ≤ μ)
    (h1 : ∀ x, 0 ≤ x → x ≤ X → D (l * x) ≤ a * x ^ 2 ∧ |ψ (l * x)| ≤ b * x ^ 3)
    (h2 : ∀ x, 0 ≤ x → l * x ≤ μ → d * x ^ 2 ≤ D (l * x))
    (h3 : ∀ θ, μ ≤ θ → θ ≤ 1.5 * μ → L ≤ D θ) :
    l * ((1 - 15 * b ^ 2 / (16 * a ^ 3)) * (∫ x in (0 : ℝ)..X, exp (-(a * x ^ 2))) -
      ∫ x in X..(μ / l), exp (-(d * x ^ 2))) - 0.5 * μ * exp (-L) ≤
      ∫ θ in (0 : ℝ)..(1.5 * μ), exp (-D θ) * cos (ψ θ) := by
  have hμ : 0 < μ := (mul_pos hX hl).trans_le hXμ
  have hXμ' : X ≤ μ / l := by rwa [le_div_iff₀ hl]
  have hf : Continuous fun θ => exp (-D θ) * cos (ψ θ) := by fun_prop
  have hfl : Continuous fun x => exp (-D (l * x)) * cos (ψ (l * x)) := by fun_prop
  have hlow : ∀ θ, -exp (-D θ) ≤ exp (-D θ) * cos (ψ θ) := fun θ => by
    have := mul_le_mul_of_nonneg_left (neg_one_le_cos (ψ θ)) (exp_pos (-D θ)).le
    linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 μ)
    (hf.intervalIntegrable μ (1.5 * μ))]
  have e1 : ∫ θ in (0 : ℝ)..μ, exp (-D θ) * cos (ψ θ) =
      l * ∫ x in (0 : ℝ)..(μ / l), exp (-D (l * x)) * cos (ψ (l * x)) := by
    have := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := μ / l)
      (f := fun θ => exp (-D θ) * cos (ψ θ)) l
    rw [this, mul_zero, mul_div_cancel₀ _ hl.ne']
  rw [e1, ← intervalIntegral.integral_add_adjacent_intervals (hfl.intervalIntegrable 0 X)
    (hfl.intervalIntegrable X (μ / l))]
  have i1 : (1 - 15 * b ^ 2 / (16 * a ^ 3)) * (∫ x in (0 : ℝ)..X, exp (-(a * x ^ 2))) ≤
      ∫ x in (0 : ℝ)..X, exp (-D (l * x)) * cos (ψ (l * x)) := by
    refine (gauss_center_ge (b := b) ha hX).trans ?_
    refine intervalIntegral.integral_mono_on hX.le
      (Continuous.intervalIntegrable (by fun_prop) _ _) (hfl.intervalIntegrable _ _) fun x hx => ?_
    obtain ⟨k1, k2⟩ := h1 x hx.1 hx.2
    have k3 : b * x ^ 3 ≤ 1.57 := (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hx.1 hx.2 3) hb).trans hbX
    have k4 : 0 ≤ cos (ψ (l * x)) := by
      rw [← cos_abs]
      have := pi_gt_d2
      exact cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [abs_nonneg (ψ (l * x))])
        (by linarith)
    have k5 : 1 - b ^ 2 * x ^ 6 / 2 ≤ cos (ψ (l * x)) := by
      refine le_trans ?_ (one_sub_sq_div_two_le_cos)
      have : ψ (l * x) ^ 2 ≤ (b * x ^ 3) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) k2 2
      linarith
    calc exp (-(a * x ^ 2)) * (1 - b ^ 2 * x ^ 6 / 2) ≤ exp (-(a * x ^ 2)) * cos (ψ (l * x)) :=
          mul_le_mul_of_nonneg_left k5 (exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_right (exp_le_exp.2 (neg_le_neg k1)) k4
  have i2 : -(∫ x in X..(μ / l), exp (-(d * x ^ 2))) ≤
      ∫ x in X..(μ / l), exp (-D (l * x)) * cos (ψ (l * x)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_mono_on hXμ' (Continuous.intervalIntegrable (by fun_prop) _ _)
      (hfl.intervalIntegrable _ _) fun x hx => ?_
    have k1 := h2 x (hX.le.trans hx.1) (by
      have := hx.2
      rw [le_div_iff₀ hl] at this
      linarith)
    exact (neg_le_neg (exp_le_exp.2 (neg_le_neg k1))).trans (hlow _)
  have i3 : -(0.5 * μ * exp (-L)) ≤ ∫ θ in μ..(1.5 * μ), exp (-D θ) * cos (ψ θ) := by
    have e : -(0.5 * μ * exp (-L)) = ∫ _ in μ..(1.5 * μ), -exp (-L) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [e]
    refine intervalIntegral.integral_mono_on (by linarith) (by simp) (hf.intervalIntegrable _ _)
      fun θ hθ => ?_
    exact (neg_le_neg (exp_le_exp.2 (neg_le_neg (h3 θ hθ.1 hθ.2)))).trans (hlow _)
  have := mul_le_mul_of_nonneg_left (add_le_add i1 i2) hl.le
  linarith

end BBKQProductMonotonicity
