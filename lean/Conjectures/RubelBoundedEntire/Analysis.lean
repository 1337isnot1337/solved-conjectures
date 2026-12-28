import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Harnack's inequality on discs, and a maximum principle on a triangle

Two general facts used in the solution of Rubel's problem.

* `harnack`: both Harnack inequalities between the centre of a disc and another point, for
  `log ‖h‖` where `h` is entire and `1 ≤ ‖h‖` on the closed disc.
* `norm_le_of_base_of_height`: an entire function that is bounded by `C` on `[-1, 1]` and by
  `exp (K / Im w)` in the triangle with vertices `-1`, `1`, `I` is at most `C * exp (4 * K)` on the open
  segment from `0` to `I`.
-/

open Complex Metric Set InnerProductSpace

namespace RubelBoundedEntire

/-- Harnack's inequality for `log ‖h‖` on a disc on which `1 ≤ ‖h‖`. -/
theorem harnack {h : ℂ → ℂ} (hh : Differentiable ℂ h) {c w : ℂ} {R r : ℝ} (hrR : r < R)
    (h1 : ∀ z ∈ closedBall c R, 1 ≤ ‖h z‖) (hw : ‖w - c‖ ≤ r) :
    Real.log ‖h w‖ ≤ (R + r) / (R - r) * Real.log ‖h c‖ ∧
      Real.log ‖h c‖ ≤ (R + r) / (R - r) * Real.log ‖h w‖ := by
  have hr : 0 ≤ r := (norm_nonneg _).trans hw
  have hR : 0 < R := hr.trans_lt hrR
  set u : ℂ → ℝ := fun z => Real.log ‖h z‖ with hu
  have harm : HarmonicOnNhd u (closedBall c R) := by
    intro z hz
    refine AnalyticAt.harmonicAt_log_norm (hh.analyticAt z) ?_
    intro h0
    have := h1 z hz
    rw [h0, norm_zero] at this
    linarith
  have hwb : w ∈ ball c R := by
    rw [mem_ball_iff_norm]; linarith
  have hsub : sphere c R ⊆ closedBall c R := sphere_subset_closedBall
  have cu : ContinuousOn u (sphere c R) := harm.continuousOn.mono hsub
  have u0 : ∀ z ∈ sphere c R, 0 ≤ u z := fun z hz => Real.log_nonneg (h1 z (hsub hz))
  have mean : Real.circleAverage u c R = u c :=
    InnerProductSpace.HarmonicOnNhd.circleAverage_eq (by rwa [abs_of_pos hR])
  have pois := harm.circleAverage_re_herglotzRieszKernel_smul hwb
  set k : ℂ → ℝ := re ∘ herglotzRieszKernel c w with hk
  have ck : ContinuousOn k (sphere c R) := by
    refine continuous_re.comp_continuousOn ?_
    rw [herglotzRieszKernel_fun_def]
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro z hz h0
    have : z = w := by linear_combination h0
    rw [mem_sphere_iff_norm, this] at hz
    linarith
  have iu : CircleIntegrable u c R := cu.circleIntegrable hR.le
  have iku : CircleIntegrable (k • u) c R := (ck.smul cu).circleIntegrable hR.le
  have kle : ∀ z ∈ sphere c R, k z ≤ (R + r) / (R - r) := by
    intro z hz
    refine (re_herglotzRieszKernel_le hz hwb).trans ?_
    exact div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)
  have lek : ∀ z ∈ sphere c R, (R - r) / (R + r) ≤ k z := by
    intro z hz
    refine le_trans ?_ (le_re_herglotzRieszKernel hz hwb)
    have := norm_nonneg (w - c)
    have h2 : ‖w - c‖ < R := by linarith
    exact div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)
  have hq : 0 < R - r := by linarith
  have hp : 0 < R + r := by linarith
  constructor
  · change u w ≤ _ * u c
    rw [← pois, ← mean, ← smul_eq_mul, ← Real.circleAverage_smul]
    refine Real.circleAverage_mono iku iu.const_smul ?_
    intro z hz
    rw [abs_of_pos hR] at hz
    exact mul_le_mul_of_nonneg_right (kle z hz) (u0 z hz)
  · change u c ≤ _ * u w
    have : (R - r) / (R + r) * u c ≤ u w := by
      rw [← pois, ← mean, ← smul_eq_mul, ← Real.circleAverage_smul]
      refine Real.circleAverage_mono iu.const_smul iku ?_
      intro z hz
      rw [abs_of_pos hR] at hz
      exact mul_le_mul_of_nonneg_right (lek z hz) (u0 z hz)
    calc u c = (R + r) / (R - r) * ((R - r) / (R + r) * u c) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)

/-- The real part of `1 / (1 - w) + 1 / (1 + w)`. -/
noncomputable def cornerWeight (w : ℂ) : ℝ :=
  (1 - w.re) / ((1 - w.re) ^ 2 + w.im ^ 2) + (1 + w.re) / ((1 + w.re) ^ 2 + w.im ^ 2)

lemma cornerWeight_eq (w : ℂ) : ((1 - w)⁻¹ + (1 + w)⁻¹).re = cornerWeight w := by
  simp only [add_re, inv_re, normSq_apply, sub_re, sub_im, one_re, one_im, add_im, cornerWeight]
  ring_nf

/-- The weight is at least the contribution of the nearer of the two corners `1` and `-1`. -/
lemma le_cornerWeight {w : ℂ} (hw : |w.re| ≤ 1) :
    (1 - |w.re|) / ((1 - |w.re|) ^ 2 + w.im ^ 2) ≤ cornerWeight w := by
  have h := abs_le.1 hw
  have a : 0 ≤ (1 - w.re) / ((1 - w.re) ^ 2 + w.im ^ 2) :=
    div_nonneg (by linarith) (by positivity)
  have b : 0 ≤ (1 + w.re) / ((1 + w.re) ^ 2 + w.im ^ 2) :=
    div_nonneg (by linarith) (by positivity)
  unfold cornerWeight
  rcases abs_cases w.re with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
  · linarith
  · rw [sub_neg_eq_add]; linarith

/-- An entire function that is bounded by `C` on `[-1, 1]` and by `exp (K / Im w)` in the triangle
with vertices `-1`, `1`, `I` is at most `C * exp (4 * K)` on the open segment from `0` to `I`. -/
theorem norm_le_of_base_of_height {H : ℂ → ℂ} (hH : Differentiable ℂ H) {C K : ℝ} (hC : 1 ≤ C)
    (hK : 0 < K) (base : ∀ u : ℝ, |u| ≤ 1 → ‖H u‖ ≤ C)
    (up : ∀ w : ℂ, 0 < w.im → w.im ≤ 1 - |w.re| → ‖H w‖ ≤ Real.exp (K / w.im))
    {t : ℝ} (t0 : 0 < t) (t1 : t < 1) : ‖H (t * I)‖ ≤ C * Real.exp (4 * K) := by
  obtain ⟨N, hN⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn
    hH.continuous.continuousOn
  set M := max N 1
  have M1 : 1 ≤ M := le_max_right _ _
  set η := min (1 / 2) (K / M)
  have η0 : 0 < η := lt_min (by norm_num) (by positivity)
  have η1 : η ≤ 1 / 2 := min_le_left _ _
  have ηK : M ≤ K / η := by
    rw [le_div_iff₀ η0]
    have := (le_div_iff₀ (by positivity : 0 < M)).1 (min_le_right (1 / 2) (K / M))
    linarith
  set G : ℂ → ℂ := fun w => H w * exp (-(2 * K : ℝ) * ((1 - w)⁻¹ + (1 + w)⁻¹)) with hG
  have nG : ∀ w, ‖G w‖ = ‖H w‖ * Real.exp (-(2 * K) * cornerWeight w) := by
    intro w
    rw [hG]
    simp only [norm_mul, norm_exp]
    rw [← ofReal_neg, re_ofReal_mul, cornerWeight_eq]
  set U : Set ℂ := {w | 0 < w.im ∧ w.im < 1 - |w.re| ∧ |w.re| < 1 - η}
  set V : Set ℂ := {w | 0 ≤ w.im ∧ w.im ≤ 1 - |w.re| ∧ |w.re| ≤ 1 - η}
  have cr : Continuous fun w : ℂ => |w.re| := continuous_re.abs
  have opU : IsOpen U := (isOpen_lt continuous_const continuous_im).inter
    ((isOpen_lt continuous_im (continuous_const.sub cr)).inter (isOpen_lt cr continuous_const))
  have clV : IsClosed V := (isClosed_le continuous_const continuous_im).inter
    ((isClosed_le continuous_im (continuous_const.sub cr)).inter (isClosed_le cr continuous_const))
  have UV : closure U ⊆ V := closure_minimal (fun w h => ⟨h.1.le, h.2.1.le, h.2.2.le⟩) clV
  have Vb : V ⊆ closedBall 0 2 := by
    intro w hw
    rw [mem_closedBall_zero_iff]
    refine (norm_le_abs_re_add_abs_im w).trans ?_
    rw [abs_of_nonneg hw.1]
    linarith [hw.2.1]
  have dG : DiffContOnCl ℂ G U := by
    refine DifferentiableOn.diffContOnCl fun w hw => ?_
    have hw' := UV hw
    have hr := abs_le.1 hw'.2.2
    have e1 : 1 - w ≠ 0 := by
      intro e; have := congrArg re e; simp at this; linarith
    have e2 : 1 + w ≠ 0 := by
      intro e; have := congrArg re e; simp at this; linarith
    refine DifferentiableAt.differentiableWithinAt ?_
    have := hH w
    refine this.mul (DifferentiableAt.cexp (DifferentiableAt.const_mul (DifferentiableAt.add ?_ ?_) _))
    · exact DifferentiableAt.inv (by fun_prop) e1
    · exact DifferentiableAt.inv (by fun_prop) e2
  have bG : ∀ w ∈ frontier U, ‖G w‖ ≤ C := by
    intro w hw
    have hw' := UV hw.1
    have hnU : w ∉ U := by simpa [opU.interior_eq] using hw.2
    have hr1 : |w.re| ≤ 1 := by linarith [hw'.2.2]
    have wt := le_cornerWeight hr1
    rw [nG]
    rcases hw'.1.eq_or_lt with h0 | h0
    · have e : w = (w.re : ℂ) := by apply Complex.ext <;> simp [← h0]
      have hb := base w.re hr1
      rw [← e] at hb
      have w0 : 0 ≤ cornerWeight w :=
        le_trans (div_nonneg (by linarith) (by positivity)) wt
      calc _ ≤ C * 1 := mul_le_mul hb (Real.exp_le_one_iff.2 (by nlinarith)) (by positivity)
            (by linarith)
        _ = C := mul_one C
    rcases hw'.2.1.eq_or_lt with h2 | h2
    · refine le_trans ?_ hC
      have hb := up w h0 h2.le
      rw [← h2] at wt
      have e : w.im / (w.im ^ 2 + w.im ^ 2) = 1 / (2 * w.im) := by field_simp; ring
      rw [e] at wt
      calc _ ≤ Real.exp (K / w.im) * Real.exp (-(2 * K) * cornerWeight w) := by gcongr
        _ = Real.exp (K / w.im + -(2 * K) * cornerWeight w) := (Real.exp_add _ _).symm
        _ ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have := mul_le_mul_of_nonneg_left wt (by positivity : 0 ≤ 2 * K)
          have e2 : 2 * K * (1 / (2 * w.im)) = K / w.im := by field_simp
          linarith
    · have h3 : |w.re| = 1 - η :=
        le_antisymm hw'.2.2 (not_lt.1 fun h3 => hnU ⟨h0, h2, h3⟩)
      refine le_trans ?_ hC
      have hb : ‖H w‖ ≤ M := (hN w (Vb hw')).trans (le_max_left _ _)
      have hy : w.im ≤ η := by linarith
      rw [h3, sub_sub_cancel] at wt
      have e : 1 / (2 * η) ≤ η / (η ^ 2 + w.im ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have e3 : K / η ≤ 2 * K * cornerWeight w := by
        have := mul_le_mul_of_nonneg_left (e.trans wt) (by positivity : 0 ≤ 2 * K)
        have e2 : 2 * K * (1 / (2 * η)) = K / η := by field_simp
        linarith
      calc _ ≤ M * Real.exp (-(2 * K) * cornerWeight w) := by gcongr
        _ ≤ Real.exp (2 * K * cornerWeight w) * Real.exp (-(2 * K) * cornerWeight w) := by
          gcongr
          linarith [Real.add_one_le_exp (2 * K * cornerWeight w)]
        _ = 1 := by rw [← Real.exp_add]; simp
  have bU : Bornology.IsBounded U :=
    isBounded_closedBall.subset ((subset_closure.trans UV).trans Vb)
  have tU : (t * I : ℂ) ∈ U := by
    refine ⟨?_, ?_, ?_⟩ <;> simp <;> linarith
  have key := norm_le_of_forall_mem_frontier_norm_le bU dG bG (subset_closure tU)
  rw [nG] at key
  have wt : cornerWeight (t * I) ≤ 2 := by
    have : 1 / (1 + t ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    simp only [cornerWeight, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, mul_im,
      sub_zero, sub_self, add_zero, one_pow]
    linarith
  calc ‖H (t * I)‖ = ‖H (t * I)‖ * Real.exp (-(2 * K) * cornerWeight (t * I)) *
        Real.exp (2 * K * cornerWeight (t * I)) := by
        rw [mul_assoc, ← Real.exp_add]; simp
    _ ≤ C * Real.exp (4 * K) := by
        refine mul_le_mul key (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by linarith)
        nlinarith

end RubelBoundedEntire
