import Conjectures.ErdosContinuumLemniscateArea.Winding
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville

/-!
# The logarithmic derivative of a function without zeros

If the argument of a zero-free function increases by at most `M` along the arcs of a circle, then
the argument oscillates by at most `M` in the disc. This bounds the logarithmic derivative.
-/

open MeasureTheory Set Metric Filter Topology

namespace ErdosContinuumLemniscateArea

noncomputable section

/-- The maximum principle for the real part. -/
lemma re_le_of_circle {F : ℂ → ℂ} {R₀ R C : ℝ} (hF : DifferentiableOn ℂ F (ball 0 R₀)) (hR : 0 < R)
    (hRR : R < R₀) (hC : ∀ w, ‖w‖ = R → (F w).re ≤ C) {w : ℂ} (hw : ‖w‖ ≤ R) : (F w).re ≤ C := by
  have hcl : closure (ball (0 : ℂ) R) ⊆ ball 0 R₀ := by
    rw [closure_ball _ hR.ne']; exact closedBall_subset_ball hRR
  have hd : DiffContOnCl ℂ (fun w => Complex.exp (F w)) (ball 0 R) :=
    DifferentiableOn.diffContOnCl (hF.mono hcl).cexp
  have h1 := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd (C := Real.exp C)
    (fun w hw => by
      rw [frontier_ball _ hR.ne', mem_sphere_zero_iff_norm] at hw
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.2 (hC w hw))
    (show w ∈ closure (ball (0 : ℂ) R) by rw [closure_ball _ hR.ne']; simpa using hw)
  rw [Complex.norm_exp] at h1
  exact Real.exp_le_exp.1 h1

/-- The derivative at the centre of a disc where the real part is bounded. -/
lemma norm_deriv_le_of_re {H : ℂ → ℂ} {w : ℂ} {d M : ℝ} (hd : 0 < d) (hM : 0 < M)
    (hH : DifferentiableOn ℂ H (ball w d)) (hre : ∀ z ∈ ball w d, (H z).re ≤ (H w).re + M) :
    ‖deriv H w‖ ≤ 4 * M / d := by
  set Φ : ℂ → ℂ := fun u => H (w + u) - H w with hΦ
  have hmap : ∀ u ∈ ball (0 : ℂ) d, w + u ∈ ball w d := fun u hu => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact mem_ball_zero_iff.1 hu
  have hΦd : DifferentiableOn ℂ Φ (ball 0 d) :=
    (hH.comp (by fun_prop) hmap).sub_const _
  have hb : ∀ u ∈ sphere (0 : ℂ) (d / 2), ‖Φ u‖ ≤ 2 * M := by
    intro u hu
    rw [mem_sphere_zero_iff_norm] at hu
    have h1 := Complex.borelCaratheodory_zero hM hΦd (fun u hu => by
      change (H (w + u) - H w).re ≤ M
      rw [Complex.sub_re]; linarith [hre _ (hmap u hu)]) hd
      (z := u) (by rw [mem_ball_zero_iff]; linarith) (by simp [hΦ])
    rw [hu] at h1
    refine h1.trans (le_of_eq ?_)
    have : d ≠ 0 := hd.ne'
    field_simp
    ring
  have hcl : closure (ball (0 : ℂ) (d / 2)) ⊆ ball 0 d := by
    rw [closure_ball _ (by positivity)]; exact closedBall_subset_ball (by linarith)
  have h2 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hd)
    (hΦd.mono hcl).diffContOnCl hb
  have h3 : deriv Φ 0 = deriv H w := by
    rw [hΦ, deriv_sub_const, deriv_comp_const_add, add_zero]
  rw [h3] at h2
  refine h2.trans (le_of_eq ?_)
  field_simp
  ring

/-- **The logarithmic derivative** of a function without zeros. -/
theorem norm_logDeriv_le {g : ℂ → ℂ} {R₀ R M : ℝ} (hg : DifferentiableOn ℂ g (ball 0 R₀))
    (hR : 0 < R) (hRR : R < R₀) (hne : ∀ w, ‖w‖ ≤ R → g w ≠ 0) (hM : 0 < M)
    (hrise : ∀ α β, α ≤ β → β ≤ α + 2 * Real.pi → rise g R α β ≤ M) {w : ℂ} (hw : ‖w‖ < R) :
    ‖deriv g w / g w‖ ≤ 4 * M / (R - ‖w‖) := by
  have hπ := Real.pi_pos
  -- a slightly larger disc without zeros
  obtain ⟨R₁, hR1, hR10, hne1⟩ : ∃ R₁, R < R₁ ∧ R₁ ≤ R₀ ∧ ∀ w ∈ ball (0 : ℂ) R₁, g w ≠ 0 := by
    have hU : IsOpen (ball (0 : ℂ) R₀ ∩ g ⁻¹' {0}ᶜ) :=
      hg.continuousOn.isOpen_inter_preimage isOpen_ball isOpen_compl_singleton
    obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall (0 : ℂ) R).exists_thickening_subset_open hU
      fun w hw => by
        rw [mem_closedBall_zero_iff] at hw
        exact ⟨mem_ball_zero_iff.2 (hw.trans_lt hRR), hne w hw⟩
    rw [thickening_closedBall hδ hR.le] at hsub
    refine ⟨min (δ + R) R₀, lt_min (by linarith) hRR, min_le_right _ _, fun w hw => ?_⟩
    exact (hsub (ball_subset_ball (min_le_left _ _) hw)).2
  have hsub : ball (0 : ℂ) R₁ ⊆ ball 0 R₀ := ball_subset_ball hR10
  obtain ⟨h, hh⟩ : ∃ h : ℂ → ℂ, ∀ w ∈ ball (0 : ℂ) R₁, HasDerivAt h (deriv g w / g w) w :=
    ((((hg.deriv isOpen_ball).mono hsub).div (hg.mono hsub) hne1).isExactOn_ball)
  have hhd : DifferentiableOn ℂ h (ball 0 R₁) := fun w hw =>
    (hh w hw).differentiableAt.differentiableWithinAt
  have hc : Clean g R₀ R := ⟨hg, hR, hRR, fun w hw => hne w hw.le⟩
  have harc : ∀ α β, (h (circleMap 0 R β)).im - (h (circleMap 0 R α)).im = rise g R α β := by
    intro α β
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ => (h (circleMap 0 R θ)).im)
      (fun θ _ => ?_) ((Complex.continuous_re.comp hc.continuous_lw).intervalIntegrable _ _)).symm
    have h1 := (hh _ (mem_ball_zero_iff.2 (by rw [norm_circle hR]; exact hR1))).comp θ
      (hasDerivAt_circleMap 0 R θ)
    refine (Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ h1).congr_deriv ?_
    change _ = (circleMap 0 R θ * deriv g (circleMap 0 R θ) / g (circleMap 0 R θ)).re
    rw [Complex.imCLM_apply, ← mul_assoc, Complex.mul_I_im]
    congr 1; ring
  have hcirc : ∀ u v : ℂ, ‖u‖ = R → ‖v‖ = R → (h u).im ≤ (h v).im + M := by
    intro u v hu hv
    have hrep : ∀ x : ℂ, ‖x‖ = R → circleMap 0 R (Complex.arg x) = x := fun x hx => by
      rw [circleMap, zero_add, ← hx, Complex.norm_mul_exp_arg_mul_I]
    have h2π : 0 < 2 * Real.pi := by positivity
    set β := toIcoMod h2π (Complex.arg v) (Complex.arg u) with hβ
    have h1 : circleMap 0 R β = u := by
      rw [hβ, toIcoMod, (periodic_circleMap 0 R).sub_zsmul_eq, hrep u hu]
    have h2 := toIcoMod_mem_Ico h2π (Complex.arg v) (Complex.arg u)
    have h3 := harc (Complex.arg v) β
    rw [h1, hrep v hv] at h3
    linarith [hrise _ _ h2.1 h2.2.le]
  have hin : ∀ z v : ℂ, ‖z‖ ≤ R → ‖v‖ = R → (h z).im ≤ (h v).im + M := by
    intro z v hz hv
    have := re_le_of_circle (hhd.const_mul (-Complex.I)) hR hR1 (C := (h v).im + M)
      (fun w hw => by simpa using hcirc w v hw hv) hz
    simpa using this
  have hall : ∀ z z' : ℂ, ‖z‖ ≤ R → ‖z'‖ ≤ R → (h z).im ≤ (h z').im + M := by
    intro z z' hz hz'
    have := re_le_of_circle (hhd.const_mul Complex.I) hR hR1 (C := M - (h z).im)
      (fun w hw => by
        have := hin z w hz hw
        simp only [Complex.mul_re, Complex.I_re, Complex.I_im]; linarith) hz'
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im] at this
    linarith
  have hsmall : ball w (R - ‖w‖) ⊆ ball 0 R := fun z hz => by
    rw [mem_ball, dist_eq_norm] at hz
    rw [mem_ball_zero_iff]
    have := norm_add_le (z - w) w
    rw [sub_add_cancel] at this; linarith
  have hfin := norm_deriv_le_of_re (H := fun z => -Complex.I * h z) (sub_pos.2 hw) hM
    ((hhd.const_mul _).mono (hsmall.trans (ball_subset_ball hR1.le))) fun z hz => by
      have := hall z w (mem_ball_zero_iff.1 (hsmall hz)).le hw.le
      simpa using this
  have hd := (hh w (mem_ball_zero_iff.2 (hw.trans hR1))).const_mul (-Complex.I)
  rw [hd.deriv, norm_mul, norm_neg, Complex.norm_I, one_mul] at hfin
  exact hfin

end

end ErdosContinuumLemniscateArea
