import Conjectures.ErdosContinuumLemniscateArea.LogGradient
import Conjectures.ErdosContinuumLemniscateArea.Means
import Conjectures.NonPeakPointsFinitePaths.Field

/-!
# The positive set in an annulus

If the argument of `f` varies on almost every circle of an annulus, then the set where `Re f > 0`
has a definite area there.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

namespace ErdosContinuumLemniscateArea

noncomputable section

/-- The part of the annulus where the real part is positive. -/
def posAnn (f : ℂ → ℂ) (s u : ℝ) : Set ℂ := {w | s < ‖w‖ ∧ ‖w‖ < u ∧ 0 < (f w).re}

variable {f : ℂ → ℂ} {R₀ R s u : ℝ}

lemma isOpen_posAnn (hf : DifferentiableOn ℂ f (ball 0 R₀)) (hu : u ≤ R₀) :
    IsOpen (posAnn f s u) := by
  have h1 : IsOpen (ball (0 : ℂ) R₀ ∩ f ⁻¹' {z | 0 < z.re}) :=
    hf.continuousOn.isOpen_inter_preimage isOpen_ball (isOpen_lt continuous_const Complex.continuous_re)
  have h2 : posAnn f s u = {w | s < ‖w‖} ∩ ({w | ‖w‖ < u} ∩ (ball (0 : ℂ) R₀ ∩ f ⁻¹' {z | 0 < z.re})) := by
    ext w
    simp only [posAnn, mem_ofPred_eq, mem_inter_iff, mem_ball_zero_iff, mem_preimage]
    exact ⟨fun h => ⟨h.1, h.2.1, h.2.1.trans_le hu, h.2.2⟩, fun h => ⟨h.1, h.2.1, h.2.2.2⟩⟩
  rw [h2]
  exact (isOpen_lt continuous_const continuous_norm).inter
    ((isOpen_lt continuous_norm continuous_const).inter h1)

lemma volume_posAnn_ne_top (f : ℂ → ℂ) (s u : ℝ) : volume (posAnn f s u) ≠ ⊤ :=
  ((measure_mono fun _ hw => mem_ball_zero_iff.2 hw.2.1).trans_lt
    (measure_ball_lt_top (x := (0 : ℂ)) (r := u))).ne

variable {p : ℕ} {ζ : Fin p → ℂ} {g : ℂ → ℂ}

/-- The integral of the variation is at most the integral of the gradient. -/
lemma Factored.area_ineq (hF : Factored f R₀ R p ζ g) (h : Clean f R₀ R) (hs : 0 ≤ s) (hsu : s ≤ u) (huR : u < R)
    {C L : ℝ} (hC : ∀ w, ‖w‖ < u → ‖deriv g w / g w‖ ≤ C)
    (hL : ∀ t, s < t → t < u → Clean f R₀ t → L ≤ ∫ θ in -Real.pi..Real.pi, pv f t θ) :
    ENNReal.ofReal (L * (u - s)) ≤
      ∑ _i : Fin p, ENNReal.ofReal (2 * Real.pi * √(volume.real (posAnn f s u) / Real.pi)) +
        ENNReal.ofReal C * volume (posAnn f s u) := by
  set E := posAnn f s u with hE
  have hEm : MeasurableSet E := (isOpen_posAnn h.hol (huR.trans h.lt).le).measurableSet
  set K : ℂ → ℝ≥0∞ := fun w => ∑ i, ‖w - ζ i‖ₑ⁻¹ + ENNReal.ofReal C with hK
  have hKm : Measurable K := by fun_prop
  -- the pointwise estimate
  have hpt : ∀ t, s < t → t < u → Clean f R₀ t → ∀ θ,
      ENNReal.ofReal (pv f t θ) ≤ ENNReal.ofReal t * E.indicator K (circleMap 0 t θ) := by
    intro t hst htu hct θ
    set w := circleMap 0 t θ with hw
    have hwn : ‖w‖ = t := norm_circle hct.pos θ
    by_cases hpos : 0 < (f w).re
    · rw [indicator_of_mem (show w ∈ E from ⟨by rwa [hwn], by rwa [hwn], hpos⟩),
        ← ENNReal.ofReal_toReal_eq_iff.2 (show ENNReal.ofReal (pv f t θ) ≠ ⊤ from
          ENNReal.ofReal_ne_top), ENNReal.toReal_ofReal (pv_nonneg f t θ)]
      have h1 : pv f t θ ≤ t * ‖deriv f w / f w‖ := by
        rw [pv, ← hw, lw, mul_div_assoc, norm_mul, hwn]
        refine mul_le_of_le_one_left (mul_nonneg hct.pos.le (norm_nonneg _))
          (max_le zero_le_one ?_)
        exact div_le_one_of_le₀ (Complex.re_le_norm _) (norm_nonneg _)
      refine (ENNReal.ofReal_le_ofReal h1).trans ?_
      rw [ENNReal.ofReal_mul hct.pos.le]
      gcongr
      rw [hF.deriv_div h.lt (by linarith) (hct.ne' θ), ofReal_norm]
      refine (enorm_add_le _ _).trans (add_le_add ((enorm_sum_le _ _).trans (le_of_eq ?_)) ?_)
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [one_div, enorm_inv]
        intro h0
        have := hF.eq w
        rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, zero_mul] at this
        exact hct.ne' θ this
      · rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hC w (by rwa [hwn]))
    · have : pv f t θ = 0 := by
        rw [pv, max_eq_left (div_nonpos_of_nonpos_of_nonneg (not_lt.1 hpos) (norm_nonneg _)),
          zero_mul]
      rw [this, ENNReal.ofReal_zero]; exact zero_le
  -- almost every circle has no zero
  have hclean : ∀ t, 0 < t → t < R → (∀ i, t ≠ ‖ζ i‖) → Clean f R₀ t := fun t ht htR hne =>
    ⟨h.hol, ht, htR.trans h.lt, fun w hw => by
      rw [hF.eq]
      refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ h0 => hne i ?_) (hF.ne w (by linarith))
      rw [← hw, sub_eq_zero.1 h0]⟩
  have hae : ∀ᵐ t : ℝ, ∀ i, t ≠ ‖ζ i‖ := by
    rw [ae_all_iff]
    exact fun i => Measure.ae_ne volume _
  calc ENNReal.ofReal (L * (u - s)) = ∫⁻ _t in Ioo s u, ENNReal.ofReal L := by
        rw [setLIntegral_const, Real.volume_Ioo, ENNReal.ofReal_mul' (sub_nonneg.2 hsu)]
    _ ≤ ∫⁻ t in Ioo s u, ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal t * E.indicator K (circleMap 0 t θ) := by
        refine lintegral_mono_ae ?_
        rw [ae_restrict_iff' measurableSet_Ioo]
        filter_upwards [hae] with t hne ht
        have hct := hclean t (hs.trans_lt ht.1) (ht.2.trans huR) hne
        refine (ENNReal.ofReal_le_ofReal (hL t ht.1 ht.2 hct)).trans ?_
        rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo,
          ofReal_integral_eq_lintegral_ofReal
            ((hct.continuous_pv.integrableOn_Icc (a := -Real.pi) (b := Real.pi)).mono_set
              Ioo_subset_Icc_self)
            (Eventually.of_forall fun θ => pv_nonneg f t θ)]
        exact lintegral_mono fun θ => hpt t ht.1 ht.2 hct θ
    _ ≤ ∫⁻ t in Ioo 0 u, ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal t * E.indicator K (circleMap 0 t θ) :=
        lintegral_mono_set (Ioo_subset_Ioo_left hs)
    _ = ∫⁻ z in ball 0 u, E.indicator K z := (lintegral_ball_polar (hKm.indicator hEm) 0 u).symm
    _ ≤ ∫⁻ z, E.indicator K z := setLIntegral_le_lintegral _ _
    _ = ∫⁻ z in E, K z := lintegral_indicator hEm _
    _ = ∑ i, (∫⁻ z in E, ‖z - ζ i‖ₑ⁻¹) + ENNReal.ofReal C * volume E := by
        rw [hK, lintegral_add_right _ measurable_const, lintegral_finsetSum _ fun i _ => by fun_prop,
          setLIntegral_const]
    _ ≤ _ := by
        gcongr with i
        exact NonPeakPointsFinitePaths.setLIntegral_inv_le hEm (volume_posAnn_ne_top f s u) (ζ i)

/-- **The area in an annulus.** -/
theorem Factored.area_annulus (hF : Factored f R₀ R p ζ g) (h : Clean f R₀ R) (hs : 0 ≤ s)
    (hsR : s < R) {M : ℝ} (hM : 0 < M) (hp : p * (2 * Real.pi) ≤ M)
    (hrise : ∀ α β, α ≤ β → β ≤ α + 2 * Real.pi → rise f R α β ≤ M)
    (hL : ∀ t, s < t → t < R → Clean f R₀ t →
      M / (4 * Real.pi) ≤ ∫ θ in -Real.pi..Real.pi, pv f t θ) :
    (R - s) ^ 2 / 1600 ≤ volume.real (posAnn f s R) := by
  have hπ := Real.pi_pos
  set δ := (R - s) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set u := s + δ with hu
  have huR : u < R := by rw [hu, hδ]; linarith
  have hrg : ∀ α β, α ≤ β → β ≤ α + 2 * Real.pi → rise g R α β ≤ M := by
    intro α β h1 h2
    have h3 := hrise α β h1 h2
    rw [hF.rise_eq h] at h3
    have : 0 ≤ ∑ i, ∫ θ in α..β, (circleMap 0 R θ / (circleMap 0 R θ - ζ i)).re :=
      Finset.sum_nonneg fun i _ => intervalIntegral.integral_nonneg h1 fun θ _ =>
        re_factor_nonneg (by rw [norm_circle h.pos]; exact hF.small i)
    linarith
  have hC : ∀ w, ‖w‖ < u → ‖deriv g w / g w‖ ≤ 4 * M / δ := fun w hw => by
    refine (norm_logDeriv_le hF.hol h.pos h.lt hF.ne hM hrg (hw.trans huR)).trans ?_
    gcongr
    rw [hδ] at *; linarith
  have h1 := hF.area_ineq h hs (by linarith) huR hC (L := M / (4 * Real.pi))
    fun t h1 h2 h3 => hL t h1 (h2.trans huR) h3
  set A := volume.real (posAnn f s u) with hA
  have hA0 : 0 ≤ A := measureReal_nonneg
  have hle : A ≤ volume.real (posAnn f s R) :=
    measureReal_mono (fun w hw => ⟨hw.1, hw.2.1.trans huR, hw.2.2⟩) (volume_posAnn_ne_top f s R)
  refine le_trans ?_ hle
  rw [← ofReal_measureReal (volume_posAnn_ne_top f s u), ← hA, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  by_contra hcon
  rw [not_le] at hcon
  have hAδ : A < (δ / 20) ^ 2 := by rw [hδ]; linarith
  have hsq : √(A / Real.pi) ≤ δ / 20 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    exact (div_le_self hA0 (by linarith [Real.two_le_pi])).trans hAδ.le
  have h2 : (p : ℝ) * (2 * Real.pi * √(A / Real.pi)) ≤ M * (δ / 20) := by
    rw [← mul_assoc]; gcongr
  have h3 : 4 * M / δ * A ≤ M * δ / 100 := by
    calc 4 * M / δ * A ≤ 4 * M / δ * (δ / 20) ^ 2 := by gcongr
      _ = M * δ / 100 := by field_simp; norm_num
  have h4 : M / (4 * Real.pi) * (u - s) = M * δ * (1 / (4 * Real.pi)) := by rw [hu]; ring
  have h5 : (1 : ℝ) / 16 ≤ 1 / (4 * Real.pi) :=
    one_div_le_one_div_of_le (by positivity) (by linarith [Real.pi_le_four])
  have h6 : 0 < M * δ := by positivity
  nlinarith

end

end ErdosContinuumLemniscateArea
