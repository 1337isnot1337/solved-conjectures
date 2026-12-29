import Conjectures.ErdosContinuumLemniscateArea.Critical
import Conjectures.ErdosContinuumLemniscateArea.Fibres
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The integrated critical point count

For a function `f` that is injective and analytic near the closed unit disc, the integral over the
disc of `Φ(T)` times the Jacobian of `B` is not positive, when `Φ` is an increasing function with
`Φ(0) = 0`. This is the inequality of Binder, Ivrii, Prause and Smirnov, equation (2.10),
integrated over the levels.
-/

open MeasureTheory Set Metric Filter
open scoped ENNReal ComplexConjugate

namespace ErdosContinuumLemniscateArea

noncomputable section

variable {f : ℂ → ℂ} {R : ℝ}

lemma measurable_Tfun (f : ℂ → ℂ) : Measurable (Tfun f) :=
  measurable_norm.div (measurable_deriv f).norm

lemma measurable_sfun : Measurable sfun := by unfold sfun; fun_prop

lemma measurable_Jac (f : ℂ → ℂ) : Measurable (Jac f) := by
  have h1 := measurable_deriv f
  have h2 := measurable_deriv (deriv f)
  have h3 := measurable_sfun
  have h4 : Measurable fun z : ℂ => conj z := Complex.continuous_conj.measurable
  have h5 : Measurable (Bz f) := by unfold Bz; fun_prop
  have h6 : Measurable (Bzb f) := by unfold Bzb; fun_prop
  exact (h5.norm.pow_const 2).sub (h6.norm.pow_const 2)

lemma measurableSet_region (f : ℂ → ℂ) (t : ℝ) : MeasurableSet (region f t) :=
  measurableSet_ball.inter ((measurableSet_singleton 0).compl.inter
    (measurableSet_lt measurable_const (measurable_Tfun f)))

/-- **The integrated count at one level.** -/
theorem Univalent.area_comparison (h : Univalent f R) {t : ℝ} (ht : 0 < t) :
    ∫⁻ z in region f t ∩ {z | 0 < Jac f z}, ENNReal.ofReal (Jac f z) ≤
      ∫⁻ z in region f t ∩ {z | Jac f z < 0}, ENNReal.ofReal (-Jac f z) := by
  have hJ := measurable_Jac f
  have hP : MeasurableSet (region f t ∩ {z | 0 < Jac f z}) :=
    (measurableSet_region f t).inter (measurableSet_lt measurable_const hJ)
  have hN : MeasurableSet (region f t ∩ {z | Jac f z < 0}) :=
    (measurableSet_region f t).inter (measurableSet_lt hJ measurable_const)
  let B' : ℂ → ℂ →L[ℝ] ℂ := fun z => wirt (Bz f z) (Bzb f z)
  have hdet : ∀ z, (B' z).det = Jac f z := fun z => det_wirt _ _
  have hB : ∀ s ⊆ region f t, ∀ z ∈ s, HasFDerivWithinAt (Bmap f) (B' z) s z := fun s hs z hz =>
    HasFDerivAt.hasFDerivWithinAt (h.hasWirt_B
      (h.mem (mem_ball_zero_iff.1 (hs hz).1).le) (hs hz).2.1)
  have e1 := lintegral_fibres hP (hB _ inter_subset_left) (fun z hz => by
    rw [hdet]; exact (ne_of_lt hz.2).symm) (k := fun _ => 1) measurable_const
  have e2 := lintegral_fibres hN (hB _ inter_subset_left) (fun z hz => by
    rw [hdet]; exact ne_of_lt hz.2) (k := fun _ => 1) measurable_const
  simp only [hdet, mul_one] at e1 e2
  have e3 : ∫⁻ z in region f t ∩ {z | 0 < Jac f z}, ENNReal.ofReal (Jac f z) =
      ∫⁻ z in region f t ∩ {z | 0 < Jac f z}, ENNReal.ofReal |Jac f z| :=
    setLIntegral_congr_fun hP fun z hz => by
      rw [abs_of_pos (show 0 < Jac f z from hz.2)]
  have e4 : ∫⁻ z in region f t ∩ {z | Jac f z < 0}, ENNReal.ofReal (-Jac f z) =
      ∫⁻ z in region f t ∩ {z | Jac f z < 0}, ENNReal.ofReal |Jac f z| :=
    setLIntegral_congr_fun hN fun z hz => by
      rw [abs_of_neg (show Jac f z < 0 from hz.2)]
  rw [e3, e4, e1, e2]
  have z1 : volume (f '' sphere 0 1) = 0 := by
    refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_
      (Measure.addHaar_sphere _ _ _)
    exact fun z hz => ((h.hasDerivAt (h.mem (by simpa using hz.le))).differentiableAt.restrictScalars
      ℝ).differentiableWithinAt
  have z2 : volume (Bmap f '' (region f t ∩ {z | Jac f z = 0})) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (hB _ inter_subset_left)
      fun z hz => by rw [hdet]; exact hz.2
  refine lintegral_mono_ae ?_
  filter_upwards [compl_mem_ae_iff.2 z1, compl_mem_ae_iff.2 z2] with ξ h1 h2
  have hreg : ∀ z ∈ region f t, Bmap f z = ξ → Jac f z ≠ 0 := fun z hz hzB hJz =>
    h2 ⟨z, ⟨hz, hJz⟩, hzB⟩
  set A := {z | z ∈ region f t ∩ {z | 0 < Jac f z} ∧ Bmap f z = ξ} with hA
  set A' := {z | z ∈ region f t ∩ {z | Jac f z < 0} ∧ Bmap f z = ξ} with hA'
  change ∑' z : A, (1 : ℝ≥0∞) ≤ ∑' z : A', 1
  rw [ENNReal.tsum_set_one, ENNReal.tsum_set_one]
  refine ENat.toENNReal_mono ?_
  by_cases hfin : A'.Finite
  · have hbound : ∀ S : Finset ℂ, ↑S ⊆ A → S.card ≤ hfin.toFinset.card := by
      intro S hS
      refine h.fibre_card_le h1 ht hreg (fun z hz => ?_) (fun z hz hz2 hz3 => ?_)
      · obtain ⟨⟨h3, h4⟩, h5⟩ := hS hz
        exact ⟨h3, h4, h5⟩
      · exact hfin.mem_toFinset.2 ⟨⟨hz, hz2⟩, hz3⟩
    rw [hfin.encard_eq_coe_toFinset_card]
    by_contra hlt
    push Not at hlt
    obtain ⟨S, hS, hcard⟩ := exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
    have hSf : S.Finite := finite_of_encard_eq_coe (k := hfin.toFinset.card + 1) (by simpa using hcard)
    have := hbound hSf.toFinset (by simpa using hS)
    rw [hSf.encard_eq_coe_toFinset_card] at hcard
    have h3 : hSf.toFinset.card = hfin.toFinset.card + 1 := by exact_mod_cast hcard
    omega
  · rw [(not_finite.1 hfin).encard_eq]; exact le_top

/-- **The weighted inequality.** -/
theorem Univalent.integral_weight_nonpos (h : Univalent f R) {Φ : ℝ → ℝ} (hΦm : Measurable Φ)
    (hΦ : ContinuousOn Φ (Ici 0)) (hmono : StrictMonoOn Φ (Ici 0)) (h0 : Φ 0 = 0)
    (hint : IntegrableOn (fun z => Φ (Tfun f z) * Jac f z) (ball 0 1)) :
    ∫ z in ball (0 : ℂ) 1, Φ (Tfun f z) * Jac f z ≤ 0 := by
  have hJ := measurable_Jac f
  have hT := measurable_Tfun f
  have hT0 : ∀ z, 0 ≤ Tfun f z := fun z => by unfold Tfun; positivity
  have hΦ0 : ∀ z, 0 ≤ Φ (Tfun f z) := fun z => h0 ▸ hmono.monotoneOn self_mem_Ici (hT0 z) (hT0 z)
  have hΦT : Measurable fun z => Φ (Tfun f z) := hΦm.comp hT
  -- the comparison of two measures on the sets `T > t`
  let α : Measure ℂ := (volume.restrict (ball 0 1)).withDensity fun z => ENNReal.ofReal (Jac f z)
  let β : Measure ℂ := (volume.restrict (ball 0 1)).withDensity fun z => ENNReal.ofReal (-Jac f z)
  have hlevel : ∀ s : ℝ, 0 < s → α {z | s < Φ (Tfun f z)} ≤ β {z | s < Φ (Tfun f z)} := by
    intro s hs
    by_cases hex : ∃ t₁, 0 ≤ t₁ ∧ s < Φ t₁
    · obtain ⟨t₁, ht₁, hst⟩ := hex
      obtain ⟨τ, ⟨hτ0, -⟩, hτ⟩ := intermediate_value_Icc ht₁ (hΦ.mono Icc_subset_Ici_self)
        (show s ∈ Icc (Φ 0) (Φ t₁) from ⟨by rw [h0]; exact hs.le, hst.le⟩)
      have hτpos : 0 < τ := lt_of_le_of_ne hτ0 (by rintro rfl; rw [h0] at hτ; exact hs.ne hτ)
      have hset : {z | s < Φ (Tfun f z)} = {z | τ < Tfun f z} := by
        ext z
        simp only [mem_ofPred_eq, ← hτ]
        exact hmono.lt_iff_lt hτ0 (hT0 z)
      have hms : MeasurableSet {z | τ < Tfun f z} := measurableSet_lt measurable_const hT
      have hreg : region f τ = {z | τ < Tfun f z} ∩ ball 0 1 := by
        ext z
        simp only [region, mem_inter_iff, mem_ofPred_eq]
        constructor
        · rintro ⟨h1, -, h2⟩; exact ⟨h2, h1⟩
        · rintro ⟨h1, h2⟩
          refine ⟨h2, ?_, h1⟩
          rintro rfl
          rw [Tfun, norm_zero, zero_div] at h1
          exact lt_asymm h1 hτpos
      have key : ∀ g : ℂ → ℝ, Measurable g → ∀ s' : Set ℂ, MeasurableSet s' →
          (∀ z, z ∉ s' → g z ≤ 0) →
          ∫⁻ z in region f τ ∩ s', ENNReal.ofReal (g z) =
            ∫⁻ z in region f τ, ENNReal.ofReal (g z) := by
        intro g hg s' hs' hz
        have h2 : ∫⁻ z in region f τ \ s', ENNReal.ofReal (g z) = 0 := by
          rw [setLIntegral_congr_fun (g := fun _ => 0) ((measurableSet_region f τ).diff hs')
            fun z hz' => ENNReal.ofReal_of_nonpos (hz z hz'.2)]
          simp
        rw [← lintegral_inter_add_sdiff _ (region f τ) hs', h2, add_zero]
      have := h.area_comparison hτpos
      rw [key _ hJ _ (measurableSet_lt measurable_const hJ) (fun z hz => not_lt.1 hz),
        key (fun z => -Jac f z) hJ.neg _ (measurableSet_lt hJ measurable_const)
          (fun z hz => neg_nonpos.2 (not_lt.1 hz))] at this
      rw [hset, withDensity_apply _ hms, withDensity_apply _ hms, Measure.restrict_restrict hms,
        ← hreg]
      exact this
    · push Not at hex
      have : {z | s < Φ (Tfun f z)} = ∅ := by
        ext z; simpa using hex _ (hT0 z)
      simp [this]
  have hle : ∫⁻ z, ENNReal.ofReal (Φ (Tfun f z)) ∂α ≤ ∫⁻ z, ENNReal.ofReal (Φ (Tfun f z)) ∂β := by
    rw [lintegral_eq_lintegral_meas_lt _ (Eventually.of_forall hΦ0) hΦT.aemeasurable,
      lintegral_eq_lintegral_meas_lt _ (Eventually.of_forall hΦ0) hΦT.aemeasurable]
    exact setLIntegral_mono' measurableSet_Ioi hlevel
  have hJn : Measurable fun z => ENNReal.ofReal (-Jac f z) := hJ.neg.ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul _ hJ.ennreal_ofReal hΦT.ennreal_ofReal,
    lintegral_withDensity_eq_lintegral_mul _ hJn hΦT.ennreal_ofReal] at hle
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint, sub_nonpos]
  have e1 : ∀ z, ENNReal.ofReal (Φ (Tfun f z) * Jac f z) =
      ENNReal.ofReal (Jac f z) * ENNReal.ofReal (Φ (Tfun f z)) := fun z => by
    rw [ENNReal.ofReal_mul (hΦ0 z), mul_comm]
  have e2 : ∀ z, ENNReal.ofReal (-(Φ (Tfun f z) * Jac f z)) =
      ENNReal.ofReal (-Jac f z) * ENNReal.ofReal (Φ (Tfun f z)) := fun z => by
    rw [← mul_neg, ENNReal.ofReal_mul (hΦ0 z), mul_comm]
  refine ENNReal.toReal_mono ?_ ?_
  · exact (hint.neg.lintegral_lt_top).ne
  · simp_rw [e1, e2]; exact hle

end

end ErdosContinuumLemniscateArea
