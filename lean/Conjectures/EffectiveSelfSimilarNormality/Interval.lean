import Conjectures.PisotRajchmanNormality.SelfSim
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# The mass of short intervals

A self-similar probability without atoms gives mass at most `C |I| ^ σ` to every interval `I`,
for some `0 < σ ≤ 1`. No separation condition is imposed. The same argument shows that there are no
atoms as soon as two codes have different coded points.
-/

open MeasureTheory Filter Topology Set
open PisotRajchmanNormality

namespace EffectiveSelfSimilarNormality

variable {m : ℕ} {μ : Measure ℝ} {p r t : Fin m → ℝ}

/-- `μ` gives mass at most `C |I| ^ σ` to every compact interval `I`. -/
def IntervalMass (μ : Measure ℝ) (σ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ x y : ℝ, x ≤ y → μ.real (Icc x y) ≤ C * (y - x) ^ σ

/-- Two codes with different coded points. -/
lemma exists_pt_ne (h : IsSelfSimilar μ p r t) [NullSingletonClass μ] :
    ∃ ω ω' : Code m, pt r t ω ≠ pt r t ω' := by
  by_contra hc
  push Not at hc
  have h1 := h.weights.isProbabilityMeasure_code
  obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure (codeLaw p)
  have h2 : pt r t = fun _ => pt r t ω := funext fun ω' => hc ω' ω
  have h3 := h.map_pt
  rw [h2, Measure.map_const, measure_univ, one_smul] at h3
  have h4 : μ {pt r t ω} = 0 := measure_singleton _
  rw [← h3] at h4
  simp at h4

/-- The mass of an interval after conditioning on `n` letters. -/
lemma measureReal_Icc_eq (h : IsSelfSimilar μ p r t) (n : ℕ) (x y : ℝ) :
    μ.real (Icc x y) = ∫ ω, μ.real {u | trans r t ω n + scale r ω n * u ∈ Icc x y} ∂codeLaw p := by
  have h1 := h.weights.isProbabilityMeasure_code
  have hP := h.prob
  have hpt := measurable_pt r t
  have hA : MeasurableSet (pt r t ⁻¹' Icc x y) := hpt measurableSet_Icc
  have e1 : μ (Icc x y) = ∫⁻ ω, μ {u | trans r t ω n + scale r ω n * u ∈ Icc x y} ∂codeLaw p := by
    conv_lhs => rw [← h.map_pt, Measure.map_apply hpt measurableSet_Icc, ← map_splice h.weights n,
      Measure.map_apply (measurable_splice n) hA, Measure.prod_apply (measurable_splice n hA)]
    refine lintegral_congr fun ω => ?_
    have h2 : MeasurableSet {u : ℝ | trans r t ω n + scale r ω n * u ∈ Icc x y} :=
      (by fun_prop : Measurable fun u : ℝ => trans r t ω n + scale r ω n * u) measurableSet_Icc
    conv_rhs => rw [← h.map_pt, Measure.map_apply hpt h2]
    congr 1; ext ω'
    simp only [mem_preimage, mem_ofPred_eq, pt_splice h.contracting t]
  have hm : Measurable fun ω => μ {u | trans r t ω n + scale r ω n * u ∈ Icc x y} := by
    have h3 : MeasurableSet {z : Code m × ℝ | trans r t z.1 n + scale r z.1 n * z.2 ∈ Icc x y} :=
      (((measurable_trans r t n).comp measurable_fst).add
        (((measurable_scale r n).comp measurable_fst).mul measurable_snd)) measurableSet_Icc
    exact measurable_measure_prodMk_left h3
  rw [measureReal_def, e1, ← integral_toReal hm.aemeasurable
    (ae_of_all _ fun ω => measure_lt_top _ _)]
  rfl

/-- One step of the iteration: a short interval misses one of two separated cylinders. -/
lemma exists_step (h : IsSelfSimilar μ p r t) (hne : ∃ ω ω' : Code m, pt r t ω ≠ pt r t ω') :
    ∃ ρ θ s : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 ≤ θ ∧ θ < 1 ∧ 0 < s ∧ ∀ x y M : ℝ, x ≤ y → y - x < s →
      (∀ x' y', x' ≤ y' → y' - x' ≤ (y - x) / ρ → μ.real (Icc x' y') ≤ M) →
      μ.real (Icc x y) ≤ θ * M := by
  have h1 := h.weights.isProbabilityMeasure_code
  have hP := h.prob
  obtain ⟨ω₁, ω₂, hne⟩ := hne
  obtain ⟨c, D, hc0, hc1, hD, hsc, hs, hpt⟩ := exists_code_bounds h.contracting t
  set Δ := |pt r t ω₁ - pt r t ω₂| with hΔ
  have hΔ0 : 0 < Δ := abs_pos.2 (sub_ne_zero.2 hne)
  have h0 : Tendsto (fun n : ℕ => c ^ n * (2 * D)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0.le hc1).mul_const (2 * D)
  obtain ⟨n, hn⟩ := ((h0.eventually (gt_mem_nhds (by positivity : 0 < Δ / 4))).and
    (eventually_ge_atTop 1)).exists
  obtain ⟨hn, hn1⟩ := hn
  -- the smallest slope
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_min_image Finset.univ (fun j => |r j|)
    ⟨ω₁ 0, Finset.mem_univ _⟩
  set ρ := |r j₀| ^ n with hρ
  have hρ0 : 0 < ρ := pow_pos (abs_pos.2 (h.ratio_ne _)) _
  have hρ1 : ρ < 1 := pow_lt_one₀ (abs_nonneg _) (h.ratio_lt _) (by omega)
  have hsl : ∀ ω : Code m, ρ ≤ |scale r ω n| := by
    intro ω
    rw [scale, Finset.abs_prod, hρ]
    calc _ = ∏ _i ∈ Finset.range n, |r j₀| := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => hj₀ _ (Finset.mem_univ _)
  let A : Code m → Set (Code m) := fun ω => {ω' | ∀ i < n, ω' i = ω i}
  have hAm : ∀ ω, MeasurableSet (A ω) := fun ω => measurableSet_of_prefix n
    fun ω' ω'' h2 h3 i hi => by rw [← h2 i hi]; exact h3 i hi
  have hA0 : ∀ ω, 0 < (codeLaw p).real (A ω) := fun ω =>
    ENNReal.toReal_pos (codeLaw_cylinder_pos h.weights ω n).ne' (measure_ne_top _ _)
  set π := min ((codeLaw p).real (A ω₁)) ((codeLaw p).real (A ω₂)) with hπ
  have hπ0 : 0 < π := lt_min (hA0 _) (hA0 _)
  have hπ1 : π ≤ 1 := (min_le_left _ _).trans measureReal_le_one
  refine ⟨ρ, 1 - π, Δ / 2, hρ0, hρ1, by linarith, by linarith, by positivity,
    fun x y M hxy hs' hM => ?_⟩
  have hM0 : 0 ≤ M := measureReal_nonneg.trans (hM x x le_rfl (by
    rw [sub_self]; exact div_nonneg (sub_nonneg.2 hxy) hρ0.le))
  -- a point of the cylinder is close to the coded point
  have hclose : ∀ ω ω' : Code m, ω' ∈ A ω → ∀ u ∈ μ.support,
      |trans r t ω' n + scale r ω' n * u - pt r t ω| < Δ / 4 := by
    intro ω ω' hω u hu
    have hu' : |u| ≤ D := by
      by_contra hcu
      refine (Measure.notMem_support_iff_exists.2 ⟨{v | D < |v|},
        (isOpen_lt continuous_const continuous_abs).mem_nhds (not_le.1 hcu), ?_⟩) hu
      rw [← h.map_pt, Measure.map_apply (measurable_pt r t)
        (measurableSet_lt measurable_const continuous_abs.measurable)]
      convert measure_empty (μ := codeLaw p)
      ext ω; simpa using hpt ω
    rw [pt_eq h.contracting t ω n, trans_congr r t hω, scale_congr r hω, add_sub_add_left_eq_sub,
      ← mul_sub, abs_mul]
    refine lt_of_le_of_lt (mul_le_mul (hsc ω n) ?_ (abs_nonneg _) (by positivity)) hn
    refine (abs_sub _ _).trans ?_
    linarith [hpt fun i => ω (n + i)]
  have hmiss : ∃ ω, π ≤ (codeLaw p).real (A ω) ∧ ∀ ω' ∈ A ω, ∀ u ∈ μ.support,
      trans r t ω' n + scale r ω' n * u ∉ Icc x y := by
    by_contra hcon
    push Not at hcon
    obtain ⟨a, ha, u, hu, hau⟩ := hcon ω₁ (min_le_left _ _)
    obtain ⟨b, hb, v, hv, hbv⟩ := hcon ω₂ (min_le_right _ _)
    have e1 := abs_lt.1 (hclose _ _ ha u hu)
    have e2 := abs_lt.1 (hclose _ _ hb v hv)
    have e3 : Δ < Δ := by
      conv_lhs => rw [hΔ]
      rw [abs_lt]
      constructor <;> linarith [hau.1, hau.2, hbv.1, hbv.2]
    exact lt_irrefl _ e3
  obtain ⟨ω₀, hπω, hmiss⟩ := hmiss
  rw [measureReal_Icc_eq h n]
  have hb1 : ∀ ω, μ.real {u | trans r t ω n + scale r ω n * u ∈ Icc x y}
      ≤ (A ω₀)ᶜ.indicator (fun _ => M) ω := by
    intro ω
    by_cases hω : ω ∈ A ω₀
    · rw [indicator_of_notMem (by simpa using hω)]
      refine le_of_eq ?_
      rw [measureReal_eq_zero_iff]
      refine measure_mono_null (t := μ.supportᶜ) (fun u hu hu' => hmiss ω hω u hu' hu) ?_
      exact Measure.measure_compl_support
    · rw [indicator_of_mem hω]
      set a := trans r t ω n
      set b := scale r ω n with hb
      have hb0 : 0 < |b| := hρ0.trans_le (hsl ω)
      have hlen : (y - x) / |b| ≤ (y - x) / ρ :=
        div_le_div_of_nonneg_left (sub_nonneg.2 hxy) hρ0 (hsl ω)
      rcases lt_or_gt_of_ne (abs_pos.1 hb0) with hb' | hb'
      · refine (measureReal_mono (s₂ := Icc ((y - a) / b) ((x - a) / b)) fun u hu => ?_).trans
          (hM _ _ ?_ ?_)
        · obtain ⟨h5, h6⟩ := hu
          exact ⟨(div_le_iff_of_neg hb').2 (by linarith), (le_div_iff_of_neg hb').2 (by linarith)⟩
        · exact (div_le_div_right_of_neg hb').2 (by linarith)
        · refine le_trans (le_of_eq ?_) hlen
          rw [abs_of_neg hb']; field_simp; ring
      · refine (measureReal_mono (s₂ := Icc ((x - a) / b) ((y - a) / b)) fun u hu => ?_).trans
          (hM _ _ ?_ ?_)
        · obtain ⟨h5, h6⟩ := hu
          exact ⟨(div_le_iff₀ hb').2 (by linarith), (le_div_iff₀ hb').2 (by linarith)⟩
        · exact (div_le_div_iff_of_pos_right hb').2 (by linarith)
        · refine le_trans (le_of_eq ?_) hlen
          rw [abs_of_pos hb']; field_simp; ring
  calc _ ≤ ∫ ω, (A ω₀)ᶜ.indicator (fun _ => M) ω ∂codeLaw p :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => measureReal_nonneg)
          ((integrable_const M).indicator (hAm ω₀).compl) (ae_of_all _ hb1)
    _ = (1 - (codeLaw p).real (A ω₀)) * M := by
        rw [integral_indicator (hAm ω₀).compl, setIntegral_const, smul_eq_mul,
          measureReal_compl (hAm ω₀)]
        simp
    _ ≤ _ := by gcongr

/-- The interval estimate for a self-similar probability with two different coded points. -/
theorem exists_intervalMass_of_ne (h : IsSelfSimilar μ p r t)
    (hne : ∃ ω ω' : Code m, pt r t ω ≠ pt r t ω') :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 ∧ IntervalMass μ σ := by
  have hP := h.prob
  obtain ⟨ρ, θ₀, s', hρ0, hρ1, hθ₀, hθ₁, hs', hstep⟩ := exists_step h hne
  set s := s' / 2 with hsdef
  have hs : 0 < s := half_pos hs'
  set θ := max θ₀ (1 / 2) with hθ
  have hθ0 : 0 < θ := lt_max_of_lt_right (by norm_num)
  have hθ1 : θ < 1 := max_lt hθ₁ (by norm_num)
  have hiter : ∀ (k : ℕ) (x y : ℝ), x ≤ y → y - x ≤ s * ρ ^ k →
      μ.real (Icc x y) ≤ θ ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro x y hxy hlt
      refine (hstep x y 1 hxy (by simp only [pow_zero, mul_one] at hlt; linarith) fun _ _ _ _ => measureReal_le_one).trans ?_
      simp [hθ]
    | succ k ih =>
      intro x y hxy hlt
      have h2 : ρ ^ (k + 1) ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
      refine (hstep x y (θ ^ (k + 1)) hxy (by nlinarith) fun x' y' h3 h4 => ih x' y' h3 ?_).trans ?_
      · refine h4.trans ?_
        rw [div_le_iff₀ hρ0]
        calc _ ≤ _ := hlt
          _ = _ := by ring
      · rw [pow_succ' θ (k + 1)]
        gcongr
        exact le_max_left _ _
  have hlρ : Real.log ρ < 0 := Real.log_neg hρ0 hρ1
  have hlθ : Real.log θ < 0 := Real.log_neg hθ0 hθ1
  set σ := min 1 (Real.log θ / Real.log ρ) with hσ
  have hσ0 : 0 < σ := lt_min one_pos (div_pos_of_neg_of_neg hlθ hlρ)
  have hθρ : θ ≤ ρ ^ σ := by
    rw [← Real.log_le_log_iff hθ0 (Real.rpow_pos_of_pos hρ0 _), Real.log_rpow hρ0]
    have h3 : σ ≤ Real.log θ / Real.log ρ := min_le_right _ _
    rwa [le_div_iff_of_neg hlρ] at h3
  refine ⟨σ, hσ0, min_le_left _ _, s⁻¹ ^ σ, fun x y hxy => ?_⟩
  rw [← Real.mul_rpow (by positivity) (sub_nonneg.2 hxy)]
  rcases hxy.eq_or_lt with rfl | hlt
  · rw [sub_self, mul_zero, Real.zero_rpow hσ0.ne']
    have h3 : Tendsto (fun k : ℕ => θ ^ (k + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0.le hθ1).comp (tendsto_add_atTop_nat 1)
    exact ge_of_tendsto' h3 fun k => hiter k x x le_rfl (by rw [sub_self]; positivity)
  rcases le_or_gt s (y - x) with h3 | h3
  · refine measureReal_le_one.trans (Real.one_le_rpow ?_ hσ0.le)
    rw [inv_mul_eq_div, one_le_div hs]; exact h3
  · obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near_of_lt_one (x := s⁻¹ * (y - x))
      (mul_pos (inv_pos.2 hs) (sub_pos.2 hlt))
      (by rw [inv_mul_eq_div, div_le_one hs]; exact h3.le) hρ0 hρ1
    refine (hiter k x y hxy ?_).trans ?_
    · rwa [inv_mul_eq_div, div_le_iff₀ hs, mul_comm] at hk2
    · calc θ ^ (k + 1) ≤ (ρ ^ σ) ^ (k + 1) := by gcongr
        _ = (ρ ^ (k + 1)) ^ σ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le, mul_comm, Real.rpow_mul hρ0.le,
            Real.rpow_natCast]
        _ ≤ _ := by gcongr

/-- **The elementary interval estimate.** Every self-similar probability without atoms gives mass
at most `C |I| ^ σ` to intervals, for some `0 < σ ≤ 1`. -/
theorem exists_intervalMass (h : IsSelfSimilar μ p r t) [NullSingletonClass μ] :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 ∧ IntervalMass μ σ :=
  exists_intervalMass_of_ne h (exists_pt_ne h)

/-- A self-similar probability with two different coded points has no atoms. -/
theorem nullSingletonClass_of_ne (h : IsSelfSimilar μ p r t)
    (hne : ∃ ω ω' : Code m, pt r t ω ≠ pt r t ω') : NullSingletonClass μ := by
  have hP := h.prob
  obtain ⟨σ, hσ, -, C, hC⟩ := exists_intervalMass_of_ne h hne
  refine ⟨fun x => ?_⟩
  have h1 := hC x x le_rfl
  rw [Icc_self, sub_self, Real.zero_rpow hσ.ne', mul_zero] at h1
  exact (measureReal_eq_zero_iff).1 (le_antisymm h1 measureReal_nonneg)

end EffectiveSelfSimilarNormality
