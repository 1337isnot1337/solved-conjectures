import Conjectures.DiscAlgebraHomeomorphisms.RudinCarleson
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Agreement on closed sets of almost full measure

A sense-preserving homeomorphism of the circle can carry a closed set of almost full arc length
onto a set of measure zero.  With the Rudin–Carleson theorem this proves that every continuous
function on the circle agrees with a function of the class `Ã` on such a set.

The homeomorphism is written down directly: if `O` is an open dense periodic set of angles, then
the normalised primitive of its indicator function is strictly increasing and maps the complement
of `O` to a null set.
-/

open Set Filter Topology Metric MeasureTheory
open scoped Real ENNReal

namespace DiscAlgebraHomeomorphisms

theorem arcLength_apply {s : Set Circle} (hs : MeasurableSet s) :
    arcLength s = volume (Circle.exp ⁻¹' s ∩ Ioc 0 (2 * π)) := by
  have hm : Measurable (Circle.exp : ℝ → Circle) := Circle.exp.continuous.measurable
  rw [arcLength, Measure.map_apply hm hs, Measure.restrict_apply (hm hs)]

instance : IsFiniteMeasure arcLength := ⟨by
  rw [arcLength_apply MeasurableSet.univ]
  exact (measure_mono inter_subset_right).trans_lt measure_Ioc_lt_top⟩

theorem arcLength_univ : arcLength univ = ENNReal.ofReal (2 * π) := by
  rw [arcLength_apply MeasurableSet.univ]; simp

theorem arcLength_singleton (z : Circle) : arcLength {z} = 0 := by
  rw [arcLength_apply (measurableSet_singleton z)]
  refine measure_mono_null inter_subset_left (Countable.measure_zero ?_ _)
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  refine (countable_range fun k : ℤ => t + k * (2 * π)).mono fun s hs => ?_
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 hs
  exact ⟨k, hk.symm⟩

/-- There are dense open sets of small arc length. -/
theorem exists_dense_open_small {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Set Circle, IsOpen V ∧ Dense V ∧ arcLength V < ENNReal.ofReal ε := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense Circle
  have h0 : arcLength D = 0 := by
    rw [← biUnion_of_singleton D]
    exact (measure_biUnion_null_iff hDc).2 fun z _ => arcLength_singleton z
  obtain ⟨V, hDV, hV, hlt⟩ := D.exists_isOpen_lt_of_lt (μ := arcLength) (ENNReal.ofReal ε)
    (by rw [h0]; exact ENNReal.ofReal_pos.2 hε)
  exact ⟨V, hV, hDd.mono hDV, hlt⟩

/-- A sense-preserving homeomorphism that maps a closed set of almost full arc length onto a set of
linear measure zero. -/
theorem exists_singular_homeo {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : Set Circle) (φ : Circle ≃ₜ Circle), IsClosed C ∧ SensePreservingHomeo φ ∧
      ENNReal.ofReal (2 * π - ε) < arcLength C ∧ μH[1] ((fun z => (φ z : ℂ)) '' C) = 0 := by
  wlog hεπ : ε ≤ π generalizing ε
  · obtain ⟨C, φ, h1, h2, h3, h4⟩ := this Real.pi_pos le_rfl
    exact ⟨C, φ, h1, h2, (ENNReal.ofReal_le_ofReal (by push Not at hεπ; linarith)).trans_lt h3, h4⟩
  obtain ⟨V, hVo, hVd, hVlt⟩ := exists_dense_open_small hε
  have hπ := Real.two_pi_pos
  set O : Set ℝ := Circle.exp ⁻¹' V with hO
  have hOo : IsOpen O := hVo.preimage Circle.exp.continuous
  have hOd : Dense O := hVd.preimage Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap
  let u : ℝ → ℝ := O.indicator fun _ => 1
  have hui : ∀ a b, IntervalIntegrable u volume a b := fun a b => by
    have : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (uIoc a b) := by simp
    exact intervalIntegrable_iff.2 (this.indicator hOo.measurableSet)
  have hup : Function.Periodic u (2 * π) := fun t => by
    have : t + 2 * π ∈ O ↔ t ∈ O := by simp only [hO, mem_preimage, circle_exp_add_two_pi]
    by_cases ht : t ∈ O
    · simp only [u, indicator_of_mem ht, indicator_of_mem (this.2 ht)]
    · simp only [u, indicator_of_notMem ht, indicator_of_notMem (mt this.1 ht)]
  let Φ : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, u t
  have hΦc : Continuous Φ := intervalIntegral.continuous_primitive hui 0
  have hdiff : ∀ x y, Φ y - Φ x = ∫ t in x..y, u t := fun x y =>
    intervalIntegral.integral_interval_sub_left (hui _ _) (hui _ _)
  have hdiffv : ∀ x y, x ≤ y → ENNReal.ofReal (Φ y - Φ x) = volume (O ∩ Ioc x y) := by
    intro x y hxy
    have hfin : volume (O ∩ Ioc x y) ≠ ⊤ :=
      ((measure_mono inter_subset_right).trans_lt measure_Ioc_lt_top).ne
    rw [hdiff, intervalIntegral.integral_of_le hxy, integral_indicator hOo.measurableSet,
      Measure.restrict_restrict hOo.measurableSet, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, ENNReal.ofReal_toReal hfin]
  have hΦm : StrictMono Φ := fun x y hxy => by
    have : 0 < volume (O ∩ Ioo x y) := by
      refine (hOo.inter isOpen_Ioo).measure_pos volume ?_
      rw [inter_comm]
      exact hOd.inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.2 hxy)
    have h2 := this.trans_le (measure_mono (inter_subset_inter_right O Ioo_subset_Ioc_self))
    rw [← hdiffv x y hxy.le, ENNReal.ofReal_pos] at h2
    linarith
  set v := Φ (2 * π) with hv
  have hΦ0 : Φ 0 = 0 := intervalIntegral.integral_same
  have hvpos : 0 < v := by rw [← hΦ0]; exact hΦm hπ
  have hΦp : ∀ t, Φ (t + 2 * π) = Φ t + v := fun t => by
    have := hup.intervalIntegral_add_eq t 0
    rw [← hdiff, ← hdiff, zero_add, hΦ0] at this
    linarith
  set c := 2 * π / v with hc
  have hcpos : 0 < c := by positivity
  let ψ : ℝ → ℝ := fun t => c * Φ t
  have hψc : Continuous ψ := hΦc.const_mul c
  have hψm : StrictMono ψ := fun x y h => mul_lt_mul_of_pos_left (hΦm h) hcpos
  have hψp : ∀ t, ψ (t + 2 * π) = ψ t + 2 * π := fun t => by
    simp only [ψ, hΦp, mul_add]
    rw [hc, div_mul_cancel₀ _ hvpos.ne']
  obtain ⟨φ, hφ, hφψ⟩ := exists_homeo_of_lift hψc hψm hψp
  have hsurj : Function.Surjective ψ := by
    intro y
    have hpz : ∀ (k : ℤ), ψ (0 + k * (2 * π)) = ψ 0 + k * (2 * π) := by
      intro k
      have hper : Function.Periodic (fun t => ψ t - t) (2 * π) := fun t => by
        simp only [hψp]; ring
      have := hper.int_mul k 0
      linarith
    have hψ0 : ψ 0 = 0 := by simp only [ψ, hΦ0, mul_zero]
    obtain ⟨n, hn⟩ := exists_nat_ge (|y| / (2 * π))
    have hn' : |y| ≤ n * (2 * π) := (div_le_iff₀ hπ).1 hn
    have h1 := hpz n
    have h2 := hpz (-n)
    push_cast at h1 h2
    exact mem_range_of_exists_le_of_exists_ge hψc
      ⟨_, h2.le.trans (by linarith [(abs_le.1 hn').1])⟩
      ⟨_, le_trans (by linarith [(abs_le.1 hn').2]) h1.ge⟩
  -- the image of the complement of `O` is a null set
  have hmap : Measure.map ψ (ENNReal.ofReal c • volume.restrict O) = volume := by
    symm
    refine Measure.ext_of_Ioc _ _ fun a b hab => ?_
    obtain ⟨x, rfl⟩ := hsurj a
    obtain ⟨y, rfl⟩ := hsurj b
    have hxy := hψm.lt_iff_lt.1 hab
    have hpre : ψ ⁻¹' Ioc (ψ x) (ψ y) = Ioc x y := by
      ext t; simp only [mem_preimage, mem_Ioc, hψm.lt_iff_lt, hψm.le_iff_le]
    rw [Measure.map_apply hψc.measurable measurableSet_Ioc, hpre, Measure.smul_apply,
      Measure.restrict_apply measurableSet_Ioc, inter_comm, ← hdiffv x y hxy.le, smul_eq_mul,
      ← ENNReal.ofReal_mul hcpos.le, Real.volume_Ioc]
    congr 1; simp only [ψ]; ring
  have hnull : volume (ψ '' Oᶜ) = 0 := by
    rw [← hmap, (hψc.measurableEmbedding hψm.injective).map_apply,
      preimage_image_eq _ hψm.injective, Measure.smul_apply,
      Measure.restrict_apply hOo.measurableSet.compl]
    simp
  refine ⟨Vᶜ, φ, hVo.isClosed_compl, hφ, ?_, ?_⟩
  · have h1 : arcLength V + arcLength Vᶜ = ENNReal.ofReal (2 * π) := by
      rw [measure_add_measure_compl hVo.measurableSet, arcLength_univ]
    by_contra hcon
    push Not at hcon
    have hfin : arcLength Vᶜ ≠ ⊤ := measure_ne_top _ _
    have h2 : arcLength V + arcLength Vᶜ < ENNReal.ofReal ε + arcLength Vᶜ :=
      ENNReal.add_lt_add_right hfin hVlt
    have h := h2.trans_le (add_le_add_right hcon _)
    rw [h1, ← ENNReal.ofReal_add hε.le (by linarith [Real.pi_pos])] at h
    exact h.ne (by congr 1; ring)
  · have himg : (fun z => (φ z : ℂ)) '' Vᶜ ⊆ (fun t : ℝ => (Circle.exp t : ℂ)) '' (ψ '' Oᶜ) := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      exact ⟨ψ t, ⟨t, hz, rfl⟩, by simp only [hφψ]⟩
    have hlip : LipschitzWith 1 (fun t : ℝ => (Circle.exp t : ℂ)) := by
      refine LipschitzWith.of_dist_le_mul fun s t => ?_
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, Circle.coe_exp, Circle.coe_exp]
      have e : Complex.exp (s * Complex.I) - Complex.exp (t * Complex.I) =
          Complex.exp (t * Complex.I) * (Complex.exp (Complex.I * (s - t : ℝ)) - 1) := by
        rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
      rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact Real.norm_exp_I_mul_ofReal_sub_one_le (x := s - t)
    refine measure_mono_null himg (nonpos_iff_eq_zero.1 ?_)
    refine (hlip.hausdorffMeasure_image_le zero_le_one _).trans ?_
    rw [hausdorffMeasure_real, hnull, mul_zero]

/-- **Theorem 1.** Let `h` be continuous on the circle and `ε > 0`.  Some `g` in `Ã` satisfies
`sup |g| ≤ sup |h|` and equals `h` on a closed set of arc length larger than `2π - ε`. -/
theorem exists_reparametrized_agreement {h : Circle → ℂ} (hh : Continuous h) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ ReparametrizedDiscAlgebra, (∀ z, ‖g z‖ ≤ ⨆ w, ‖h w‖) ∧
      ∃ C : Set Circle, IsClosed C ∧ ENNReal.ofReal (2 * π - ε) < arcLength C ∧
        ∀ z ∈ C, g z = h z := by
  obtain ⟨C, φ, hC, hφ, hlt, hnull⟩ := exists_singular_homeo hε
  obtain ⟨G, hG, hGh⟩ := exists_planar (hh.comp φ.symm.continuous)
  have hbdd : BddAbove (range fun w => ‖h w‖) := (isCompact_range hh.norm).bddAbove
  have hEs : (fun z => (φ z : ℂ)) '' C ⊆ sphere 0 1 := by
    rintro _ ⟨z, -, rfl⟩; simp
  have hEc : IsCompact ((fun z => (φ z : ℂ)) '' C) :=
    hC.isCompact.image (continuous_subtype_val.comp φ.continuous)
  obtain ⟨f, hf, hfE, hfB⟩ := rudin_carleson hEc hEs hnull (hG.mono hEs)
    (B := ⨆ w, ‖h w‖) (Real.iSup_nonneg fun _ => norm_nonneg _) (by
      rintro _ ⟨z, -, rfl⟩
      simp only [hGh]
      exact le_ciSup hbdd _)
  refine ⟨fun z => f (φ z), ⟨f, hf, φ, hφ, fun _ => rfl⟩, fun z => hfB _ (by simp), C, hC, hlt,
    fun z hz => ?_⟩
  exact (hfE _ ⟨z, hz, rfl⟩).trans ((hGh _).trans (congrArg h (φ.symm_apply_apply z)))

end DiscAlgebraHomeomorphisms
