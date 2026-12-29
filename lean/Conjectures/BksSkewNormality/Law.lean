import Conjectures.BksSkewNormality.Fixed
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.Disintegration
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The laws

The law of the standardized major index of a uniform standard tableau, the standardized sum of
independent uniform variables, and the passage from characteristic functions to distribution
functions.
-/

open scoped Classical ENNReal
open Finset Filter Topology MeasureTheory

namespace BksSkewNormality

open Straight

/-- The law of the standardized major index of a uniform standard tableau. -/
noncomputable def law (s : Diagram) : Measure ℝ :=
  ((tabs s).card : ℝ≥0∞)⁻¹ • ∑ f ∈ tabs s, Measure.dirac (((major f : ℝ) - avg s) / sd s)

theorem law_apply (s : Diagram) {A : Set ℝ} (hA : MeasurableSet A) : law s A =
    ((tabs s).card : ℝ≥0∞)⁻¹ *
      ((tabs s).filter fun f => ((major f : ℝ) - avg s) / sd s ∈ A).card := by
  rw [law, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
  congr 1
  simp only [Measure.dirac_apply' _ hA, Set.indicator_apply, Pi.one_apply]
  rw [sum_boole]

instance (s : Diagram) : IsProbabilityMeasure (law s) := ⟨by
  rw [law_apply s MeasurableSet.univ]
  simp only [Set.mem_univ, filter_true]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast (card_tabs_pos s).ne') (ENNReal.natCast_ne_top _)⟩

theorem law_Iic (s : Diagram) (x : ℝ) : (law s).real (Set.Iic x) = cdf s x := by
  rw [measureReal_def, law_apply s measurableSet_Iic, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, cdf, div_eq_inv_mul]
  rfl

theorem charFun_law (s : Diagram) (t : ℝ) : charFun (law s) t = Ph s ((t / sd s : ℝ) : ℂ) := by
  rw [charFun_apply_real, law, integral_smul_measure,
    integral_finsetSum_measure fun f _ => integrable_dirac (by simp), Ph]
  simp only [integral_dirac]
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul, div_eq_inv_mul]
  push_cast
  congr 1
  refine sum_congr rfl fun f _ => ?_
  congr 1; ring

/-- Convergence of characteristic functions gives convergence of distribution functions. -/
theorem cdf_tendsto {s : ℕ → Diagram} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ]
    (h : ∀ t : ℝ, Tendsto (fun k => Ph (s k) ((t / sd (s k) : ℝ) : ℂ)) atTop (𝓝 (charFun μ t)))
    (x : ℝ) : Tendsto (fun k => cdf (s k) x) atTop (𝓝 (μ.real (Set.Iic x))) := by
  let P : ProbabilityMeasure ℝ := ⟨μ, inferInstance⟩
  let Q : ℕ → ProbabilityMeasure ℝ := fun k => ⟨law (s k), inferInstance⟩
  have h1 : Tendsto Q atTop (𝓝 P) := by
    rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
    intro t
    refine (h t).congr fun k => (charFun_law (s k) t).symm
  have h2 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto h1 (E := Set.Iic x) (by
    rw [frontier_Iic]
    have : μ {x} = 0 := measure_singleton x
    exact (ENNReal.toNNReal_eq_zero_iff _).2 (Or.inl this))
  have h3 := (NNReal.tendsto_coe.2 h2)
  refine h3.congr fun k => ?_
  exact law_Iic (s k) x

/-! ## Sums of independent uniform variables -/

/-- The law of `m` independent uniform variables on the unit interval. -/
noncomputable def cube (m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi fun _ => volume.restrict (Set.Icc (0 : ℝ) 1)

/-- The sum of `m` independent uniform `[0, 1]` variables, centered at its mean `m / 2` and divided
by its standard deviation `√(m / 12)`. -/
noncomputable def unif (m : ℕ) : Measure ℝ :=
  (cube m).map fun u => (∑ i, u i - m / 2) / √(m / 12)

instance : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩

instance (m : ℕ) : IsProbabilityMeasure (cube m) := by unfold cube; infer_instance

theorem unif_measurable (m : ℕ) :
    Measurable fun u : Fin m → ℝ => (∑ i, u i - m / 2) / √(m / 12) := by fun_prop

instance (m : ℕ) : IsProbabilityMeasure (unif m) :=
  (Measure.isProbabilityMeasure_map_iff (unif_measurable m).aemeasurable).2 inferInstance

theorem cube_eq (m : ℕ) : cube m =
    (volume : Measure (Fin m → ℝ)).restrict (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1) := by
  rw [cube, ← Measure.restrict_pi_pi]; rfl

theorem unif_null {m : ℕ} (hm : 0 < m) : NullSingletonClass (unif m) := ⟨fun x => by
  have hc : (0 : ℝ) < √(m / 12) := Real.sqrt_pos.2 (by positivity)
  rw [unif, Measure.map_apply (unif_measurable m) (measurableSet_singleton x), cube_eq]
  refine Measure.absolutelyContinuous_of_le Measure.restrict_le_self ?_
  let L : (Fin m → ℝ) →ₗ[ℝ] ℝ := ∑ i, LinearMap.proj i
  have hL : ∀ u, L u = ∑ i, u i := fun u => by simp [L]
  have hs : Function.Surjective L := fun y => ⟨Pi.single ⟨0, hm⟩ y, by rw [hL]; simp⟩
  have h1 := (ae_comp_linearMap_mem_iff (L := L) (μ := volume) (ν := volume) hs
    (s := {x * √(m / 12) + m / 2}ᶜ) (measurableSet_singleton _).compl).2
      (compl_mem_ae_iff.2 (by simp))
  rw [ae_iff] at h1
  refine measure_mono_null (fun u hu => ?_) h1
  have hu : (∑ i, u i - (m : ℝ) / 2) / √(m / 12) = x := hu
  rw [div_eq_iff hc.ne'] at hu
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff, not_not, Set.mem_ofPred_eq, hL]
  linarith⟩

theorem integral_unit (c : ℝ) : ∫ u in Set.Icc (0 : ℝ) 1, Complex.exp (c * (u - 1 / 2) * Complex.I) =
    (Real.sinc (c / 2) : ℝ) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  by_cases hc : c = 0
  · subst hc; simp
  have h1 := intervalIntegral.integral_comp_mul_sub (a := 0) (b := 1)
    (fun x : ℝ => Complex.exp (x * Complex.I)) hc (c / 2)
  rw [show c * 0 - c / 2 = -(c / 2) by ring, show c * 1 - c / 2 = c / 2 by ring,
    integral_exp_mul_I_eq_sinc] at h1
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  refine Eq.trans ?_ (h1.trans ?_)
  · refine intervalIntegral.integral_congr fun u _ => ?_
    congr 1; push_cast; ring
  · rw [Complex.real_smul]; push_cast; field_simp

theorem charFun_unif (m : ℕ) (t : ℝ) :
    charFun (unif m) t = ((Real.sinc (t / √(m / 12) / 2) ^ m : ℝ) : ℂ) := by
  rw [charFun_apply_real, unif, integral_map (unif_measurable m).aemeasurable
    (by fun_prop)]
  have h1 : ∀ u : Fin m → ℝ, Complex.exp (t * (((∑ i, u i - m / 2) / √(m / 12) : ℝ) : ℂ) * Complex.I) =
      ∏ i, Complex.exp (((t / √(m / 12) : ℝ) : ℂ) * (u i - 1 / 2) * Complex.I) := fun u => by
    rw [← Complex.exp_sum]
    congr 1
    rw [← sum_mul, ← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  simp only [h1]
  rw [cube, integral_fintype_prod_eq_prod fun (_ : Fin m) (u : ℝ) =>
    Complex.exp (((t / √(m / 12) : ℝ) : ℂ) * (u - 1 / 2) * Complex.I)]
  simp only [integral_unit]
  rw [prod_const, card_univ, Fintype.card_fin]; push_cast; rfl

theorem unit_memLp : MemLp (fun u : ℝ => u) 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  memLp_of_bounded (a := 0) (b := 1) (ae_restrict_mem measurableSet_Icc)
    measurable_id.aestronglyMeasurable 2

theorem unit_integral (k : ℕ) : ∫ u in Set.Icc (0 : ℝ) 1, u ^ k = 1 / (k + 1) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  simp

/-- The limit law has mean zero and variance one. -/
theorem unif_standard {m : ℕ} (hm : 0 < m) :
    ∫ x, x ∂unif m = 0 ∧ ProbabilityTheory.variance id (unif m) = 1 := by
  have hc : (0 : ℝ) < √(m / 12) := Real.sqrt_pos.2 (by positivity)
  have hmean : ∫ u in Set.Icc (0 : ℝ) 1, u = 1 / 2 := by
    have := unit_integral 1
    simp only [pow_one] at this
    rw [this]; norm_num
  have hi : Integrable (fun u : ℝ => u) (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    unit_memLp.integrable one_le_two
  have hie : ∀ i : Fin m, Integrable (fun u : Fin m → ℝ => u i) (cube m) := fun i => by
    rw [cube]
    exact integrable_comp_eval (μ := fun _ : Fin m => volume.restrict (Set.Icc (0 : ℝ) 1)) (i := i)
      (f := fun x : ℝ => x) hi
  constructor
  · rw [unif, integral_map (unif_measurable m).aemeasurable (by fun_prop), integral_div,
      integral_sub (integrable_finsetSum _ fun i _ => hie i) (integrable_const _),
      integral_finsetSum _ fun i _ => hie i]
    have h1 : ∀ i : Fin m, ∫ u, u i ∂cube m = 1 / 2 := fun i => by
      rw [← hmean, cube]
      exact integral_comp_eval (μ := fun _ : Fin m => volume.restrict (Set.Icc (0 : ℝ) 1)) (i := i)
        (f := fun x : ℝ => x) measurable_id.aestronglyMeasurable
    simp only [h1]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, integral_const, probReal_univ,
      smul_eq_mul]
    ring
  · have hv : ProbabilityTheory.variance (fun u : ℝ => u) (volume.restrict (Set.Icc (0 : ℝ) 1)) =
        1 / 12 := by
      rw [ProbabilityTheory.variance_eq_sub unit_memLp, hmean]
      have := unit_integral 2
      simp only [Pi.pow_apply]
      rw [this]; norm_num
    have hsum := ProbabilityTheory.variance_sum_pi (ι := Fin m)
      (μ := fun _ => volume.restrict (Set.Icc (0 : ℝ) 1)) (X := fun _ (u : ℝ) => u)
      fun _ => unit_memLp
    simp only [hv] at hsum
    rw [unif, ProbabilityTheory.variance_id_map (unif_measurable m).aemeasurable]
    have h1 : (fun u : Fin m → ℝ => (∑ i, u i - (m : ℝ) / 2) / √(m / 12)) =
        fun u => (√(m / 12))⁻¹ * ((∑ i, fun u : Fin m → ℝ => u i) u - (m : ℝ) / 2) := by
      funext u; rw [Finset.sum_apply, div_eq_inv_mul]
    rw [h1, ProbabilityTheory.variance_const_mul, ProbabilityTheory.variance_sub_const
      (by
        rw [show (∑ i, fun u : Fin m → ℝ => u i) = fun u : Fin m → ℝ => ∑ i, u i by
          funext u; rw [Finset.sum_apply]]
        fun_prop), cube, hsum, inv_pow, Real.sq_sqrt (by positivity)]
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

/-- The limit law has bounded support. -/
theorem unif_Iic (m : ℕ) : (unif m).real (Set.Iic (-(m / 2 / √(m / 12)) - 1)) = 0 := by
  rw [measureReal_def, unif, Measure.map_apply (unif_measurable m) measurableSet_Iic, cube_eq,
    Measure.restrict_apply ((unif_measurable m) measurableSet_Iic)]
  rw [show (fun u : Fin m → ℝ => (∑ i, u i - (m : ℝ) / 2) / √(m / 12)) ⁻¹'
      Set.Iic (-(m / 2 / √(m / 12)) - 1) ∩ Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1) = ∅ from ?_]
  · simp
  · refine Set.eq_empty_of_forall_notMem fun u hu => ?_
    have h1 : (∑ i, u i - (m : ℝ) / 2) / √(m / 12) ≤ -(m / 2 / √(m / 12)) - 1 := hu.1
    have h2 : 0 ≤ ∑ i, u i := sum_nonneg fun i _ => (hu.2 i (Set.mem_univ i)).1
    have h3 : 0 ≤ (∑ i, u i) / √(m / 12) := by positivity
    rw [sub_div] at h1; linarith

/-! ## The normal law -/

theorem gauss_Iic (x : ℝ) : (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic x) =
    ∫ t in Set.Iic x, Real.exp (-(t ^ 2) / 2) / Real.sqrt (2 * Real.pi) := by
  rw [measureReal_def, ProbabilityTheory.gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  exact (div_eq_inv_mul _ _).symm

theorem gauss_pos (x : ℝ) : 0 < (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic x) := by
  refine ENNReal.toReal_pos (fun h => ?_) (measure_ne_top _ _)
  have := ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 one_ne_zero h
  simp at this

theorem charFun_gauss (t : ℝ) : charFun (ProbabilityTheory.gaussianReal 0 1) t =
    Complex.exp (-(t : ℂ) ^ 2 / 2) := by
  rw [ProbabilityTheory.charFun_gaussianReal]; congr 1; push_cast; ring

end BksSkewNormality
