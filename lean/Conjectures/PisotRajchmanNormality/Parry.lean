import Conjectures.PisotRajchmanNormality.Greedy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Function.Floor

/-!
# The Rényi–Parry probability

The density `∑_j b^{-j} 1_{[0, T^j 1)}`, normalised on the unit interval, its invariance, its
bounds, and the convergence `∫_0^u g (T^n y) dy → u ∫ g dP`.
-/

open MeasureTheory Filter Topology Finset Set
open scoped ENNReal

namespace PisotRajchmanNormality

/-- The unnormalised density `∑_{j ≥ 0} b^{-j} 1_{[0, T_b^j 1)}`. -/
noncomputable def parryDensity (b x : ℝ) : ℝ :=
  ∑' j : ℕ, (b⁻¹) ^ j * (Set.Ico 0 ((greedy b)^[j] 1)).indicator 1 x

/-- The Rényi–Parry probability of the greedy map: the probability on `[0,1]` whose density is
proportional to `parryDensity b`. -/
noncomputable def parry (b : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Icc 0 1)).withDensity fun x =>
    ENNReal.ofReal (parryDensity b x / ∫ y in Set.Icc (0 : ℝ) 1, parryDensity b y)

@[fun_prop]
lemma measurable_greedy (b : ℝ) : Measurable (greedy b) := by
  have : greedy b = fun x => Int.fract (b * x) := rfl
  rw [this]
  exact measurable_fract.comp (measurable_const_mul b)

lemma measurable_parryDensity (b : ℝ) : Measurable (parryDensity b) := by
  unfold parryDensity
  refine Measurable.tsum fun j => ?_
  exact (measurable_one.indicator measurableSet_Ico).const_mul _

section

variable {b : ℝ} (hb : 1 < b)

lemma indicator_abs_le (s : Set ℝ) (x : ℝ) : |s.indicator (1 : ℝ → ℝ) x| ≤ 1 := by
  by_cases h : x ∈ s <;> simp [h]

include hb

lemma parryDensity_nonneg (x : ℝ) : 0 ≤ parryDensity b x :=
  tsum_nonneg fun j => mul_nonneg (by positivity) (Set.indicator_nonneg (by simp) x)

lemma one_le_parryDensity {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) : 1 ≤ parryDensity b x := by
  have h := (summable_mass hb (f := fun j => (Set.Ico 0 ((greedy b)^[j] 1)).indicator 1 x)
    (fun j => indicator_abs_le _ x)).sum_le_tsum (Finset.range 1) (fun j _ =>
      mul_nonneg (by positivity) (Set.indicator_nonneg (by simp) x))
  simpa [hx.1, hx.2, parryDensity] using h

lemma parryDensity_le (x : ℝ) : parryDensity b x ≤ b / (b - 1) := by
  have h : parryDensity b x ≤ ∑' j : ℕ, (b⁻¹) ^ j := by
    refine Summable.tsum_le_tsum (fun j => ?_) (summable_mass hb (fun j => indicator_abs_le _ x))
      (summable_pow_inv hb)
    exact mul_le_of_le_one_right (by positivity) ((le_abs_self _).trans (indicator_abs_le _ x))
  rw [tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hb)] at h
  refine h.trans (le_of_eq ?_)
  have : b ≠ 0 := by positivity
  have : b - 1 ≠ 0 := by linarith [sub_pos.2 hb]
  field_simp

/-- Integration against the unnormalised density. -/
lemma integral_parryDensity_mul {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    ∫ x in Set.Icc (0 : ℝ) 1, parryDensity b x * g x
      = ∑' j : ℕ, (b⁻¹) ^ j * ∫ x in (0 : ℝ)..((greedy b)^[j] 1), g x := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  set F : ℕ → ℝ → ℝ := fun j x =>
    (b⁻¹) ^ j * (Set.Ico 0 ((greedy b)^[j] 1)).indicator 1 x * g x with hF
  have hbd : ∀ j x, ‖F j x‖ ≤ (b⁻¹) ^ j * C := fun j x => by
    rw [hF, norm_mul, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (b⁻¹) ^ j)]
    have := indicator_abs_le (Set.Ico 0 ((greedy b)^[j] 1)) x
    calc _ ≤ (b⁻¹) ^ j * 1 * C := by gcongr; exacts [this, hC x]
      _ = _ := by ring
  have hmeas : ∀ j, Measurable (F j) := fun j =>
    ((measurable_one.indicator measurableSet_Ico).const_mul _).mul hg
  have hint : ∀ j, Integrable (F j) (volume.restrict (Set.Icc (0 : ℝ) 1)) := fun j =>
    Integrable.of_bound (hmeas j).aestronglyMeasurable _ (ae_of_all _ (hbd j))
  have h1 : ∀ x, parryDensity b x * g x = ∑' j, F j x := fun x => by
    rw [parryDensity, ← tsum_mul_right]
  simp only [h1]
  rw [← integral_tsum_of_summable_integral_norm hint]
  · refine tsum_congr fun j => ?_
    have hs := iterate_greedy_mem b one_mem j
    rw [intervalIntegral.integral_of_le hs.1, ← integral_const_mul, integral_Ioc_eq_integral_Ioo,
      ← integral_Ico_eq_integral_Ioo, ← integral_indicator measurableSet_Ico,
      ← integral_indicator measurableSet_Icc]
    congr 1
    ext x
    by_cases hx : x ∈ Set.Ico 0 ((greedy b)^[j] 1)
    · have : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.le.trans hs.2⟩
      simp [hF, hx.1, hx.2, this.2]
    · by_cases h2 : x ∈ Set.Icc (0 : ℝ) 1
      · rw [Set.indicator_of_mem h2, Set.indicator_of_notMem hx, hF]
        simp [Set.indicator_of_notMem hx]
      · rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem hx]
  · refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun x => norm_nonneg _) (fun j => ?_)
      ((summable_pow_inv hb).mul_right C)
    calc _ ≤ ∫ x in Set.Icc (0 : ℝ) 1, (b⁻¹) ^ j * C :=
          integral_mono (hint j).norm (integrable_const _) (hbd j)
      _ = _ := by simp

lemma integral_parryDensity : ∫ x in Set.Icc (0 : ℝ) 1, parryDensity b x = mass b := by
  have := integral_parryDensity_mul hb (g := fun _ => 1) measurable_const (C := 1) (by simp)
  simpa [mass] using this

/-- Integration against the Rényi–Parry probability. -/
lemma integral_parry {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    ∫ x, g x ∂(parry b)
      = (∑' j : ℕ, (b⁻¹) ^ j * ∫ x in (0 : ℝ)..((greedy b)^[j] 1), g x) / mass b := by
  have hm := one_le_mass hb
  rw [parry, integral_withDensity_eq_integral_toReal_smul, integral_parryDensity hb,
    ← integral_parryDensity_mul hb hg hC, ← integral_div]
  · refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (div_nonneg (parryDensity_nonneg hb x) (by linarith))]
    ring
  · exact ((measurable_parryDensity b).div_const _).ennreal_ofReal
  · exact ae_of_all _ fun x => ENNReal.ofReal_lt_top

lemma isProbabilityMeasure_parry : IsProbabilityMeasure (parry b) := by
  have hm := one_le_mass hb
  have hfin : IsFiniteMeasure (parry b) := by
    refine isFiniteMeasure_withDensity_ofReal ?_
    refine (Integrable.of_bound (C := b / (b - 1) / mass b)
      ((measurable_parryDensity b).div_const _).aestronglyMeasurable (ae_of_all _ fun x => ?_)).2
    rw [integral_parryDensity hb, Real.norm_of_nonneg
      (div_nonneg (parryDensity_nonneg hb x) (by linarith))]
    gcongr
    exact parryDensity_le hb x
  have h := integral_parry hb (g := fun _ => 1) measurable_const (C := 1) (by simp)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h
  rw [show (∑' j : ℕ, (b⁻¹) ^ j * (greedy b)^[j] 1) = mass b from rfl, div_self (by linarith),
    integral_const, smul_eq_mul, mul_one] at h
  constructor
  rw [← ENNReal.toReal_eq_one_iff]
  exact h

omit hb in
lemma parry_absolutelyContinuous : parry b ≪ volume.restrict (Set.Icc (0 : ℝ) 1) :=
  withDensity_absolutelyContinuous _ _

/-- The density is bounded below: Lebesgue measure on the unit interval is absolutely continuous
with respect to the Rényi–Parry probability. -/
lemma absolutelyContinuous_parry : volume.restrict (Set.Icc (0 : ℝ) 1) ≪ parry b := by
  have hm := one_le_mass hb
  refine withDensity_absolutelyContinuous' ?_ ?_
  · exact ((measurable_parryDensity b).div_const _).ennreal_ofReal.aemeasurable
  · have : ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), x ≠ 1 :=
      (measure_eq_zero_iff_ae_notMem.1 (by simp : volume.restrict (Set.Icc (0:ℝ) 1) {1} = 0)).mono
        fun x hx => by simpa using hx
    filter_upwards [this, ae_restrict_mem measurableSet_Icc] with x hx1 hx
    have := one_le_parryDensity hb ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩
    rw [integral_parryDensity hb]
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity

omit hb in
lemma parry_compl_Icc : parry b (Set.Icc (0 : ℝ) 1)ᶜ = 0 :=
  parry_absolutelyContinuous (by rw [Measure.restrict_apply measurableSet_Icc.compl]; simp)

/-- One application of the greedy map under the integral. -/
lemma integral_greedy_step {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C)
    (u : ℝ) : ∫ y in (0 : ℝ)..u, g (greedy b y)
      = b⁻¹ * (⌊b * u⌋ * (∫ y in (0 : ℝ)..1, g y) + ∫ y in (0 : ℝ)..greedy b u, g y) := by
  have hb0 : b ≠ 0 := by positivity
  set k : ℝ → ℝ := fun t => g (Int.fract t) with hk
  have hkm : Measurable k := hg.comp measurable_fract
  have hint : ∀ a c, IntervalIntegrable k volume a c := fun a c =>
    (intervalIntegrable_const (c := C)).mono_fun hkm.aestronglyMeasurable
      (ae_of_all _ fun x => by
        exact (hC _).trans (le_abs_self C))
  have hper : Function.Periodic k 1 := fun t => by simp [hk]
  have hz : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∫ t in (0 : ℝ)..r, k t = ∫ t in (0 : ℝ)..r, g t := by
    intro r hr
    rw [intervalIntegral.integral_of_le hr.1, intervalIntegral.integral_of_le hr.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    simp only [hk]
    rw [Int.fract_eq_self.2 ⟨ht.1.le, ht.2.trans_le hr.2⟩]
  have h1 : ∫ y in (0 : ℝ)..u, g (greedy b y) = b⁻¹ * ∫ t in (0 : ℝ)..b * u, k t := by
    have := intervalIntegral.integral_comp_mul_left (a := 0) (b := u) k hb0
    rw [mul_zero, smul_eq_mul] at this
    rw [← this]; rfl
  have h2 : ∫ t in (0 : ℝ)..(⌊b * u⌋ : ℝ), k t = ⌊b * u⌋ * ∫ y in (0 : ℝ)..1, g y := by
    have := hper.intervalIntegral_add_zsmul_eq ⌊b * u⌋ 0 hint
    simp only [zero_add, zsmul_eq_mul, mul_one] at this
    rw [this, hz 1 one_mem]
  have h3 : ∫ t in (⌊b * u⌋ : ℝ)..b * u, k t = ∫ y in (0 : ℝ)..greedy b u, g y := by
    rw [← hz _ (greedy_mem b u)]
    have h := intervalIntegral.integral_comp_add_right (a := 0) (b := greedy b u) k (⌊b * u⌋ : ℝ)
    rw [zero_add, add_comm (greedy b u), floor_add_greedy] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp [hk]
  rw [h1, ← intervalIntegral.integral_add_adjacent_intervals (hint 0 ⌊b * u⌋) (hint _ _), h2, h3]

omit hb in
lemma measurable_iterate_greedy (n : ℕ) : Measurable (greedy b)^[n] :=
  (measurable_greedy b).iterate n

lemma renewal {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    Renewal b (fun n u => ∫ y in (0 : ℝ)..u, g ((greedy b)^[n] y)) C where
  step n u _ := by
    simp only [Function.iterate_succ_apply]
    exact integral_greedy_step hb (hg.comp (measurable_iterate_greedy n)) (fun x => hC _) u
  bound n u hu := by
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := u)
      (f := fun y => g ((greedy b)^[n] y)) (C := C) fun x _ => hC _
    rw [sub_zero, abs_of_nonneg hu.1] at this
    exact this.trans (mul_le_of_le_one_right hC0 hu.2)

/-- Convergence of the images of Lebesgue measure on `[0,u]` under the iterates, tested on every
bounded measurable function. -/
theorem tendsto_integral_iterate {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n => ∫ y in (0 : ℝ)..u, g ((greedy b)^[n] y)) atTop
      (𝓝 (u * ∫ y, g y ∂(parry b))) := by
  have := (renewal hb hg hC).limit hb hu
  rw [integral_parry hb hg hC]
  exact this

/-- The Rényi–Parry probability is invariant. -/
theorem measurePreserving_greedy : MeasurePreserving (greedy b) (parry b) (parry b) := by
  have hP := isProbabilityMeasure_parry hb
  refine ⟨measurable_greedy b, ?_⟩
  ext s hs
  have h1 : ∀ x, |s.indicator (1 : ℝ → ℝ) x| ≤ 1 := indicator_abs_le s
  have hm : Measurable (s.indicator (1 : ℝ → ℝ)) := measurable_one.indicator hs
  have h := (renewal hb hm h1).conserved hb 1
  simp only [Function.iterate_one, Function.iterate_zero, id] at h
  have h2 : ∫ x, s.indicator (1 : ℝ → ℝ) (greedy b x) ∂(parry b)
      = ∫ x, s.indicator (1 : ℝ → ℝ) x ∂(parry b) := by
    rw [integral_parry hb (g := fun x => s.indicator (1 : ℝ → ℝ) (greedy b x))
      (hm.comp (measurable_greedy b)) (fun x => h1 _),
      integral_parry hb hm h1, h]
  rw [← integral_map (measurable_greedy b).aemeasurable hm.aestronglyMeasurable,
    integral_indicator_one hs, integral_indicator_one hs] at h2
  have : IsProbabilityMeasure ((parry b).map (greedy b)) := inferInstance
  exact (measureReal_eq_measureReal_iff).1 h2

end

end PisotRajchmanNormality
