import Conjectures.PisotRajchmanNormality.Parry
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-!
# Mixing of finite products of greedy maps

For real bases `b i > 1`, not assumed distinct, the images of an absolutely continuous
probability on the unit cube under the iterates of the product of the greedy maps converge weakly
to the product of the Rényi–Parry probabilities. Consequently the product is mixing and ergodic,
and an invariant absolutely continuous probability equals the product of the Rényi–Parry
probabilities.
-/

open MeasureTheory Filter Topology Finset Set
open scoped ENNReal BoundedContinuousFunction

namespace PisotRajchmanNormality

variable {ι : Type*}

/-- The coordinatewise product of the greedy maps. -/
noncomputable def prodGreedy (b : ι → ℝ) (x : ι → ℝ) : ι → ℝ := fun i => greedy (b i) (x i)

lemma iterate_prodGreedy (b : ι → ℝ) (n : ℕ) (x : ι → ℝ) :
    (prodGreedy b)^[n] x = fun i => (greedy (b i))^[n] (x i) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ih]; rfl

@[fun_prop]
lemma measurable_prodGreedy (b : ι → ℝ) : Measurable (prodGreedy b) :=
  Measurable.of_eval fun i => (measurable_greedy (b i)).comp (measurable_pi_apply i)

/-- Lebesgue measure on the unit interval. -/
noncomputable abbrev unitVol : Measure ℝ := volume.restrict (Set.Icc 0 1)

instance : IsProbabilityMeasure unitVol := ⟨by simp [unitVol]⟩

variable [Fintype ι]

/-- The product of the Rényi–Parry probabilities. -/
noncomputable def parryPi (b : ι → ℝ) : Measure (ι → ℝ) := Measure.pi fun i => parry (b i)

/-- Lebesgue measure on the unit cube. -/
noncomputable abbrev cubeVol (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ => unitVol

lemma cubeVol_eq : cubeVol ι = volume.restrict (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1) := by
  rw [volume_pi, Measure.restrict_pi_pi]

variable {b : ι → ℝ} (hb : ∀ i, 1 < b i)
include hb

lemma isProbabilityMeasure_parryPi : IsProbabilityMeasure (parryPi b) := by
  have := fun i => isProbabilityMeasure_parry (hb i)
  unfold parryPi; infer_instance

lemma measurePreserving_prodGreedy : MeasurePreserving (prodGreedy b) (parryPi b) (parryPi b) := by
  have := fun i => isProbabilityMeasure_parry (hb i)
  exact measurePreserving_pi _ _ fun i => measurePreserving_greedy (hb i)

omit [Fintype ι] hb in
/-- Weak convergence of the images of normalised Lebesgue measure on an initial interval. -/
lemma tendsto_one_dim {b : ℝ} (hb : 1 < b) {a : ℝ} (g : ℝ →ᵇ ℝ) :
    Tendsto (fun n => ∫ y in Set.Iio a, g ((greedy b)^[n] y) ∂unitVol) atTop
      (𝓝 (unitVol.real (Set.Iio a) * ∫ y, g y ∂(parry b))) := by
  have hC : ∀ x, |g x| ≤ ‖g‖ := fun x => g.norm_coe_le_norm x
  have key : ∀ f : ℝ → ℝ, ∫ y in Set.Iio a, f y ∂unitVol
      = ∫ y in (0 : ℝ)..(max 0 (min a 1)), f y := by
    intro f
    rw [Measure.restrict_restrict measurableSet_Iio, intervalIntegral.integral_of_le
      (le_max_left _ _), integral_Ioc_eq_integral_Ioo, ← integral_Ico_eq_integral_Ioo]
    refine setIntegral_congr_set ?_
    have h1 : ∀ᵐ x : ℝ, x ≠ 1 := by simp [ae_iff]
    filter_upwards [h1] with x hx
    apply propext
    change (x < a ∧ 0 ≤ x ∧ x ≤ 1) ↔ (0 ≤ x ∧ x < max 0 (min a 1))
    rw [lt_max_iff, lt_min_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, Or.inr ⟨h1, lt_of_le_of_ne h3 hx⟩⟩
    · rintro ⟨h1, h2 | h2⟩
      · linarith
      · exact ⟨h2.1, h1, h2.2.le⟩
  have hu : max 0 (min a 1) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left _ _, by simp⟩
  have h2 : unitVol.real (Set.Iio a) = max 0 (min a 1) := by
    have := key fun _ => 1
    simpa using this
  rw [h2]
  refine (tendsto_integral_iterate hb g.continuous.measurable hC hu).congr fun n => ?_
  rw [key]

lemma tendsto_box (a : ι → ℝ) (G : (ι → ℝ) →ᵇ ℝ) :
    Tendsto (fun n => ∫ x in Set.univ.pi fun i => Set.Iio (a i),
        G ((prodGreedy b)^[n] x) ∂(cubeVol ι)) atTop
      (𝓝 ((cubeVol ι).real (Set.univ.pi fun i => Set.Iio (a i)) * ∫ x, G x ∂(parryPi b))) := by
  have hPi := fun i => isProbabilityMeasure_parry (hb i)
  by_cases h0 : ∃ i, unitVol (Set.Iio (a i)) = 0
  · have hz : cubeVol ι (Set.univ.pi fun i => Set.Iio (a i)) = 0 := by
      obtain ⟨i, hi⟩ := h0
      rw [Measure.pi_pi]; exact prod_eq_zero (Finset.mem_univ i) hi
    simp [Measure.restrict_eq_zero.2 hz, Measure.real, hz]
  push Not at h0
  set m : ι → ℝ≥0∞ := fun i => unitVol (Set.Iio (a i))
  have hmt : ∀ i, m i ≠ ⊤ := fun i => measure_ne_top _ _
  set ρ : ι → Measure ℝ := fun i => (m i)⁻¹ • unitVol.restrict (Set.Iio (a i)) with hρ
  have hρp : ∀ i, IsProbabilityMeasure (ρ i) := fun i => ⟨by
    simp only [hρ, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (h0 i) (hmt i)⟩
  have hres : (cubeVol ι).restrict (Set.univ.pi fun i => Set.Iio (a i))
      = (∏ i, m i) • Measure.pi ρ := by
    rw [Measure.restrict_pi_pi]
    refine Measure.pi_eq fun s _ => ?_
    rw [Measure.smul_apply, Measure.pi_pi, smul_eq_mul, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    simp only [hρ, Measure.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ENNReal.mul_inv_cancel (h0 i) (hmt i), one_mul]
  -- weak convergence of the factors
  let ρP : ι → ProbabilityMeasure ℝ := fun i => ⟨ρ i, hρp i⟩
  let PP : ι → ProbabilityMeasure ℝ := fun i => ⟨parry (b i), hPi i⟩
  have hone : ∀ i, Tendsto (fun n => (ρP i).map (greedy (b i))^[n]) atTop (𝓝 (PP i)) := by
    intro i
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro g
    have h1 := (tendsto_one_dim (hb i) (a := a i) g).const_mul (m i)⁻¹.toReal
    have h2 : (m i)⁻¹.toReal * (unitVol.real (Set.Iio (a i)) * ∫ y, g y ∂(parry (b i)))
        = ∫ y, g y ∂(parry (b i)) := by
      rw [← mul_assoc, ENNReal.toReal_inv, Measure.real,
        inv_mul_cancel₀ (ENNReal.toReal_ne_zero.2 ⟨h0 i, hmt i⟩), one_mul]
    rw [h2] at h1
    refine h1.congr fun n => ?_
    rw [ProbabilityMeasure.toMeasure_map, integral_map (measurable_iterate_greedy n).aemeasurable
      g.continuous.aestronglyMeasurable]
    change _ = ∫ x, g ((greedy (b i))^[n] x) ∂(ρ i)
    rw [hρ, integral_smul_measure, smul_eq_mul]
  have hpi := (ProbabilityMeasure.continuous_pi.tendsto PP).comp (tendsto_pi_nhds.2 hone)
  have hG := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hpi G
  have h3 := hG.const_mul (∏ i, m i).toReal
  have h4 : (cubeVol ι).real (Set.univ.pi fun i => Set.Iio (a i)) = (∏ i, m i).toReal := by
    rw [Measure.real, Measure.pi_pi]
  rw [h4]
  refine h3.congr fun n => ?_
  rw [hres, integral_smul_measure, smul_eq_mul]
  congr 1
  have h5 : ((ProbabilityMeasure.pi fun i => (ρP i).map (greedy (b i))^[n] :
      ProbabilityMeasure (ι → ℝ)) : Measure (ι → ℝ))
      = (Measure.pi ρ).map (prodGreedy b)^[n] := by
    have h6 : (prodGreedy b)^[n] = fun x i => (greedy (b i))^[n] (x i) :=
      funext fun x => iterate_prodGreedy b n x
    rw [h6, Measure.pi_map_pi fun i => (measurable_iterate_greedy n).aemeasurable]
    rfl
  simp only [Function.comp]
  rw [h5, integral_map ((measurable_prodGreedy b).iterate n).aemeasurable
    G.continuous.aestronglyMeasurable]

lemma tendsto_set (G : (ι → ℝ) →ᵇ ℝ) {A : Set (ι → ℝ)} (hA : MeasurableSet A) :
    Tendsto (fun n => ∫ x in A, G ((prodGreedy b)^[n] x) ∂(cubeVol ι)) atTop
      (𝓝 ((cubeVol ι).real A * ∫ x, G x ∂(parryPi b))) := by
  have hm : ∀ n, Measurable fun x => G ((prodGreedy b)^[n] x) := fun n =>
    G.continuous.measurable.comp ((measurable_prodGreedy b).iterate n)
  have hint : ∀ n, Integrable (fun x => G ((prodGreedy b)^[n] x)) (cubeVol ι) := fun n =>
    Integrable.of_bound (hm n).aestronglyMeasurable ‖G‖ (ae_of_all _ fun x => G.norm_coe_le_norm _)
  have huniv : Tendsto (fun n => ∫ x, G ((prodGreedy b)^[n] x) ∂(cubeVol ι)) atTop
      (𝓝 (∫ x, G x ∂(parryPi b))) := by
    have h := tendsto_box hb (fun _ => 2) G
    have h1 : (cubeVol ι) (Set.univ.pi fun _ => Set.Iio (2 : ℝ))ᶜ = 0 := by
      rw [prob_compl_eq_zero_iff (MeasurableSet.univ_pi fun _ => measurableSet_Iio), Measure.pi_pi]
      refine prod_eq_one fun i _ => ?_
      rw [Measure.restrict_apply measurableSet_Iio, Set.inter_eq_right.2]
      · simp
      · intro x hx; exact lt_of_le_of_lt hx.2 (by norm_num)
    have h2 : (cubeVol ι).restrict (Set.univ.pi fun _ => Set.Iio (2 : ℝ)) = cubeVol ι :=
      Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact h1)
    have h3 : (cubeVol ι).real (Set.univ.pi fun _ => Set.Iio (2 : ℝ)) = 1 := by
      rw [Measure.real, (prob_compl_eq_zero_iff
        (MeasurableSet.univ_pi fun _ => measurableSet_Iio)).1 h1]; simp
    rwa [h2, h3, one_mul] at h
  have hspan : IsCountablySpanning (range (Set.Iio (α := ℝ))) := by
    refine ⟨fun n : ℕ => Set.Iio (n : ℝ), fun n => ⟨_, rfl⟩, ?_⟩
    exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 (exists_nat_gt x)
  have hgen : (inferInstance : MeasurableSpace (ι → ℝ))
      = MeasurableSpace.generateFrom (Set.univ.pi '' Set.univ.pi fun _ : ι => range (Set.Iio (α := ℝ))) :=
    (generateFrom_eq_pi (fun _ => by
      rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_Iio])
      (fun _ => hspan)).symm
  induction A, hA using MeasurableSpace.induction_on_inter hgen
    (IsPiSystem.pi fun _ => isPiSystem_Iio) with
  | empty => simp
  | basic t ht =>
    obtain ⟨s, hs, rfl⟩ := ht
    choose a ha using fun i => hs i (Set.mem_univ i)
    have : s = fun i => Set.Iio (a i) := funext fun i => (ha i).symm
    rw [this]
    exact tendsto_box hb a G
  | compl t ht ih =>
    have := huniv.sub ih
    rw [probReal_compl_eq_one_sub ht, sub_mul, one_mul]
    refine this.congr fun n => ?_
    rw [← integral_add_compl ht (hint n)]; ring
  | iUnion f hd hf ih =>
    have hs : HasSum (fun i => (cubeVol ι).real (f i)) ((cubeVol ι).real (⋃ i, f i)) := by
      have := measure_iUnion (μ := cubeVol ι) hd hf
      have h1 := ENNReal.hasSum_toReal (f := fun i => cubeVol ι (f i))
        (by rw [← this]; exact measure_ne_top _ _)
      rwa [← ENNReal.tsum_toReal_eq (fun i => measure_ne_top _ _), ← this] at h1
    rw [← hs.tsum_eq, ← tsum_mul_right]
    have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
      (f := fun n i => ∫ x in f i, G ((prodGreedy b)^[n] x) ∂(cubeVol ι))
      (bound := fun i => ‖G‖ * (cubeVol ι).real (f i)) (hs.summable.mul_left _) ih
      (Eventually.of_forall fun n i =>
        norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun x _ => G.norm_coe_le_norm _)
    refine h.congr fun n => ?_
    exact (integral_iUnion hf hd (hint n).integrableOn).symm

/-- For an integrable density `f` on the cube and a bounded continuous test function `G`,
`∫ f · G ∘ T^n` converges to `(∫ f) (∫ G dP)`. -/
theorem tendsto_density (G : (ι → ℝ) →ᵇ ℝ) {f : (ι → ℝ) → ℝ} (hf : Integrable f (cubeVol ι)) :
    Tendsto (fun n => ∫ x, f x * G ((prodGreedy b)^[n] x) ∂(cubeVol ι)) atTop
      (𝓝 ((∫ x, f x ∂(cubeVol ι)) * ∫ x, G x ∂(parryPi b))) := by
  have hP := isProbabilityMeasure_parryPi hb
  have hm : ∀ n, Measurable fun x => G ((prodGreedy b)^[n] x) := fun n =>
    G.continuous.measurable.comp ((measurable_prodGreedy b).iterate n)
  have hbd : ∀ n x, ‖G ((prodGreedy b)^[n] x)‖ ≤ ‖G‖ := fun n x => G.norm_coe_le_norm _
  have hint : ∀ n (g : (ι → ℝ) → ℝ), Integrable g (cubeVol ι) →
      Integrable (fun x => g x * G ((prodGreedy b)^[n] x)) (cubeVol ι) := fun n g hg =>
    hg.mul_bdd (hm n).aestronglyMeasurable (ae_of_all _ (hbd n))
  have hI : |∫ x, G x ∂(parryPi b)| ≤ ‖G‖ := by
    have := norm_integral_le_of_norm_le_const (μ := parryPi b) (ae_of_all _ G.norm_coe_le_norm)
    simpa using this
  -- the difference is Lipschitz in `f`
  have hlip : ∀ n (g h : (ι → ℝ) → ℝ), Integrable g (cubeVol ι) → Integrable h (cubeVol ι) →
      |∫ x, g x * G ((prodGreedy b)^[n] x) ∂(cubeVol ι)
        - ∫ x, h x * G ((prodGreedy b)^[n] x) ∂(cubeVol ι)|
        ≤ ‖G‖ * ∫ x, ‖g x - h x‖ ∂(cubeVol ι) := by
    intro n g h hg hh
    rw [← integral_sub (hint n g hg) (hint n h hh), ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((hg.sub hh).norm.const_mul _) (ae_of_all _ fun x => ?_)
    rw [← sub_mul, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hbd n x) (norm_nonneg _)
  refine Integrable.induction (P := fun f => Tendsto
    (fun n => ∫ x, f x * G ((prodGreedy b)^[n] x) ∂(cubeVol ι)) atTop
      (𝓝 ((∫ x, f x ∂(cubeVol ι)) * ∫ x, G x ∂(parryPi b)))) ?_ ?_ ?_ ?_ hf
  · intro c s hs _
    have h := (tendsto_set hb G hs).const_mul c
    have h2 : (∫ x, s.indicator (fun _ => c) x ∂(cubeVol ι)) * ∫ x, G x ∂(parryPi b)
        = c * ((cubeVol ι).real s * ∫ x, G x ∂(parryPi b)) := by
      rw [integral_indicator_const _ hs, smul_eq_mul]; ring
    rw [h2]
    refine h.congr fun n => ?_
    rw [← integral_const_mul, ← integral_indicator hs]
    congr 1; ext x
    by_cases hx : x ∈ s <;> simp [hx]
  · intro f g _ hf hg h1 h2
    have h := h1.add h2
    rw [← add_mul, ← integral_add hf hg] at h
    refine h.congr fun n => ?_
    rw [← integral_add (hint n f hf) (hint n g hg)]
    simp only [Pi.add_apply, add_mul]
  · refine isClosed_of_closure_subset fun f hf => ?_
    simp only [Set.mem_ofPred_eq]
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.1 hf (ε / (3 * (‖G‖ + 1))) (by positivity)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hg (ε / 3) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have hfi := L1.integrable_coeFn f
    have hgi := L1.integrable_coeFn g
    have hd : ∫ x, ‖f x - g x‖ ∂(cubeVol ι) = dist f g := by
      rw [dist_eq_norm, L1.norm_eq_integral_norm]
      refine integral_congr_ae ((Lp.coeFn_sub f g).mono fun x hx => ?_)
      simp only [hx, Pi.sub_apply]
    have h0 : ‖G‖ * dist f g ≤ ε / 3 := by
      have h1 : ‖G‖ * dist f g ≤ (‖G‖ + 1) * (ε / (3 * (‖G‖ + 1))) := by gcongr; linarith
      refine h1.trans (le_of_eq ?_)
      have : ‖G‖ + 1 ≠ 0 := by positivity
      field_simp
    have h1 := hlip n f g hfi hgi
    rw [hd] at h1
    have h2 : |(∫ x, g x ∂(cubeVol ι)) * ∫ x, G x ∂(parryPi b)
        - (∫ x, f x ∂(cubeVol ι)) * ∫ x, G x ∂(parryPi b)| ≤ ‖G‖ * dist f g := by
      rw [← sub_mul, ← integral_sub hgi hfi, abs_mul, mul_comm]
      gcongr
      rw [← hd, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      simp only [norm_sub_rev]
    have h3 := hN n hn
    refine lt_of_le_of_lt (dist_triangle4 _ (∫ x, g x * G ((prodGreedy b)^[n] x) ∂(cubeVol ι))
      ((∫ x, g x ∂(cubeVol ι)) * ∫ x, G x ∂(parryPi b)) _) ?_
    rw [Real.dist_eq, Real.dist_eq _ ((∫ x, f x ∂(cubeVol ι)) * _)]
    linarith
  · intro f g hfg hf h
    rw [← integral_congr_ae hfg]
    refine h.congr fun n => ?_
    exact integral_congr_ae (hfg.mono fun x hx => by simp only [hx])

omit hb in
/-- Finite products preserve absolute continuity in the form needed here. -/
lemma pi_absolutelyContinuous {μ ν : ι → Measure ℝ} [∀ i, SigmaFinite (μ i)] (k : ι → ℝ≥0∞)
    (hk : ∀ i, k i ≠ 0) (h : ∀ i, k i • μ i ≤ ν i) : Measure.pi μ ≪ Measure.pi ν := by
  have h1 : ((∏ i, k i) • Measure.pi μ).toOuterMeasure
      ≤ OuterMeasure.pi fun i => (ν i).toOuterMeasure := by
    refine OuterMeasure.le_pi.2 fun s _ => ?_
    simp only [Measure.coe_toOuterMeasure, Measure.smul_apply, Measure.pi_pi, smul_eq_mul]
    rw [← prod_mul_distrib]
    exact Finset.prod_le_prod fun i _ => by simpa using h i (s i)
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
  have h2 := h1 s
  rw [Measure.pi, toMeasure_apply _ _ hs] at h0
  rw [h0] at h2
  simp only [Measure.coe_toOuterMeasure, Measure.smul_apply, smul_eq_mul, nonpos_iff_eq_zero,
    mul_eq_zero] at h2
  exact h2.resolve_left (prod_ne_zero_iff.2 fun i _ => hk i)

lemma parryPi_absolutelyContinuous : parryPi b ≪ cubeVol ι := by
  have hP := fun i => isProbabilityMeasure_parry (hb i)
  refine pi_absolutelyContinuous (fun i => (ENNReal.ofReal (b i / (b i - 1)))⁻¹) (fun i => by simp)
    fun i => ?_
  have h1 : 0 < b i / (b i - 1) := div_pos (by linarith [hb i]) (by linarith [hb i])
  have h2 : parry (b i) ≤ ENNReal.ofReal (b i / (b i - 1)) • unitVol := by
    rw [parry, ← withDensity_const]
    refine withDensity_mono (ae_of_all _ fun x => ENNReal.ofReal_le_ofReal ?_)
    rw [integral_parryDensity (hb i)]
    exact (div_le_self (parryDensity_nonneg (hb i) x) (one_le_mass (hb i))).trans
      (parryDensity_le (hb i) x)
  intro s
  have h3 := h2 s
  simp only [Measure.smul_apply, smul_eq_mul] at h3 ⊢
  rw [ENNReal.inv_mul_le_iff (by simpa using h1) ENNReal.ofReal_ne_top]
  exact h3

lemma absolutelyContinuous_parryPi : cubeVol ι ≪ parryPi b := by
  refine pi_absolutelyContinuous (fun i => ENNReal.ofReal (1 / mass (b i)))
    (fun i => by simpa using lt_of_lt_of_le one_pos (one_le_mass (hb i))) fun i => ?_
  have hm := one_le_mass (hb i)
  rw [parry, ← withDensity_const]
  refine withDensity_mono ?_
  have : ∀ᵐ x ∂unitVol, x ≠ 1 :=
    (measure_eq_zero_iff_ae_notMem.1 (by simp [unitVol] : unitVol {1} = 0)).mono
      fun x hx => by simpa using hx
  filter_upwards [this, ae_restrict_mem measurableSet_Icc] with x hx1 hx
  rw [integral_parryDensity (hb i)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := one_le_parryDensity (hb i) ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩
  gcongr

/-- An invariant probability on the unit cube that is absolutely continuous with respect to
Lebesgue measure is the product of the Rényi–Parry probabilities. -/
theorem eq_parryPi {ν : Measure (ι → ℝ)} [IsProbabilityMeasure ν] (hac : ν ≪ cubeVol ι)
    (hinv : ν.map (prodGreedy b) = ν) : ν = parryPi b := by
  have hP := isProbabilityMeasure_parryPi hb
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun G => ?_
  have h1 := tendsto_density hb G (f := fun x => (ν.rnDeriv (cubeVol ι) x).toReal)
    Measure.integrable_toReal_rnDeriv
  have h2 : ∫ x, (ν.rnDeriv (cubeVol ι) x).toReal ∂(cubeVol ι) = 1 := by
    rw [Measure.integral_toReal_rnDeriv hac]; simp
  rw [h2, one_mul] at h1
  have h3 : ∀ n, ∫ x, (ν.rnDeriv (cubeVol ι) x).toReal * G ((prodGreedy b)^[n] x) ∂(cubeVol ι)
      = ∫ x, G x ∂ν := by
    intro n
    have h4 := integral_rnDeriv_smul (f := fun x => G ((prodGreedy b)^[n] x)) hac
    simp only [smul_eq_mul] at h4
    have hmp : MeasurePreserving (prodGreedy b) ν ν := ⟨measurable_prodGreedy b, hinv⟩
    rw [h4, ← integral_map ((measurable_prodGreedy b).iterate n).aemeasurable
      G.continuous.aestronglyMeasurable, (hmp.iterate n).map_eq]
  simp only [h3] at h1
  exact tendsto_nhds_unique tendsto_const_nhds h1

/-- The product of the greedy maps is mixing for the product of the Rényi–Parry probabilities. -/
theorem mixing_prodGreedy {A B : Set (ι → ℝ)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun n => (parryPi b).real (A ∩ (prodGreedy b)^[n] ⁻¹' B)) atTop
      (𝓝 ((parryPi b).real A * (parryPi b).real B)) := by
  have hP := isProbabilityMeasure_parryPi hb
  have hac := parryPi_absolutelyContinuous hb
  have hTm := fun n => (measurable_prodGreedy b).iterate n
  -- continuous test functions
  have hcont : ∀ G : (ι → ℝ) →ᵇ ℝ, Tendsto
      (fun n => ∫ x in A, G ((prodGreedy b)^[n] x) ∂(parryPi b)) atTop
      (𝓝 ((parryPi b).real A * ∫ x, G x ∂(parryPi b))) := by
    intro G
    have hi : Integrable (fun x => ((parryPi b).rnDeriv (cubeVol ι) x).toReal) (cubeVol ι) :=
      Measure.integrable_toReal_rnDeriv
    have h1 := tendsto_density hb G (hi.indicator hA)
    have h2 : ∀ f : (ι → ℝ) → ℝ, ∫ x, A.indicator
        (fun x => ((parryPi b).rnDeriv (cubeVol ι) x).toReal) x * f x ∂(cubeVol ι)
        = ∫ x in A, f x ∂(parryPi b) := by
      intro f
      rw [← integral_indicator hA, ← integral_rnDeriv_smul hac]
      congr 1; ext x
      by_cases hx : x ∈ A <;> simp [hx]
    have h3 := h2 fun _ => 1
    simp only [mul_one, integral_const, smul_eq_mul, measureReal_restrict_apply_univ] at h3
    rw [h3] at h1
    exact h1.congr fun n => h2 _
  have hexp : ∀ n, (parryPi b).real (A ∩ (prodGreedy b)^[n] ⁻¹' B)
      = ∫ x in A, B.indicator (1 : (ι → ℝ) → ℝ) ((prodGreedy b)^[n] x) ∂(parryPi b) := by
    intro n
    have : (fun x => B.indicator (1 : (ι → ℝ) → ℝ) ((prodGreedy b)^[n] x))
        = ((prodGreedy b)^[n] ⁻¹' B).indicator 1 := rfl
    rw [this, integral_indicator_one (hTm n hB), measureReal_restrict_apply (hTm n hB),
      Set.inter_comm]
  have hBi : Integrable (B.indicator (1 : (ι → ℝ) → ℝ)) (parryPi b) :=
    (integrable_const (1 : ℝ)).indicator hB
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨G, hG, hGi⟩ := hBi.exists_boundedContinuous_integral_sub_le (ε := ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hcont G) (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hmp := (measurePreserving_prodGreedy hb).iterate n
  have h1 : |(parryPi b).real (A ∩ (prodGreedy b)^[n] ⁻¹' B)
      - ∫ x in A, G ((prodGreedy b)^[n] x) ∂(parryPi b)| ≤ ε / 3 := by
    have i1 : Integrable (fun x => B.indicator (1 : (ι → ℝ) → ℝ) ((prodGreedy b)^[n] x))
      (parryPi b) := hmp.integrable_comp_of_integrable hBi
    have i2 : Integrable (fun x => G ((prodGreedy b)^[n] x)) (parryPi b) :=
      hmp.integrable_comp_of_integrable hGi
    rw [hexp, ← integral_sub i1.integrableOn i2.integrableOn, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (setIntegral_le_integral (i1.sub i2).norm (ae_of_all _ fun x => norm_nonneg _)).trans ?_
    have h4 := integral_map (μ := parryPi b) (hTm n).aemeasurable
      (f := fun y => ‖B.indicator (1 : (ι → ℝ) → ℝ) y - G y‖)
      ((measurable_one.indicator hB).sub G.continuous.measurable).norm.aestronglyMeasurable
    rw [hmp.map_eq] at h4
    exact h4 ▸ hG
  have h2 : |(parryPi b).real A * ∫ x, G x ∂(parryPi b) - (parryPi b).real A * (parryPi b).real B|
      ≤ ε / 3 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg measureReal_nonneg, ← integral_indicator_one hB,
      ← integral_sub hGi hBi, ← Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) measureReal_le_one).trans ?_
    refine (norm_integral_le_integral_norm _).trans ?_
    simpa only [norm_sub_rev] using hG
  have h3 := hN n hn
  rw [Real.dist_eq] at h3 ⊢
  rw [abs_lt] at h3 ⊢
  rw [abs_le] at h1 h2
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- The product of the greedy maps is ergodic for the product of the Rényi–Parry
probabilities. -/
theorem ergodic_prodGreedy : Ergodic (prodGreedy b) (parryPi b) := by
  have hP := isProbabilityMeasure_parryPi hb
  have hmp := measurePreserving_prodGreedy hb
  refine { toMeasurePreserving := hmp, aeconst_set := fun s hs hinv => ?_ }
  obtain ⟨t, -, ht, hts⟩ := hs.exists_measurable_superset_ae_eq
  have h1 : ∀ n, (prodGreedy b)^[n] ⁻¹' t =ᵐ[parryPi b] t := fun n =>
    ((hmp.iterate n).quasiMeasurePreserving.preimage_ae_eq hts).trans
      ((hmp.quasiMeasurePreserving.preimage_iterate_ae_eq n hinv).trans hts.symm)
  have h2 := mixing_prodGreedy hb ht ht
  have h3 : ∀ n, (parryPi b).real (t ∩ (prodGreedy b)^[n] ⁻¹' t) = (parryPi b).real t := fun n =>
    measureReal_congr ((Filter.EventuallyEqSet.inter (ae_eq_refl t) (h1 n)).trans
      (by rw [Set.inter_self]))
  simp only [h3] at h2
  have h4 := tendsto_nhds_unique tendsto_const_nhds h2
  have h5 : (parryPi b).real t = 0 ∨ (parryPi b).real t = 1 := by
    have : (parryPi b).real t * ((parryPi b).real t - 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  rw [eventuallyEmptyOrUniv_iff']
  rcases h5 with h | h
  · left
    exact hts.symm.trans (ae_eq_empty.2 ((measureReal_eq_zero_iff).1 h))
  · right
    refine hts.symm.trans (ae_eq_univ.2 ?_)
    rw [prob_compl_eq_zero_iff ht, ← ENNReal.toReal_eq_one_iff]
    exact h

end PisotRajchmanNormality
