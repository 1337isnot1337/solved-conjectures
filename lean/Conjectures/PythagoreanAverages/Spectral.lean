import Conjectures.PythagoreanAverages.Ratios
import Conjectures.PlaneRigidity.OAI.Analysis.PlaneSpectrum.SpectralMeasure

/-!
# Pythagorean averages: spectral measures

Spectral measures of unitary representations of the positive rationals on the compact group of
completely multiplicative phases.  The construction (Gelfand duality and the Riesz
representation theorem) is reused from the plane-rigidity development.
-/

noncomputable section

namespace PythagoreanAverages

open Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
open OAI.EuclideanFiveColor OAI.EuclideanFiveColor.CommutingSpectral
  OAI.EuclideanFiveColor.BoundedMeasurable

instance : MeasurableSpace Phase := borel Phase
instance : BorelSpace Phase := ⟨rfl⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A unitary representation of the group of positive rationals. -/
abbrev Rep (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :=
  PosRat →* unitary (H →L[ℂ] H)

/-- The operator of a group element. -/
def Rep.op (U : Rep H) (g : PosRat) : H →L[ℂ] H := U g

variable (U : Rep H)

theorem op_one (f : H) : U.op 1 f = f := by simp [Rep.op]

theorem op_mul (g h : PosRat) (f : H) : U.op (g * h) f = U.op g (U.op h f) := by
  simp [Rep.op]

theorem op_comm (g h : PosRat) (f : H) : U.op g (U.op h f) = U.op h (U.op g f) := by
  rw [← op_mul, mul_comm, op_mul]

theorem inner_op (g : PosRat) (u v : H) : ⟪U.op g u, U.op g v⟫_ℂ = ⟪u, v⟫_ℂ := by
  have h : (star (U g : H →L[ℂ] H)) * (U g : H →L[ℂ] H) = 1 := (U g).2.1
  rw [Rep.op, ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
  have := congrArg (fun T : H →L[ℂ] H => T v) h
  simp only [mul_apply_eq_comp, one_apply_eq_self] at this
  rw [this]

theorem norm_op (g : PosRat) (u : H) : ‖U.op g u‖ = ‖u‖ := by
  have h := inner_op U g u u
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h1 : ‖U.op g u‖ ^ 2 = ‖u‖ ^ 2 := by exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1

theorem measurable_eval (g : PosRat) : Measurable fun ξ : Phase => (ξ g : ℂ) :=
  (evaluation (G := PosRat) g).continuous.measurable

theorem norm_phase (ξ : Phase) (g : PosRat) : ‖(ξ g : ℂ)‖ = 1 := Circle.norm_coe _

/-- `ν` is a spectral measure of `f`: a finite measure on the phases whose Fourier coefficients
are the correlations of `f`. -/
structure IsSpec (f : H) (ν : Measure Phase) : Prop where
  finite : IsFiniteMeasure ν
  coeff : ∀ g : PosRat, ∫ ξ, (ξ g : ℂ) ∂ν = ⟪f, U.op g f⟫_ℂ

/-- The regular spectral measure of a vector. -/
def specMeasure (f : H) : Measure Phase := VectorMeasure.measure (calculus U) f

instance (f : H) : IsFiniteMeasure (specMeasure U f) := by
  unfold specMeasure; infer_instance

instance (f : H) : (specMeasure U f).Regular := by
  unfold specMeasure; infer_instance

theorem isSpec_specMeasure (f : H) : IsSpec U f (specMeasure U f) := by
  refine ⟨inferInstance, fun g => ?_⟩
  have h := VectorMeasure.integral_complex (calculus U) f (evaluation g)
  rw [calculus_evaluation] at h
  exact h

/-- The regular spectral measure is unique. -/
theorem IsSpec.eq_specMeasure {f : H} {ν : Measure Phase} (h : IsSpec U f ν) [ν.Regular] :
    ν = specMeasure U f := by
  have := h.finite
  exact measure_eq_of_fourier _ _ fun g =>
    (h.coeff g).trans ((isSpec_specMeasure U f).coeff g).symm

variable {U}

theorem integrable_of_bound {ν : Measure Phase} [IsFiniteMeasure ν] {F : Phase → ℂ}
    (hF : Measurable F) (C : ℝ) (h : ∀ ξ, ‖F ξ‖ ≤ C) : Integrable F ν :=
  Integrable.of_bound hF.aestronglyMeasurable C (.of_forall h)

/-- The inner product of two translates in spectral terms. -/
theorem IsSpec.inner_eq {f : H} {ν : Measure Phase} (h : IsSpec U f ν) (g k : PosRat) :
    ⟪U.op g f, U.op k f⟫_ℂ = ∫ ξ, conj (ξ g : ℂ) * (ξ k : ℂ) ∂ν := by
  have e : U.op k f = U.op g (U.op (g⁻¹ * k) f) := by rw [← op_mul]; simp
  rw [e, inner_op, ← h.coeff]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  simp only [map_mul, map_inv, Circle.coe_mul, Circle.coe_inv_eq_conj]

/-- The norm of a finite combination of translates in spectral terms. -/
theorem IsSpec.norm_sum_sq {f : H} {ν : Measure Phase} (h : IsSpec U f ν) {ι : Type*}
    (s : Finset ι) (c : ι → ℂ) (g : ι → PosRat) :
    ‖∑ i ∈ s, c i • U.op (g i) f‖ ^ 2 = ∫ ξ, ‖∑ i ∈ s, c i * (ξ (g i) : ℂ)‖ ^ 2 ∂ν := by
  have := h.finite
  have hint : ∀ i j, Integrable (fun ξ : Phase => (conj (c i) * c j) *
      (conj (ξ (g i) : ℂ) * (ξ (g j) : ℂ))) ν := fun i j =>
    (integrable_of_bound ((Complex.continuous_conj.measurable.comp (measurable_eval (g i))).mul
      (measurable_eval (g j))) 1 fun ξ => by simp).const_mul _
  have h1 : (⟪∑ i ∈ s, c i • U.op (g i) f, ∑ i ∈ s, c i • U.op (g i) f⟫_ℂ) =
      ∫ ξ, ((‖∑ i ∈ s, c i * (ξ (g i) : ℂ)‖ ^ 2 : ℝ) : ℂ) ∂ν := by
    have h2 : ∀ ξ : Phase, ((‖∑ i ∈ s, c i * (ξ (g i) : ℂ)‖ ^ 2 : ℝ) : ℂ) =
        ∑ i ∈ s, ∑ j ∈ s, (conj (c i) * c j) * (conj (ξ (g i) : ℂ) * (ξ (g j) : ℂ)) := by
      intro ξ
      rw [Complex.ofReal_pow, ← Complex.conj_mul', map_sum, sum_mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [map_mul]; ring
    simp only [h2]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j, sum_inner]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hint i j, inner_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [inner_smul_left, inner_smul_right, h.inner_eq, integral_const_mul]
    ring
  rw [inner_self_eq_norm_sq_to_K, integral_complex_ofReal] at h1
  have h3 := congrArg Complex.re h1
  rw [Complex.ofReal_re] at h3
  rw [← h3, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]

theorem IsSpec.norm_sq {f : H} {ν : Measure Phase} (h : IsSpec U f ν) :
    ‖f‖ ^ 2 = ν.real Set.univ := by
  have h1 := h.norm_sum_sq (univ : Finset Unit) (fun _ => 1) fun _ => 1
  simpa [op_one, norm_phase] using h1

theorem IsSpec.norm_sub_sq {f : H} {ν : Measure Phase} (h : IsSpec U f ν) (g k : PosRat) :
    ‖U.op g f - U.op k f‖ ^ 2 = ∫ ξ, ‖(ξ g : ℂ) - ξ k‖ ^ 2 ∂ν := by
  have h1 := h.norm_sum_sq (univ : Finset Bool) (fun b => if b then 1 else -1)
    fun b => if b then g else k
  simpa [sub_eq_add_neg] using h1

/-- The indicator of a Borel set of phases as a bounded measurable function. -/
def indF {C : Set Phase} (hC : MeasurableSet C) : Func Phase :=
  ⟨C.indicator fun _ => 1, measurable_const.indicator hC, 1, fun ξ => by
    by_cases h : ξ ∈ C <;> simp [h]⟩

variable (U) in
/-- The component of a vector with spectrum in a Borel set. -/
def proj (f : H) {C : Set Phase} (hC : MeasurableSet C) : H :=
  VectorMeasure.cyclicMap (calculus U) f (l2 (VectorMeasure.measure (calculus U) f) (indF hC))

theorem proj_add_compl (f : H) {C : Set Phase} (hC : MeasurableSet C) :
    proj U f hC + proj U f hC.compl = f := by
  unfold proj
  rw [← map_add, ← map_add]
  have h : indF hC + indF hC.compl = (1 : Func Phase) := by
    ext ξ; by_cases h : ξ ∈ C <;> simp [indF, h]
  rw [h]
  exact VectorMeasure.cyclicMap_one (calculus U) f

theorem op_proj (f : H) {C : Set Phase} (hC : MeasurableSet C) (g : PosRat) :
    U.op g (proj U f hC) = VectorMeasure.cyclicMap (calculus U) f
      (l2 (VectorMeasure.measure (calculus U) f) (VectorMeasure.boundedCM (evaluation g) * indF hC)) := by
  have h := VectorMeasure.cyclicMap_mul (calculus U) f (evaluation g)
    (l2 (VectorMeasure.measure (calculus U) f) (indF hC))
  rw [calculus_evaluation, mulLp_l2] at h
  exact h.symm

theorem inner_proj (f : H) {C D : Set Phase} (hC : MeasurableSet C) (hD : MeasurableSet D)
    (g : PosRat) : ⟪proj U f hD, U.op g (proj U f hC)⟫_ℂ =
      ∫ ξ in D ∩ C, (ξ g : ℂ) ∂specMeasure U f := by
  change _ = ∫ ξ in D ∩ C, (ξ g : ℂ) ∂VectorMeasure.measure (calculus U) f
  rw [op_proj, proj, VectorMeasure.cyclicMap_inner, L2.inner_def,
    ← integral_indicator (hD.inter hC)]
  refine integral_congr_ae ?_
  filter_upwards [l2_ae (VectorMeasure.measure (calculus U) f) (indF hD),
    l2_ae (VectorMeasure.measure (calculus U) f)
      (VectorMeasure.boundedCM (evaluation g) * indF hC)] with ξ h1 h2
  rw [h1, h2]
  have h3 : evaluation g ξ = (ξ g : ℂ) := rfl
  by_cases hc : ξ ∈ C <;> by_cases hd : ξ ∈ D <;> simp [indF, hc, hd, h3]

/-- The spectral measure of a component is the restriction of the spectral measure. -/
theorem isSpec_proj (f : H) {C : Set Phase} (hC : MeasurableSet C) :
    IsSpec U (proj U f hC) ((specMeasure U f).restrict C) := by
  refine ⟨inferInstance, fun g => ?_⟩
  rw [inner_proj, Set.inter_self]

theorem specMeasure_proj (f : H) {C : Set Phase} (hC : MeasurableSet C) :
    specMeasure U (proj U f hC) = (specMeasure U f).restrict C := by
  have : ((specMeasure U f).restrict C).Regular :=
    Measure.Regular.restrict_of_measure_ne_top (measure_ne_top _ _)
  exact ((isSpec_proj f hC).eq_specMeasure U).symm

/-- Components contract differences of translates. -/
theorem norm_sub_proj_le (f : H) {C : Set Phase} (hC : MeasurableSet C) (g k : PosRat) :
    ‖U.op g (proj U f hC) - U.op k (proj U f hC)‖ ≤ ‖U.op g f - U.op k f‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [(isSpec_proj f hC).norm_sub_sq, (isSpec_specMeasure U f).norm_sub_sq]
  refine setIntegral_le_integral ?_ (.of_forall fun ξ => by positivity)
  refine Integrable.of_bound (C := 4)
    (((measurable_eval g).sub (measurable_eval k)).norm.pow_const 2).aestronglyMeasurable
    (.of_forall fun ξ => ?_)
  have h1 : ‖(ξ g : ℂ) - ξ k‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_phase, norm_phase]; norm_num
  rw [Real.norm_of_nonneg (by positivity)]
  nlinarith [norm_nonneg ((ξ g : ℂ) - ξ k)]

theorem norm_proj_sq (f : H) {C : Set Phase} (hC : MeasurableSet C) :
    ‖proj U f hC‖ ^ 2 = (specMeasure U f).real C := by
  rw [(isSpec_proj f hC).norm_sq]; simp [Measure.real]

end PythagoreanAverages

end
