import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.Star.Unitary

/-!
# The orthogonal group and the uniform probability on a sphere

For a finite-dimensional real inner product space `E` we use the compact group `O E` of linear
isometries with its Haar probability `haar E`. The uniform probability `sph E` on the unit sphere,
as a measure on `E`, is the law of the image of a fixed unit vector.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace BukhZeroSumSphere

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The orthogonal group of `E`. -/
abbrev O := unitary (E →L[ℝ] E)

instance : ContinuousStar (E →L[ℝ] E) :=
  ⟨(ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := E)).continuous⟩

variable {E}

/-- The action of an isometry on a vector. -/
def act (g : O E) (x : E) : E := (g : E →L[ℝ] E) x

theorem norm_act (g : O E) (x : E) : ‖act g x‖ = ‖x‖ := Unitary.norm_map g x

theorem inner_act (g : O E) (x y : E) : ⟪act g x, act g y⟫ = ⟪x, y⟫ := Unitary.inner_map_map g x y

@[simp] theorem act_add (g : O E) (x y : E) : act g (x + y) = act g x + act g y := map_add _ _ _
@[simp] theorem act_sub (g : O E) (x y : E) : act g (x - y) = act g x - act g y := map_sub _ _ _
@[simp] theorem act_neg (g : O E) (x : E) : act g (-x) = -act g x := map_neg _ _
@[simp] theorem act_smul (g : O E) (c : ℝ) (x : E) : act g (c • x) = c • act g x := map_smul _ _ _
@[simp] theorem act_mul (g k : O E) (x : E) : act (g * k) x = act g (act k x) := rfl

theorem continuous_act : Continuous fun y : O E × E => act y.1 y.2 :=
  (continuous_subtype_val.comp continuous_fst).clm_apply continuous_snd

theorem continuous_act_left (x : E) : Continuous fun g : O E => act g x :=
  continuous_act.comp (continuous_id.prodMk continuous_const)

theorem continuous_act_right (g : O E) : Continuous (act g) :=
  continuous_act.comp (continuous_const.prodMk continuous_id)

/-- A linear isometry as an element of the group. -/
def ofIso (φ : E ≃ₗᵢ[ℝ] E) : O E := Unitary.linearIsometryEquiv.symm φ

@[simp] theorem act_ofIso (φ : E ≃ₗᵢ[ℝ] E) (x : E) : act (ofIso φ) x = φ x := rfl

theorem exists_act_eq {p p' : E} (h : ‖p‖ = ‖p'‖) : ∃ k : O E, act k p = p' ∧
    ∀ x, ⟪p, x⟫ = ⟪p', x⟫ → act k x = x := by
  refine ⟨ofIso (Submodule.reflection (ℝ ∙ (p - p'))ᗮ), ?_, fun x hx => ?_⟩
  · rw [act_ofIso]; exact Submodule.reflection_sub h
  · rw [act_ofIso]
    refine Submodule.reflection_mem_subspace_eq_self ?_
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left, hx, sub_self]

/-- Two pairs of vectors with the same Gram matrix differ by an isometry. -/
theorem exists_act_pair {p q p' q' : E} (hp : ‖p‖ = ‖p'‖) (hq : ‖q‖ = ‖q'‖)
    (h : ⟪p, q⟫ = ⟪p', q'⟫) : ∃ k : O E, act k p = p' ∧ act k q = q' := by
  obtain ⟨k, hk, -⟩ := exists_act_eq hp
  obtain ⟨l, hl, hl'⟩ := exists_act_eq (p := act k q) (p' := q') (by rw [norm_act, hq])
  refine ⟨l * k, ?_, hl⟩
  rw [act_mul, hk]
  refine hl' p' ?_
  rw [real_inner_comm, ← hk, inner_act, h, hk, real_inner_comm]

instance : CompactSpace (O E) := by
  have hproper : ProperSpace (E →L[ℝ] E) := FiniteDimensional.proper ℝ _
  refine isCompact_iff_compactSpace.mp
    (Metric.isCompact_of_isClosed_isBounded isClosed_unitary ?_)
  refine isBounded_iff_forall_norm_le.mpr ⟨1, fun g hg => ?_⟩
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]
    exact (norm_act ⟨g, hg⟩ x).le

instance : SecondCountableTopology (O E) :=
  have : FiniteDimensional ℝ (E →L[ℝ] E) := inferInstance
  have : ProperSpace (E →L[ℝ] E) := FiniteDimensional.proper ℝ _
  inferInstance

variable (E) in
/-- The Haar probability on the orthogonal group. -/
def haar : Measure (O E) := Measure.haarMeasure ⊤

instance : (haar E).IsHaarMeasure := by unfold haar; infer_instance

instance : IsProbabilityMeasure (haar E) := ⟨by
  have h := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (O E)))
  rwa [TopologicalSpace.PositiveCompacts.coe_top] at h⟩

instance : (haar E).IsMulRightInvariant := by
  refine ⟨fun k => ?_⟩
  have h1 : IsProbabilityMeasure (Measure.map (· * k) (haar E)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have h2 : (Measure.map (· * k) (haar E)).IsHaarMeasure := by infer_instance
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

theorem integral_right (k : O E) (φ : O E → ℝ) : ∫ g, φ (g * k) ∂haar E = ∫ g, φ g ∂haar E :=
  integral_mul_right_eq_self φ k

/-- The integral over a random isometry of a function of two vectors depends only on their
Gram matrix. -/
theorem integral_pair {p q p' q' : E} (hp : ‖p‖ = ‖p'‖) (hq : ‖q‖ = ‖q'‖)
    (h : ⟪p, q⟫ = ⟪p', q'⟫) (F : E → E → ℝ) :
    ∫ g, F (act g p) (act g q) ∂haar E = ∫ g, F (act g p') (act g q') ∂haar E := by
  obtain ⟨k, hk, hk'⟩ := exists_act_pair hp hq h
  rw [← integral_right k]
  simp [hk, hk']

section Measurable

variable [MeasurableSpace E] [BorelSpace E]

theorem measurable_act : Measurable fun y : O E × E => act y.1 y.2 := continuous_act.measurable

theorem measurable_act_left (x : E) : Measurable fun g : O E => act g x :=
  (continuous_act_left x).measurable

theorem measurable_act_right (g : O E) : Measurable (act g) := (continuous_act_right g).measurable

end Measurable

variable [Nontrivial E]

variable (E) in
/-- A fixed unit vector. -/
def pole : E := Classical.choose (exists_norm_eq E zero_le_one)

variable (E) in
omit [FiniteDimensional ℝ E] in
theorem norm_pole : ‖pole E‖ = 1 := Classical.choose_spec (exists_norm_eq E zero_le_one)

variable [MeasurableSpace E] [BorelSpace E]

variable (E) in
/-- The uniform probability on the unit sphere of `E`, as a measure on `E`. -/
def sph : Measure E := (haar E).map fun g => act g (pole E)

instance : IsProbabilityMeasure (sph E) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_act_left _).aemeasurable).mpr inferInstance

/-- The image of any fixed unit vector under a random isometry is uniform. -/
theorem mp_act {p : E} (hp : ‖p‖ = 1) : MeasurePreserving (fun g => act g p) (haar E) (sph E) := by
  refine ⟨measurable_act_left p, ?_⟩
  obtain ⟨k, hk, -⟩ := exists_act_eq (p := pole E) (p' := p) (by rw [norm_pole, hp])
  have h : (haar E).map (· * k) = haar E := map_mul_right_eq_self _ k
  conv_rhs => rw [sph, ← h]
  rw [Measure.map_map (measurable_act_left _) (by fun_prop)]
  congr 1
  funext g
  simp [hk]

/-- The uniform probability is invariant under isometries. -/
theorem mp_sph (k : O E) : MeasurePreserving (act k) (sph E) (sph E) := by
  refine ⟨measurable_act_right k, ?_⟩
  have h : (haar E).map (k * ·) = haar E := map_mul_left_eq_self _ k
  conv_rhs => rw [sph, ← h]
  rw [sph, Measure.map_map (measurable_act_right _) (measurable_act_left _),
    Measure.map_map (measurable_act_left _) (by fun_prop)]
  rfl

theorem ae_norm : ∀ᵐ x ∂sph E, ‖x‖ = 1 := by
  rw [sph, ae_map_iff (measurable_act_left _).aemeasurable
    (measurableSet_eq_fun measurable_norm measurable_const)]
  exact ae_of_all _ fun g => by rw [norm_act, norm_pole]

/-- The uniform probability is the only invariant probability on the unit sphere. -/
theorem sph_unique {μ : Measure E} [IsProbabilityMeasure μ] (h1 : ∀ᵐ x ∂μ, ‖x‖ = 1)
    (h : ∀ k : O E, μ.map (act k) = μ) : μ = sph E := by
  ext s hs
  have hind : Measurable (s.indicator (1 : E → ENNReal)) := measurable_one.indicator hs
  calc μ s = ∫⁻ k, μ.map (act k) s ∂haar E := by simp [h]
    _ = ∫⁻ k, ∫⁻ x, s.indicator 1 (act k x) ∂μ ∂haar E := by
        refine lintegral_congr fun k => ?_
        rw [← lintegral_indicator_one hs, lintegral_map hind (measurable_act_right k)]
    _ = ∫⁻ x, ∫⁻ k, s.indicator 1 (act k x) ∂haar E ∂μ :=
        lintegral_lintegral_swap (hind.comp measurable_act).aemeasurable
    _ = ∫⁻ x, sph E s ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [h1] with x hx
        rw [← lintegral_indicator_one hs, ← (mp_act hx).lintegral_comp hind]
    _ = sph E s := by simp

/-- It is enough to test invariance on reflections in hyperplanes. -/
theorem sph_unique_of_reflection {μ : Measure E} [IsProbabilityMeasure μ]
    (h1 : ∀ᵐ x ∂μ, ‖x‖ = 1)
    (h : ∀ v : E, μ.map (Submodule.reflection (ℝ ∙ v)ᗮ) = μ) : μ = sph E := by
  refine sph_unique h1 fun k => ?_
  obtain ⟨l, -, hl⟩ := (Unitary.linearIsometryEquiv k).reflections_generate_dim
  have h2 : ∀ l : List E, μ.map
      ((l.map fun v => Submodule.reflection (ℝ ∙ v)ᗮ).prod : E ≃ₗᵢ[ℝ] E) = μ := by
    intro l
    induction l with
    | nil => simp [LinearIsometryEquiv.coe_one]
    | cons v l ih =>
      rw [List.map_cons, List.prod_cons, LinearIsometryEquiv.coe_mul,
        ← Measure.map_map (LinearIsometryEquiv.continuous _).measurable
          (LinearIsometryEquiv.continuous _).measurable, ih, h]
  have h3 := h2 l
  rw [← hl] at h3
  exact h3

end BukhZeroSumSphere
