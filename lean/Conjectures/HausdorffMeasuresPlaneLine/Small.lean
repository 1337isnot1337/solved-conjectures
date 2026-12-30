import Mathlib.Probability.Kernel.Representation
import Mathlib.Dynamics.Ergodic.Action.OfMinimal
import Mathlib.Dynamics.Ergodic.Action.Regular
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Probability.ConditionalProbability

/-!
# Small sets

Let `T` be an infinite index type such that `T` null sets never cover the unit interval, while some
family of real numbers indexed by `T` is not null. A set is small if it is covered by `T` null
sets.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace HausdorffMeasuresPlaneLine

local notation "I" => unitInterval

/-- `T` null sets do not cover the unit interval. -/
def NoCover (T : Type) : Prop :=
  ∀ N : T → Set I, (∀ t, volume (N t) = 0) → ∃ x, ∀ t, x ∉ N t

/-- The family `a` meets every measurable set of positive measure. -/
def Meets {T X : Type*} [MeasurableSpace X] (μ : Measure X) (a : T → X) : Prop :=
  ∀ F, MeasurableSet F → μ F ≠ 0 → ∃ t, a t ∈ F

theorem NoCover.exists_mem {T : Type} (hT : NoCover T) {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {F : Set X}
    (hF : MeasurableSet F) (hF0 : μ F ≠ 0) (N : T → Set X) (hN : ∀ t, μ (N t) = 0) :
    ∃ x ∈ F, ∀ t, x ∉ N t := by
  have hp : IsProbabilityMeasure (ProbabilityTheory.cond μ F) :=
    ProbabilityTheory.cond_isProbabilityMeasure hF0
  have hne : Nonempty X := (nonempty_of_measure_ne_zero hF0).to_type
  obtain ⟨φ, hφ, hmap⟩ := MeasureTheory.Measure.exists_measurable_map_eq
    (ProbabilityTheory.cond μ F)
  have h1 : ∀ t, volume (φ ⁻¹' (N t ∪ Fᶜ)) = 0 := fun t => by
    refine Measure.preimage_null_of_map_null hφ.aemeasurable ?_
    rw [hmap]
    refine measure_union_null (ProbabilityTheory.cond_absolutelyContinuous (hN t)) ?_
    rw [ProbabilityTheory.cond_apply hF]; simp
  obtain ⟨x, hx⟩ := hT _ h1
  by_cases hTe : Nonempty T
  · obtain ⟨t⟩ := hTe
    exact ⟨φ x, by by_contra h; exact hx t (Or.inr h), fun t h => hx t (Or.inl h)⟩
  · obtain ⟨y, hy⟩ := nonempty_of_measure_ne_zero hF0
    exact ⟨y, hy, fun t => absurd ⟨t⟩ hTe⟩

theorem volume_eq_zero_of_periodic {A : Set ℝ} (hA : ∀ (n : ℤ) (x : ℝ), x + n ∈ A ↔ x ∈ A)
    (h : volume (A ∩ Ioc 0 1) = 0) : volume A = 0 := by
  refine measure_mono_null (t := ⋃ n : ℤ, (fun x : ℝ => x + n) ⁻¹' (A ∩ Ioc 0 1)) (fun x hx => ?_)
    (measure_iUnion_null fun n => by rw [measure_preimage_add_right]; exact h)
  refine mem_iUnion.2 ⟨-(⌈x⌉ - 1), (hA _ x).2 hx, ?_, ?_⟩
  · push_cast; linarith [Int.ceil_lt_add_one x]
  · push_cast; linarith [Int.le_ceil x]

/-- The rational translates of a set of positive measure fill the line up to a null set. -/
theorem volume_compl_translates {F : Set ℝ} (hF : MeasurableSet F) (h : volume F ≠ 0) :
    volume (⋃ q : ℚ, (fun x : ℝ => x + q) ⁻¹' F)ᶜ = 0 := by
  set E : Set ℝ := ⋃ q : ℚ, (fun x : ℝ => x + q) ⁻¹' F
  have hE : MeasurableSet E := MeasurableSet.iUnion fun q => (measurable_add_const _) hF
  have hinv : ∀ (q : ℚ) (x : ℝ), x + q ∈ E ↔ x ∈ E := by
    intro q x
    simp only [E, mem_iUnion, mem_preimage]
    constructor
    · rintro ⟨r, hr⟩; exact ⟨q + r, by push_cast; rwa [← add_assoc]⟩
    · rintro ⟨r, hr⟩
      refine ⟨r - q, ?_⟩
      push_cast
      rwa [show x + q + (r - q : ℝ) = x + r by ring]
  let r : UnitAddCircle → ℝ := fun y => (AddCircle.measurableEquivIoc 1 0 y : ℝ)
  have hr : Measurable r := measurable_subtype_coe.comp (AddCircle.measurableEquivIoc 1 0).measurable
  have hrc : ∀ y, (r y : UnitAddCircle) = y := fun y => (AddCircle.equivIoc 1 0).symm_apply_apply y
  have hE' : MeasurableSet (r ⁻¹' E) := hr hE
  have hmem : ∀ x : ℝ, (x : UnitAddCircle) ∈ r ⁻¹' E ↔ x ∈ E := by
    intro x
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 (hrc (x : UnitAddCircle)))
    have h1 : x = r x + (n : ℚ) := by
      rw [zsmul_eq_mul, mul_one] at hn
      push_cast; linarith
    rw [mem_preimage]
    conv_rhs => rw [h1, hinv]
  have hd : Dense {q : UnitAddCircle | (q +ᵥ ·) ⁻¹' (r ⁻¹' E) =ᵐ[volume] r ⁻¹' E} := by
    have h1 : DenseRange fun q : ℚ => ((q : ℝ) : UnitAddCircle) :=
      (QuotientAddGroup.mk_surjective.denseRange).comp Rat.denseRange_cast continuous_quotient_mk'
    refine h1.mono ?_
    rintro _ ⟨q, rfl⟩
    rw [mem_ofPred_eq]
    refine Filter.EventuallyEq.of_eq ?_
    ext y
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
    change ((q : ℝ) : UnitAddCircle) + (x : UnitAddCircle) ∈ r ⁻¹' E ↔ (x : UnitAddCircle) ∈ r ⁻¹' E
    rw [← AddCircle.coe_add, hmem, hmem, add_comm, hinv]
  have hmp := AddCircle.measurePreserving_mk 1 0
  rw [zero_add] at hmp
  have hpre : (fun x : ℝ => (x : UnitAddCircle)) ⁻¹' (r ⁻¹' E) = E := by ext x; exact hmem x
  have hzero : ∀ A : Set UnitAddCircle, MeasurableSet A → volume A = 0 →
      volume ((fun x : ℝ => (x : UnitAddCircle)) ⁻¹' A ∩ Ioc 0 1) = 0 := fun A hA h => by
    rw [← Measure.restrict_apply (hmp.measurable hA), hmp.measure_preimage hA.nullMeasurableSet, h]
  have hEn : volume E ≠ 0 := fun h0 => h (measure_mono_null (fun x hx =>
    mem_iUnion.2 ⟨0, by simpa using hx⟩) h0)
  have hper : ∀ (n : ℤ) (x : ℝ), x + n ∈ E ↔ x ∈ E := fun n x => by
    have := hinv n x
    push_cast at this
    exact this
  rcases eventuallyEmptyOrUniv_iff'.1
    (aeconst_of_dense_setOfPred_preimage_vadd_ae (M := UnitAddCircle) hE'.nullMeasurableSet hd)
    with h1 | h1
  · refine absurd (volume_eq_zero_of_periodic hper ?_) hEn
    have := hzero _ hE' (by rw [measure_congr h1, measure_empty])
    rwa [hpre] at this
  · refine volume_eq_zero_of_periodic (fun n x => not_congr (hper n x)) ?_
    have := hzero _ hE'.compl (by rw [measure_congr h1.compl, compl_univ, measure_empty])
    rwa [preimage_compl, hpre] at this

theorem Meets.reindex {T T' X : Type*} [MeasurableSpace X] {μ : Measure X} {a : T → X}
    (h : Meets μ a) (e : T' → T) (he : Function.Surjective e) : Meets μ (a ∘ e) := fun F hF hF0 => by
  obtain ⟨t, ht⟩ := h F hF hF0
  obtain ⟨t', rfl⟩ := he t
  exact ⟨t', ht⟩

/-- A measurable set that contains no typical member of the family is null. -/
theorem Meets.null {T X : Type*} [MeasurableSpace X] {μ : Measure X} {a : T → X} (ha : Meets μ a)
    {A B : Set X} (hB : MeasurableSet B) (hA : NullMeasurableSet A (μ.restrict B)) {P : X → Prop}
    (hP : ∀ᵐ x ∂μ.restrict B, P x) (h : ∀ t, a t ∈ B → P (a t) → a t ∉ A) : μ.restrict B A = 0 := by
  obtain ⟨F, hFA, hF, hFe⟩ := hA.exists_measurable_subset_ae_eq
  obtain ⟨Q, hPQ, hQ, hQ0⟩ := exists_measurable_superset_of_null (ae_iff.1 hP)
  by_contra hne
  rw [← measure_congr hFe, ← measure_sdiff_null hQ0,
    Measure.restrict_apply (hF.diff hQ)] at hne
  obtain ⟨t, ht⟩ := ha _ ((hF.diff hQ).inter hB) hne
  refine h t ht.2 ?_ (hFA ht.1.1)
  by_contra hc
  exact ht.1.2 (hPQ hc)

/-- If a family of real numbers is not null, there is a family with the same index type that meets
every set of positive measure. -/
theorem exists_meets {T : Type} [Infinite T] {a₀ : T → ℝ} (h : volume (range a₀) ≠ 0) :
    ∃ a : T → ℝ, Meets volume a := by
  obtain ⟨e⟩ : Nonempty (T ≃ T × ℚ) := by
    refine Cardinal.eq.1 ?_
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_eq_aleph0 ℚ,
      Cardinal.mul_aleph0_eq (Cardinal.aleph0_le_mk T)]
  refine ⟨(fun p : T × ℚ => a₀ p.1 + p.2) ∘ e, Meets.reindex (fun F hF hF0 => ?_) e e.surjective⟩
  have h1 := volume_compl_translates hF hF0
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ : ∃ x ∈ range a₀, x ∈ ⋃ q : ℚ, (fun x : ℝ => x + q) ⁻¹' F := by
    by_contra hc
    push Not at hc
    exact h (measure_mono_null hc h1)
  obtain ⟨q, hq⟩ := mem_iUnion.1 ht
  exact ⟨(t, q), hq⟩

/-- Every standard Borel probability space has a family that meets all sets of positive measure. -/
theorem Meets.exists_of_real {T : Type} {a : T → ℝ} (ha : Meets volume a) {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    ∃ z : T → X, Meets μ z := by
  classical
  have hne : Nonempty X := (nonempty_of_measure_ne_zero (IsProbabilityMeasure.ne_zero μ |> fun h =>
    (Measure.measure_univ_ne_zero.2 h))).to_type
  obtain ⟨φ, hφ, hmap⟩ := MeasureTheory.Measure.exists_measurable_map_eq μ
  refine ⟨fun t => if h : a t ∈ Icc (0 : ℝ) 1 then φ ⟨a t, h⟩ else φ 0, fun F hF hF0 => ?_⟩
  have h1 : volume ((↑) '' (φ ⁻¹' F) : Set ℝ) ≠ 0 := by
    rw [← hmap, Measure.map_apply hφ hF, Measure.Subtype.volume_def,
      Measure.comap_apply _ Subtype.val_injective
        (fun s hs => measurableSet_Icc.subtype_image hs) _ (hφ hF)] at hF0
    exact hF0
  obtain ⟨t, x, hx, hxt⟩ := ha _ (measurableSet_Icc.subtype_image (hφ hF)) h1
  refine ⟨t, ?_⟩
  have h2 : a t ∈ Icc (0 : ℝ) 1 := hxt ▸ x.2
  simp only [h2, dite_true]
  have h3 : (⟨a t, h2⟩ : I) = x := Subtype.ext hxt.symm
  rw [h3]; exact hx

/-- A family that meets all sets of positive measure can be translated away from a small set. -/
theorem Meets.exists_translate {T : Type} (e : T ≃ T × T) (hT : NoCover T) {a : T → ℝ}
    (ha : Meets volume a) (N : T → Set ℝ) (hN : ∀ t, volume (N t) = 0) :
    ∃ v : T → ℝ, Meets volume v ∧ ∀ s t, v s ∉ N t := by
  obtain ⟨θ, hθ⟩ := hT (fun t => (↑) ⁻¹' ((fun x : ℝ => x + a (e t).1) ⁻¹' N (e t).2)) fun t => by
    have h1 : MeasurePreserving ((↑) : I → ℝ) volume (volume.restrict (Icc 0 1)) :=
      measurePreserving_subtype_coe measurableSet_Icc
    refine h1.quasiMeasurePreserving.preimage_null (Measure.absolutelyContinuous_of_le
      Measure.restrict_le_self ?_)
    rw [measure_preimage_add_right]; exact hN _
  refine ⟨fun t => a t + θ, fun F hF hF0 => ?_, fun s t h => ?_⟩
  · exact ha ((fun x : ℝ => x + θ) ⁻¹' F) (measurable_add_const _ hF)
      (by rwa [measure_preimage_add_right])
  · refine hθ (e.symm (s, t)) ?_
    simp only [mem_preimage, Equiv.apply_symm_apply]
    rwa [add_comm]

end HausdorffMeasuresPlaneLine
