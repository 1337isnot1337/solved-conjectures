import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Martingale.Convergence

/-!
# Lower densities, sets determined by coordinates, and averages over coordinates

Definitions and general lemmas for the proof that every product of probability spaces has a
lifting that respects coordinates.

* `DeterminedBy J E`: the set `E` of a product is determined by the coordinates in `J`.
* `IsLowerDensity P φ`: `φ` is a lower density for (the completion of) `P`.
* `mix A x y`: the point that agrees with `x` on `A` and with `y` off `A`.
* `avg μ A E x`: the measure of all `y` with `mix A x y ∈ E`.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace LiftingsRespectCoordinates

universe u v w

variable {ι : Type u} {X : ι → Type v}

/-- A set `E` in a product is determined by the coordinates in `J`. -/
def DeterminedBy (J : Set ι) (E : Set (∀ i, X i)) : Prop :=
  ∀ ⦃x⦄, x ∈ E → ∀ x' : ∀ i, X i, (∀ i ∈ J, x i = x' i) → x' ∈ E

/-- A lower density for the completion of the measure `P`. The sets in the domain of the
completion are the null-measurable sets, and `=ᵐ[P]` is equality up to a null set. The values are
null-measurable by the last condition, see `IsLowerDensity.nullMeasurableSet`. -/
structure IsLowerDensity {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (φ : Set Ω → Set Ω) : Prop where
  empty : φ ∅ = ∅
  univ : φ univ = univ
  inter : ∀ E F, NullMeasurableSet E P → NullMeasurableSet F P → φ (E ∩ F) = φ E ∩ φ F
  congr : ∀ E F, NullMeasurableSet E P → NullMeasurableSet F P → E =ᵐ[P] F → φ E = φ F
  ae_eq : ∀ E, NullMeasurableSet E P → φ E =ᵐ[P] E

namespace IsLowerDensity

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {φ : Set Ω → Set Ω}

lemma nullMeasurableSet (h : IsLowerDensity P φ) {E : Set Ω} (hE : NullMeasurableSet E P) :
    NullMeasurableSet (φ E) P := hE.congr (h.ae_eq E hE).symm

lemma eq_empty (h : IsLowerDensity P φ) {E : Set Ω} (hE : P E = 0) : φ E = ∅ := by
  rw [h.congr E ∅ (NullMeasurableSet.of_null hE) MeasurableSet.empty.nullMeasurableSet
    (ae_eq_empty.2 hE), h.empty]

end IsLowerDensity

lemma DeterminedBy.mono {J J' : Set ι} {E : Set (∀ i, X i)} (h : DeterminedBy J E) (hJ : J ⊆ J') :
    DeterminedBy J' E := fun _ hx x' hxx' => h hx x' fun i hi => hxx' i (hJ hi)

lemma DeterminedBy.mem_iff {J : Set ι} {E : Set (∀ i, X i)} (h : DeterminedBy J E)
    {x x' : ∀ i, X i} (hx : ∀ i ∈ J, x i = x' i) : x ∈ E ↔ x' ∈ E :=
  ⟨fun H => h H x' hx, fun H => h H x fun i hi => (hx i hi).symm⟩

lemma DeterminedBy.inter {J : Set ι} {E F : Set (∀ i, X i)} (hE : DeterminedBy J E)
    (hF : DeterminedBy J F) : DeterminedBy J (E ∩ F) :=
  fun _ hx x' h => ⟨hE hx.1 x' h, hF hx.2 x' h⟩

lemma DeterminedBy.inter_index {J J' : Set ι} {E : Set (∀ i, X i)} (h : DeterminedBy J E)
    (h' : DeterminedBy J' E) : DeterminedBy (J ∩ J') E := by
  classical
  intro x hx x' hxx'
  have h1 : (fun i => if i ∈ J then x i else x' i) ∈ E :=
    h hx _ fun i hi => by simp [hi]
  refine h' h1 x' fun i hi => ?_
  by_cases hj : i ∈ J
  · simpa [hj] using hxx' i ⟨hj, hi⟩
  · simp [hj]

lemma determinedBy_empty_iff {E : Set (∀ i, X i)} (h : DeterminedBy ∅ E) : E = ∅ ∨ E = univ := by
  rcases E.eq_empty_or_nonempty with h0 | ⟨x, hx⟩
  · exact Or.inl h0
  · exact Or.inr (eq_univ_of_forall fun y => h hx y (by simp))

lemma determinedBy_univ (E : Set (∀ i, X i)) : DeterminedBy univ E := by
  intro x hx x' h
  rwa [← funext fun i => h i (mem_univ i)]

/-- A measurable set of a product is determined by countably many coordinates. -/
lemma exists_countable_determinedBy [∀ i, MeasurableSpace (X i)] {E : Set (∀ i, X i)}
    (hE : MeasurableSet E) : ∃ M : Set ι, M.Countable ∧ DeterminedBy M E := by
  obtain ⟨M, t, hM, rfl⟩ := hE.eq_preimage_restrict_countable
  refine ⟨M, hM, fun x hx x' h => ?_⟩
  have : M.domRestrict x' = M.domRestrict x := funext fun i => (h i i.2).symm
  simpa only [mem_preimage, this] using hx

/-- The point that agrees with `x` on `A` and with `y` off `A`. -/
noncomputable def mix (A : Set ι) (x y : ∀ i, X i) : ∀ i, X i :=
  open Classical in fun i => if i ∈ A then x i else y i

lemma mix_of_mem {A : Set ι} {x y : ∀ i, X i} {i : ι} (h : i ∈ A) : mix A x y i = x i := by
  simp [mix, h]

lemma mix_of_notMem {A : Set ι} {x y : ∀ i, X i} {i : ι} (h : i ∉ A) : mix A x y i = y i := by
  simp [mix, h]

lemma mix_congr {A : Set ι} {x x' : ∀ i, X i} (h : ∀ i ∈ A, x i = x' i) (y : ∀ i, X i) :
    mix A x y = mix A x' y := by
  funext i
  by_cases hi : i ∈ A
  · simp [mix, hi, h i hi]
  · simp [mix, hi]

lemma DeterminedBy.mix_mem_iff {A : Set ι} {E : Set (∀ i, X i)} (h : DeterminedBy A E)
    (x y : ∀ i, X i) : mix A x y ∈ E ↔ x ∈ E :=
  h.mem_iff fun _ hi => mix_of_mem hi

variable [∀ i, MeasurableSpace (X i)]

lemma measurable_mix_cylinder (A : Set ι) :
    @Measurable _ _ ((cylinderEvents A).prod MeasurableSpace.pi) MeasurableSpace.pi
      (fun p : (∀ i, X i) × (∀ i, X i) => mix A p.1 p.2) := by
  rw [@measurable_pi_iff]
  intro i
  by_cases hi : i ∈ A
  · simp only [mix_of_mem hi]
    exact (measurable_cylinderEvent_apply hi).comp measurable_fst
  · simp only [mix_of_notMem hi]
    exact (measurable_pi_apply i).comp measurable_snd

@[fun_prop]
lemma measurable_mix (A : Set ι) :
    Measurable (fun p : (∀ i, X i) × (∀ i, X i) => mix A p.1 p.2) := by
  rw [measurable_pi_iff]
  intro i
  by_cases hi : i ∈ A
  · simp only [mix_of_mem hi]; fun_prop
  · simp only [mix_of_notMem hi]; fun_prop

lemma measurable_mix_right (A : Set ι) (x : ∀ i, X i) : Measurable (mix A x) :=
  (measurable_mix A).comp measurable_prodMk_left

/-- A measurable set that is determined by coordinates in `A` belongs to the σ-algebra of the
coordinates in `A`. -/
lemma DeterminedBy.measurableSet_cylinderEvents {A : Set ι} {E : Set (∀ i, X i)}
    (h : DeterminedBy A E) (hE : MeasurableSet E) :
    MeasurableSet[cylinderEvents A] E := by
  rcases E.eq_empty_or_nonempty with rfl | ⟨x₀, -⟩
  · exact @MeasurableSet.empty _ (cylinderEvents A)
  have hm : @Measurable _ _ (cylinderEvents A) MeasurableSpace.pi (fun x => mix A x x₀) := by
    rw [@measurable_pi_iff]
    intro i
    by_cases hi : i ∈ A
    · simp only [mix_of_mem hi]
      exact measurable_cylinderEvent_apply hi
    · simp only [mix_of_notMem hi]
      exact @measurable_const _ _ _ (cylinderEvents A) _
  have : E = (fun x => mix A x x₀) ⁻¹' E := by
    ext x
    exact (h.mix_mem_iff x x₀).symm
  rw [this]
  exact hm hE

lemma determinedBy_of_measurableSet_cylinderEvents {A : Set ι} {E : Set (∀ i, X i)}
    (h : MeasurableSet[cylinderEvents A] E) : DeterminedBy A E := by
  have hle : (cylinderEvents A : MeasurableSpace (∀ i, X i)) ≤
      MeasurableSpace.comap (A.domRestrict) ⊤ := by
    refine iSup₂_le fun i hi => ?_
    rintro s ⟨t, -, rfl⟩
    exact ⟨(fun z => z ⟨i, hi⟩) ⁻¹' t, trivial, rfl⟩
  obtain ⟨t, -, rfl⟩ := hle _ h
  intro x hx x' hxx'
  have : A.domRestrict x' = A.domRestrict x := funext fun i => (hxx' i i.2).symm
  simpa only [mem_preimage, this] using hx

variable (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]

/-- Independent choices of the coordinates in `A` and of the other coordinates. -/
lemma measurePreserving_mix (A : Set ι) :
    MeasurePreserving (fun p : (∀ i, X i) × (∀ i, X i) => mix A p.1 p.2)
      ((Measure.infinitePi μ).prod (Measure.infinitePi μ)) (Measure.infinitePi μ) := by
  classical
  refine ⟨measurable_mix A, Measure.eq_infinitePi μ fun s t ht => ?_⟩
  rw [Measure.map_apply (measurable_mix A) (.pi s.countable_toSet fun _ _ => ht _)]
  have : (fun p : (∀ i, X i) × (∀ i, X i) => mix A p.1 p.2) ⁻¹' ((s : Set ι).pi t) =
      (((s.filter (· ∈ A) : Finset ι) : Set ι).pi t) ×ˢ
        (((s.filter (· ∉ A) : Finset ι) : Set ι).pi t) := by
    ext ⟨x, y⟩
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, Finset.mem_filter]
    constructor
    · intro h
      exact ⟨fun i hi => by simpa [mix, hi.2] using h i hi.1,
        fun i hi => by simpa [mix, hi.2] using h i hi.1⟩
    · intro h i hi
      by_cases hA : i ∈ A
      · simpa [mix, hA] using h.1 i ⟨hi, hA⟩
      · simpa [mix, hA] using h.2 i ⟨hi, hA⟩
  rw [this, Measure.prod_prod, Measure.infinitePi_pi _ fun i _ => ht i,
    Measure.infinitePi_pi _ fun i _ => ht i, Finset.prod_filter_mul_prod_filter_not]

/-- The conditional measure of `E` if the coordinates in `A` are those of `x`. -/
noncomputable def avg (A : Set ι) (E : Set (∀ i, X i)) (x : ∀ i, X i) : ℝ :=
  (Measure.infinitePi μ).real {y | mix A x y ∈ E}

omit [∀ i, IsProbabilityMeasure (μ i)] in
lemma avg_nonneg (A : Set ι) (E : Set (∀ i, X i)) (x : ∀ i, X i) : 0 ≤ avg μ A E x :=
  measureReal_nonneg

lemma avg_le_one (A : Set ι) (E : Set (∀ i, X i)) (x : ∀ i, X i) : avg μ A E x ≤ 1 :=
  measureReal_le_one

omit [∀ i, IsProbabilityMeasure (μ i)] in
lemma avg_congr (A : Set ι) (E : Set (∀ i, X i)) {x x' : ∀ i, X i} (h : ∀ i ∈ A, x i = x' i) :
    avg μ A E x = avg μ A E x' := by
  simp only [avg, mix_congr h]

lemma measurable_avg_cylinder (A : Set ι) {E : Set (∀ i, X i)} (hE : MeasurableSet E) :
    Measurable[cylinderEvents A] (avg μ A E) := by
  have h1 := measurable_mix_cylinder (X := X) A hE
  exact (@measurable_measure_prodMk_left _ _ (cylinderEvents A) _ (Measure.infinitePi μ) _ _
    h1).ennreal_toReal

lemma measurable_avg (A : Set ι) {E : Set (∀ i, X i)} (hE : MeasurableSet E) :
    Measurable (avg μ A E) :=
  (measurable_avg_cylinder μ A hE).mono cylinderEvents_le_pi le_rfl

omit [∀ i, IsProbabilityMeasure (μ i)] in
lemma avg_empty (A : Set ι) (x : ∀ i, X i) : avg μ A ∅ x = 0 := by simp [avg]

lemma avg_univ (A : Set ι) (x : ∀ i, X i) : avg μ A univ x = 1 := by simp [avg]

lemma avg_of_determinedBy {A : Set ι} {E : Set (∀ i, X i)} (h : DeterminedBy A E)
    (x : ∀ i, X i) : avg μ A E x = E.indicator (fun _ => 1) x := by
  by_cases hx : x ∈ E <;> simp [avg, h.mix_mem_iff, hx]

lemma avg_mono_ae (A : Set ι) {E F : Set (∀ i, X i)}
    (h : ∀ᵐ x ∂Measure.infinitePi μ, x ∈ E → x ∈ F) :
    ∀ᵐ x ∂Measure.infinitePi μ, avg μ A E x ≤ avg μ A F x := by
  have h1 := (measurePreserving_mix μ A).quasiMeasurePreserving.ae h
  filter_upwards [Measure.ae_ae_of_ae_prod h1] with x hx
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hx)

lemma avg_inter_ge (A : Set ι) {E F : Set (∀ i, X i)} (hF : MeasurableSet F)
    (x : ∀ i, X i) : avg μ A E x + avg μ A F x - 1 ≤ avg μ A (E ∩ F) x := by
  have hF' : MeasurableSet {y | mix A x y ∈ F} := measurable_mix_right A x hF
  have h := measureReal_union_add_inter (μ := Measure.infinitePi μ) (s := {y | mix A x y ∈ E}) hF'
  have h1 : (Measure.infinitePi μ).real ({y | mix A x y ∈ E} ∪ {y | mix A x y ∈ F}) ≤ 1 :=
    measureReal_le_one
  have h2 : avg μ A (E ∩ F) x =
      (Measure.infinitePi μ).real ({y | mix A x y ∈ E} ∩ {y | mix A x y ∈ F}) := rfl
  rw [h2]
  simp only [avg]
  linarith

/-- Fubini's theorem: `avg μ A E` is a version of the conditional expectation. -/
lemma avg_ae_eq_condExp (A : Set ι) {E : Set (∀ i, X i)} (hE : MeasurableSet E) :
    avg μ A E =ᵐ[Measure.infinitePi μ]
      (Measure.infinitePi μ)[E.indicator (fun _ => (1 : ℝ)) | cylinderEvents A] := by
  have hint : Integrable (avg μ A E) (Measure.infinitePi μ) :=
    Integrable.of_bound (measurable_avg μ A hE).aestronglyMeasurable 1
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (avg_nonneg μ A E x)]; exact avg_le_one μ A E x)
  refine ae_eq_condExp_of_forall_setIntegral_eq cylinderEvents_le_pi
    ((integrable_const 1).indicator hE) (fun _ _ _ => hint.integrableOn) ?_
    (measurable_avg_cylinder μ A hE).stronglyMeasurable.aestronglyMeasurable
  intro S hS _
  have hS' : MeasurableSet S := cylinderEvents_le_pi _ hS
  have hd := determinedBy_of_measurableSet_cylinderEvents hS
  rw [setIntegral_indicator hE, setIntegral_const, smul_eq_mul, mul_one,
    ← integral_indicator hS', measureReal_def,
    ← (measurePreserving_mix μ A).measure_preimage (hS'.inter hE).nullMeasurableSet,
    ← measureReal_def, Measure.real, Measure.prod_apply (measurable_mix A (hS'.inter hE)),
    ← integral_toReal]
  · refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ S
    · simp only [indicator_of_mem hx, avg, Measure.real]
      congr 2
      ext y
      simp [hd.mix_mem_iff, hx]
    · simp only [indicator_of_notMem hx]
      symm
      rw [ENNReal.toReal_eq_zero_iff]
      left
      convert measure_empty (μ := Measure.infinitePi μ)
      ext y
      simp [hd.mix_mem_iff, hx]
  · exact (measurable_measure_prodMk_left (measurable_mix A (hS'.inter hE))).aemeasurable
  · exact ae_of_all _ fun x => measure_lt_top _ _

/-- Martingale convergence: the averages converge to the indicator function of `E` almost
everywhere, along an increasing sequence of sets of coordinates that determine `E` together. -/
lemma tendsto_avg {A : ℕ → Set ι} (hA : Monotone A) {E : Set (∀ i, X i)} (hE : MeasurableSet E)
    (hd : DeterminedBy (⋃ n, A n) E) :
    ∀ᵐ x ∂Measure.infinitePi μ,
      Tendsto (fun n => avg μ (A n) E x) atTop (𝓝 (E.indicator (fun _ => 1) x)) := by
  let ℱ : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (∀ i, X i)) :=
    ⟨fun n => cylinderEvents (A n), fun _ _ h => cylinderEvents_mono (hA h),
      fun _ => cylinderEvents_le_pi⟩
  have hsup : (⨆ n, ℱ n) = cylinderEvents (⋃ n, A n) := by
    simp only [ℱ, cylinderEvents, mem_iUnion]
    rw [iSup_comm]
    refine iSup_congr fun i => ?_
    rw [iSup_exists]
  have hs : MeasurableSet[⨆ n, ℱ n] E := by
    rw [hsup]; exact hd.measurableSet_cylinderEvents hE
  have key := Integrable.tendsto_ae_condExp (μ := Measure.infinitePi μ) (ℱ := ℱ)
    (g := E.indicator (fun _ => (1 : ℝ))) ((integrable_const 1).indicator hE)
    (StronglyMeasurable.indicator (@stronglyMeasurable_const _ _ (⨆ n, ℱ n) _ 1) hs)
  have h2 := ae_all_iff.2 fun n => avg_ae_eq_condExp μ (A n) hE
  filter_upwards [key, h2] with x hx hx2
  simp only [hx2]
  exact hx

end LiftingsRespectCoordinates
