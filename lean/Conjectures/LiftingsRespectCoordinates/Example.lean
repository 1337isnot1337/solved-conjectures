import Conjectures.LiftingsRespectCoordinates.Reduction

/-!
# The example of sequences of finite spaces

The example after Proposition 1 of the written proof, which contains the biased coin that Fremlin
mentions. For sequences of countable discrete spaces whose points all have positive measure, the
points at which `E` has density one along the first `n` coordinates form a lower density with
property (∗).
-/

open MeasureTheory Set Filter Function
open scoped Topology ENNReal

namespace LiftingsRespectCoordinates

universe u v

section Cylinder

variable {κ : Type u} {Y : κ → Type v}

/-- All points that agree with `x` on `A`. -/
def agree (A : Set κ) (x : ∀ i, Y i) : Set (∀ i, Y i) := {y | ∀ i ∈ A, y i = x i}

variable [∀ i, MeasurableSpace (Y i)]
  (μ : ∀ i, Measure (Y i)) [∀ i, IsProbabilityMeasure (μ i)]

/-- The averages are the relative measures in the cylinders. -/
lemma measureReal_inter_agree (A : Set κ) {E : Set (∀ i, Y i)}
    (hE : NullMeasurableSet E (Measure.infinitePi μ)) (x : ∀ i, Y i)
    (hA : MeasurableSet (agree A x)) :
    (Measure.infinitePi μ).real (E ∩ agree A x) =
      (Measure.infinitePi μ).real (agree A x) * avg μ A E x := by
  have h := (measurePreserving_mix μ A).measure_preimage (hE.inter hA.nullMeasurableSet)
  have h2 : (fun p : (∀ i, Y i) × (∀ i, Y i) => mix A p.1 p.2) ⁻¹' (E ∩ agree A x) =
      agree A x ×ˢ {y | mix A x y ∈ E} := by
    ext ⟨a, b⟩
    simp only [mem_preimage, mem_inter_iff, mem_prod, mem_ofPred_eq, agree]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : ∀ i ∈ A, a i = x i := fun i hi => by rw [← h2 i hi, mix_of_mem hi]
      exact ⟨h3, by rwa [← mix_congr h3 b]⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rwa [mix_congr h1 b], fun i hi => by rw [mix_of_mem hi, h1 i hi]⟩
  rw [h2, Measure.prod_prod] at h
  simp only [Measure.real, avg, ← h, ENNReal.toReal_mul]

omit [∀ i, MeasurableSpace (Y i)] in
lemma agree_eq_pi {A : Set κ} (hA : A.Finite) (x : ∀ i, Y i) :
    agree A x = (hA.toFinset : Set κ).pi fun i => {x i} := by
  ext y; simp [agree]

variable [∀ i, MeasurableSingletonClass (Y i)]

omit [∀ i, IsProbabilityMeasure (μ i)] in
lemma measurableSet_agree {A : Set κ} (hA : A.Finite) (x : ∀ i, Y i) :
    MeasurableSet (agree A x) := by
  rw [agree_eq_pi hA]
  exact .pi (Finset.countable_toSet _) fun _ _ => measurableSet_singleton _

lemma measureReal_agree_pos (hpos : ∀ i a, μ i {a} ≠ 0) {A : Set κ} (hA : A.Finite)
    (x : ∀ i, Y i) : 0 < (Measure.infinitePi μ).real (agree A x) := by
  refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  rw [agree_eq_pi hA, Measure.infinitePi_pi _ fun _ _ => measurableSet_singleton _]
  exact Finset.prod_ne_zero_iff.2 fun i _ => hpos i _

lemma ratio_eq_avg (hpos : ∀ i a, μ i {a} ≠ 0) {A : Set κ} (hA : A.Finite) {E : Set (∀ i, Y i)}
    (hE : NullMeasurableSet E (Measure.infinitePi μ)) (x : ∀ i, Y i) :
    (Measure.infinitePi μ).real (E ∩ agree A x) / (Measure.infinitePi μ).real (agree A x) =
      avg μ A E x := by
  rw [measureReal_inter_agree μ A hE x (measurableSet_agree hA x),
    mul_div_cancel_left₀ _ (measureReal_agree_pos μ hpos hA x).ne']

lemma avg_congr_ae (hpos : ∀ i a, μ i {a} ≠ 0) {A : Set κ} (hA : A.Finite) {E E' : Set (∀ i, Y i)}
    (hE : NullMeasurableSet E (Measure.infinitePi μ)) (h : E =ᵐ[Measure.infinitePi μ] E')
    (x : ∀ i, Y i) : avg μ A E x = avg μ A E' x := by
  rw [← ratio_eq_avg μ hpos hA hE, ← ratio_eq_avg μ hpos hA (hE.congr h),
    measureReal_congr (h.inter .rfl)]

end Cylinder

variable {X : ℕ → Type v} [∀ n, MeasurableSpace (X n)] [∀ n, MeasurableSingletonClass (X n)]
  (μ : ∀ n, Measure (X n))

/-- The points `x` at which `E` has density one: `μ (E ∩ C_n(x)) / μ (C_n(x)) → 1`, where `C_n(x)`
is the set of all points that agree with `x` in the first `n` coordinates. -/
def densityPoints (E : Set (∀ n, X n)) : Set (∀ n, X n) :=
  {x | Tendsto (fun n => (Measure.infinitePi μ).real (E ∩ agree (Iio n) x) /
    (Measure.infinitePi μ).real (agree (Iio n) x)) atTop (𝓝 1)}

variable [∀ n, IsProbabilityMeasure (μ n)]

lemma mem_densityPoints (hpos : ∀ n a, μ n {a} ≠ 0) {E : Set (∀ n, X n)}
    (hE : NullMeasurableSet E (Measure.infinitePi μ)) (x : ∀ n, X n) :
    x ∈ densityPoints μ E ↔ Tendsto (fun n => avg μ (Iio n) E x) atTop (𝓝 1) := by
  simp only [densityPoints, mem_ofPred_eq, ratio_eq_avg μ hpos (finite_Iio _) hE]

omit [∀ n, MeasurableSingletonClass (X n)] in
/-- If the averages of finitely many sets tend to one, then so do those of the intersection. -/
lemma tendsto_avg_inter {κ : Type u} {Y : κ → Type v} [∀ i, MeasurableSpace (Y i)]
    (ν : ∀ i, Measure (Y i)) [∀ i, IsProbabilityMeasure (ν i)] (A : ℕ → Set κ)
    {E F : Set (∀ i, Y i)} (hF : MeasurableSet F) {y : ∀ i, Y i}
    (h : Tendsto (fun n => avg ν (A n) E y) atTop (𝓝 1))
    (h' : Tendsto (fun n => avg ν (A n) F y) atTop (𝓝 1)) :
    Tendsto (fun n => avg ν (A n) (E ∩ F) y) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n => avg ν (A n) E y + avg ν (A n) F y - 1) atTop (𝓝 1) := by
    simpa using (h.add h').sub_const 1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds
    (fun n => avg_inter_ge ν (A n) hF y) (fun n => avg_le_one ν (A n) _ y)

/-- The density points form a lower density. -/
theorem isLowerDensity_densityPoints (hpos : ∀ n a, μ n {a} ≠ 0) :
    IsLowerDensity (Measure.infinitePi μ) (densityPoints μ) := by
  have hcongr : ∀ E F, NullMeasurableSet E (Measure.infinitePi μ) →
      NullMeasurableSet F (Measure.infinitePi μ) → E =ᵐ[Measure.infinitePi μ] F →
      densityPoints μ E = densityPoints μ F := by
    intro E F hE hF h
    ext x
    rw [mem_densityPoints μ hpos hE, mem_densityPoints μ hpos hF]
    simp only [avg_congr_ae μ hpos (finite_Iio _) hE h x]
  have hinter : ∀ E F, MeasurableSet E → MeasurableSet F →
      densityPoints μ (E ∩ F) = densityPoints μ E ∩ densityPoints μ F := by
    intro E F hE hF
    ext x
    rw [mem_inter_iff, mem_densityPoints μ hpos hE.nullMeasurableSet,
      mem_densityPoints μ hpos hF.nullMeasurableSet,
      mem_densityPoints μ hpos (hE.inter hF).nullMeasurableSet]
    refine ⟨fun h => ⟨?_, ?_⟩, fun h => tendsto_avg_inter μ _ hF h.1 h.2⟩
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
        (fun n => measureReal_mono fun y hy => hy.1) (fun n => avg_le_one μ _ _ x)
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
        (fun n => measureReal_mono fun y hy => hy.2) (fun n => avg_le_one μ _ _ x)
  refine ⟨?_, ?_, fun E F hE hF => ?_, hcongr, fun E hE => ?_⟩
  · refine eq_empty_of_forall_notMem fun x hx => ?_
    rw [mem_densityPoints μ hpos MeasurableSet.empty.nullMeasurableSet] at hx
    simp only [avg_empty] at hx
    exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hx)
  · refine eq_univ_of_forall fun x => ?_
    rw [mem_densityPoints μ hpos MeasurableSet.univ.nullMeasurableSet]
    simp only [avg_univ]
    exact tendsto_const_nhds
  · have mE := measurableSet_toMeasurable (Measure.infinitePi μ) E
    have mF := measurableSet_toMeasurable (Measure.infinitePi μ) F
    rw [hcongr _ _ hE mE.nullMeasurableSet hE.toMeasurable_ae_eq.symm,
      hcongr _ _ hF mF.nullMeasurableSet hF.toMeasurable_ae_eq.symm, ← hinter _ _ mE mF]
    exact hcongr _ _ (hE.inter hF) (mE.inter mF).nullMeasurableSet
      (hE.toMeasurable_ae_eq.symm.inter hF.toMeasurable_ae_eq.symm)
  · have mE := measurableSet_toMeasurable (Measure.infinitePi μ) E
    rw [hcongr _ _ hE mE.nullMeasurableSet hE.toMeasurable_ae_eq.symm]
    refine EventuallyEq.trans (Filter.Eventually.set_eq ?_) hE.toMeasurable_ae_eq
    have hu : (⋃ n : ℕ, Iio n) = univ := iUnion_Iio
    filter_upwards [tendsto_avg μ (A := fun n => Iio n) (fun _ _ h => Iio_subset_Iio h) mE
      (by rw [hu]; exact determinedBy_univ _)] with x hx
    rw [mem_densityPoints μ hpos mE.nullMeasurableSet]
    constructor
    · intro h
      by_contra hxE
      rw [indicator_of_notMem hxE] at hx
      exact zero_ne_one (tendsto_nhds_unique hx h)
    · intro hxE
      rwa [indicator_of_mem hxE] at hx

/-- The density points have property (∗), by looking at the diagonal point of the larger product. -/
theorem propertyStar_densityPoints (hpos : ∀ n a, μ n {a} ≠ 0) :
    PropertyStar μ (densityPoints μ) := by
  intro F _ E₀ hE₀ hx₀
  let μF : ∀ p : Σ i, copies F i, Measure (X p.1) := fun p => μ p.1
  let h : ∀ p : Σ i, copies F i, X p.1 := fun p => p.2.1
  let A : ℕ → Set (Σ i, copies F i) := fun n => {p | p.1 < n}
  -- replace the sets by measurable sets
  let E : F → Set (∀ n, X n) := fun x => toMeasurable (Measure.infinitePi μ) (E₀ x)
  have mE : ∀ x, MeasurableSet (E x) := fun x => measurableSet_toMeasurable _ _
  have hae : ∀ x, E x =ᵐ[Measure.infinitePi μ] E₀ x := fun x => (hE₀ x).toMeasurable_ae_eq
  have hx : ∀ x : F, Tendsto (fun n => avg μ (Iio n) (E x) x.1) atTop (𝓝 1) := by
    intro x
    rw [← mem_densityPoints μ hpos (mE x).nullMeasurableSet,
      (isLowerDensity_densityPoints μ hpos).congr _ _ (mE x).nullMeasurableSet (hE₀ x) (hae x)]
    exact hx₀ x
  have hsel : ∀ (x : F) n, avg μF (A n) (select F x ⁻¹' E x) h = avg μ (Iio n) (E x) x.1 := by
    intro x n
    have h1 := (measurePreserving_select μ F x).measure_preimage
      (measurable_mix_right (Iio n) x.1 (mE x)).nullMeasurableSet
    -- `select F x (mix (A n) h y)` and `mix (Iio n) x.1 (select F x y)` agree by definition
    exact congrArg ENNReal.toReal h1
  have mS : ∀ x : F, MeasurableSet (select F x ⁻¹' E x) := fun x =>
    (measurePreserving_select μ F x).measurable (mE x)
  have hfin : ∀ s : Finset F, Tendsto (fun n => avg μF (A n) (⋂ x ∈ s, select F x ⁻¹' E x) h)
      atTop (𝓝 1) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp [avg_univ]
    | insert a s _ ih =>
      rw [Finset.set_biInter_insert, inter_comm]
      refine tendsto_avg_inter μF A (mS a) ih ?_
      simp only [hsel]
      exact hx a
  have hlim := hfin Finset.univ
  simp only [Finset.mem_univ, iInter_true] at hlim
  rw [pos_iff_ne_zero]
  intro h0
  have h1 : Measure.infinitePi μF (⋂ x : F, select F x ⁻¹' E x) = 0 := by
    have h2 : (⋂ x : F, select F x ⁻¹' E x) =ᵐ[copyMeasure μ F] ⋂ x : F, select F x ⁻¹' E₀ x :=
      EventuallyEqSet.countable_iInter fun x =>
        (measurePreserving_select μ F x).quasiMeasurePreserving.preimage_ae_eq (hae x)
    exact (measure_congr h2).trans h0
  have hAfin : ∀ n, (A n).Finite := by
    intro n
    have : A n = (Iio n).sigma fun _ => univ := by ext p; simp [A]
    rw [this]
    exact (finite_Iio n).sigma fun i _ => finite_univ
  have h3 : ∀ n, avg μF (A n) (⋂ x : F, select F x ⁻¹' E x) h = 0 := by
    intro n
    rw [← ratio_eq_avg μF (fun p a => hpos p.1 a) (hAfin n)
      (MeasurableSet.iInter mS).nullMeasurableSet,
      measureReal_def, measure_mono_null inter_subset_left h1]
    simp
  simp only [h3] at hlim
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hlim)

end LiftingsRespectCoordinates
