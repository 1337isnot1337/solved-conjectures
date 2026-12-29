import Conjectures.LiftingsRespectCoordinates.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# Reduction to finite sets of points

Proposition 1 of the written proof. For a finite set `F` of points of a product, `copies F i` is the
set of the values `x i` with `x ∈ F`. The larger product has one copy of `X i` for each of these
values, and `select F x` selects the copies that belong to `x`. A lower density with property (∗)
(`PropertyStar`) lies below a lifting that respects coordinates.
-/

open MeasureTheory Set Filter Function
open scoped Topology ENNReal

namespace LiftingsRespectCoordinates

universe u v

/-- `θ` is a lifting for the completion of the measure `P`: a homomorphism of Boolean algebras on
the null-measurable sets that sends null sets to `∅` and changes sets only by null sets. The values
are null-measurable by the last condition. -/
structure IsLifting {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (θ : Set Ω → Set Ω) :
    Prop where
  inter : ∀ E F, NullMeasurableSet E P → NullMeasurableSet F P → θ (E ∩ F) = θ E ∩ θ F
  compl : ∀ E, NullMeasurableSet E P → θ Eᶜ = (θ E)ᶜ
  null : ∀ E, P E = 0 → θ E = ∅
  ae_eq : ∀ E, NullMeasurableSet E P → θ E =ᵐ[P] E

variable {ι : Type u} {X : ι → Type v}

/-- `θ` respects coordinates: if a null-measurable set `E` is determined by the coordinates in `J`,
then so is `θ E`, for every set `J` of coordinates. -/
def RespectsCoordinates [∀ i, MeasurableSpace (X i)] (P : Measure (∀ i, X i))
    (θ : Set (∀ i, X i) → Set (∀ i, X i)) : Prop :=
  ∀ (J : Set ι) (E : Set (∀ i, X i)), NullMeasurableSet E P →
    DeterminedBy J E → DeterminedBy J (θ E)

/-- The set `F_i` of the values `x i` of the points `x ∈ F`. -/
abbrev copies (F : Finset (∀ i, X i)) (i : ι) : Set (X i) := (fun x => x i) '' (F : Set (∀ i, X i))

/-- The index `(i, x i)` of the copy of `X i` that belongs to the point `x ∈ F`. -/
def selectIndex (F : Finset (∀ i, X i)) (x : F) (i : ι) : Σ i, copies F i :=
  ⟨i, ⟨x.1 i, x.1, x.2, rfl⟩⟩

lemma selectIndex_injective (F : Finset (∀ i, X i)) (x : F) : Injective (selectIndex F x) :=
  fun _ _ h => congrArg Sigma.fst h

/-- The map `p_x` that selects the coordinates `(i, x i)`. -/
def select (F : Finset (∀ i, X i)) (x : F) (y : ∀ p : Σ i, copies F i, X p.1) : ∀ i, X i :=
  fun i => y (selectIndex F x i)

variable [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))

/-- The product measure `μ_F` on the product with one copy of `X i` for each element of `F_i`. -/
noncomputable def copyMeasure (F : Finset (∀ i, X i)) :
    Measure (∀ p : Σ i, copies F i, X p.1) := Measure.infinitePi fun p => μ p.1

instance [∀ i, IsProbabilityMeasure (μ i)] (F : Finset (∀ i, X i)) :
    IsProbabilityMeasure (copyMeasure μ F) := by unfold copyMeasure; infer_instance

lemma measurePreserving_select [∀ i, IsProbabilityMeasure (μ i)] (F : Finset (∀ i, X i)) (x : F) :
    MeasurePreserving (select F x) (copyMeasure μ F) (Measure.infinitePi μ) :=
  ⟨measurable_pi_iff.2 fun _ => measurable_pi_apply _,
    Measure.map_infinitePi_infinitePi_of_inj (P := fun p : Σ i, copies F i => μ p.1)
      (selectIndex_injective F x)⟩

/-- Property (∗) of the written proof. -/
def PropertyStar (φ : Set (∀ i, X i) → Set (∀ i, X i)) : Prop :=
  ∀ F : Finset (∀ i, X i), F.Nonempty → ∀ E : F → Set (∀ i, X i),
    (∀ x : F, NullMeasurableSet (E x) (Measure.infinitePi μ)) → (∀ x : F, x.1 ∈ φ (E x)) →
    0 < copyMeasure μ F (⋂ x : F, select F x ⁻¹' E x)

/-- The conditions on the points of `F`: `z x E` says that `E` belongs to the ultrafilter that is
chosen for the point `x`. -/
def conditions (φ : Set (∀ i, X i) → Set (∀ i, X i)) (F : Finset (∀ i, X i)) :
    Set ((∀ i, X i) → Set (∀ i, X i) → Bool) :=
  {z | ∀ x ∈ F,
    (∀ E E', NullMeasurableSet E (Measure.infinitePi μ) →
      NullMeasurableSet E' (Measure.infinitePi μ) → z x (E ∩ E') = (z x E && z x E')) ∧
    (∀ E, NullMeasurableSet E (Measure.infinitePi μ) → z x Eᶜ = !z x E) ∧
    (∀ E, Measure.infinitePi μ E = 0 → z x E = false) ∧
    (∀ E, NullMeasurableSet E (Measure.infinitePi μ) → x ∈ φ E → z x E = true) ∧
    ∀ x' ∈ F, ∀ E, NullMeasurableSet E (Measure.infinitePi μ) →
      DeterminedBy {i | x i = x' i} E → z x E = z x' E}

lemma isClosed_conditions (φ : Set (∀ i, X i) → Set (∀ i, X i)) (F : Finset (∀ i, X i)) :
    IsClosed (conditions μ φ F) := by
  have hc : ∀ x E, Continuous fun z : (∀ i, X i) → Set (∀ i, X i) → Bool => z x E :=
    fun x E => (continuous_apply E).comp (continuous_apply x)
  simp only [conditions, ofPred_forall, ofPred_and]
  refine isClosed_iInter fun x => isClosed_iInter fun _ => ?_
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)))
  · refine isClosed_iInter fun E => isClosed_iInter fun E' => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_eq (hc _ _) ?_
    exact (continuous_of_discreteTopology (f := fun p : Bool × Bool => p.1 && p.2)).comp
      ((hc x E).prodMk (hc x E'))
  · exact isClosed_iInter fun E => isClosed_iInter fun _ => isClosed_eq (hc _ _)
      ((continuous_of_discreteTopology (f := Bool.not)).comp (hc x E))
  · exact isClosed_iInter fun E => isClosed_iInter fun _ => isClosed_eq (hc _ _) continuous_const
  · exact isClosed_iInter fun E => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq (hc _ _) continuous_const
  · exact isClosed_iInter fun x' => isClosed_iInter fun _ => isClosed_iInter fun E =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (hc _ _) (hc _ _)

variable [∀ i, IsProbabilityMeasure (μ i)]

/-- The filter generated by the sets `E` with `x ∈ φ E`. -/
def densityFilter {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {φ : Set Ω → Set Ω}
    (hφ : IsLowerDensity P φ) (x : Ω) : Filter Ω where
  sets := {A | ∃ E, NullMeasurableSet E P ∧ x ∈ φ E ∧ E ⊆ A}
  univ_sets := ⟨univ, MeasurableSet.univ.nullMeasurableSet, by rw [hφ.univ]; trivial, subset_univ _⟩
  sets_of_superset := fun ⟨E, h1, h2, h3⟩ h => ⟨E, h1, h2, h3.trans h⟩
  inter_sets := fun ⟨E, h1, h2, h3⟩ ⟨E', h1', h2', h3'⟩ =>
    ⟨E ∩ E', h1.inter h1', by rw [hφ.inter E E' h1 h1']; exact ⟨h2, h2'⟩, inter_subset_inter h3 h3'⟩

/-- Finitely many points can be treated with one ultrafilter on the larger product. -/
lemma conditions_nonempty {φ : Set (∀ i, X i) → Set (∀ i, X i)}
    (hφ : IsLowerDensity (Measure.infinitePi μ) φ) (hstar : PropertyStar μ φ)
    (F : Finset (∀ i, X i)) : (conditions μ φ F).Nonempty := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | hF
  · exact ⟨fun _ _ => false, by simp [conditions]⟩
  have hne : (ae (copyMeasure μ F) ⊓
      ⨅ x : F, comap (select F x) (densityFilter hφ x.1)).NeBot := by
    rw [inf_neBot_iff]
    intro s hs t ht
    rw [mem_iInf_of_finite] at ht
    obtain ⟨T, hT, hTt⟩ := ht
    have : ∀ x : F, ∃ E, NullMeasurableSet E (Measure.infinitePi μ) ∧ x.1 ∈ φ E ∧
        select F x ⁻¹' E ⊆ T x := by
      intro x
      obtain ⟨A, ⟨E, h1, h2, h3⟩, h4⟩ := hT x
      exact ⟨E, h1, h2, (preimage_mono h3).trans h4⟩
    choose E h1 h2 h3 using this
    have hpos := hstar F hF E h1 h2
    have hf : ∃ᵐ y ∂copyMeasure μ F, y ∈ ⋂ x : F, select F x ⁻¹' E x :=
      frequently_ae_iff.2 hpos.ne'
    obtain ⟨y, hy, hys⟩ := (hf.and_eventually hs).exists
    exact ⟨y, hys, by rw [hTt]; exact iInter_mono h3 hy⟩
  obtain ⟨w, hw⟩ := Ultrafilter.exists_le (ae (copyMeasure μ F) ⊓
      ⨅ x : F, comap (select F x) (densityFilter hφ x.1))
  have hw1 : (w : Filter _) ≤ ae (copyMeasure μ F) := hw.trans inf_le_left
  have hw2 : ∀ x : F, (w : Filter _) ≤ comap (select F x) (densityFilter hφ x.1) :=
    fun x => hw.trans (inf_le_right.trans (iInf_le _ x))
  refine ⟨fun x E => if hx : x ∈ F then decide (select F ⟨x, hx⟩ ⁻¹' E ∈ w) else false, ?_⟩
  intro x hx
  refine ⟨fun E E' _ _ => ?_, fun E _ => ?_, fun E hE => ?_, fun E hE hxE => ?_,
    fun x' hx' E _ hE => ?_⟩
  · simp only [hx, dite_true, preimage_inter]
    rw [← Bool.decide_and]
    exact decide_eq_decide.2 inter_mem_iff
  · simp only [hx, dite_true, preimage_compl]
    rw [← decide_not]
    exact decide_eq_decide.2 Ultrafilter.compl_mem_iff_notMem
  · simp only [hx, dite_true, decide_eq_false_iff_not]
    rw [← Ultrafilter.compl_mem_iff_notMem]
    refine hw1 ?_
    rw [mem_ae_iff, compl_compl]
    exact (measurePreserving_select μ F ⟨x, hx⟩).quasiMeasurePreserving.preimage_null hE
  · simp only [hx, dite_true, decide_eq_true_eq]
    exact hw2 ⟨x, hx⟩ (preimage_mem_comap ⟨E, hE, hxE, Subset.rfl⟩)
  · simp only [hx, hx', dite_true]
    have : select F ⟨x, hx⟩ ⁻¹' E = select F ⟨x', hx'⟩ ⁻¹' E := by
      ext y
      refine hE.mem_iff fun i hi => ?_
      have : selectIndex F ⟨x, hx⟩ i = selectIndex F ⟨x', hx'⟩ i := by
        have hi' : x i = x' i := hi
        simp only [selectIndex, hi']
      have h2 : ∀ (p q : Σ i, copies F i), p = q → HEq (y p) (y q) := by
        rintro p _ rfl; rfl
      exact eq_of_heq (h2 _ _ this)
    rw [this]

/-- **Proposition 1.** If `φ` is a lower density for a product of probability spaces with property
(∗), then there is a lifting `θ` that respects coordinates, with `φ E ⊆ θ E` for all `E`. -/
theorem exists_lifting_of_propertyStar {φ : Set (∀ i, X i) → Set (∀ i, X i)}
    (hφ : IsLowerDensity (Measure.infinitePi μ) φ) (hstar : PropertyStar μ φ) :
    ∃ θ : Set (∀ i, X i) → Set (∀ i, X i), IsLifting (Measure.infinitePi μ) θ ∧
      RespectsCoordinates (Measure.infinitePi μ) θ ∧
      ∀ E, NullMeasurableSet E (Measure.infinitePi μ) → φ E ⊆ θ E := by
  classical
  have hdir : Directed (· ⊇ ·) (conditions μ φ) := by
    have hanti : ∀ {F F' : Finset (∀ i, X i)}, F ⊆ F' → conditions μ φ F' ⊆ conditions μ φ F := by
      intro F F' h z hz x hx
      obtain ⟨h1, h2, h3, h4, h5⟩ := hz x (h hx)
      exact ⟨h1, h2, h3, h4, fun x' hx' => h5 x' (h hx')⟩
    exact fun F F' => ⟨F ∪ F', hanti Finset.subset_union_left, hanti Finset.subset_union_right⟩
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (conditions μ φ) hdir (conditions_nonempty μ hφ hstar)
    (fun F => (isClosed_conditions μ φ F).isCompact) (isClosed_conditions μ φ)
  have hz' : ∀ F, z ∈ conditions μ φ F := mem_iInter.1 hz
  have h1 := fun x => hz' {x} x (Finset.mem_singleton_self x)
  have hsub : ∀ E, NullMeasurableSet E (Measure.infinitePi μ) → φ E ⊆ {x | z x E = true} :=
    fun E hE x hx => (h1 x).2.2.2.1 E hE hx
  have hcompl : ∀ E, NullMeasurableSet E (Measure.infinitePi μ) →
      {x | z x Eᶜ = true} = {x | z x E = true}ᶜ := by
    intro E hE
    ext x
    simp [(h1 x).2.1 E hE]
  refine ⟨fun E => {x | z x E = true}, ⟨fun E E' hE hE' => ?_, hcompl, fun E hE => ?_,
    fun E hE => ?_⟩, fun J E hE hJ x hx x' hxx' => ?_, hsub⟩
  · ext x
    simp [(h1 x).1 E E' hE hE']
  · ext x
    simp [(h1 x).2.2.1 E hE]
  · filter_upwards [(hφ.ae_eq E hE).mem_iff, (hφ.ae_eq Eᶜ hE.compl).mem_iff] with x h2 h3
    refine propext ⟨fun h => ?_, fun h => hsub E hE (h2.2 h)⟩
    by_contra hxE
    have h4 := hsub Eᶜ hE.compl (h3.2 hxE)
    rw [hcompl E hE] at h4
    exact h4 h
  · have h2 := (hz' {x, x'} x (by simp)).2.2.2.2 x' (by simp) E hE (hJ.mono hxx')
    change z x' E = true
    rw [← h2]
    exact hx

end LiftingsRespectCoordinates
