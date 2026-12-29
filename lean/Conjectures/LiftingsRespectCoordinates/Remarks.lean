import Conjectures.LiftingsRespectCoordinates.Reduction
import Mathlib.Topology.Order.Compact

/-!
# Liftings of partial products and of functions

Remark 1 of the written proof. A lifting that respects coordinates induces liftings of all partial
products, and these are compatible with each other. Every lifting extends to a multiplicative linear
lifting of the essentially bounded functions, and this extension respects coordinates if the
lifting does.
-/

open MeasureTheory Set Filter Function
open scoped Topology ENNReal

namespace LiftingsRespectCoordinates

universe u v

namespace IsLifting

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {θ : Set Ω → Set Ω}

lemma nullMeasurableSet (h : IsLifting P θ) {E : Set Ω} (hE : NullMeasurableSet E P) :
    NullMeasurableSet (θ E) P := hE.congr (h.ae_eq E hE).symm

lemma empty (h : IsLifting P θ) : θ ∅ = ∅ := h.null ∅ measure_empty

lemma univ (h : IsLifting P θ) : θ univ = univ := by
  rw [← compl_empty, h.compl ∅ MeasurableSet.empty.nullMeasurableSet, h.empty]

lemma mono (h : IsLifting P θ) {E F : Set Ω} (hE : NullMeasurableSet E P)
    (hF : NullMeasurableSet F P) (hEF : E ⊆ F) : θ E ⊆ θ F := by
  have := h.inter E F hE hF
  rw [inter_eq_left.2 hEF] at this
  rw [this]
  exact inter_subset_right

lemma union (h : IsLifting P θ) {E F : Set Ω} (hE : NullMeasurableSet E P)
    (hF : NullMeasurableSet F P) : θ (E ∪ F) = θ E ∪ θ F := by
  have h1 := h.compl _ (hE.union hF)
  rw [compl_union, h.inter _ _ hE.compl hF.compl, h.compl _ hE, h.compl _ hF, ← compl_union] at h1
  exact (compl_injective h1).symm

/-- Sets that differ by a null set have the same lifting. -/
lemma congr (h : IsLifting P θ) {E F : Set Ω} (hE : NullMeasurableSet E P)
    (hF : NullMeasurableSet F P) (hEF : E =ᵐ[P] F) : θ E = θ F := by
  have key : ∀ {E F : Set Ω}, NullMeasurableSet E P → NullMeasurableSet F P → E =ᵐ[P] F →
      θ E ⊆ θ F := by
    intro E F hE hF hEF x hx
    by_contra hxF
    have h1 : x ∈ θ (E ∩ Fᶜ) := by
      rw [h.inter _ _ hE hF.compl, h.compl _ hF]; exact ⟨hx, hxF⟩
    rw [h.null (E ∩ Fᶜ) (ae_le_set.1 hEF.le)] at h1
    exact h1
  exact subset_antisymm (key hE hF hEF) (key hF hE hEF.symm)

end IsLifting

section PartialProducts

variable {ι : Type u} {X : ι → Type v}

/-- The restriction of a point of the product to the coordinates in `J`. -/
def restr (J : Set ι) (x : ∀ i, X i) (i : J) : X i := x i

/-- The set function that `θ` induces on the partial product over `J`. -/
def induced (θ : Set (∀ i, X i) → Set (∀ i, X i)) (J : Set ι) (E : Set (∀ i : J, X i)) :
    Set (∀ i : J, X i) := restr J '' θ (restr J ⁻¹' E)

lemma determinedBy_restr_preimage (J : Set ι) (E : Set (∀ i : J, X i)) :
    DeterminedBy J (restr J ⁻¹' E) := by
  intro x hx x' h
  have : restr J x' = restr J x := funext fun i => (h i i.2).symm
  rwa [mem_preimage, this]

variable [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]

lemma measurePreserving_restr (J : Set ι) : MeasurePreserving (restr (X := X) J)
    (Measure.infinitePi μ) (Measure.infinitePi fun i : J => μ i) :=
  ⟨measurable_pi_iff.2 fun i => measurable_pi_apply i.1, Measure.infinitePi_map_restrict' μ⟩

/-- A set in the partial product is a null set if its preimage is one. -/
lemma null_of_restr_preimage_null (J : Set ι) {N : Set (∀ i : J, X i)}
    (h : Measure.infinitePi μ (restr J ⁻¹' N) = 0) :
    Measure.infinitePi (fun i : J => μ i) N = 0 := by
  classical
  obtain ⟨M, hNM, hM, hM0⟩ := exists_measurable_superset_of_null h
  have h1 : ∀ᵐ x ∂Measure.infinitePi μ, x ∉ M := measure_eq_zero_iff_ae_notMem.1 hM0
  have h2 := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
    ((measurePreserving_mix μ J).quasiMeasurePreserving.ae h1))
  obtain ⟨y, hy⟩ := h2.exists
  let glue : (∀ i : J, X i) → ∀ i, X i := fun z i => if hi : i ∈ J then z ⟨i, hi⟩ else y i
  have hg : Measurable glue := by
    refine measurable_pi_iff.2 fun i => ?_
    by_cases hi : i ∈ J
    · simp only [glue, hi, dite_true]; fun_prop
    · simp only [glue, hi, dite_false]; fun_prop
  have hglue : ∀ x, glue (restr J x) = mix J x y := by
    intro x
    funext i
    by_cases hi : i ∈ J <;> simp [glue, restr, mix, hi]
  have hr : ∀ z, restr J (glue z) = z := fun z => funext fun i => by simp [restr, glue]
  refine measure_mono_null (t := glue ⁻¹' M) (fun z hz => hNM ?_) ?_
  · rw [mem_preimage, hr]; exact hz
  · rw [← (measurePreserving_restr μ J).measure_preimage (hg hM).nullMeasurableSet,
      measure_eq_zero_iff_ae_notMem]
    filter_upwards [hy] with x hx
    rw [mem_preimage, mem_preimage, hglue]
    exact hx

variable {μ} {θ : Set (∀ i, X i) → Set (∀ i, X i)}

lemma restr_preimage_induced (hr : RespectsCoordinates (Measure.infinitePi μ) θ) (J : Set ι)
    {E : Set (∀ i : J, X i)} (hE : NullMeasurableSet E (Measure.infinitePi fun i : J => μ i)) :
    restr J ⁻¹' induced θ J E = θ (restr J ⁻¹' E) := by
  refine subset_antisymm ?_ (subset_preimage_image _ _)
  rintro x ⟨x', hx', h⟩
  exact hr J _ (hE.preimage (measurePreserving_restr μ J).quasiMeasurePreserving)
    (determinedBy_restr_preimage J E) hx' x fun i hi => congrFun h ⟨i, hi⟩

omit [∀ i, MeasurableSpace (X i)] in
lemma restr_surjective [∀ i, Nonempty (X i)] (J : Set ι) : Surjective (restr (X := X) J) := by
  classical
  intro z
  exact ⟨fun i => if hi : i ∈ J then z ⟨i, hi⟩ else Classical.arbitrary _,
    funext fun i => by simp [restr]⟩

/-- **Remark 1, first part.** A lifting that respects coordinates induces for every `J` a lifting of
the partial product over `J`. The induced liftings respect coordinates, and they are compatible with
each other and with the given lifting. -/
theorem induced_liftings (hθ : IsLifting (Measure.infinitePi μ) θ)
    (hr : RespectsCoordinates (Measure.infinitePi μ) θ) :
    (∀ J : Set ι, IsLifting (Measure.infinitePi fun i : J => μ i) (induced θ J) ∧
      RespectsCoordinates (Measure.infinitePi fun i : J => μ i) (induced θ J) ∧
      ∀ E, NullMeasurableSet E (Measure.infinitePi fun i : J => μ i) →
        restr J ⁻¹' induced θ J E = θ (restr J ⁻¹' E)) ∧
    ∀ (J J' : Set ι) (h : J ⊆ J') (E : Set (∀ i : J, X i)),
      NullMeasurableSet E (Measure.infinitePi fun i : J => μ i) →
        (fun (y : ∀ i : J', X i) (i : J) => y ⟨i, h i.2⟩) ⁻¹' induced θ J E =
          induced θ J' ((fun (y : ∀ i : J', X i) (i : J) => y ⟨i, h i.2⟩) ⁻¹' E) := by
  have hne : ∀ i, Nonempty (X i) := fun i => nonempty_of_isProbabilityMeasure (μ i)
  have hq := fun J => (measurePreserving_restr μ J).quasiMeasurePreserving
  have hinj := fun J : Set ι => (restr_surjective (X := X) J).preimage_injective
  refine ⟨fun J => ⟨⟨fun E F hE hF => ?_, fun E hE => ?_, fun E hE => ?_, fun E hE => ?_⟩,
    fun K E hE hK => ?_, fun E hE => restr_preimage_induced hr J hE⟩, fun J J' h E hE => ?_⟩
  · apply hinj J
    rw [restr_preimage_induced hr J (hE.inter hF), preimage_inter, preimage_inter,
      hθ.inter _ _ (hE.preimage (hq J)) (hF.preimage (hq J)), restr_preimage_induced hr J hE,
      restr_preimage_induced hr J hF]
  · apply hinj J
    rw [restr_preimage_induced hr J hE.compl, preimage_compl, preimage_compl,
      hθ.compl _ (hE.preimage (hq J)), restr_preimage_induced hr J hE]
  · rw [induced, hθ.null _ ((hq J).preimage_null hE), image_empty]
  · have h1 := (hθ.ae_eq _ (hE.preimage (hq J))).mem_iff
    rw [← restr_preimage_induced hr J hE] at h1
    exact Filter.Eventually.set_eq (null_of_restr_preimage_null μ J (ae_iff.1 h1))
  · intro z hz z' hzz'
    obtain ⟨x, rfl⟩ := restr_surjective J z
    obtain ⟨x', rfl⟩ := restr_surjective J z'
    rw [← mem_preimage, restr_preimage_induced hr J hE] at hz ⊢
    refine hr (Subtype.val '' K) _ (hE.preimage (hq J)) ?_ hz x' ?_
    · intro a ha b hab
      exact hK ha _ fun i hi => hab i ⟨i, hi, rfl⟩
    · rintro _ ⟨i, hi, rfl⟩
      exact hzz' i hi
  · have hm : MeasurePreserving (fun (y : ∀ i : J', X i) (i : J) => y ⟨i, h i.2⟩)
        (Measure.infinitePi fun i : J' => μ i) (Measure.infinitePi fun i : J => μ i) :=
      ⟨measurable_pi_iff.2 fun i => measurable_pi_apply _,
        Measure.map_infinitePi_infinitePi_of_inj (P := fun i : J' => μ i)
          (f := fun i : J => (⟨i, h i.2⟩ : J')) fun a b hab =>
            Subtype.ext (congrArg (fun z : J' => (z : ι)) hab)⟩
    apply hinj J'
    rw [restr_preimage_induced hr J' (hE.preimage hm.quasiMeasurePreserving)]
    exact restr_preimage_induced hr J hE

end PartialProducts

section Functions

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {θ : Set Ω → Set Ω}

/-- The filter of the sets whose lifting contains `x`. -/
def liftFilter (hθ : IsLifting P θ) (x : Ω) : Filter Ω where
  sets := {A | ∃ E, NullMeasurableSet E P ∧ x ∈ θ E ∧ E ⊆ A}
  univ_sets := ⟨univ, MeasurableSet.univ.nullMeasurableSet, by rw [hθ.univ]; trivial, subset_univ _⟩
  sets_of_superset := fun ⟨E, h1, h2, h3⟩ h => ⟨E, h1, h2, h3.trans h⟩
  inter_sets := fun ⟨E, h1, h2, h3⟩ ⟨E', h1', h2', h3'⟩ =>
    ⟨E ∩ E', h1.inter h1', by rw [hθ.inter E E' h1 h1']; exact ⟨h2, h2'⟩, inter_subset_inter h3 h3'⟩

lemma mem_liftFilter (hθ : IsLifting P θ) {x : Ω} {E : Set Ω} (hE : NullMeasurableSet E P) :
    E ∈ liftFilter hθ x ↔ x ∈ θ E :=
  ⟨fun ⟨_, h1, h2, h3⟩ => hθ.mono h1 hE h3 h2, fun h => ⟨E, hE, h, Subset.rfl⟩⟩

instance (hθ : IsLifting P θ) (x : Ω) : (liftFilter hθ x).NeBot := by
  rw [neBot_iff, Ne, ← empty_mem_iff_bot, mem_liftFilter hθ MeasurableSet.empty.nullMeasurableSet,
    hθ.empty]
  exact fun h => h

lemma liftFilter_le_ae (hθ : IsLifting P θ) (x : Ω) : liftFilter hθ x ≤ ae P := by
  intro A hA
  have h0 : P Aᶜ = 0 := mem_ae_iff.1 hA
  have h1 : NullMeasurableSet A P := by simpa using (NullMeasurableSet.of_null h0).compl
  rw [mem_liftFilter hθ h1]
  have h2 := hθ.null _ h0
  rw [hθ.compl A h1, compl_empty_iff] at h2
  rw [h2]; trivial

/-- `f` is measurable for the completion of `P` and essentially bounded. The classes of these
functions form `L^∞(P)`. -/
def EssBounded (P : Measure Ω) (f : Ω → ℝ) : Prop :=
  AEMeasurable f P ∧ ∃ C : ℝ, ∀ᵐ x ∂P, |f x| ≤ C

/-- The lifting of a function: its limit along the filter of `x`. -/
noncomputable def liftFun (hθ : IsLifting P θ) (f : Ω → ℝ) (x : Ω) : ℝ := limUnder (liftFilter hθ x) f

lemma tendsto_liftFun (hθ : IsLifting P θ) {f : Ω → ℝ} (hf : EssBounded P f) (x : Ω) :
    Tendsto f (liftFilter hθ x) (𝓝 (liftFun hθ f x)) := by
  obtain ⟨hm, C, hC⟩ := hf
  refine tendsto_nhds_limUnder ?_
  obtain ⟨w, hw⟩ := Ultrafilter.exists_le (liftFilter hθ x)
  have hb : Icc (-C) C ∈ w.map f :=
    hw (liftFilter_le_ae hθ x (hC.mono fun y hy => abs_le.1 hy))
  obtain ⟨l, -, hl⟩ := isCompact_Icc.ultrafilter_le_nhds (w.map f) (le_principal_iff.2 hb)
  refine ⟨l, fun U hU => ?_⟩
  obtain ⟨V, hVU, hV, hlV⟩ := mem_nhds_iff.1 hU
  have hn : NullMeasurableSet (f ⁻¹' V) P := hm.nullMeasurable hV.measurableSet
  suffices h : f ⁻¹' V ∈ liftFilter hθ x from mem_of_superset h (preimage_mono hVU)
  rw [mem_liftFilter hθ hn]
  by_contra hc
  have h1 : (f ⁻¹' V)ᶜ ∈ w := hw ((mem_liftFilter hθ hn.compl).2 (by rw [hθ.compl _ hn]; exact hc))
  have h2 : f ⁻¹' V ∈ w := hl (hV.mem_nhds hlV)
  exact Ultrafilter.compl_mem_iff_notMem.1 h1 h2

lemma liftFun_eq (hθ : IsLifting P θ) {f : Ω → ℝ} {x : Ω} {l : ℝ}
    (h : Tendsto f (liftFilter hθ x) (𝓝 l)) : liftFun hθ f x = l := h.limUnder_eq

/-- **Remark 1, second part.** Every lifting `θ` extends to a multiplicative linear lifting of the
essentially bounded functions. -/
theorem liftFun_spec (hθ : IsLifting P θ) :
    (∀ f, EssBounded P f → liftFun hθ f =ᵐ[P] f) ∧
    (∀ f g, EssBounded P f → EssBounded P g → f =ᵐ[P] g → liftFun hθ f = liftFun hθ g) ∧
    (∀ f g, EssBounded P f → EssBounded P g →
      liftFun hθ (f + g) = liftFun hθ f + liftFun hθ g) ∧
    (∀ (c : ℝ) f, EssBounded P f → liftFun hθ (c • f) = c • liftFun hθ f) ∧
    (∀ f g, EssBounded P f → EssBounded P g →
      liftFun hθ (f * g) = liftFun hθ f * liftFun hθ g) ∧
    (∀ f, EssBounded P f → 0 ≤ᵐ[P] f → 0 ≤ liftFun hθ f) ∧
    (∀ f (C : ℝ), EssBounded P f → (∀ᵐ x ∂P, |f x| ≤ C) → ∀ x, |liftFun hθ f x| ≤ C) ∧
    (∀ E, NullMeasurableSet E P →
      liftFun hθ (E.indicator fun _ => 1) = (θ E).indicator fun _ => 1) ∧
    liftFun hθ 1 = 1 := by
  have ht := fun {f : Ω → ℝ} (hf : EssBounded P f) x => tendsto_liftFun hθ hf x
  have hae := liftFilter_le_ae hθ
  refine ⟨fun f hf => ?_, fun f g hf hg h => ?_, fun f g hf hg => ?_, fun c f hf => ?_,
    fun f g hf hg => ?_, fun f hf h0 x => ?_, fun f C hf hC x => ?_, fun E hE => ?_, ?_⟩
  · have h1 : ∀ᵐ x ∂P, ∀ q : ℚ, (x ∈ θ (f ⁻¹' Iio (q : ℝ)) ↔ f x < q) ∧
        (x ∈ θ (f ⁻¹' Ioi (q : ℝ)) ↔ (q : ℝ) < f x) :=
      ae_all_iff.2 fun q => (hθ.ae_eq _ (hf.1.nullMeasurable measurableSet_Iio)).mem_iff.and
        (hθ.ae_eq _ (hf.1.nullMeasurable measurableSet_Ioi)).mem_iff
    filter_upwards [h1] with x hx
    refine le_antisymm (le_of_not_gt fun h => ?_) (le_of_not_gt fun h => ?_)
    · obtain ⟨q, h2, h3⟩ := exists_rat_btwn h
      have h4 := (ht hf x).eventually_const_lt h3
      have h5 := (mem_liftFilter hθ (hf.1.nullMeasurable measurableSet_Ioi)).1 h4
      exact lt_asymm h2 ((hx q).2.1 h5)
    · obtain ⟨q, h2, h3⟩ := exists_rat_btwn h
      have h4 := (ht hf x).eventually_lt_const h2
      have h5 := (mem_liftFilter hθ (hf.1.nullMeasurable measurableSet_Iio)).1 h4
      exact lt_asymm h3 ((hx q).1.1 h5)
  · funext x
    exact liftFun_eq hθ ((ht hg x).congr' (hae x h.symm))
  · funext x
    exact liftFun_eq hθ ((ht hf x).add (ht hg x))
  · funext x
    exact liftFun_eq hθ ((ht hf x).const_smul c)
  · funext x
    exact liftFun_eq hθ ((ht hf x).mul (ht hg x))
  · exact ge_of_tendsto (ht hf x) (hae x h0)
  · exact le_of_tendsto (ht hf x).abs (hae x hC)
  · funext x
    by_cases hx : x ∈ θ E
    · rw [indicator_of_mem hx]
      refine liftFun_eq hθ (tendsto_const_nhds.congr' ?_)
      filter_upwards [(mem_liftFilter hθ hE).2 hx] with y hy
      rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hx]
      refine liftFun_eq hθ (tendsto_const_nhds.congr' ?_)
      filter_upwards [(mem_liftFilter hθ hE.compl).2 (by rw [hθ.compl _ hE]; exact hx)] with y hy
      rw [indicator_of_notMem hy]
  · funext x
    exact liftFun_eq hθ tendsto_const_nhds

/-- **Remark 1, third part.** If the lifting respects coordinates, then the image of a function that
depends only on the coordinates in `J` depends only on the coordinates in `J`. -/
theorem liftFun_respectsCoordinates {ι : Type u} {X : ι → Type v} [∀ i, MeasurableSpace (X i)]
    {P : Measure (∀ i, X i)} {θ : Set (∀ i, X i) → Set (∀ i, X i)} (hθ : IsLifting P θ)
    (hr : RespectsCoordinates P θ) {f : (∀ i, X i) → ℝ} (hf : EssBounded P f) {J : Set ι}
    (hJ : DependsOn f J) : DependsOn (liftFun hθ f) J := by
  intro x x' hxx'
  symm
  refine liftFun_eq hθ fun U hU => ?_
  obtain ⟨V, hVU, hV, hlV⟩ := mem_nhds_iff.1 hU
  have hn : NullMeasurableSet (f ⁻¹' V) P := hf.1.nullMeasurable hV.measurableSet
  have hd : DeterminedBy J (f ⁻¹' V) := fun y hy y' h => by
    rwa [mem_preimage, ← hJ h]
  refine mem_of_superset ((mem_liftFilter hθ hn).2 ?_) (preimage_mono hVU)
  exact hr J _ hn hd ((mem_liftFilter hθ hn).1 (tendsto_liftFun hθ hf x (hV.mem_nhds hlV))) x' hxx'

end Functions

end LiftingsRespectCoordinates
