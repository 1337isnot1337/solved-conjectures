import Conjectures.WiredMinimalSpanningForestEnds.Counting
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Probability.ProductMeasure
import Mathlib.Logic.Function.DependsOn

/-!
# Independent labels: resampling, independence, symmetry and measurability
-/

open MeasureTheory Set
open WiredMinimalSpanningForestEnds (Labels law openGraph cluster sub)

namespace MinimalSpanningForests

open scoped Classical in
/-- The configuration that agrees with `η` on `S` and with `ω` outside `S`. -/
noncomputable def mix {ι : Type*} {X : ι → Type*} (S : Set ι) (ω η : ∀ i, X i) : ∀ i, X i :=
  fun i ↦ if i ∈ S then η i else ω i

section Mix

variable {ι : Type*} {X : ι → Type*}

lemma mix_mem {S : Set ι} {ω η : ∀ i, X i} {i : ι} (h : i ∈ S) : mix S ω η i = η i := ite_eq_left h

lemma mix_notMem {S : Set ι} {ω η : ∀ i, X i} {i : ι} (h : i ∉ S) : mix S ω η i = ω i :=
  ite_eq_right h

variable [∀ i, MeasurableSpace (X i)]

lemma measurable_mix (S : Set ι) :
    Measurable fun q : (∀ i, X i) × (∀ i, X i) ↦ mix S q.1 q.2 := by
  refine Measurable.of_eval fun i ↦ ?_
  by_cases h : i ∈ S
  · simp only [mix_mem h]; exact (measurable_pi_apply i).comp measurable_snd
  · simp only [mix_notMem h]; exact (measurable_pi_apply i).comp measurable_fst

lemma measurable_mix_right (S : Set ι) (ω : ∀ i, X i) : Measurable fun η ↦ mix S ω η :=
  (measurable_mix S).comp (measurable_const.prodMk measurable_id)

variable (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]

/-- Resampling the coordinates in `S` does not change the law. -/
lemma map_mix (S : Set ι) :
    ((Measure.infinitePi μ).prod (Measure.infinitePi μ)).map (fun q ↦ mix S q.1 q.2) =
      Measure.infinitePi μ := by
  classical
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  rw [Measure.map_apply (measurable_mix S) (MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i)]
  have : (fun q : (∀ i, X i) × (∀ i, X i) ↦ mix S q.1 q.2) ⁻¹' (s : Set ι).pi t =
      ((s.filter (· ∉ S) : Finset ι) : Set ι).pi t ×ˢ
        ((s.filter (· ∈ S) : Finset ι) : Set ι).pi t := by
    ext ⟨ω, η⟩
    simp only [mem_preimage, mem_pi, mem_prod, Finset.coe_filter, mem_ofPred, Finset.mem_coe]
    constructor
    · intro h
      exact ⟨fun i hi ↦ by have := h i hi.1; rwa [mix_notMem hi.2] at this,
        fun i hi ↦ by have := h i hi.1; rwa [mix_mem hi.2] at this⟩
    · rintro ⟨h1, h2⟩ i hi
      by_cases hS : i ∈ S
      · rw [mix_mem hS]; exact h2 i ⟨hi, hS⟩
      · rw [mix_notMem hS]; exact h1 i ⟨hi, hS⟩
  rw [this, Measure.prod_prod, Measure.infinitePi_pi _ fun i _ ↦ ht i,
    Measure.infinitePi_pi _ fun i _ ↦ ht i, mul_comm]
  exact Finset.prod_filter_mul_prod_filter_not s (· ∈ S) fun i ↦ μ i (t i)

lemma lintegral_mix (S : Set ι) {f : (∀ i, X i) → ENNReal} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂Measure.infinitePi μ =
      ∫⁻ ω, ∫⁻ η, f (mix S ω η) ∂Measure.infinitePi μ ∂Measure.infinitePi μ := by
  conv_lhs => rw [← map_mix μ S]
  rw [lintegral_map hf (measurable_mix S)]
  exact lintegral_prod _ (hf.comp (measurable_mix S)).aemeasurable

/-- Functions of disjoint sets of coordinates are independent. -/
lemma lintegral_mul_of_disjoint {S T : Set ι} (hST : Disjoint S T)
    {f g : (∀ i, X i) → ENNReal} (hf : Measurable f) (hg : Measurable g) (hfS : DependsOn f S)
    (hgT : DependsOn g T) : ∫⁻ ω, f ω * g ω ∂Measure.infinitePi μ =
      (∫⁻ ω, f ω ∂Measure.infinitePi μ) * ∫⁻ ω, g ω ∂Measure.infinitePi μ := by
  refine (lintegral_mix μ T (hf.mul hg)).trans ?_
  have : ∀ ω η, f (mix T ω η) * g (mix T ω η) = f ω * g η := fun ω η ↦ by
    rw [hfS fun i hi ↦ mix_notMem (disjoint_left.1 hST hi), hgT fun i hi ↦ mix_mem hi]
  simp only [Pi.mul_apply, this]
  simp_rw [lintegral_const_mul _ hg]
  rw [lintegral_mul_const _ hf]

lemma measure_inter_of_disjoint {S T : Set ι} (hST : Disjoint S T) {E F : Set (∀ i, X i)}
    (hE : MeasurableSet E) (hF : MeasurableSet F) (hES : DependsOn (· ∈ E) S)
    (hFT : DependsOn (· ∈ F) T) : Measure.infinitePi μ (E ∩ F) =
      Measure.infinitePi μ E * Measure.infinitePi μ F := by
  have h := lintegral_mul_of_disjoint μ hST (f := E.indicator 1) (g := F.indicator 1)
    (measurable_one.indicator hE) (measurable_one.indicator hF)
    (fun ω ω' h ↦ by
      have : (ω ∈ E) = (ω' ∈ E) := hES h
      by_cases h' : ω ∈ E
      · rw [indicator_of_mem h', indicator_of_mem (this ▸ h')]; rfl
      · rw [indicator_of_notMem h', indicator_of_notMem (this ▸ h')])
    (fun ω ω' h ↦ by
      have : (ω ∈ F) = (ω' ∈ F) := hFT h
      by_cases h' : ω ∈ F
      · rw [indicator_of_mem h', indicator_of_mem (this ▸ h')]; rfl
      · rw [indicator_of_notMem h', indicator_of_notMem (this ▸ h')])
  rw [lintegral_indicator_one hE, lintegral_indicator_one hF] at h
  rw [← h, ← lintegral_indicator_one (hE.inter hF)]
  congr 1
  ext ω
  rw [inter_indicator_one]; rfl

end Mix

/-! ## Labels on the edges of a graph -/

variable {V : Type*} {G : SimpleGraph V}

lemma uniform_closed {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (volume : Measure unitInterval) {u | p < (u : ℝ)} = ENNReal.ofReal (1 - p) := by
  have := unitInterval.volume_Ioi (x := ⟨p, h0, h1⟩)
  exact this

/-- All edges in a finite set are closed. -/
lemma law_closed {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (s : Finset G.edgeSet) :
    law G {ω | ∀ e ∈ s, p < (ω e : ℝ)} = ENNReal.ofReal (1 - p) ^ s.card := by
  have : {ω : Labels G | ∀ e ∈ s, p < (ω e : ℝ)} =
      (s : Set G.edgeSet).pi fun _ ↦ {u : unitInterval | p < (u : ℝ)} := rfl
  rw [this, law, Measure.infinitePi_pi _ fun i _ ↦
    measurableSet_lt measurable_const measurable_subtype_coe]
  rw [Finset.prod_const, uniform_closed h0 h1]

lemma measurableSet_closed {p : ℝ} (e : G.edgeSet) :
    MeasurableSet {ω : Labels G | p < (ω e : ℝ)} :=
  measurableSet_lt measurable_const (measurable_subtype_coe.comp (measurable_pi_apply e))

/-- The labels that are translated by an automorphism. -/
noncomputable def shift (g : G ≃g G) : Labels G ≃ᵐ Labels G :=
  MeasurableEquiv.piCongrLeft (fun _ ↦ unitInterval) g.mapEdgeSet.symm

lemma shift_apply (g : G ≃g G) (ω : Labels G) (e : G.edgeSet) :
    shift g ω e = ω (g.mapEdgeSet e) := by
  have := Equiv.piCongrLeft_apply_apply (fun _ : G.edgeSet ↦ unitInterval) g.mapEdgeSet.symm ω
    (g.mapEdgeSet e)
  rwa [Equiv.symm_apply_apply] at this

lemma measurePreserving_shift (g : G ≃g G) : MeasurePreserving (shift g) (law G) (law G) :=
  ⟨(shift g).measurable, Measure.infinitePi_map_piCongrLeft
    (fun _ : G.edgeSet ↦ (volume : Measure unitInterval)) g.mapEdgeSet.symm⟩

lemma law_shift (g : G ≃g G) (E : Set (Labels G)) : law G (shift g ⁻¹' E) = law G E :=
  (measurePreserving_shift g).measure_preimage_equiv E

lemma openGraph_adj {ω : Labels G} {p : ℝ} {x y : V} :
    (openGraph ω p).Adj x y ↔ ∃ h : G.Adj x y, (ω ⟨s(x, y), h⟩ : ℝ) ≤ p := Iff.rfl

lemma openGraph_shift (g : G ≃g G) (ω : Labels G) (p : ℝ) (x y : V) :
    (openGraph (shift g ω) p).Adj x y ↔ (openGraph ω p).Adj (g x) (g y) := by
  rw [openGraph_adj, openGraph_adj]
  constructor
  · rintro ⟨h, hU⟩
    refine ⟨g.map_adj_iff.2 h, ?_⟩
    rwa [shift_apply] at hU
  · rintro ⟨h, hU⟩
    refine ⟨g.map_adj_iff.1 h, ?_⟩
    rw [shift_apply]; exact hU

lemma measurableSet_openAdj (p : ℝ) (x y : V) :
    MeasurableSet {ω : Labels G | (openGraph ω p).Adj x y} := by
  by_cases h : G.Adj x y
  · have : {ω : Labels G | (openGraph ω p).Adj x y} = {ω | (ω ⟨s(x, y), h⟩ : ℝ) ≤ p} := by
      ext ω; exact ⟨fun ⟨_, h'⟩ ↦ h', fun h' ↦ ⟨h, h'⟩⟩
    rw [this]
    exact measurableSet_le (measurable_subtype_coe.comp (measurable_pi_apply _)) measurable_const
  · have : {ω : Labels G | (openGraph ω p).Adj x y} = ∅ := by
      ext ω; exact ⟨fun ⟨h', _⟩ ↦ h h', fun h' ↦ h'.elim⟩
    rw [this]; exact .empty

/-- If adjacency in a random graph is measurable, then so is connection. -/
lemma measurableSet_reachable [Countable V] {Ω : Type*} [MeasurableSpace Ω]
    {H : Ω → SimpleGraph V} (hH : ∀ x y, MeasurableSet {ω | (H ω).Adj x y}) (x y : V) :
    MeasurableSet {ω | (H ω).Reachable x y} := by
  have hn : ∀ (n : ℕ) (x y : V),
      MeasurableSet {ω | ∃ q : (H ω).Walk x y, q.length = n} := by
    intro n
    induction n with
    | zero =>
      intro x y
      by_cases h : x = y
      · subst h
        convert MeasurableSet.univ
        ext ω; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨.nil, rfl⟩⟩
      · convert MeasurableSet.empty
        ext ω
        exact ⟨fun ⟨q, hq⟩ ↦ h (SimpleGraph.Walk.eq_of_length_eq_zero hq), fun h ↦ h.elim⟩
    | succ n ih =>
      intro x y
      have : {ω | ∃ q : (H ω).Walk x y, q.length = n + 1} =
          ⋃ z, {ω | (H ω).Adj x z} ∩ {ω | ∃ q : (H ω).Walk z y, q.length = n} := by
        ext ω
        simp only [mem_iUnion, mem_inter_iff, mem_ofPred]
        constructor
        · rintro ⟨q, hq⟩
          cases q with
          | nil => simp at hq
          | cons h q => exact ⟨_, h, q, by simpa using hq⟩
        · rintro ⟨z, h, q, hq⟩
          exact ⟨.cons h q, by simp [hq]⟩
      rw [this]
      exact .iUnion fun z ↦ (hH x z).inter (ih z y)
  have : {ω | (H ω).Reachable x y} = ⋃ n, {ω | ∃ q : (H ω).Walk x y, q.length = n} := by
    ext ω
    simp only [mem_iUnion, mem_ofPred]
    exact ⟨fun ⟨q⟩ ↦ ⟨_, q, rfl⟩, fun ⟨_, q, _⟩ ↦ ⟨q⟩⟩
  rw [this]
  exact .iUnion fun n ↦ hn n x y

lemma measurableSet_infinite [Countable V] {Ω : Type*} [MeasurableSpace Ω] {S : Ω → Set V}
    (hS : ∀ y, MeasurableSet {ω | y ∈ S ω}) : MeasurableSet {ω | (S ω).Infinite} := by
  have : {ω | (S ω).Infinite} = ⋂ F : Finset V, ⋃ y ∈ (F : Set V)ᶜ, {ω | y ∈ S ω} := by
    ext ω
    simp only [mem_iInter, mem_iUnion, mem_ofPred, exists_prop]
    constructor
    · intro h F
      obtain ⟨y, h1, h2⟩ := h.exists_notMem_finset F
      exact ⟨y, h2, h1⟩
    · intro h hf
      obtain ⟨y, h1, h2⟩ := h hf.toFinset
      exact h1 (hf.mem_toFinset.2 h2)
  rw [this]
  exact .iInter fun F ↦ .biUnion (to_countable _) fun y _ ↦ hS y

end MinimalSpanningForests
