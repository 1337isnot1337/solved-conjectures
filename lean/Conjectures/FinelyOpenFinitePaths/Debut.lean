import Conjectures.FinelyOpenFinitePaths.Defs
import Conjectures.MauldinMatrixSubrings.ContentDim
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Hitting times of Borel sets are measurable

An analytic set is measurable up to a set of measure zero for every finite measure.  Therefore the
hitting time of a Borel set by a process with continuous paths, and the position at that time, are
almost everywhere measurable.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal unitInterval

namespace FinelyOpenFinitePaths

section analytic
open MauldinMatrixSubrings (box exists_box_subset)

/-- Bounds for the terms of the sequences, chosen one after another, keep the measure of the image
large.  This is the argument for the content in `Conjectures.MauldinMatrixSubrings.ContentDim`. -/
lemma exists_bounds {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : (ℕ → ℕ) → X} {c : ℝ≥0∞}
    (h : c < μ (range f)) : ∃ N : ℕ → ℕ, ∀ k, c < μ (f '' box k N) := by
  have step : ∀ (k : ℕ) (N : ℕ → ℕ), c < μ (f '' box k N) →
      ∃ m, c < μ (f '' box (k + 1) (Function.update N k m)) := by
    intro k N hN
    have e : f '' box k N ⊆ ⋃ m, f '' box (k + 1) (Function.update N k m) := by
      rintro _ ⟨x, hx, rfl⟩
      refine mem_iUnion.2 ⟨x k, x, fun i hi => ?_, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · rw [Function.update_of_ne h.ne]; exact hx i h
      · simp
    have hm : Monotone fun m => f '' box (k + 1) (Function.update N k m) := by
      refine fun m m' h => image_mono fun x hx i hi => (hx i hi).trans ?_
      rcases eq_or_ne i k with rfl | h'
      · simpa using h
      · simp [Function.update_of_ne h']
    exact lt_iSup_iff.1 (hN.trans_le ((measure_mono e).trans hm.measure_iUnion.le))
  let S : (k : ℕ) → {N : ℕ → ℕ // c < μ (f '' box k N)} := fun k =>
    Nat.rec ⟨fun _ => 0, by simpa [box] using h⟩
      (fun k N => ⟨Function.update N.1 k (step k N.1 N.2).choose, (step k N.1 N.2).choose_spec⟩) k
  have hS : ∀ k, (S (k + 1)).1 = Function.update (S k).1 k (step k (S k).1 (S k).2).choose :=
    fun k => rfl
  have hst : ∀ i k, i < k → (S k).1 i = (S (i + 1)).1 i := by
    intro i k hik
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hik with h | rfl
      · rw [hS, Function.update_of_ne h.ne, ih h]
      · rfl
  refine ⟨fun i => (S (i + 1)).1 i, fun k => ?_⟩
  have : box k (fun i => (S (i + 1)).1 i) = box k (S k).1 := by
    ext x; exact forall₂_congr fun i hi => by rw [hst i k hi]
  rw [this]; exact (S k).2

lemma isCompact_bounded (N : ℕ → ℕ) : IsCompact {x : ℕ → ℕ | ∀ i, x i ≤ N i} := by
  convert isCompact_univ_pi fun i => (finite_Iic (N i)).isCompact using 1
  ext x; simp [Pi.le_def]

/-- An analytic set is measurable up to a null set. -/
theorem nullMeasurableSet_of_analytic {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] [μ.OuterRegular]
    {A : Set X} (hA : AnalyticSet A) : NullMeasurableSet A μ := by
  rw [AnalyticSet] at hA
  rcases hA with rfl | ⟨f, hf, rfl⟩
  · exact MeasurableSet.empty.nullMeasurableSet
  have key : ∀ c < μ (range f), ∃ K ⊆ range f, IsCompact K ∧ c ≤ μ K := by
    intro c hc
    obtain ⟨N, hN⟩ := exists_bounds hc
    refine ⟨f '' {x | ∀ i, x i ≤ N i}, image_subset_range _ _, (isCompact_bounded N).image hf, ?_⟩
    rw [Set.measure_eq_iInf_isOpen]
    refine le_iInf₂ fun U hU => le_iInf fun hUo => ?_
    obtain ⟨k, hk⟩ := exists_box_subset (hUo.preimage hf) (image_subset_iff.1 hU)
    exact (hN k).le.trans (measure_mono (image_subset_iff.2 hk))
  rcases eq_or_ne (μ (range f)) 0 with h0 | h0
  · exact NullMeasurableSet.of_null h0
  obtain ⟨u, -, hu, hlim⟩ := exists_seq_strictMono_tendsto' (pos_iff_ne_zero.2 h0)
  choose K hK hKc hKm using fun j => key (u j) (hu j).2
  have hL : MeasurableSet (⋃ j, K j) := MeasurableSet.iUnion fun j => (hKc j).measurableSet
  refine hL.nullMeasurableSet.congr (ae_eq_of_subset_of_measure_ge (iUnion_subset hK) ?_
    hL.nullMeasurableSet (measure_ne_top _ _))
  exact le_of_tendsto' hlim fun j => (hKm j).trans (measure_mono (subset_iUnion K j))

end analytic

variable {n : ℕ} {S : Type*} [MeasurableSpace S] {W : ℝ≥0 → S → Eu n} {P : Measure S}
  {A : Set (Eu n)}

omit [MeasurableSpace S] in
lemma hittingTime_lt_iff {ω : S} {a : ℝ≥0∞} :
    hittingTime W A ω < a ↔ ∃ s : ℝ≥0, 0 < s ∧ W s ω ∈ A ∧ (s : ℝ≥0∞) < a := by
  simp only [hittingTime, iInf_lt_iff, exists_prop, and_assoc]

/-- The hitting time of a Borel set is almost everywhere measurable. -/
theorem aemeasurable_hittingTime [IsFiniteMeasure P] (hW : ∀ t, Measurable (W t))
    (hc : ∀ ω, Continuous fun t => W t ω) (hA : MeasurableSet A) :
    AEMeasurable (hittingTime W A) P := by
  have key : ∀ t : ℝ≥0, NullMeasurableSet {ω | hittingTime W A ω < t} P := by
    intro t
    let F : S → C(I, Eu n) := fun ω =>
      ⟨fun p => W (t * ⟨p, p.2.1⟩) ω, (hc ω).comp (by fun_prop)⟩
    have hF : Measurable F := ContinuousMap.measurable_iff_eval.2 fun p => hW _
    have hAn : AnalyticSet {γ : C(I, Eu n) | ∃ p : I, (0 : ℝ≥0) < t * ⟨p, p.2.1⟩ ∧ p < 1 ∧ γ p ∈ A} := by
      have h1 : MeasurableSet {q : C(I, Eu n) × I | (0 : ℝ≥0) < t * ⟨q.2, q.2.2.1⟩ ∧ q.2 < 1 ∧
          q.1 q.2 ∈ A} := by
        refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
        · exact (isOpen_lt continuous_const (by fun_prop)).measurableSet
        · exact (isOpen_lt continuous_snd continuous_const).measurableSet
        · exact (continuous_eval.measurable hA)
      convert h1.analyticSet.image_of_continuous continuous_fst using 1
      ext γ
      simp
    have h2 := (nullMeasurableSet_of_analytic (μ := P.map F) hAn).preimage
      (hF.quasiMeasurePreserving P)
    convert h2 using 1
    ext ω
    rw [mem_ofPred_eq, hittingTime_lt_iff]
    constructor
    · rintro ⟨s, hs, hsA, hst⟩
      have hst' : s < t := by exact_mod_cast hst
      have ht : 0 < t := hs.trans hst'
      have hp : s / t ≤ 1 := (div_le_one ht).2 hst'.le
      have h3 : t * (s / t) = s := mul_div_cancel₀ s ht.ne'
      refine ⟨⟨(s / t : ℝ≥0), (s / t).2, by exact_mod_cast hp⟩, ?_, ?_, ?_⟩
      · change 0 < t * (s / t); rwa [h3]
      · change ((s / t : ℝ≥0) : ℝ) < 1; exact_mod_cast (div_lt_one ht).2 hst'
      · change W (t * (s / t)) ω ∈ A; rwa [h3]
    · rintro ⟨p, h3, h4, h5⟩
      refine ⟨_, h3, h5, ?_⟩
      have h6 : (⟨p, p.2.1⟩ : ℝ≥0) < 1 := h4
      exact_mod_cast mul_lt_of_lt_one_right (pos_of_mul_pos_left h3 zero_le) h6
  have key' : ∀ a : ℝ≥0∞, NullMeasurableSet (hittingTime W A ⁻¹' Iio a) P := by
    intro a
    have h1 : hittingTime W A ⁻¹' Iio a = ⋃ (q : ℚ) (_ : (Real.toNNReal q : ℝ≥0∞) < a),
        {ω | hittingTime W A ω < (Real.toNNReal q : ℝ≥0∞)} := by
      ext ω
      simp only [mem_preimage, mem_Iio, mem_iUnion, exists_prop]
      constructor
      · intro h
        obtain ⟨q, -, h1, h2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 h
        exact ⟨q, h2, h1⟩
      · rintro ⟨q, h1, h2⟩; exact h2.trans h1
    rw [h1]
    exact NullMeasurableSet.iUnion fun q => NullMeasurableSet.iUnion fun _ => key _
  have h1 : Measurable (β := ℝ≥0∞) (α := NullMeasurableSpace S P) (hittingTime W A) :=
    measurable_of_Iio key'
  exact NullMeasurable.aemeasurable h1

/-- The position at the hitting time of a Borel set is almost everywhere measurable. -/
theorem aemeasurable_hittingPoint [IsFiniteMeasure P] (hW : ∀ t, Measurable (W t))
    (hc : ∀ ω, Continuous fun t => W t ω) (hA : MeasurableSet A) :
    AEMeasurable (hittingPoint W A) P := by
  obtain ⟨T, hT, hTe⟩ := aemeasurable_hittingTime (P := P) hW hc hA
  have h1 : Measurable (Function.uncurry W) := measurable_uncurry_of_continuous_of_measurable hc hW
  refine ⟨fun ω => W (T ω).toNNReal ω, h1.comp (hT.ennreal_toNNReal.prodMk measurable_id), ?_⟩
  filter_upwards [hTe] with ω hω
  rw [hittingPoint, hω]

end FinelyOpenFinitePaths
