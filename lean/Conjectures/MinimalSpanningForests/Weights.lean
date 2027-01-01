import Conjectures.MinimalSpanningForests.Tools

/-!
# Products of independent factors

Two lemmas on integrals of functions of independent coordinates. They replace the conditioning in
the proof of Lemma 6.
-/

open MeasureTheory Set
open scoped ENNReal

namespace MinimalSpanningForests

variable {ι : Type*} {X : ι → Type*}

lemma dependsOn_mono {β : Type*} {f : (∀ i, X i) → β} {S T : Set ι} (hf : DependsOn f S)
    (h : S ⊆ T) : DependsOn f T := fun _ _ h' ↦ hf fun i hi ↦ h' i (h hi)

lemma dependsOn_mul {f g : (∀ i, X i) → ℝ≥0∞} {S : Set ι} (hf : DependsOn f S)
    (hg : DependsOn g S) : DependsOn (fun ω ↦ f ω * g ω) S := fun ω ω' h ↦ by
  change f ω * g ω = f ω' * g ω'
  rw [hf h, hg h]

lemma dependsOn_prod {J : Type*} {s : Finset J} {f : J → (∀ i, X i) → ℝ≥0∞} {S : Set ι}
    (hf : ∀ j ∈ s, DependsOn (f j) S) : DependsOn (fun ω ↦ ∏ j ∈ s, f j ω) S := fun _ _ h ↦
  Finset.prod_congr rfl fun j hj ↦ hf j hj h

lemma dependsOn_indicator {E : Set (∀ i, X i)} {S : Set ι} (hE : DependsOn (· ∈ E) S) :
    DependsOn (E.indicator (1 : (∀ i, X i) → ℝ≥0∞)) S := fun ω ω' h ↦ by
  classical
  have : (ω ∈ E) = (ω' ∈ E) := hE h
  simp only [indicator_apply, this, Pi.one_apply]

lemma indicator_biInter {Ω J : Type*} (s : Finset J) (E : J → Set Ω) (ω : Ω) :
    (⋂ j ∈ s, E j).indicator (1 : Ω → ℝ≥0∞) ω = ∏ j ∈ s, (E j).indicator 1 ω := by
  classical
  by_cases h : ∀ j ∈ s, ω ∈ E j
  · rw [indicator_of_mem (mem_iInter₂.2 h), Finset.prod_eq_one fun j hj ↦ indicator_of_mem (h j hj) _]
    rfl
  · rw [indicator_of_notMem (mt mem_iInter₂.1 h)]
    push Not at h
    obtain ⟨j, hj, h⟩ := h
    exact (Finset.prod_eq_zero hj (indicator_of_notMem h _)).symm

open scoped Classical in
/-- The function that is `r` on `O` and `1` elsewhere. -/
noncomputable def wgt (r : ℝ≥0∞) (O : Set (∀ i, X i)) (ω : ∀ i, X i) : ℝ≥0∞ :=
  if ω ∈ O then r else 1

lemma dependsOn_wgt {r : ℝ≥0∞} {E : Set (∀ i, X i)} {S : Set ι} (hE : DependsOn (· ∈ E) S) :
    DependsOn (wgt r E) S := fun ω ω' h ↦ by
  have : ω ∈ E ↔ ω' ∈ E := (hE h).to_iff
  unfold wgt
  by_cases h' : ω ∈ E
  · rw [ite_eq_left h', ite_eq_left (this.1 h')]
  · rw [ite_eq_right h', ite_eq_right (mt this.2 h')]

variable [∀ i, MeasurableSpace (X i)]

lemma measurable_wgt {r : ℝ≥0∞} {E : Set (∀ i, X i)} (hE : MeasurableSet E) :
    Measurable (wgt r E) := Measurable.ite hE measurable_const measurable_const

variable (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]

lemma lintegral_ind_le {f g : (∀ i, X i) → ℝ≥0∞} {S T : Set ι} (hST : Disjoint T S)
    (hf : Measurable f) (hfT : DependsOn f T) {O C G : Set (∀ i, X i)} (hO : MeasurableSet O)
    (hOT : DependsOn (· ∈ O) T) (hC : MeasurableSet C) (hCS : DependsOn (· ∈ C) S)
    (hG : MeasurableSet G) (hGS : DependsOn (· ∈ G) S) {r c : ℝ≥0∞}
    (h1 : Measure.infinitePi μ (C ∩ G) ≤ r * c) (h2 : Measure.infinitePi μ G ≤ c)
    (hg : ∀ ω, g ω ≤ ({ω | ω ∈ O → ω ∈ C} ∩ G).indicator 1 ω) :
    ∫⁻ ω, f ω * g ω ∂Measure.infinitePi μ ≤ c * ∫⁻ ω, f ω * wgt r O ω ∂Measure.infinitePi μ := by
  classical
  have e1 : ∀ ω, f ω * g ω ≤ f ω * O.indicator 1 ω * (C ∩ G).indicator 1 ω +
      f ω * Oᶜ.indicator 1 ω * G.indicator 1 ω := by
    intro ω
    refine (mul_le_mul_right (hg ω) (f ω)).trans ?_
    by_cases hω : ω ∈ O <;> by_cases hC' : ω ∈ C <;> by_cases hG' : ω ∈ G <;>
      simp [hω, hC', hG']
  have e2 : ∀ ω, f ω * wgt r O ω =
      r * (f ω * O.indicator 1 ω) + f ω * Oᶜ.indicator 1 ω := by
    intro ω
    by_cases hω : ω ∈ O <;> simp [wgt, hω, mul_comm]
  have m1 : Measurable fun ω ↦ f ω * O.indicator 1 ω := hf.mul (measurable_one.indicator hO)
  have m2 : Measurable fun ω ↦ f ω * Oᶜ.indicator 1 ω := hf.mul (measurable_one.indicator hO.compl)
  have d1 : DependsOn (fun ω ↦ f ω * O.indicator 1 ω) T :=
    dependsOn_mul hfT (dependsOn_indicator hOT)
  have d2 : DependsOn (fun ω ↦ f ω * Oᶜ.indicator 1 ω) T :=
    dependsOn_mul hfT (dependsOn_indicator fun ω ω' h ↦ by
      have : (ω ∈ O) = (ω' ∈ O) := hOT h
      exact congrArg Not this)
  have d3 : DependsOn (· ∈ C ∩ G) S := fun ω ω' h ↦ by
    have a : (ω ∈ C) = (ω' ∈ C) := hCS h
    have b : (ω ∈ G) = (ω' ∈ G) := hGS h
    exact congrArg₂ And a b
  calc ∫⁻ ω, f ω * g ω ∂Measure.infinitePi μ
      ≤ ∫⁻ ω, f ω * O.indicator 1 ω * (C ∩ G).indicator 1 ω +
        f ω * Oᶜ.indicator 1 ω * G.indicator 1 ω ∂Measure.infinitePi μ := lintegral_mono e1
    _ = (∫⁻ ω, f ω * O.indicator 1 ω ∂Measure.infinitePi μ) * Measure.infinitePi μ (C ∩ G) +
        (∫⁻ ω, f ω * Oᶜ.indicator 1 ω ∂Measure.infinitePi μ) * Measure.infinitePi μ G := by
      have m3 : Measurable fun ω ↦ f ω * O.indicator 1 ω * (C ∩ G).indicator 1 ω :=
        m1.mul (measurable_one.indicator (hC.inter hG))
      rw [lintegral_add_left m3,
        lintegral_mul_of_disjoint μ hST m1 (measurable_one.indicator (hC.inter hG)) d1
          (dependsOn_indicator d3), lintegral_indicator_one (hC.inter hG),
        lintegral_mul_of_disjoint μ hST m2 (measurable_one.indicator hG) d2
          (dependsOn_indicator hGS), lintegral_indicator_one hG]
    _ ≤ (∫⁻ ω, f ω * O.indicator 1 ω ∂Measure.infinitePi μ) * (r * c) +
        (∫⁻ ω, f ω * Oᶜ.indicator 1 ω ∂Measure.infinitePi μ) * c := by gcongr
    _ = c * ∫⁻ ω, f ω * wgt r O ω ∂Measure.infinitePi μ := by
      simp_rw [e2]
      rw [lintegral_add_left (m1.const_mul r), lintegral_const_mul _ m1]
      ring

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- One factor after the other is replaced by its bound. -/
lemma lintegral_prod_le {J : Type*} [DecidableEq J] (s : Finset J)
    {h w : J → (∀ i, X i) → ℝ≥0∞} {F : J → Set ι} {c : ℝ≥0∞}
    (hh : ∀ j ∈ s, Measurable (h j)) (hw : ∀ j ∈ s, Measurable (w j))
    (hhF : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → DependsOn (h j) (F i)ᶜ)
    (hwF : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → DependsOn (w j) (F i)ᶜ)
    (hstep : ∀ i ∈ s, ∀ Φ : (∀ i, X i) → ℝ≥0∞, Measurable Φ → DependsOn Φ (F i)ᶜ →
      ∫⁻ ω, Φ ω * h i ω ∂Measure.infinitePi μ ≤ c * ∫⁻ ω, Φ ω * w i ω ∂Measure.infinitePi μ) :
    ∀ Φ : (∀ i, X i) → ℝ≥0∞, Measurable Φ → (∀ i ∈ s, DependsOn Φ (F i)ᶜ) →
      ∫⁻ ω, Φ ω * ∏ i ∈ s, h i ω ∂Measure.infinitePi μ ≤
        c ^ s.card * ∫⁻ ω, Φ ω * ∏ i ∈ s, w i ω ∂Measure.infinitePi μ := by
  induction s using Finset.induction_on with
  | empty => intro Φ _ _; simp
  | insert j s hj ih =>
    intro Φ hΦ hd
    have hsub : ∀ {i}, i ∈ s → i ∈ insert j s := fun h ↦ Finset.mem_insert_of_mem h
    have hjm := Finset.mem_insert_self j s
    have hne : ∀ i ∈ s, i ≠ j := fun i hi e ↦ hj (e ▸ hi)
    have ih' := ih (fun i hi ↦ hh i (hsub hi)) (fun i hi ↦ hw i (hsub hi))
      (fun i hi k hk ↦ hhF i (hsub hi) k (hsub hk)) (fun i hi k hk ↦ hwF i (hsub hi) k (hsub hk))
      (fun i hi ↦ hstep i (hsub hi)) (fun ω ↦ Φ ω * w j ω) (hΦ.mul (hw j hjm))
      fun i hi ↦ dependsOn_mul (hd i (hsub hi)) (hwF i (hsub hi) j hjm (hne i hi))
    simp_rw [Finset.prod_insert hj]
    calc ∫⁻ ω, Φ ω * (h j ω * ∏ i ∈ s, h i ω) ∂Measure.infinitePi μ
        = ∫⁻ ω, (Φ ω * ∏ i ∈ s, h i ω) * h j ω ∂Measure.infinitePi μ :=
          lintegral_congr fun ω ↦ by ring
      _ ≤ c * ∫⁻ ω, (Φ ω * ∏ i ∈ s, h i ω) * w j ω ∂Measure.infinitePi μ :=
          hstep j hjm _ (hΦ.mul (Finset.measurable_prod _ fun i hi ↦ hh i (hsub hi)))
            (dependsOn_mul (hd j hjm) (dependsOn_prod fun i hi ↦
              hhF j hjm i (hsub hi) (hne i hi).symm))
      _ = c * ∫⁻ ω, (Φ ω * w j ω) * ∏ i ∈ s, h i ω ∂Measure.infinitePi μ := by
          congr 1; exact lintegral_congr fun ω ↦ by ring
      _ ≤ c * (c ^ s.card * ∫⁻ ω, (Φ ω * w j ω) * ∏ i ∈ s, w i ω ∂Measure.infinitePi μ) := by
          gcongr
      _ = _ := by
          rw [← mul_assoc, ← pow_succ', Finset.card_insert_of_notMem hj]
          congr 1; exact lintegral_congr fun ω ↦ by ring

end MinimalSpanningForests
