import Conjectures.MetricCompletionsInd.CoveringDimension
import Conjectures.MetricCompletionsInd.Embedding
import Conjectures.MetricCompletionsInd.Lavrentieff

/-!
# Metrizable spaces whose completions all have larger small inductive dimension

This file formalizes `results/metric-completions-ind/PROOF.md`.

* `theorem_1`: for every `n` there is a metrizable space `Y` with `ind Y = 0` and `dim Y = n` such
  that every completely metrizable space that contains `Y` contains a copy of the cube `[0,1]^n`.
* `corollary_2`: there is a metrizable space `Y` with `ind Y = 0` such that every completely
  metrizable space that contains `Y` has infinite small inductive dimension and contains a copy of
  every finite-dimensional separable metrizable space.
* `corollary_2_completions`: the same statement for the completions of `Y`.
* `kulesza_question_2`: there is a metric space no completion of which preserves `ind`.

Lemmas 1–6 of the text are `lemma_1`, `lemma_2` (`Cuts.lean`) and `CutSystem.lemma_3`, …,
`CutSystem.lemma_6` (`Space.lean`). The dimension `ind` is `smallInductiveDimension` of Mathlib, and
`dim` is the covering dimension `WeakSelectionsMetrizable.covDim`, defined by finite open covers.

No published theorem is assumed. The theorem of Lavrentieff (`Lavrentieff.lean`), the equalities
`ind I^n = dim I^n = n` (`CubeDimension.lean`), the theorem on unions of zero-dimensional subspaces
(`Decomposition.lean`) and the embedding theorem of Menger and Nöbeling (`Embedding.lean`) are
proved in the submodules.
-/

open Set Topology WeakSelectionsMetrizable

namespace MetricCompletionsInd

universe u v

/-- The space `Y_n` for the cube `I^n`. -/
def SpaceY (n : ℕ) : Type := (nonempty_cutSystem n).some.Y

noncomputable instance (n : ℕ) : TopologicalSpace (SpaceY n) :=
  inferInstanceAs (TopologicalSpace (nonempty_cutSystem n).some.Y)

instance (n : ℕ) : TopologicalSpace.MetrizableSpace (SpaceY n) :=
  inferInstanceAs (TopologicalSpace.MetrizableSpace (nonempty_cutSystem n).some.Y)

instance (n : ℕ) : Nonempty (SpaceY n) :=
  inferInstanceAs (Nonempty (nonempty_cutSystem n).some.Y)

theorem zeroDim_spaceY (n : ℕ) : ZeroDim (SpaceY n) := (nonempty_cutSystem n).some.zeroDim

theorem ind_spaceY (n : ℕ) : smallInductiveDimension (SpaceY n) = 0 :=
  (nonempty_cutSystem n).some.lemma_5

/-- `dim Y_n = n`. -/
theorem covDim_spaceY (n : ℕ) : covDim (SpaceY n) = n := by
  refine le_antisymm (covDim_le_iff.2 ?_) ?_
  · obtain ⟨Z, h1, h2⟩ := cube_decomposition n
    exact (nonempty_cutSystem n).some.dimLE_Y Z h1 h2
  · cases n with
    | zero => simp
    | succ n =>
      have h := covDim_le_iff.not.2 (nonempty_cutSystem (n + 1)).some.not_dimLE_Y
      exact_mod_cast Order.add_one_le_of_lt (not_le.1 h)

/-- Every completely metrizable space that contains `Y_n` contains a copy of `I^n`. -/
theorem exists_cube (n : ℕ) {Z : Type u} [TopologicalSpace Z]
    [TopologicalSpace.IsCompletelyMetrizableSpace Z] {e : SpaceY n → Z} (he : IsEmbedding e) :
    ∃ g : Cube n → Z, IsEmbedding g := by
  let S := (nonempty_cutSystem n).some
  have he' : IsEmbedding (fun y : S.Y => e y) := he
  obtain ⟨G, hYG, F, hG, hF, -, -⟩ := lavrentieff he'
  obtain ⟨a, ha⟩ := S.lemma_6 hG hYG
  exact ⟨fun x => F ⟨S.s x a, ha x⟩, hF.comp ((S.isEmbedding_s a).codRestrict G ha)⟩

/-- **Theorem 1.** For every `n` there is a metrizable space `Y` with `ind Y = 0` and `dim Y = n`
such that every completely metrizable space that contains `Y` as a subspace contains a copy of the
cube `I^n`. -/
theorem theorem_1 (n : ℕ) : ∃ (Y : Type) (_ : TopologicalSpace Y),
    TopologicalSpace.MetrizableSpace Y ∧ smallInductiveDimension Y = 0 ∧ covDim Y = n ∧
      ∀ (Z : Type u) [TopologicalSpace Z] [TopologicalSpace.IsCompletelyMetrizableSpace Z]
        (e : Y → Z), IsEmbedding e → ∃ g : Cube n → Z, IsEmbedding g :=
  ⟨SpaceY n, inferInstance, inferInstance, ind_spaceY n, covDim_spaceY n,
    fun _ _ _ _ he => exists_cube n he⟩

/-- Every completely metrizable space that contains `Y_n` has `ind ≥ n`. -/
theorem le_ind_of_embedding (n : ℕ) {Z : Type u} [TopologicalSpace Z]
    [TopologicalSpace.IsCompletelyMetrizableSpace Z] {e : SpaceY n → Z} (he : IsEmbedding e) :
    (n : WithBot ℕ∞) ≤ smallInductiveDimension Z := by
  obtain ⟨g, hg⟩ := exists_cube n he
  rw [← ind_cube n]
  exact hg.isInducing.smallInductiveDimension_le

/-- No completion of `Y_1` preserves `ind`. -/
theorem spaceY_one_completions {Z : Type u} [MetricSpace Z] [CompleteSpace Z] {e : SpaceY 1 → Z}
    (he : IsDenseEmbedding e) : smallInductiveDimension Z ≠ smallInductiveDimension (SpaceY 1) := by
  intro h
  have h1 := le_ind_of_embedding 1 he.isEmbedding
  rw [h, ind_spaceY] at h1
  exact absurd h1 (by decide)

/-- The discrete sum of the spaces `Y_n`, `n ≥ 1`. -/
abbrev SumY : Type := Σ n : ℕ, SpaceY (n + 1)

instance : TopologicalSpace.MetrizableSpace SumY := by
  let := fun n => TopologicalSpace.metrizableSpaceMetric (SpaceY (n + 1))
  let : MetricSpace SumY := Metric.Sigma.metricSpace
  infer_instance

/-- The inclusion of `Y_(n+1)` in the sum. -/
def incl (n : ℕ) (y : SpaceY (n + 1)) : SumY := ⟨n, y⟩

theorem isOpenEmbedding_incl (n : ℕ) : IsOpenEmbedding (incl n) :=
  IsOpenEmbedding.sigmaMk (σ := fun n : ℕ => SpaceY (n + 1))

theorem isClosedMap_incl (n : ℕ) : IsClosedMap (incl n) :=
  isClosedMap_sigmaMk (σ := fun n : ℕ => SpaceY (n + 1))

theorem ind_sumY : smallInductiveDimension SumY = 0 := by
  refine smallInductiveDimension_eq 0 (zeroDimensionalSpace_iff_isTopologicalBasis_isClopen.2
    (zeroDim_iff.2 ?_)) ?_
  · rintro ⟨n, y⟩ O hO hy
    obtain ⟨C, h1, h2, h3⟩ := zeroDim_iff.1 (zeroDim_spaceY (n + 1)) y (incl n ⁻¹' O)
      (hO.preimage (isOpenEmbedding_incl n).continuous) hy
    exact ⟨incl n '' C,
      ⟨isClosedMap_incl n _ h1.isClosed, (isOpenEmbedding_incl n).isOpenMap _ h1.isOpen⟩,
      ⟨y, h2, rfl⟩, image_subset_iff.2 h3⟩
  · obtain ⟨y⟩ := (inferInstance : Nonempty (SpaceY (0 + 1)))
    exact fun h => (hasSmallInductiveDimensionLT_zero_iff.1 h).elim ⟨0, y⟩

/-- A separable metrizable space with finite covering dimension or finite small inductive
dimension embeds in a cube. -/
theorem exists_embedding_cube (X : Type v) [TopologicalSpace X]
    [TopologicalSpace.MetrizableSpace X] [TopologicalSpace.SeparableSpace X]
    (hX : covDim X ≠ ⊤ ∨ smallInductiveDimension X ≠ ⊤) :
    ∃ (n : ℕ) (f : X → Cube (n + 1)), IsEmbedding f := by
  have : SecondCountableTopology X := by
    let := TopologicalSpace.metrizableSpaceMetric X
    exact UniformSpace.secondCountable_of_separable X
  have : ∃ d, DimLE X d := by
    rcases hX with h | h
    · obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.1 h
      exact ⟨d, covDim_le_iff.1 hd.symm.le⟩
    · by_contra! hn
      refine h (eq_top_iff.2 (le_sInf fun a ha => ?_))
      by_contra hlt
      induction a using WithBot.recBotCoe with
      | bot => exact hn 0 (dimLE_of_ind (ha 1 (WithBot.bot_lt_coe _)))
      | coe a =>
        induction a using ENat.recTopCoe with
        | top => exact hlt le_rfl
        | coe a => exact hn a (dimLE_of_ind (ha (a + 1) (by exact_mod_cast Nat.lt_succ_self a)))
  obtain ⟨d, hd⟩ := this
  obtain ⟨f, hf⟩ := menger_nobeling hd
  exact ⟨2 * d, f, hf⟩

/-- **Corollary 2**, for all completely metrizable spaces that contain `Y`. There is a metrizable
space `Y` with `ind Y = 0` such that every completely metrizable space `Z` that contains `Y` as a
subspace satisfies `ind Z = ∞` and contains a copy of every finite-dimensional separable metrizable
space `X`. -/
theorem corollary_2 : ∃ (Y : Type) (_ : TopologicalSpace Y),
    TopologicalSpace.MetrizableSpace Y ∧ smallInductiveDimension Y = 0 ∧
      ∀ (Z : Type u) [TopologicalSpace Z] [TopologicalSpace.IsCompletelyMetrizableSpace Z]
        (e : Y → Z), IsEmbedding e → smallInductiveDimension Z = ⊤ ∧
          ∀ (X : Type v) [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
            [TopologicalSpace.SeparableSpace X],
            (covDim X ≠ ⊤ ∨ smallInductiveDimension X ≠ ⊤) → ∃ g : X → Z, IsEmbedding g := by
  refine ⟨SumY, inferInstance, inferInstance, ind_sumY, fun Z _ _ e he => ⟨?_, fun X _ _ _ hX => ?_⟩⟩
  · refine eq_top_iff.2 (le_sInf fun a ha => ?_)
    have h : ∀ n : ℕ, ¬ a < ((n + 1 : ℕ) : WithBot ℕ∞) := fun n hn =>
      absurd (le_ind_of_embedding (n + 1) (he.comp (isOpenEmbedding_incl n).isEmbedding))
        (not_le.2 (smallInductiveDimension_lt_iff.2 (ha (n + 1) hn)))
    induction a using WithBot.recBotCoe with
    | bot => exact absurd (WithBot.bot_lt_coe _) (h 0)
    | coe a =>
      induction a using ENat.recTopCoe with
      | top => exact le_rfl
      | coe a => exact absurd (by exact_mod_cast Nat.lt_succ_self a) (h a)
  · obtain ⟨n, f, hf⟩ := exists_embedding_cube X hX
    obtain ⟨g, hg⟩ := exists_cube (n + 1) (he.comp (isOpenEmbedding_incl n).isEmbedding)
    exact ⟨g ∘ f, hg.comp hf⟩

/-- **Corollary 2.** There is a metrizable space `Y` with `ind Y = 0` such that every completion `Z`
of `Y` satisfies `ind Z = ∞` and contains a copy of every finite-dimensional separable metrizable
space. A completion is a complete metric space `Z` with a dense embedding `Y → Z`. -/
theorem corollary_2_completions : ∃ (Y : Type) (_ : TopologicalSpace Y),
    TopologicalSpace.MetrizableSpace Y ∧ smallInductiveDimension Y = 0 ∧
      ∀ (Z : Type u) [MetricSpace Z] [CompleteSpace Z] (e : Y → Z), IsDenseEmbedding e →
        smallInductiveDimension Z = ⊤ ∧
          ∀ (X : Type v) [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
            [TopologicalSpace.SeparableSpace X],
            (covDim X ≠ ⊤ ∨ smallInductiveDimension X ≠ ⊤) → ∃ g : X → Z, IsEmbedding g := by
  obtain ⟨Y, tY, h1, h2, h3⟩ := corollary_2.{u, v}
  exact ⟨Y, tY, h1, h2, fun Z _ _ e he => h3 Z e he.isEmbedding⟩

/-- The affirmative answer to **Question 2 of Kulesza**: there is a metric space `Y` such that no
completion of `Y`, for any metric that gives the topology of `Y`, preserves `ind`. -/
theorem kulesza_question_2 : ∃ (Y : Type) (_ : MetricSpace Y), smallInductiveDimension Y = 0 ∧
    ∀ (Z : Type u) [MetricSpace Z] [CompleteSpace Z] (e : Y → Z), IsDenseEmbedding e →
      smallInductiveDimension Z ≠ smallInductiveDimension Y := by
  let := TopologicalSpace.metrizableSpaceMetric (SpaceY 1)
  exact ⟨SpaceY 1, this, ind_spaceY 1, fun Z _ _ e he => spaceY_one_completions he⟩

/-- The completion of `SumY` for any metric that gives its topology has infinite `ind`. -/
theorem ind_completion_sumY (d : MetricSpace SumY)
    (hd : d.toUniformSpace.toTopologicalSpace = inferInstanceAs (TopologicalSpace SumY)) :
    smallInductiveDimension (@UniformSpace.Completion SumY d.toUniformSpace) = ⊤ := by
  have h : @IsEmbedding SumY _ (inferInstanceAs (TopologicalSpace SumY)) _
      (@UniformSpace.Completion.coe' SumY d.toUniformSpace) := by
    rw [← hd]
    exact (@UniformSpace.Completion.isUniformEmbedding_coe SumY d.toUniformSpace _).isEmbedding
  refine eq_top_iff.2 (le_sInf fun a ha => ?_)
  have h2 : ∀ n : ℕ, ¬ a < ((n + 1 : ℕ) : WithBot ℕ∞) := fun n hn =>
    absurd (le_ind_of_embedding (n + 1) (h.comp (isOpenEmbedding_incl n).isEmbedding))
      (not_le.2 (smallInductiveDimension_lt_iff.2 (ha (n + 1) hn)))
  induction a using WithBot.recBotCoe with
  | bot => exact absurd (WithBot.bot_lt_coe _) (h2 0)
  | coe a =>
    induction a using ENat.recTopCoe with
    | top => exact le_rfl
    | coe a => exact absurd (by exact_mod_cast Nat.lt_succ_self a) (h2 a)

/-- The completion of `Y_1` for any metric that gives its topology has `ind ≥ 1`. -/
theorem one_le_ind_completion_spaceY (d : MetricSpace (SpaceY 1))
    (hd : d.toUniformSpace.toTopologicalSpace =
      inferInstanceAs (TopologicalSpace (SpaceY 1))) :
    1 ≤ smallInductiveDimension (@UniformSpace.Completion (SpaceY 1) d.toUniformSpace) := by
  have h : @IsEmbedding (SpaceY 1) _ (inferInstanceAs (TopologicalSpace (SpaceY 1))) _
      (@UniformSpace.Completion.coe' (SpaceY 1) d.toUniformSpace) := by
    rw [← hd]
    exact (@UniformSpace.Completion.isUniformEmbedding_coe _ d.toUniformSpace _).isEmbedding
  exact_mod_cast le_ind_of_embedding 1 h

/-- The covering dimension of a closed subspace is not larger. -/
theorem dimLE_of_isClosedEmbedding {X : Type u} {T : Type v} [TopologicalSpace X]
    [TopologicalSpace T] {f : T → X} (hf : IsClosedEmbedding f) {n : ℕ} (h : DimLE X n) :
    DimLE T n := by
  refine dimLE_of_shrink fun ι _ U hU hc => ?_
  choose O hO hOU using fun i => hf.isInducing.isOpen_iff.1 (hU i)
  obtain ⟨W, w1, w2, w3, w4⟩ := h.shrink (fun o : Option ι => o.elim (range f)ᶜ O)
    (by rintro (_ | i); exacts [hf.isClosed_range.isOpen_compl, hO i])
    (by
      refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
      by_cases hx : x ∈ range f
      · obtain ⟨t, rfl⟩ := hx
        obtain ⟨i, hi⟩ := mem_iUnion.1 (hc ▸ mem_univ t)
        exact ⟨some i, by rw [← hOU i] at hi; exact hi⟩
      · exact ⟨none, hx⟩)
  refine ⟨fun i => f ⁻¹' W (some i), fun i => (w1 _).preimage hf.continuous,
    fun i t ht => hOU i ▸ w2 (some i) ht, eq_univ_of_forall fun t => ?_, fun t => ?_⟩
  · obtain ⟨_ | i, hi⟩ := mem_iUnion.1 (w3 ▸ mem_univ (f t))
    · exact absurd (mem_range_self t) (w2 none hi)
    · exact mem_iUnion.2 ⟨i, hi⟩
  · rw [← (Option.some_injective ι).encard_image]
    refine (encard_le_encard ?_).trans (w4 (f t))
    rintro _ ⟨i, hi, rfl⟩
    exact hi

/-- The space of Corollary 2 has `ind = 0` and infinite covering dimension. -/
theorem covDim_sumY : covDim SumY = ⊤ := by
  by_contra h
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.1 h
  have h1 := dimLE_of_isClosedEmbedding
    (IsClosedEmbedding.of_continuous_injective_isClosedMap (isOpenEmbedding_incl d).continuous
      (isOpenEmbedding_incl d).injective (isClosedMap_incl d)) (covDim_le_iff.1 hd.symm.le)
  have h2 := covDim_le_iff.2 h1
  rw [covDim_spaceY] at h2
  exact absurd (by exact_mod_cast h2 : d + 1 ≤ d) (by omega)

end MetricCompletionsInd
