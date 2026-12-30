import Conjectures.HausdorffMeasuresPlaneLine.Continuum
import Conjectures.HausdorffMeasuresPlaneLine.Contradiction
import Conjectures.HausdorffMeasuresPlaneLine.Transfer

/-!
# Hausdorff measures of proportional dimensions on the plane and on the line

Fremlin asks whether the plane with one-dimensional Hausdorff measure and the line with
half-dimensional Hausdorff measure are isomorphic measure spaces (*Measure Theory* 471Z(a),
Problem GU). The domains of the measures are the σ-algebras of Carathéodory measurable sets.

* `exists_isomorphism_of_continuum_hypothesis`: under the continuum hypothesis they are isomorphic.
* `not_exists_isomorphism_of_nonN_lt_covN`: if some subset of `[0, 1]` that is not null has fewer
  points than the number of null sets needed to cover `[0, 1]`, they are not isomorphic.
* `IsIsomorphism.not_measurable` and `IsIsomorphism.not_measurable_symm`: no isomorphism is a Borel
  map, in either direction.
* `not_exists_isomorphism_onto_range_of_nonN_lt_covN` and `IsIsomorphismOntoRange.not_measurable`:
  the last two statements also hold for isomorphisms onto a subset of the line.

The hypotheses on cardinals are hypotheses of the theorems. Their consistency is not formalized.
-/

open MeasureTheory Set Filter Topology Cardinal
open scoped ENNReal

namespace HausdorffMeasuresPlaneLine

/-- The least cardinal of a subset of `[0, 1]` that is not a null set. -/
noncomputable def nonN : Cardinal.{0} :=
  sInf {κ | ∃ A : Set ℝ, A ⊆ Icc 0 1 ∧ volume A ≠ 0 ∧ #A = κ}

/-- The least number of null subsets of `[0, 1]` that cover `[0, 1]`. -/
noncomputable def covN : Cardinal.{0} :=
  sInf {κ | ∃ 𝒩 : Set (Set ℝ), (∀ N ∈ 𝒩, N ⊆ Icc 0 1 ∧ volume N = 0) ∧ ⋃₀ 𝒩 = Icc 0 1 ∧ #𝒩 = κ}

/-- `g` is an isomorphism of the plane with one-dimensional Hausdorff measure onto its range with
the subspace measure of half-dimensional Hausdorff measure. The measurable subsets of the range are
the traces of the Carathéodory measurable subsets of the line, and their measure is the outer
measure. -/
structure IsIsomorphismOntoRange (g : Plane → ℝ) : Prop where
  injective : Function.Injective g
  /-- `g` and its inverse map measurable sets to measurable sets. -/
  cara_iff : ∀ A : Set Plane, (∃ F, Cara (1 / 2) F ∧ g '' A = F ∩ range g) ↔ Cara 1 A
  /-- `g` preserves the measure of measurable sets. -/
  measure_image : ∀ A : Set Plane, Cara 1 A → μH[1 / 2] (g '' A) = μH[1] A

/-- An isomorphism onto the line is an isomorphism onto its range. -/
theorem IsIsomorphism.ontoRange {g : Plane ≃ ℝ} (hg : IsIsomorphism g) :
    IsIsomorphismOntoRange g where
  injective := g.injective
  cara_iff A := by
    rw [← hg.cara_iff]
    simp only [g.surjective.range_eq, inter_univ]
    exact ⟨fun ⟨F, hF, h⟩ => h ▸ hF, fun h => ⟨_, h, rfl⟩⟩
  measure_image := hg.measure_image

theorem IsIsomorphismOntoRange.cara_preimage {g : Plane → ℝ} (hg : IsIsomorphismOntoRange g)
    {F : Set ℝ} (hF : Cara (1 / 2) F) : Cara 1 (g ⁻¹' F) :=
  (hg.cara_iff _).1 ⟨F, hF, image_preimage_eq_inter_range⟩

/-- An isomorphism preserves the outer measure of every set. -/
theorem IsIsomorphismOntoRange.outer {g : Plane → ℝ} (hg : IsIsomorphismOntoRange g)
    (A : Set Plane) : μH[1 / 2] (g '' A) = μH[1] A := by
  apply le_antisymm
  · calc μH[1 / 2] (g '' A) ≤ μH[1 / 2] (g '' toMeasurable μH[1] A) :=
          measure_mono (image_mono (subset_toMeasurable _ _))
      _ = μH[1] A := by
          rw [hg.measure_image _ (cara_of_measurableSet (measurableSet_toMeasurable _ _)),
            measure_toMeasurable]
  · set F := toMeasurable (μH[1 / 2] : Measure ℝ) (g '' A)
    calc μH[1] A ≤ μH[1] (g ⁻¹' F) :=
          measure_mono fun x hx => subset_toMeasurable _ _ (mem_image_of_mem g hx)
      _ = μH[1 / 2] (g '' (g ⁻¹' F)) := (hg.measure_image _ (hg.cara_preimage
          (cara_of_measurableSet (measurableSet_toMeasurable _ _)))).symm
      _ ≤ μH[1 / 2] F := measure_mono (image_preimage_subset _ _)
      _ = _ := measure_toMeasurable _

/-- If `nonN < covN`, a nonnull set of the least cardinal provides an index type for the
construction. -/
theorem exists_index (hN : nonN < covN) :
    ∃ T : Type, Nonempty (T ≃ T × T) ∧ NoCover T ∧ ∃ x : T → ℝ, Meets volume x := by
  obtain ⟨A, -, hA0, hA⟩ := csInf_mem (s := {κ : Cardinal.{0} |
    ∃ A : Set ℝ, A ⊆ Icc 0 1 ∧ volume A ≠ 0 ∧ #A = κ}) ⟨_, Icc 0 1, Subset.rfl, by simp, rfl⟩
  have hinf : Infinite A := by
    by_contra hc
    exact hA0 (Set.Finite.measure_zero (not_infinite_iff_finite.1 hc) _)
  have he : Nonempty (A ≃ A × A) := by
    refine Cardinal.eq.1 ?_
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mul_eq_self (Cardinal.aleph0_le_mk A)]
  have hT : NoCover A := by
    intro N hN0
    by_contra hc
    push Not at hc
    refine (hN.trans_le (csInf_le' (a := #(range fun t : A => ((↑) : unitInterval → ℝ) '' N t))
      ⟨_, ?_, ?_, rfl⟩)).not_ge (Cardinal.mk_range_le.trans hA.le)
    · rintro _ ⟨t, rfl⟩
      refine ⟨?_, ?_⟩
      · rintro _ ⟨x, -, rfl⟩; exact x.2
      · rw [volume_image_subtype_coe measurableSet_Icc, hN0]
    · ext x
      simp only [sUnion_range, mem_iUnion]
      constructor
      · rintro ⟨t, y, -, rfl⟩; exact y.2
      · intro hx
        obtain ⟨t, ht⟩ := hc ⟨x, hx⟩
        exact ⟨t, _, ht, rfl⟩
  exact ⟨A, he, hT, exists_meets (a₀ := ((↑) : A → ℝ)) (by rwa [Subtype.range_coe])⟩

section Transport

variable {g : Plane → ℝ}

theorem outer_complex (h : ∀ A : Set Plane, μH[1 / 2] (g '' A) = μH[1] A) (A : Set ℂ) :
    μH[1 / 2] ((g ∘ planeEquiv.symm) '' A) = μH[1] A := by
  rw [image_comp, h]
  exact planeEquiv.symm.hausdorffMeasure_image _ _

theorem cara_complex {A : Set Plane} (h : Cara 1 A) : Cara 1 (planeEquiv.symm ⁻¹' A) := by
  rw [cara_iff] at h ⊢
  intro T
  have h1 : ∀ B : Set ℂ, μH[1] (planeEquiv.symm '' B) = μH[1] B := fun B =>
    planeEquiv.symm.hausdorffMeasure_image _ _
  have h2 := h (planeEquiv.symm '' T)
  rwa [← image_inter_preimage, ← image_sdiff_preimage, h1, h1, h1] at h2

/-- A Borel map from the plane to the line does not preserve the outer measures of all sets. -/
theorem not_outer_of_measurable (hg : Measurable g) :
    ¬ ∀ A : Set Plane, μH[1 / 2] (g '' A) = μH[1] A := fun h =>
  not_agrees (hg.comp planeEquiv.symm.continuous.measurable) (outer_complex h) (agrees_self _)

/-- If `nonN < covN`, there is no map `g` from the plane to the line that preserves the outer
measures of all sets and for which the preimages of Borel sets are measurable. -/
theorem not_outer_of_nonN_lt_covN (hN : nonN < covN)
    (hM : ∀ O : Set ℝ, MeasurableSet O → Cara 1 (g ⁻¹' O)) :
    ¬ ∀ A : Set Plane, μH[1 / 2] (g '' A) = μH[1] A := by
  intro h
  obtain ⟨T, ⟨e⟩, hT, x, hx⟩ := exists_index hN
  have hM' : ∀ O : Set ℝ, MeasurableSet O → Cara 1 ((g ∘ planeEquiv.symm) ⁻¹' O) := fun O hO => by
    rw [preimage_comp]; exact cara_complex (hM O hO)
  obtain ⟨G, hG, hgG⟩ := exists_agrees hM' e hT hx
  exact not_agrees hG (outer_complex h) hgG

end Transport

/-- **Part 2 of the theorem.** If the least cardinal of a set that is not null is less than the least
number of null sets that cover `[0, 1]`, then the two measure spaces are not isomorphic. -/
theorem not_exists_isomorphism_of_nonN_lt_covN (h : nonN < covN) :
    ¬ ∃ g : Plane ≃ ℝ, IsIsomorphism g := fun ⟨_, hg⟩ =>
  not_outer_of_nonN_lt_covN h
    (fun _ hO => hg.ontoRange.cara_preimage (cara_of_measurableSet hO)) hg.ontoRange.outer

/-- **Part 3 of the theorem.** No isomorphism of the two measure spaces is a Borel map. -/
theorem IsIsomorphism.not_measurable {g : Plane ≃ ℝ} (hg : IsIsomorphism g) : ¬ Measurable g :=
  fun h => not_outer_of_measurable h hg.ontoRange.outer

/-- The inverse of an isomorphism is not a Borel map either. -/
theorem IsIsomorphism.not_measurable_symm {g : Plane ≃ ℝ} (hg : IsIsomorphism g) :
    ¬ Measurable g.symm := fun h => by
  refine hg.not_measurable fun O hO => ?_
  rw [← g.image_symm_eq_preimage]
  exact (h.measurableEmbedding g.symm.injective).measurableSet_image.2 hO

/-- **Remark 2, first statement.** Under the hypothesis of part 2 the plane is not isomorphic to a
subset of the line with the subspace measure. -/
theorem not_exists_isomorphism_onto_range_of_nonN_lt_covN (h : nonN < covN) :
    ¬ ∃ g : Plane → ℝ, IsIsomorphismOntoRange g := fun ⟨_, hg⟩ =>
  not_outer_of_nonN_lt_covN h (fun _ hO => hg.cara_preimage (cara_of_measurableSet hO)) hg.outer

/-- **Remark 2, second statement.** No isomorphism of the plane onto a subset of the line with the
subspace measure is a Borel map. -/
theorem IsIsomorphismOntoRange.not_measurable {g : Plane → ℝ} (hg : IsIsomorphismOntoRange g) :
    ¬ Measurable g := fun h => not_outer_of_measurable h hg.outer

/-- The two hypotheses on cardinals exclude each other. -/
theorem covN_le_nonN_of_continuum_hypothesis (hCH : continuum.{0} = ℵ₁) : covN ≤ nonN :=
  not_lt.1 fun h => not_exists_isomorphism_of_nonN_lt_covN h
    (exists_isomorphism_of_continuum_hypothesis hCH)

/-- An isomorphism is the same as a bijection that preserves the outer measure of every set. -/
theorem isIsomorphism_iff_outer {g : Plane ≃ ℝ} :
    IsIsomorphism g ↔ ∀ A : Set Plane, μH[1 / 2] (g '' A) = μH[1] A :=
  ⟨fun hg => hg.ontoRange.outer, isIsomorphism_of_outer⟩

/-- The inverse of an isomorphism preserves the measure of measurable sets. -/
theorem IsIsomorphism.measure_preimage {g : Plane ≃ ℝ} (hg : IsIsomorphism g) {F : Set ℝ}
    (hF : Cara (1 / 2) F) : Cara 1 (g ⁻¹' F) ∧ μH[1] (g ⁻¹' F) = μH[1 / 2] F := by
  have h : Cara 1 (g ⁻¹' F) := (hg.cara_iff _).1 (by rwa [g.image_preimage])
  exact ⟨h, by rw [← hg.measure_image _ h, g.image_preimage]⟩

/-- The infimum in the definition of `covN` is attained: `[0, 1]` is covered by its points. -/
theorem covN_mem : covN ∈ {κ : Cardinal.{0} | ∃ 𝒩 : Set (Set ℝ),
    (∀ N ∈ 𝒩, N ⊆ Icc 0 1 ∧ volume N = 0) ∧ ⋃₀ 𝒩 = Icc 0 1 ∧ #𝒩 = κ} := by
  refine csInf_mem ⟨_, (fun x : ℝ => ({x} : Set ℝ)) '' Icc 0 1, ?_, ?_, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨singleton_subset_iff.2 hx, Real.volume_singleton⟩
  · rw [sUnion_image, biUnion_of_singleton]

/-- Countably many null sets do not cover `[0, 1]`. -/
theorem aleph0_lt_covN : ℵ₀ < covN := by
  obtain ⟨𝒩, h1, h2, h3⟩ := covN_mem
  rw [← h3]
  by_contra hc
  have hct : 𝒩.Countable := Cardinal.le_aleph0_iff_set_countable.1 (not_lt.1 hc)
  have h4 : volume (⋃₀ 𝒩) = 0 := (measure_sUnion_null_iff hct).2 fun N hN => (h1 N hN).2
  rw [h2, Real.volume_Icc] at h4
  norm_num at h4

/-- Every set of real numbers with fewer than `nonN` points in `[0, 1]` is null there. -/
theorem volume_eq_zero_of_lt_nonN {A : Set ℝ} (hA : A ⊆ Icc 0 1) (h : #A < nonN) :
    volume A = 0 := by
  by_contra hc
  exact h.not_ge (csInf_le' ⟨A, hA, hc, rfl⟩)

/-- Countable sets are null, so `nonN` is uncountable. -/
theorem aleph0_lt_nonN : ℵ₀ < nonN := by
  obtain ⟨A, -, h1, h2⟩ := csInf_mem (s := {κ : Cardinal.{0} |
    ∃ A : Set ℝ, A ⊆ Icc 0 1 ∧ volume A ≠ 0 ∧ #A = κ}) ⟨_, Icc 0 1, Subset.rfl, by simp, rfl⟩
  change #A = nonN at h2
  rw [← h2]
  by_contra hc
  exact h1 ((Cardinal.le_aleph0_iff_set_countable.1 (not_lt.1 hc)).measure_zero _)

end HausdorffMeasuresPlaneLine
