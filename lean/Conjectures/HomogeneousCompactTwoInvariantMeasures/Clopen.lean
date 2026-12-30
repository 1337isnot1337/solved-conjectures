import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Content
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.InductiveDimension.Classes

/-!
# Radon measures on zero-dimensional compact spaces

Regular finite Borel measures on a compact zero-dimensional Hausdorff space correspond to finitely
additive functions on the clopen sets (`exists_regular_of_clopen`, `ext_of_clopen`). The lemma
`measure_preimage_eq_of_pieces` says that a map preserves the measure if it agrees with measure
preserving bijections on countably many pieces that cover almost everything and have almost disjoint
images.
-/

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HomogeneousCompactTwoInvariantMeasures

section extension

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [ZeroDimensionalSpace X]

/-- The value of a monotone set function on a compact set, computed from clopen supersets. -/
noncomputable def outerVal (F : Set X → ℝ≥0) (K : Set X) : ℝ≥0 :=
  ⨅ V : {V : Set X // IsClopen V ∧ K ⊆ V}, F V.1

instance nonempty_clopen_superset (K : Set X) : Nonempty {V : Set X // IsClopen V ∧ K ⊆ V} :=
  ⟨⟨univ, isClopen_univ, subset_univ _⟩⟩

omit [CompactSpace X] [T2Space X] [ZeroDimensionalSpace X] in
lemma outerVal_le (F : Set X → ℝ≥0) {K V : Set X} (hV : IsClopen V) (h : K ⊆ V) :
    outerVal F K ≤ F V :=
  ciInf_le (OrderBot.bddBelow _) (⟨V, hV, h⟩ : {V : Set X // IsClopen V ∧ K ⊆ V})

omit [CompactSpace X] [T2Space X] [ZeroDimensionalSpace X] in
lemma mono_of_additive {F : Set X → ℝ≥0}
    (hF : ∀ U V, IsClopen U → IsClopen V → Disjoint U V → F (U ∪ V) = F U + F V)
    {U V : Set X} (hU : IsClopen U) (hV : IsClopen V) (h : U ⊆ V) : F U ≤ F V := by
  have := hF U (V \ U) hU (hV.diff hU) disjoint_sdiff_self_right
  rw [union_sdiff_cancel h] at this
  rw [this]
  exact le_self_add

omit [CompactSpace X] [T2Space X] [ZeroDimensionalSpace X] in
lemma outerVal_clopen {F : Set X → ℝ≥0}
    (hF : ∀ U V, IsClopen U → IsClopen V → Disjoint U V → F (U ∪ V) = F U + F V)
    {V : Set X} (hV : IsClopen V) : outerVal F V = F V :=
  le_antisymm (outerVal_le F hV subset_rfl)
    (le_ciInf fun W ↦ mono_of_additive hF hV W.2.1 W.2.2)

/-- A finitely additive function on the clopen subsets of a compact zero-dimensional Hausdorff
space extends to a regular Borel measure. -/
theorem exists_regular_of_clopen [MeasurableSpace X] [BorelSpace X] (F : Set X → ℝ≥0)
    (hF : ∀ U V, IsClopen U → IsClopen V → Disjoint U V → F (U ∪ V) = F U + F V) :
    ∃ μ : Measure X, μ.Regular ∧ ∀ V, IsClopen V → μ V = F V := by
  let c : Content X :=
    { toFun := fun K ↦ outerVal F K
      mono' := fun K₁ K₂ h ↦ le_ciInf fun V ↦ outerVal_le F V.2.1 (h.trans V.2.2)
      sup_disjoint' := by
        intro K₁ K₂ hd h1 h2
        refine le_antisymm (NNReal.le_iInf_add_iInf fun V W ↦ ?_) (le_ciInf fun V ↦ ?_)
        · refine (outerVal_le F (V.2.1.union W.2.1)
            (by rw [Compacts.coe_sup]; exact union_subset_union V.2.2 W.2.2)).trans ?_
          have := hF V.1 (W.1 \ V.1) V.2.1 (W.2.1.diff V.2.1) disjoint_sdiff_self_right
          rw [union_sdiff_self] at this
          rw [this]
          gcongr
          exact mono_of_additive hF (W.2.1.diff V.2.1) W.2.1 sdiff_subset
        · obtain ⟨V, hV0, hV⟩ := V
          obtain ⟨W, hW, hKW, hWK⟩ := exists_clopen_of_closed_subset_open h1 h2.isOpen_compl
            hd.subset_compl_right
          change _ ≤ F V
          rw [Compacts.coe_sup, union_subset_iff] at hV
          have := hF (V ∩ W) (V \ W) (hV0.inter hW) (hV0.diff hW)
            (disjoint_sdiff_inter.symm)
          rw [inter_union_sdiff] at this
          rw [this]
          exact add_le_add (outerVal_le F (hV0.inter hW) (subset_inter hV.1 hKW))
            (outerVal_le F (hV0.diff hW) fun x hx ↦ ⟨hV.2 hx, fun h ↦ hWK h hx⟩)
      sup_le' := by
        intro K₁ K₂
        refine NNReal.le_iInf_add_iInf fun V W ↦ ?_
        refine (outerVal_le F (V.2.1.union W.2.1)
          (by rw [Compacts.coe_sup]; exact union_subset_union V.2.2 W.2.2)).trans ?_
        have := hF V.1 (W.1 \ V.1) V.2.1 (W.2.1.diff V.2.1) disjoint_sdiff_self_right
        rw [union_sdiff_self] at this
        rw [this]
        gcongr
        exact mono_of_additive hF (W.2.1.diff V.2.1) W.2.1 sdiff_subset }
  refine ⟨c.measure, inferInstance, fun V hV ↦ ?_⟩
  rw [c.measure_apply hV.isOpen.measurableSet, c.outerMeasure_of_isOpen V hV.isOpen,
    c.innerContent_of_isCompact hV.isClosed.isCompact hV.isOpen]
  change ((outerVal F V : ℝ≥0) : ℝ≥0∞) = _
  rw [outerVal_clopen hF hV]

/-- A regular finite Borel measure on a compact zero-dimensional Hausdorff space is determined by
its values on clopen sets. -/
theorem ext_of_clopen [MeasurableSpace X] [BorelSpace X] {μ ν : Measure X} [μ.Regular] [ν.Regular]
    (h : ∀ V, IsClopen V → μ V = ν V) : μ = ν := by
  have key : ∀ (μ ν : Measure X) [μ.Regular], (∀ V, IsClopen V → μ V = ν V) →
      ∀ U, IsOpen U → μ U ≤ ν U := by
    intro μ ν _ h U hU
    rw [hU.measure_eq_iSup_isCompact]
    refine iSup₂_le fun K hKU ↦ iSup_le fun hK ↦ ?_
    obtain ⟨C, hC, h1, h2⟩ := exists_clopen_of_closed_subset_open hK.isClosed hU hKU
    exact (measure_mono h1).trans ((h C hC).trans_le (measure_mono h2))
  exact Measure.OuterRegular.ext_isOpen fun U hU ↦
    le_antisymm (key μ ν h U hU) (key ν μ (fun V hV ↦ (h V hV).symm) U hU)

end extension

/-- Countable sets are null sets if points are. -/
lemma null_of_countable {X : Type*} [MeasurableSpace X] {μ : Measure X} (h0 : ∀ x, μ {x} = 0)
    {s : Set X} (hs : s.Countable) : μ s = 0 := by
  rw [← biUnion_of_singleton s]
  exact (measure_biUnion_null_iff hs).2 fun x _ ↦ h0 x

/-- Suppose that countably many measurable sets `P i` cover almost all of `X`,
that `f` agrees on `P i` with a measure preserving bijection `k i`, and that the sets `k i '' P i`
are almost disjoint. Then the preimages under `f` of measurable sets have the same measure. -/
theorem measure_preimage_eq_of_pieces {X ι : Type*} [MeasurableSpace X] [Countable ι]
    {μ : Measure X} [IsProbabilityMeasure μ] (f : X → X) (P : ι → Set X) (k : ι → X ≃ᵐ X)
    (hP : ∀ i, MeasurableSet (P i))
    (hcov : μ (⋃ i, P i)ᶜ = 0) (hk : ∀ i, μ.map (k i) = μ) (hf : ∀ i, ∀ x ∈ P i, f x = k i x)
    (him : Pairwise fun i j ↦ μ ((k i '' P i) ∩ (k j '' P j)) = 0)
    {E : Set X} (hE : MeasurableSet E) : μ (f ⁻¹' E) = μ E := by
  have key : ∀ E, MeasurableSet E → μ (f ⁻¹' E) ≤ μ E := by
    intro E hE
    have h1 : f ⁻¹' E ⊆ (⋃ i, P i)ᶜ ∪ ⋃ i, (k i) ⁻¹' ((k i '' P i) ∩ E) := by
      intro x hx
      by_cases hx' : x ∈ ⋃ i, P i
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hx'
        refine Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ hi, ?_⟩)
        rw [← hf i x hi]
        exact hx
      · exact Or.inl hx'
    have h2 : ∀ i, MeasurableSet ((k i '' P i) ∩ E) := fun i ↦
      ((k i).measurableSet_image.2 (hP i)).inter hE
    calc μ (f ⁻¹' E) ≤ μ (⋃ i, P i)ᶜ + ∑' i, μ ((k i) ⁻¹' ((k i '' P i) ∩ E)) :=
          (measure_mono h1).trans
            ((measure_union_le _ _).trans (by gcongr; exact measure_iUnion_le _))
      _ = ∑' i, μ ((k i '' P i) ∩ E) := by
          rw [hcov, zero_add]
          refine tsum_congr fun i ↦ ?_
          conv_rhs => rw [← hk i]
          rw [(k i).map_apply]
      _ = μ (⋃ i, (k i '' P i) ∩ E) := by
          refine (measure_iUnion₀ (fun i j hij ↦ ?_) fun i ↦ (h2 i).nullMeasurableSet).symm
          exact measure_mono_null (inter_subset_inter inter_subset_left inter_subset_left) (him hij)
      _ ≤ μ E := measure_mono (iUnion_subset fun i ↦ inter_subset_right)
  refine le_antisymm (key E hE) ?_
  have h1 : (1 : ℝ≥0∞) ≤ μ (f ⁻¹' E) + μ Eᶜ := by
    calc (1 : ℝ≥0∞) = μ (f ⁻¹' E ∪ f ⁻¹' Eᶜ) := by
          rw [← preimage_union, union_compl_self, preimage_univ, measure_univ]
      _ ≤ _ := (measure_union_le _ _).trans (add_le_add_right (key _ hE.compl) _)
  rw [← prob_add_prob_compl (μ := μ) hE] at h1
  exact (ENNReal.add_le_add_iff_right (measure_ne_top _ _)).1 h1

end HomogeneousCompactTwoInvariantMeasures
