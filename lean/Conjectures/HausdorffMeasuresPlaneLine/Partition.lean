import Conjectures.HausdorffMeasuresPlaneLine.BorelIso
import Mathlib.MeasureTheory.MeasurableSpace.Card
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Data.Set.Lattice.Disjoint

/-!
# Partitions into σ-finite pieces under the continuum hypothesis

The method of Elekes: under the continuum hypothesis a space without atoms is a disjoint union of
σ-finite Borel sets of infinite measure such that every set of finite outer measure is covered by
countably many of them. Two such spaces are isomorphic.
-/

open MeasureTheory Set Filter Topology Cardinal
open scoped ENNReal

namespace HausdorffMeasuresPlaneLine

variable {M : Type*} [MeasurableSpace M] {H : Measure M}

/-- `A` is a countable union of Borel sets of finite measure. -/
def SF (H : Measure M) (A : Set M) : Prop :=
  ∃ t : ℕ → Set M, (∀ n, MeasurableSet (t n) ∧ H (t n) < ∞) ∧ A = ⋃ n, t n

theorem SF.measurableSet {A : Set M} (h : SF H A) : MeasurableSet A := by
  obtain ⟨t, ht, rfl⟩ := h; exact MeasurableSet.iUnion fun n => (ht n).1

theorem SF.iUnion {ι : Type*} [Countable ι] {A : ι → Set M} (h : ∀ i, SF H (A i)) :
    SF H (⋃ i, A i) := by
  choose t ht hA using h
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨fun _ => ∅, by simp, by simp⟩
  · obtain ⟨f, hf⟩ := exists_surjective_nat (ι × ℕ)
    refine ⟨fun n => t (f n).1 (f n).2, fun n => ht _ _, ?_⟩
    ext x
    simp only [hA, mem_iUnion]
    constructor
    · rintro ⟨i, n, h⟩
      obtain ⟨k, hk⟩ := hf (i, n)
      exact ⟨k, by rwa [hk]⟩
    · rintro ⟨k, h⟩; exact ⟨_, _, h⟩

theorem SF.of_finite {A : Set M} (h : MeasurableSet A) (hf : H A < ∞) : SF H A :=
  ⟨fun _ => A, fun _ => ⟨h, hf⟩, (iUnion_const A).symm⟩

theorem SF.union {A B : Set M} (hA : SF H A) (hB : SF H B) : SF H (A ∪ B) := by
  rw [union_eq_iUnion]
  exact SF.iUnion fun b => by cases b <;> assumption

theorem SF.diff {A B : Set M} (hA : SF H A) (hB : MeasurableSet B) : SF H (A \ B) := by
  obtain ⟨t, ht, rfl⟩ := hA
  exact ⟨fun n => t n \ B, fun n => ⟨(ht n).1.diff hB, (measure_mono sdiff_subset).trans_lt
    (ht n).2⟩, by rw [iUnion_sdiff]⟩

/-- A partition of `M` into σ-finite Borel sets of infinite measure, such that countably many of
them cover any given Borel set of finite measure. -/
structure IsGoodPartition {I : Type*} (H : Measure M) (P : I → Set M) : Prop where
  sf : ∀ i, SF H (P i)
  top : ∀ i, H (P i) = ∞
  disj : Pairwise (Function.onFun Disjoint P)
  cover : ∀ B, MeasurableSet B → H B < ∞ → ∃ c : Set I, c.Countable ∧ B ⊆ ⋃ i ∈ c, P i

theorem exists_isGoodPartition {I : Type*} [LinearOrder I] [WellFoundedLT I]
    (hI : ∀ i : I, (Iio i).Countable)
    (hstar : ∀ A, SF H A → ∃ F ⊆ Aᶜ, SF H F ∧ H F = ∞)
    (enum : I → Set M) (henum : ∀ B, MeasurableSet B → ∃ i, enum i = B) :
    ∃ P : I → Set M, IsGoodPartition H P := by
  classical
  choose! F hF using hstar
  let B : I → Set M := fun i => if MeasurableSet (enum i) ∧ H (enum i) < ∞ then enum i else ∅
  have hB : ∀ i, SF H (B i) := fun i => by
    by_cases h : MeasurableSet (enum i) ∧ H (enum i) < ∞
    · simp only [B, ite_eq_left h]; exact SF.of_finite h.1 h.2
    · simp only [B, ite_eq_right h]; exact SF.of_finite MeasurableSet.empty (by simp)
  let stp : (i : I) → ((j : I) → j < i → Set M) → Set M := fun i p =>
    F (⋃ j : Iio i, p j j.2) ∪ (B i \ ⋃ j : Iio i, p j j.2)
  let P : I → Set M := (wellFounded_lt : WellFounded ((· < ·) : I → I → Prop)).fix stp
  have hP : ∀ i, P i = F (⋃ j : Iio i, P j) ∪ (B i \ ⋃ j : Iio i, P j) := fun i =>
    WellFounded.fix_eq _ _ _
  have hSF : ∀ i, SF H (P i) := fun i => by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have : Countable (Iio i) := (hI i).to_subtype
      have hU : SF H (⋃ j : Iio i, P j) := SF.iUnion fun j => ih j j.2
      rw [hP]
      exact (hF _ hU).2.1.union ((hB i).diff hU.measurableSet)
  have hU : ∀ i : I, SF H (⋃ j : Iio i, P j) := fun i => by
    have : Countable (Iio i) := (hI i).to_subtype
    exact SF.iUnion (A := fun j : Iio i => P j) fun j => hSF j
  have hdis : ∀ i j, j < i → Disjoint (P i) (P j) := fun i j hji => by
    rw [hP i, Set.disjoint_left]
    intro x hx hxj
    have hxU : x ∈ ⋃ j : Iio i, P j := mem_iUnion.2 ⟨⟨j, hji⟩, hxj⟩
    rcases hx with hx | hx
    · exact (hF _ (hU i)).1 hx hxU
    · exact hx.2 hxU
  refine ⟨P, hSF, fun i => ?_, fun i j hij => ?_, fun S hS hSf => ?_⟩
  · refine top_unique ((hF _ (hU i)).2.2.symm.le.trans (measure_mono ?_))
    conv_rhs => rw [hP i]
    exact subset_union_left
  · rcases lt_or_gt_of_ne hij with h | h
    · exact (hdis j i h).symm
    · exact hdis i j h
  · obtain ⟨i, rfl⟩ := henum S hS
    refine ⟨Iic i, by rw [← Iio_insert]; exact (hI i).insert i, fun x hx => ?_⟩
    by_cases h : x ∈ ⋃ j : Iio i, P j
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact mem_biUnion (show (j : I) ∈ Iic i from le_of_lt j.2) hj
    · refine mem_biUnion (show i ∈ Iic i from le_rfl) ?_
      rw [hP i]
      refine Or.inr ⟨?_, h⟩
      simp only [B, ite_eq_left (And.intro hS hSf)]; exact hx

theorem IsGoodPartition.existsUnique [MeasurableSingletonClass M] {I : Type*} {P : I → Set M}
    (hP : IsGoodPartition H P) (h0 : ∀ x, H {x} = 0) (x : M) : ∃! i, x ∈ P i := by
  obtain ⟨c, -, hc⟩ := hP.cover {x} (measurableSet_singleton x) (by simp [h0])
  obtain ⟨i, -, hi⟩ := mem_iUnion₂.1 (hc (mem_singleton x))
  refine ⟨i, hi, fun j hj => ?_⟩
  by_contra hij
  exact Set.disjoint_left.1 (hP.disj hij) hj hi

theorem IsGoodPartition.cover_set {I : Type*} {P : I → Set M} (hP : IsGoodPartition H P)
    {S : Set M} (hS : H S < ∞) : ∃ c : Set I, c.Countable ∧ S ⊆ ⋃ i ∈ c, P i := by
  obtain ⟨c, hc, h⟩ := hP.cover (toMeasurable H S) (measurableSet_toMeasurable _ _)
    (by rwa [measure_toMeasurable])
  exact ⟨c, hc, (subset_toMeasurable _ _).trans h⟩

/-- The measure of an arbitrary set is the sum over countably many pieces that cover it. -/
theorem measure_eq_tsum_pieces {I : Type*} {P : I → Set M} (hP : IsGoodPartition H P)
    {c : Set I} (hc : c.Countable) {A : Set M} (hA : A ⊆ ⋃ i ∈ c, P i) :
    H A = ∑' i : c, H (A ∩ P i) := by
  have : Countable c := hc.to_subtype
  have h1 : (H.restrict A) (⋃ i : c, P i) = ∑' i : c, (H.restrict A) (P i) :=
    measure_iUnion (f := fun i : c => P i) (fun i j hij => hP.disj fun h => hij (Subtype.ext h))
      fun i => (hP.sf i).measurableSet
  rw [Measure.restrict_apply (MeasurableSet.iUnion fun i : c => (hP.sf i).measurableSet)] at h1
  have h2 : (⋃ i : c, P i) ∩ A = A := by
    rw [biUnion_eq_iUnion] at hA; exact inter_eq_right.2 hA
  rw [h2] at h1
  rw [h1]
  refine tsum_congr fun i => ?_
  rw [Measure.restrict_apply (hP.sf i).measurableSet, inter_comm]

theorem sigmaFinite_comap {A : Set M} (hA : SF H A) :
    SigmaFinite (H.comap ((↑) : A → M)) := by
  have hm := hA.measurableSet
  obtain ⟨t, ht, h⟩ := hA
  refine ⟨⟨⟨fun n => (↑) ⁻¹' t n, fun _ => trivial, fun n => ?_, ?_⟩⟩⟩
  · rw [(MeasurableEmbedding.subtype_coe hm).comap_apply]
    exact (measure_mono (image_preimage_subset _ _)).trans_lt (ht n).2
  · ext x; simpa [h] using x.2

theorem exists_halfLine_equiv [StandardBorelSpace M] (h0 : ∀ x, H {x} = 0) {B : Set M}
    (hB : SF H B) (hBt : H B = ∞) :
    ∃ e : B ≃ᵐ ℝ, (H.comap ((↑) : B → M)).map e = volume.restrict (Ioi 0) := by
  have := hB.measurableSet.standardBorel
  have := sigmaFinite_comap hB
  have hc := (MeasurableEmbedding.subtype_coe hB.measurableSet).comap_apply H
  refine exists_measurableEquiv _ (fun x => ?_) ?_
  · rw [hc, image_singleton, h0]
  · rw [hc, image_univ, Subtype.range_coe, hBt]

/-- Two pieces of partitions are isomorphic, and the isomorphism preserves the outer measure of
every subset. -/
theorem exists_piece_equiv {M' : Type*} [MeasurableSpace M'] {H' : Measure M'}
    [StandardBorelSpace M] [StandardBorelSpace M'] (h0 : ∀ x, H {x} = 0) (h0' : ∀ x, H' {x} = 0)
    {A : Set M} {A' : Set M'} (hA : SF H A) (hA' : SF H' A') (hAt : H A = ∞) (hAt' : H' A' = ∞) :
    ∃ e : A ≃ A', ∀ S : Set A, H' ((↑) '' (e '' S)) = H ((↑) '' S) := by
  obtain ⟨e, he⟩ := exists_halfLine_equiv h0 hA hAt
  obtain ⟨e', he'⟩ := exists_halfLine_equiv h0' hA' hAt'
  refine ⟨(e.trans e'.symm).toEquiv, fun S => ?_⟩
  have hc := (MeasurableEmbedding.subtype_coe hA.measurableSet).comap_apply H
  have hc' := (MeasurableEmbedding.subtype_coe hA'.measurableSet).comap_apply H'
  have h1 : ∀ T : Set ℝ, H ((↑) '' (e ⁻¹' T)) = H' ((↑) '' (e' ⁻¹' T)) := fun T => by
    rw [← hc, ← hc', ← e.map_apply, ← e'.map_apply, he, he']
  have h2 := h1 (e '' S)
  rw [preimage_image_eq _ e.injective] at h2
  rw [h2]
  congr 2
  ext y
  simp only [mem_image, mem_preimage]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, (e'.apply_symm_apply _).symm⟩
  · rintro ⟨x, hx, h⟩; exact ⟨x, hx, (e'.symm_apply_eq).2 h⟩

/-- Spaces with good partitions over the same index set are isomorphic. -/
theorem exists_equiv_of_partitions {M' : Type*} [MeasurableSpace M'] {H' : Measure M'}
    [StandardBorelSpace M] [StandardBorelSpace M'] (h0 : ∀ x, H {x} = 0) (h0' : ∀ x, H' {x} = 0)
    {I : Type*} {P : I → Set M} {P' : I → Set M'} (hP : IsGoodPartition H P)
    (hP' : IsGoodPartition H' P') :
    ∃ g : M ≃ M', ∀ A : Set M, H' (g '' A) = H A := by
  choose e he using fun i =>
    exists_piece_equiv h0 h0' (hP.sf i) (hP'.sf i) (hP.top i) (hP'.top i)
  let σ := Set.sigmaEquiv P (hP.existsUnique h0)
  let σ' := Set.sigmaEquiv P' (hP'.existsUnique h0')
  let g : M ≃ M' := σ.symm.trans ((Equiv.sigmaCongrRight e).trans σ')
  have hg : ∀ i (x : P i), g x = e i x := fun i x => by
    have : σ.symm (x : M) = ⟨i, x⟩ := σ.symm_apply_eq.2 rfl
    show σ' (Equiv.sigmaCongrRight e (σ.symm x)) = _
    rw [this]; rfl
  have hgs : ∀ i (y : P' i), g.symm y = (e i).symm y := fun i y => by
    rw [Equiv.symm_apply_eq, hg, Equiv.apply_symm_apply]
  have hpiece : ∀ i (A : Set M), g '' A ∩ P' i = g '' (A ∩ P i) := fun i A => by
    ext y; constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      refine ⟨x, ⟨hx, ?_⟩, rfl⟩
      have := hgs i ⟨g x, hy⟩
      simp only [Equiv.symm_apply_apply] at this
      rw [this]; exact Subtype.coe_prop _
    · rintro ⟨x, ⟨hx, hxi⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, by rw [hg i ⟨x, hxi⟩]; exact Subtype.coe_prop _⟩
  have hpm : ∀ i (A : Set M), H' (g '' A ∩ P' i) = H (A ∩ P i) := fun i A => by
    have h1 := he i ((↑) ⁻¹' A)
    rw [hpiece]
    convert h1 using 2
    · ext y; constructor
      · rintro ⟨x, ⟨hx, hxi⟩, rfl⟩
        exact ⟨e i ⟨x, hxi⟩, ⟨_, hx, rfl⟩, (hg i ⟨x, hxi⟩).symm⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, ⟨hx, x.2⟩, hg i x⟩
    · rw [Subtype.image_preimage_coe, inter_comm]
  refine ⟨g, fun A => ?_⟩
  have hsum : ∀ c : Set I, c.Countable → (A ⊆ ⋃ i ∈ c, P i) → (g '' A ⊆ ⋃ i ∈ c, P' i) →
      H' (g '' A) = H A := fun c hc h1 h2 => by
    rw [measure_eq_tsum_pieces hP hc h1, measure_eq_tsum_pieces hP' hc h2]
    exact tsum_congr fun i => hpm i A
  have himg : ∀ c : Set I, A ⊆ ⋃ i ∈ c, P i ↔ g '' A ⊆ ⋃ i ∈ c, P' i := fun c => by
    constructor
    · rintro h _ ⟨x, hx, rfl⟩
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (h hx)
      exact mem_iUnion₂.2 ⟨i, hi, ((hpiece i A).symm.subset ⟨x, ⟨hx, hxi⟩, rfl⟩).2⟩
    · intro h x hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (h ⟨x, hx, rfl⟩)
      obtain ⟨z, hz, hzx⟩ := (hpiece i A).subset ⟨⟨x, hx, rfl⟩, hxi⟩
      exact mem_iUnion₂.2 ⟨i, hi, g.injective hzx ▸ hz.2⟩
  by_cases h : H A < ∞
  · obtain ⟨c, hc, hA⟩ := hP.cover_set h
    exact hsum c hc hA ((himg c).1 hA)
  · by_cases h' : H' (g '' A) < ∞
    · obtain ⟨c, hc, hA⟩ := hP'.cover_set h'
      exact hsum c hc ((himg c).2 hA) hA
    · rw [not_lt, top_le_iff] at h h'; rw [h, h']

/-- Under the continuum hypothesis, atomless spaces in which every σ-finite set misses a σ-finite
Borel set of infinite measure are isomorphic. -/
theorem exists_equiv_of_CH (hCH : continuum.{0} = ℵ₁) {M M' : Type} [MeasurableSpace M] [MeasurableSpace M']
    [StandardBorelSpace M] [StandardBorelSpace M'] {H : Measure M} {H' : Measure M'}
    (h0 : ∀ x, H {x} = 0) (h0' : ∀ x, H' {x} = 0)
    (hstar : ∀ A, SF H A → ∃ F ⊆ Aᶜ, SF H F ∧ H F = ∞)
    (hstar' : ∀ A, SF H' A → ∃ F ⊆ Aᶜ, SF H' F ∧ H' F = ∞) :
    ∃ g : M ≃ M', ∀ A : Set M, H' (g '' A) = H A := by
  let I : Type := (Cardinal.ord 𝔠).ToType
  have hIc : #I = 𝔠 := by simp [I]
  have hI : ∀ i : I, (Iio i).Countable := fun i => by
    have h1 := (mk_Iio_lt i (by simp [I])).trans_eq (hIc.trans hCH)
    rw [lt_aleph_one_iff] at h1
    exact mk_le_aleph0_iff.1 h1
  have henum : ∀ (N : Type) [MeasurableSpace N] [StandardBorelSpace N],
      ∃ enum : I → Set N, ∀ B, MeasurableSet B → ∃ i, enum i = B := by
    intro N hN _
    obtain ⟨b, hb, hgen⟩ := MeasurableSpace.CountablyGenerated.isCountablyGenerated (α := N)
    have h1 : #{t : Set N | MeasurableSet t} ≤ #I := by
      rw [hIc]
      have := MeasurableSpace.cardinal_measurableSet_le_continuum
        ((mk_le_aleph0_iff.2 hb.to_subtype).trans aleph0_le_continuum)
      rwa [← hgen] at this
    obtain ⟨f⟩ := h1
    have hne : Nonempty {t : Set N | MeasurableSet t} := ⟨⟨∅, MeasurableSet.empty⟩⟩
    refine ⟨fun i => (Function.invFun f i : {t : Set N | MeasurableSet t}), fun B hB => ?_⟩
    exact ⟨f ⟨B, hB⟩, congrArg Subtype.val (Function.leftInverse_invFun f.injective ⟨B, hB⟩)⟩
  obtain ⟨en, hen⟩ := henum M
  obtain ⟨en', hen'⟩ := henum M'
  obtain ⟨P, hP⟩ := exists_isGoodPartition hI hstar en hen
  obtain ⟨P', hP'⟩ := exists_isGoodPartition hI hstar' en' hen'
  exact exists_equiv_of_partitions h0 h0' hP hP'

end HausdorffMeasuresPlaneLine
