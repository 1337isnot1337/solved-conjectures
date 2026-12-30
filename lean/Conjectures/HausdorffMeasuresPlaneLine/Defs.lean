import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Hausdorff measures on the plane and on the line: definitions

`μH[d]` is Mathlib's `d`-dimensional Hausdorff measure. Its value on an arbitrary set is the outer
measure given by coverings with the sums `∑ diam ^ d`, without a further constant.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal MeasureTheory

namespace HausdorffMeasuresPlaneLine

/-- `A` is measurable in the sense of Carathéodory for the `d`-dimensional Hausdorff outer
measure. -/
def Cara {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] (d : ℝ) (A : Set X) :
    Prop :=
  (μH[d] : Measure X).toOuterMeasure.IsCaratheodory A

/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- `g` is an isomorphism of measure spaces from the plane with one-dimensional Hausdorff measure
onto the line with half-dimensional Hausdorff measure. The domains of both measures are the
σ-algebras of Carathéodory measurable sets. -/
structure IsIsomorphism (g : Plane ≃ ℝ) : Prop where
  /-- `g` and its inverse map measurable sets to measurable sets. -/
  cara_iff : ∀ A : Set Plane, Cara (1 / 2) (g '' A) ↔ Cara 1 A
  /-- `g` preserves the measure of measurable sets. -/
  measure_image : ∀ A : Set Plane, Cara 1 A → μH[1 / 2] (g '' A) = μH[1] A

section
variable {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] {d : ℝ}

theorem cara_of_measurableSet {A : Set X} (hA : MeasurableSet A) : Cara d A :=
  le_toOuterMeasure_caratheodory _ _ hA

theorem cara_iff {A : Set X} :
    Cara d A ↔ ∀ T : Set X, μH[d] T = μH[d] (T ∩ A) + μH[d] (T \ A) := Iff.rfl

theorem Cara.compl {A : Set X} (hA : Cara d A) : Cara d Aᶜ :=
  OuterMeasure.isCaratheodory_compl _ hA

theorem Cara.inter {A B : Set X} (hA : Cara d A) (hB : Cara d B) : Cara d (A ∩ B) :=
  OuterMeasure.isCaratheodory_inter _ hA hB

/-- Inside a Borel set of finite measure, Carathéodory measurable sets are measurable for the
completion. -/
theorem Cara.nullMeasurableSet {A B : Set X} (hA : Cara d A) (hB : MeasurableSet B)
    (hf : μH[d] B ≠ ∞) : NullMeasurableSet A ((μH[d] : Measure X).restrict B) := by
  set H : Measure X := μH[d] with hH
  set P := toMeasurable H (B ∩ A)
  set Q := toMeasurable H (B \ A)
  have h1 : H B = H (B ∩ A) + H (B \ A) := hA B
  have hBA : H (B ∩ A) ≠ ∞ := ne_top_of_le_ne_top hf (measure_mono inter_subset_left)
  have hcov : B ⊆ P ∪ Q := fun x hx => by
    by_cases hxA : x ∈ A
    · exact Or.inl (subset_toMeasurable _ _ ⟨hx, hxA⟩)
    · exact Or.inr (subset_toMeasurable _ _ ⟨hx, hxA⟩)
  have hPQ : H (B ∩ (P ∩ Q)) = 0 := by
    have hP : MeasurableSet (B ∩ P) := hB.inter (measurableSet_toMeasurable _ _)
    have hQ : MeasurableSet (B ∩ Q) := hB.inter (measurableSet_toMeasurable _ _)
    have h2 := measure_union_add_inter (μ := H) (B ∩ P) hQ
    have h3 : B ∩ P ∪ B ∩ Q = B := by
      rw [← inter_union_distrib_left]; exact inter_eq_left.2 hcov
    have h4 : H (B ∩ P) ≤ H (B ∩ A) :=
      (measure_mono inter_subset_right).trans (measure_toMeasurable _).le
    have h5 : H (B ∩ Q) ≤ H (B \ A) :=
      (measure_mono inter_subset_right).trans (measure_toMeasurable _).le
    have h6 : (B ∩ P) ∩ (B ∩ Q) = B ∩ (P ∩ Q) := by ext; simp; tauto
    rw [h3, h6] at h2
    have h7 : H B + H (B ∩ (P ∩ Q)) ≤ H B + 0 := by
      rw [h2, add_zero, h1]; exact add_le_add h4 h5
    exact le_antisymm ((ENNReal.add_le_add_iff_left hf).1 h7) bot_le
  refine ⟨P, measurableSet_toMeasurable _ _, ?_⟩
  rw [ae_eq_set, Measure.restrict_apply' hB, Measure.restrict_apply' hB]
  constructor
  · have : A \ P ∩ B = ∅ := by
      ext x; simp only [mem_inter_iff, Set.mem_sdiff, mem_empty_iff_false, iff_false]
      rintro ⟨⟨h, h'⟩, hx⟩; exact h' (subset_toMeasurable _ _ ⟨hx, h⟩)
    rw [this]; simp
  · refine measure_mono_null ?_ hPQ
    rintro x ⟨⟨hP, hnA⟩, hxB⟩
    exact ⟨hxB, hP, subset_toMeasurable _ _ ⟨hxB, hnA⟩⟩

end

end HausdorffMeasuresPlaneLine
