import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace Rohrbach
open Finset
noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology Classical

variable {n m k t s j i z d h q r Q K N : ℕ} {C L c a b δ : ℝ}
  {u v w : ℕ → ℝ} {A B : Finset ℤ}

abbrev Point := Set.Icc (0:ℝ) 1
abbrev Dist := ProbabilityMeasure Point

def addPair (x : Point × Point) : ℝ := x.1.val + x.2.val

@[fun_prop] theorem addPair_continuous : Continuous addPair :=
  (continuous_subtype_val.comp continuous_fst).add (continuous_subtype_val.comp continuous_snd)

/-- Sum of two independent samples, viewed as a measure on the whole real line. -/
def sums (μ : Dist) : Measure ℝ :=
  (μ.prod μ).toMeasure.map addPair

instance (μ : Dist) : IsProbabilityMeasure (sums μ) :=
  (Measure.isProbabilityMeasure_map_iff addPair_continuous.measurable.aemeasurable).mpr inferInstance

theorem sums_apply (μ : Dist) {S : Set ℝ} (h : MeasurableSet S) :
    sums μ S = μ.toMeasure.prod μ.toMeasure (addPair ⁻¹' S) :=
  Measure.map_apply addPair_continuous.measurable h

def Majorizes (μ : Dist) (b : ℝ) :=
  ENNReal.ofReal b • volume.restrict (Set.Icc (0:ℝ) 1) ≤ sums μ

def admissible := {b : ℝ | ∃ μ : Dist, Majorizes μ b}

def beta : ℝ := sSup admissible

theorem Majorizes.apply {μ : Dist} (h : Majorizes μ b) {S : Set ℝ} (hs : MeasurableSet S)
    (hu : S ⊆ Set.Icc 0 1) :
    ENNReal.ofReal b * volume S ≤ sums μ S := by
  have hl := Measure.le_iff.mp h S hs
  rwa [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hs,Set.inter_eq_self_of_subset_left hu]
    at hl

theorem Majorizes.one {μ : Dist} (h : Majorizes μ b) : b ≤ 1 := by
  have hl := (h.apply measurableSet_Icc (Set.Subset.refl _)).trans (prob_le_one)
  simpa using hl

end
end Rohrbach
