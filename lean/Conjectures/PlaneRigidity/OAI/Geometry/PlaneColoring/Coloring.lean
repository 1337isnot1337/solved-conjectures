/-
Source: https://github.com/plasma-ai/erdos-173 at aecd9f4346a62acacbef0f430cadd86055866207,
  OAI/Geometry/PlaneColoring/Coloring.lean, Apache License 2.0. The file comes from
  openai/math, commit adc7f1241b42e322a6451854ab7e4b4c146bf78a, and changed by Plasma AI. Changed here:
  the module keywords and import paths. See LICENSE-erdos-173 and NOTICE-erdos-173 in lean/.
-/
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

namespace OAI

namespace EuclideanFiveColor

end EuclideanFiveColor

noncomputable section
open MeasureTheory
namespace EuclideanFiveColor
instance anglePeriodPositive : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
abbrev Angles := AddCircle (2*Real.pi)
def angularMeasure : Measure Angles := AddCircle.haarAddCircle
def direction (t : Angles) : ℂ := AddCircle.toCircle t
instance : IsProbabilityMeasure angularMeasure := inferInstanceAs (IsProbabilityMeasure (AddCircle.haarAddCircle (T := 2*Real.pi)))
instance : angularMeasure.IsAddHaarMeasure := inferInstanceAs (AddCircle.haarAddCircle (T := 2*Real.pi)).IsAddHaarMeasure
@[simp] lemma direction_norm (t : Angles) : ‖direction t‖ = 1 := Circle.norm_coe _
@[simp] lemma direction_real (t : ℝ) : direction (t : Angles) = (Circle.exp t : ℂ) := by
  simp [direction,AddCircle.toCircle_apply_mk,Real.pi_ne_zero]

end EuclideanFiveColor
end

end OAI
