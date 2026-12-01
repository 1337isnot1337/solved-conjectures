import Mathlib

namespace Prove2MeFeldheimWeightedTail

noncomputable def tail (μ : MeasureTheory.Measure ℝ) (t : ℝ) : ℝ :=
  (μ (Set.Ioi t)).toReal

noncomputable def weightedTail (μ ν : MeasureTheory.Measure ℝ) (w t : ℝ) : ℝ :=
  ((μ.prod ν) {p : ℝ × ℝ | t < w*p.1+(1-w)*p.2}).toReal

end Prove2MeFeldheimWeightedTail
