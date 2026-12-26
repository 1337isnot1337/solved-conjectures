import Mathlib

namespace Prove2MeTriangleAreaRatio

noncomputable def triangleArea (p q r : ℝ × ℝ) : ℝ :=
  |(q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)| / 2

def positiveAreas (S : Finset (ℝ × ℝ)) : Set ℝ :=
  {a | 0 < a ∧ ∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, triangleArea p q r = a}

def HasAreaRatio (S : Finset (ℝ × ℝ)) (x : ℝ) : Prop :=
  ∃ t T : ℝ, IsLeast (positiveAreas S) t ∧ IsGreatest (positiveAreas S) T ∧ x = T / t

end Prove2MeTriangleAreaRatio
