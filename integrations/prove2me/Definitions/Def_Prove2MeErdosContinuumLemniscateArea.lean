import Mathlib

namespace Prove2MeErdosContinuumLemniscateArea

open scoped ENNReal

noncomputable def feketeDiameter (K : Set ℂ) (m : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ x : Fin m → ℂ, (∀ i, x i ∈ K) ∧
    r = Real.rpow (∏ i : Fin m, ∏ j : Fin m, if i < j then ‖x i - x j‖ else 1)
      (2 / ((m : ℝ) * ((m : ℝ) - 1)))}

def IsContinuumOfCapacity (K : Set ℂ) (d : ℝ) : Prop :=
  IsCompact K ∧ IsConnected K ∧ K.Nontrivial ∧
    Filter.Tendsto (fun k : ℕ => feketeDiameter K (k + 2)) Filter.atTop (nhds d)

def centeredSegment (c : ℝ) : Set ℂ :=
  Complex.ofReal '' Set.Icc (-2 * (1 - c)) (2 * (1 - c))

noncomputable def lemniscateArea {n : ℕ} (z : Fin n → ℂ) : ℝ≥0∞ :=
  MeasureTheory.volume {w : ℂ | ‖∏ i : Fin n, (w - z i)‖ ≤ 1}

end Prove2MeErdosContinuumLemniscateArea
