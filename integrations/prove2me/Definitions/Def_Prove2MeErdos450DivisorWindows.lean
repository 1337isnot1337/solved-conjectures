import Mathlib

namespace Prove2MeErdos450DivisorWindows

def Marked (n m : ℕ) : Prop :=
  ∃ d : ℕ, n < d ∧ d < 2 * n ∧ d ∣ m

noncomputable def openDensity (n x y : ℕ) : ℝ :=
  (Set.ncard {m : ℕ | x < m ∧ m < x + y ∧ Marked n m} : ℝ) / (y : ℝ)

noncomputable def halfOpenDensity (n : ℕ) (x : ℝ) (y : ℕ) : ℝ :=
  (Set.ncard {m : ℕ | x < (m : ℝ) ∧ (m : ℝ) ≤ x + (y : ℝ) ∧ Marked n m} : ℝ) / (y : ℝ)

noncomputable def worstDensity (n y : ℕ) : ℝ :=
  sSup (Set.range fun x : ℕ => openDensity n x y)

def IsWindowThreshold (n : ℕ) (ε : ℝ) (Y : ℕ) : Prop :=
  IsLeast {t : ℕ | 0 < t ∧ ∀ y : ℕ, t ≤ y → worstDensity n y ≤ ε} Y

noncomputable def windowScale (n y : ℕ) : ℝ :=
  min (n : ℝ) ((y : ℝ) / (n : ℝ))

noncomputable def fordDelta : ℝ :=
  1 - (1 + Real.log (Real.log 2)) / Real.log 2

noncomputable def densityOrder (h : ℝ) : ℝ :=
  1 / (Real.rpow (Real.log h) fordDelta * Real.rpow (Real.log (Real.log h)) (3 / 2))

noncomputable def logThresholdOrder (ε : ℝ) : ℝ :=
  Real.rpow ε (-1 / fordDelta) * Real.rpow (Real.log (1 / ε)) (-3 / (2 * fordDelta))

end Prove2MeErdos450DivisorWindows
