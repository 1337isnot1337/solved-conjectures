import Mathlib

open scoped ENNReal

namespace Prove2MeErdosPrefixPowers

/-- An infinite sequence on the complex unit circle, with repetitions allowed.
Index zero denotes the first point. -/
def IsUnitSequence (z : ℕ → ℂ) : Prop :=
  ∀ j : ℕ, ‖z j‖ = 1

/-- Magnitude of the sum of the k-th powers of the first m points. -/
noncomputable def prefixMagnitude (z : ℕ → ℂ) (k m : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ‖∑ j ∈ Finset.range m, (z j) ^ k‖

/-- Bₖ, the possibly infinite supremum over all positive prefix lengths. -/
noncomputable def prefixSup (z : ℕ → ℂ) (k : ℕ) : ℝ≥0∞ :=
  ⨆ m : ℕ, prefixMagnitude z k (m + 1)

/-- Aₖ, the possibly infinite limit superior as the prefix length tends to infinity. -/
noncomputable def prefixLimsup (z : ℕ → ℂ) (k : ℕ) : ℝ≥0∞ :=
  Filter.limsup (prefixMagnitude z k) Filter.atTop

end Prove2MeErdosPrefixPowers
