import Mathlib

open scoped Classical
open Filter Topology

namespace Prove2MeReciprocalGrowth

noncomputable def mass (a : ℕ → ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range ⌈x⌉₊, if (a i : ℝ) < x then (a i : ℝ)⁻¹ else 0

end Prove2MeReciprocalGrowth
