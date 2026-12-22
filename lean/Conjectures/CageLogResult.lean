import Conjectures.CageLogUpper
import Conjectures.CageLogTrace
import Conjectures.CageLogWeights

namespace MooreGap.Cage.Log
open Roots Finset

/-- A polynomial majorant on the spectral interval with a uniform trace budget. -/
theorem certificate {z : ℝ} (hz : 2 ≤ z) :
    ∃ (a : ℕ → ℝ) (M : ℕ),
      (∀ x : ℝ, |x| ≤ 2 → p 256 x ≠ 0 →
        Real.log |p 256 x| ≤ ∑ j ∈ range M, a j * p (2*j) x) ∧
      (∑ j ∈ range M, a j * (z⁻¹)^j) ≤ 1/16 := by
  obtain ⟨a,h⟩ := price_linear
  refine ⟨a,258,fun x hx hn => ?_, ?_⟩
  · exact (upper hx hn).trans_eq (h (evenAt x))
  · exact (h (fun j => (z⁻¹)^j)).symm.trans_le (trace_le hz)

end MooreGap.Cage.Log
