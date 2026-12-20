import Conjectures.LiuMubayiNonjump
import Conjectures.MubayiShapes

/-! Finite rooted 3-graphs with nonnegative vertex weights. -/

namespace LiuMubayiNonjump.Canopy

open Finset

structure Rooted where
  V : Type
  ft : Fintype V
  de : DecidableEq V
  top : V
  edges : Finset (Finset V)
  uniform : Unif3 edges

attribute [instance] Rooted.ft Rooted.de

/-- The actual graph realizes the recursive values up to domination at the
same root mass. Each actual weighting gives a feasible value in return. -/
structure Realizes (T : Tree) (R : Rooted) : Prop where
  upper : ∀ w ∈ Simp R.V, Feasible T (w R.top) (Pol R.edges w)
  attain : ∀ t v, Feasible T t v → ∃ w ∈ Simp R.V, w R.top = t ∧ v ≤ Pol R.edges w

/-- Normalize a branch, using an arbitrary unit weighting on a zero-mass branch. -/
theorem Rooted.normalize (R : Rooted) (z : R.V → ℝ) (hz : ∀ v, 0 ≤ z v) :
    ∃ w ∈ Simp R.V, z = fun i => (∑ v, z v) * w i := by
  set a := ∑ v, z v
  have nn : 0 ≤ a := sum_nonneg (fun v _ => hz v)
  rcases nn.eq_or_lt with eq | pos
  · obtain ⟨w, hw⟩ := simp_nonempty R.V R.top
    refine ⟨w, hw, funext fun i => ?_⟩
    rw [← eq, zero_mul]
    exact eq_zero_of_sum_zero z hz eq.symm i
  · refine ⟨fun i => a⁻¹ * z i, ⟨fun i => mul_nonneg (inv_nonneg.mpr nn) (hz i), ?_⟩, ?_⟩
    · rw [← mul_sum]
      exact inv_mul_cancel₀ pos.ne'
    · funext i
      rw [← mul_assoc, mul_inv_cancel₀ pos.ne', one_mul]

end LiuMubayiNonjump.Canopy
