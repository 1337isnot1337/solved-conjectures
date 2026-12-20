import Conjectures.EightCycleOrders
import Conjectures.EightCycleBoundarySupply

/-! Matching estimates for the ordinary condition on the full sparse
range, including degree of order the cube root of the number of vertices. -/

namespace EightCycle
open Finset Filter
open scoped Classical
noncomputable section

private theorem boundary_examples : Boundary.Examples := by
  intro D hD
  exact Boundary.boundary hD

theorem sparse_order {c C α : ℝ} (hc : 0 < c) (hC : 0 < C)
    (ha : 0 < α) (ht : α ≤ 1/3) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      c*n*(n:ℝ)^α ≤ m → (m:ℝ) ≤ C*n*(n:ℝ)^α →
      Forces n m (a*(1+((m:ℝ)/n)^4/n)) ∧
      ∃ h : ℕ, Quad.AtMost n m h ∧ (h:ℝ) ≤ b*(1+((m:ℝ)/n)^4/n) :=
  sparse_of_boundary boundary_examples hc hC ha ht

theorem sparse_exponent {β : ℝ} (hb : 2/3 ≤ β) (ht : β < 1) :
    SharpOrder β (max 0 (3-4*β)) :=
  sparse_beta_of_boundary boundary_examples hb ht

theorem middle_order {β : ℝ} (hb : 2/3 ≤ β) (ht : β ≤ 3/4) :
    SharpOrder β (3-4*β) := by
  have h := sparse_exponent hb (by linarith)
  rwa [max_eq_right (by linarith : 0 ≤ 3-4*β)] at h

theorem constant_order {β : ℝ} (hb : 3/4 ≤ β) (ht : β < 1) :
    SharpOrder β 0 := by
  have h := sparse_exponent (by linarith) ht
  rwa [max_eq_left (by linarith : 3-4*β ≤ 0)] at h

end
end EightCycle
