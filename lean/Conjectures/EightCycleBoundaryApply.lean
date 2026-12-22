import Conjectures.EightCycleBoundaryScale
import Conjectures.EightCycleQuadPlane

/-! The finite boundary examples imply the exact sparse upper bound
at the cube-root endpoint. -/

namespace EightCycle.Boundary
open Finset Filter
open scoped Classical
noncomputable section

def Examples : Prop :=
  ∀ {D : ℕ}, 1 ≤ D → ∃ L : ℕ, ∀ᶠ t : ℕ in atTop, Example (2*t^192) (D*t^64) 4 (L*t^64)

theorem upper (ex : Examples) {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      c*n*(n:ℝ)^((1:ℝ)/3) ≤ m → (m:ℝ) ≤ C*n*(n:ℝ)^((1:ℝ)/3) →
      ∃ h : ℕ, Quad.AtMost n m h ∧ (h:ℝ) ≤ K*(1+((m:ℝ)/n)^4/n) := by
  obtain ⟨D,hD⟩ := exists_nat_gt (8*C*(4*2^64))
  have pos : 0 < (D:ℝ) := lt_trans (by positivity) hD
  obtain ⟨L,ok⟩ := ex (show 1 ≤ D from Nat.succ_le_of_lt (by exact_mod_cast pos))
  obtain ⟨T,all⟩ := eventually_atTop.1 ok
  refine ⟨((L:ℝ)+1)*(1/c^4),by positivity,?_⟩
  filter_upwards [choose_order T,eventually_gt_atTop 0] with n choice hn
  obtain ⟨t,ht,_,lo,hi⟩ := choice
  obtain ⟨fit,room⟩ := order_fit lo hi
  intro m low high
  have edges := enough_edges hC hD.le room high
  exact ⟨L*t^64,(all t ht).exact (by omega) (by decide) edges,
    boundary_cap _ hc (by positivity) fit low⟩

end
end EightCycle.Boundary
