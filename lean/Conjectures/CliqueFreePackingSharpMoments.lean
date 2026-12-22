import Conjectures.CliqueFreePackingSharpGroups

/-! Interface between the independent group draws and the local
calculations for one resource. The mark b records every group update,
including those whose multiplier vanishes. -/

namespace CliqueFreePacking.Sharp
open Finset
noncomputable section

def penalty (R₀ h : ℝ) := (max (h-R₀) 0)^2

structure Moments {I Ω : Type} [DecidableEq I] [Fintype Ω]
    (N : I → Finset I) (x : I → ℝ) (G : Finset I)
    (P : Ω → ℝ) (M b : I → Ω → ℝ) (d : I → ℝ) (R α β ε U g : ℝ) : Prop where
  nn : ∀ z, 0 ≤ P z
  total : ∑ z, P z = 1
  bounds : ∀ i z, 0 ≤ M i z ∧ M i z ≤ U
  marks : ∀ i z, b i z = 0 ∨ b i z = 1
  unmarked : ∀ i, i ∉ G → ∀ z, b i z = 0
  drop : ∀ i, 0 ≤ d i
  lower : ∀ i, 1-α*d i/R-β*ε ≤ ∑ z, P z * M i z
  upper : ∀ i, ∑ z, P z * M i z ≤ 1
  update : ∀ i, ∑ z, P z * (M i z * b i z) ≤ β * (if i ∈ G then 1 else 0)
  pair : ∀ i j, j ∈ N i → ∑ z, P z * (M i z * M j z) ≤ 1
  pressure : ∀ i, (∑ j ∈ N i, x j * ∑ z, P z * (M i z * M j z)) ≤
    mass x (N i) - (d i + β*g*(if i ∈ G then 1 else 0))/2
  budget : ∀ i j, j ∈ N i → ∀ m : ℝ, 1 ≤ m →
    ∑ z, P z * (M i z * M j z * (m-b j z)) ≤ m-β*(if j ∈ G then 1 else 0)
  square : ∀ i, ∀ J ⊆ N i, (∑ z, P z * (M i z * (∑ j ∈ J, x j * M j z)^2)) ≤ 2*mass x J^2
  upward : ∀ i, ∀ R₀ : ℝ, 0 ≤ R₀ →
    (∑ z, P z * (M i z * penalty R₀ (∑ j ∈ N i, x j * M j z))) ≤
      penalty R₀ (mass x (N i)) + 10*α*R*d i + 10*β*ε*R^2

end
end CliqueFreePacking.Sharp
