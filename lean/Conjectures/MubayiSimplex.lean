import Conjectures.MubayiBlock

/-! Apex mass, block masses and conditional weights. -/

namespace LiuMubayiNonjump.Canopy

variable {I : Type} [Fintype I]

noncomputable def Objective (B : I → Block) (z : ℝ) (x : I → ℝ)
    (w : ∀ i, (B i).V → ℝ) : ℝ :=
  z*((∑ i, x i)^2 - ∑ i, (x i)^2)/2 +
    ∑ i, ((x i)^3 * Pol (B i).edges (w i) + z * (x i)^2 * Pol (B i).link (w i))

structure Valid (B : I → Block) (z : ℝ) (x : I → ℝ)
    (w : ∀ i, (B i).V → ℝ) : Prop where
  apex : 0 ≤ z
  masses : ∀ i, 0 ≤ x i
  total : z+(∑ i, x i) = 1
  weights : ∀ i, w i ∈ Simp (B i).V

end LiuMubayiNonjump.Canopy
