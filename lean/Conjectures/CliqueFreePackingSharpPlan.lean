import Conjectures.CliqueFreePackingSharpCharges

/-! A doubly stochastic matrix on each active board. The entries
outside its support are zero, including inactive rows and columns. -/

namespace CliqueFreePacking.Sharp
open Finset Sampling
noncomputable section

variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ}

structure Plan (D : B → Board k V) (f : Weights B k V) (p η : ℝ)
    (y : Cell B k V → ℝ) : Prop where
  nn : ∀ i, 0 ≤ y i
  off : ∀ i, i ∉ support D i.1 → y i = 0
  bound : ∀ i ∈ support D i.1, p*(1-η)*y i ≤ f.w i
  unit : ∀ b z, z ∈ sites D b → ∑ i ∈ line D b z, y i = 1

structure Live (D : B → Board k V) (f : Weights B k V) (p η : ℝ) : Prop where
  nn : ∀ i, 0 ≤ f.x i
  support_iff : ∀ i, i ∈ support D i.1 ↔ 0 < f.x i
  lower : ∀ b z, z ∈ sites D b → p ≤ f.π b z
  upper : ∀ b z, z ∈ sites D b → f.π b z ≤ (1+η/100)*p
  prob : ∀ b z, z ∈ sites D b → f.π b z ≤ 1
  lines : ∀ b z, z ∈ sites D b → LineData D f b z

end
end CliqueFreePacking.Sharp
