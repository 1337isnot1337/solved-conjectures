import Definitions.Def_Prove2MeByrneTaitNonnormalSidon

open Prove2MeByrneTaitNonnormalSidon

open scoped BigOperators

theorem Prove2MeByrneTaitNonnormalSidon.uniform_gap {Γ : Type*} [Group Γ] [Fintype Γ] (H : Subgroup Γ)
    (hAbl : ∀ a b : H, a*b=b*a) (k : ℕ) (hk : 2 ≤ k) (A : Finset Γ)
    (hh : 2 ≤ H.index) (hΓ : 2*(2*H.index)^k ≤ Fintype.card Γ) (hS : Sidon A k) :
    let h := (H.index : ℝ)
    (A.card : ℝ) ≤ (1+((2*(h-1))^k)⁻¹)^(-(1 : ℝ)/k)*
      (Fintype.card Γ : ℝ)^((1 : ℝ)/k) := by sorry
