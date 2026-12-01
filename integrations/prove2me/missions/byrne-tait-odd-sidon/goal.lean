import Definitions.Def_Prove2MeByrneTaitNonnormalSidon

open Prove2MeByrneTaitNonnormalSidon

open scoped BigOperators

theorem Prove2MeByrneTaitNonnormalSidon.explicit_density {Γ : Type*} [Group Γ] [Fintype Γ] (H : Subgroup Γ)
    (hAbl : ∀ a b : H, a*b=b*a) (k : ℕ) (hk : 2 ≤ k) (A : Finset Γ)
    (hh : 2 ≤ H.index) (hm : H.index < A.card) (hS : Sidon A k) :
    let h := (H.index : ℝ)
    let m := (A.card : ℝ)
    m^k/(Fintype.card Γ : ℝ) ≤ (1+((1-h/m)/(h-1))^k)⁻¹ := by sorry
