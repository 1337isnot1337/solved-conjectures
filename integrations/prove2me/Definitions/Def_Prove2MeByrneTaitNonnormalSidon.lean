import Mathlib

namespace Prove2MeByrneTaitNonnormalSidon

def wordProduct {Γ : Type*} [Group Γ] (A : Finset Γ) (k : ℕ)
    (w : Fin k → {a : Γ // a ∈ A}) : Γ :=
  (List.ofFn (fun i => (w i).val)).prod

def Sidon {Γ : Type*} [Group Γ] (A : Finset Γ) (k : ℕ) : Prop :=
  Function.Injective (wordProduct A k)

end Prove2MeByrneTaitNonnormalSidon
