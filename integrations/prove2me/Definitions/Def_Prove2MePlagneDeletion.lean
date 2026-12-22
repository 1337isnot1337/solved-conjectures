import Mathlib

open Filter

namespace Prove2MePlagneDeletion

def sufficient (A : Set ℤ) (h : ℕ) : Prop :=
  ∀ᶠ z : ℤ in atTop, ∃ f : Fin h → ℤ, (∀ i, f i ∈ A) ∧ ∑ i, f i = z

end Prove2MePlagneDeletion
