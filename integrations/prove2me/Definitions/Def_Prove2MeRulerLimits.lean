import Mathlib

open Filter
open scoped Topology

namespace Prove2MeRulerLimits

def ruler (d N : ℕ) (A : Finset (Fin d → ℤ)) : Prop :=
  (∀ a ∈ A, ∀ i, 0 ≤ a i ∧ a i ≤ (N : ℤ)) ∧
  ∀ v : Fin d → ℤ, (∀ i, |v i| ≤ (N : ℤ)) → ∃ a ∈ A, ∃ b ∈ A, a - b = v

noncomputable def marks (d N : ℕ) : ℕ :=
  sInf {k | ∃ A : Finset (Fin d → ℤ), ruler d N A ∧ A.card = k}

end Prove2MeRulerLimits
