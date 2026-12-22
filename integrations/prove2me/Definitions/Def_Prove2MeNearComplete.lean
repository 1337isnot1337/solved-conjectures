import Mathlib

namespace Prove2MeNearComplete

abbrev Family (n : ℕ) := Finset (Finset (Fin n))

def unavoidable {n : ℕ} (r e : ℕ) (P : Family n) : Prop :=
  (∀ U ∈ P, U.card = r) ∧
  ∀ H : Family n, (∀ U ∈ H, U.card = r) → H.card = e →
    ∃ σ : Equiv.Perm (Fin n), ∀ U ∈ P, U.image σ ∈ H

noncomputable def estimate (n r m : ℕ) : ℝ :=
  if m = 0 then (n : ℝ) ^ r else
    min ((n : ℝ) ^ r) ((n : ℝ) ^ (r + 1) * Real.log n / m)

end Prove2MeNearComplete
