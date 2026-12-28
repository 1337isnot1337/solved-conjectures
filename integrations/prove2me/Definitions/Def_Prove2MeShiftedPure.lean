import Mathlib

namespace Prove2MeShiftedPure

open scoped Classical

noncomputable section

def P (e : ℕ) : Polynomial ℤ := (1 + Polynomial.X)^e

def Q (e : ℕ) : Polynomial ℤ :=
  (1 + Polynomial.X + Polynomial.X^2)^2 * (1 + Polynomial.X)^(e-5)

def deg {n : ℕ} (a : Fin n → ℕ) : ℕ := ∑ i, a i

def PureCounts (e : ℕ) (p : Polynomial ℤ) : Prop :=
  ∃ (n : ℕ) (F : Finset (Fin n → ℕ)), F.Nonempty ∧
    (∀ a ∈ F, ∀ b, b ≤ a → b ∈ F) ∧
    (∀ a ∈ F, deg a ≤ e ∧ ∃ b ∈ F, a ≤ b ∧ deg b = e) ∧
    ∀ j : ℕ, p.coeff j = ((F.filter fun a => deg a = j).card : ℤ)

end

end Prove2MeShiftedPure
