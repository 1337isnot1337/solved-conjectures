import Mathlib

namespace Prove2MeUnavoidableJ

def Tests (d : ℕ) (A : Set ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ f : Fin k → ℕ → ℕ, (∀ i t, 0 < f i t) →
    ∀ T : Finset (Polynomial ℕ), T.Nonempty →
      (∀ p ∈ T, p ≠ 0 ∧ p.eval 0 = 0 ∧ p.natDegree ≤ d) →
      ∃ (a : ℕ) (H : Finset ℕ), 0 < a ∧ H.Nonempty ∧
        ∀ i, ∀ p ∈ T, a + p.eval (∑ t ∈ H, f i t) ∈ A

def Solves {s : ℕ} (R : MvPolynomial (Fin s) ℤ) (A : Set ℕ) : Prop :=
  ∃ b ∈ A, ∃ x : Fin s → ℕ, (∀ i, x i ∈ A) ∧ (∃ i, x i ≠ b) ∧
    MvPolynomial.eval (fun i => (x i : ℤ) - b) R = 0

def Curve {s : ℕ} (R : MvPolynomial (Fin s) ℤ) (d : ℕ) : Prop :=
  ∃ p : Fin s → Polynomial ℚ, (∃ i, p i ≠ 0) ∧
    (∀ i, (p i).eval 0 = 0 ∧ (p i).natDegree ≤ d) ∧
    MvPolynomial.eval₂ (Int.castRingHom (Polynomial ℚ)) p R = 0

end Prove2MeUnavoidableJ
