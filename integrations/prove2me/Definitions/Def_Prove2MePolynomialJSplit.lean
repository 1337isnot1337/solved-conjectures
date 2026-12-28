import Mathlib

namespace Prove2MePolynomialJSplit

def IsJ (A : Set ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ f : Fin k → ℕ → ℕ, (∀ i t, 0 < f i t) →
    ∃ (a : ℕ) (H : Finset ℕ), 0 < a ∧ H.Nonempty ∧
      ∀ i, a + (∑ t ∈ H, f i t) ∈ A

def PolyJ (A : Set ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ f : Fin k → ℕ → ℕ, (∀ i t, 0 < f i t) →
    ∀ T : Finset (Polynomial ℤ), T.Nonempty → (∀ p ∈ T, p.eval 0 = 0) →
      ∃ (a : ℕ) (H : Finset ℕ), 0 < a ∧ H.Nonempty ∧
        ∀ i, ∀ p ∈ T, ∃ z ∈ A,
          (z : ℤ) = a + p.eval (∑ t ∈ H, (f i t : ℤ))

def Avoids (A : Set ℕ) : Prop :=
  ∀ F : Finset ℕ, F.Nonempty → ∀ b ∈ A,
    let t := ∑ i ∈ F, (2 : ℕ) ^ Nat.factorial (i+2)
    ¬ (b+t ∈ A ∧ b+t^2 ∈ A)

end Prove2MePolynomialJSplit
