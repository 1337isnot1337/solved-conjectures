import Mathlib

namespace Prove2MeBabaiPathSpectrum

def distanceGraph (n : ℕ) (D : Finset ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ Nat.dist i.val j.val ∈ D
  symm.symm := by
    intro i j h
    exact ⟨h.1.symm, by simpa [Nat.dist_comm] using h.2⟩
  loopless.irrefl := by simp

def spectrum (n k : ℕ) : Set ℕ :=
  {r | ∃ D : Finset ℕ, D ⊆ Finset.Ico 1 n ∧ D.card = k ∧
    (distanceGraph n D).chromaticNumber = (r : ℕ∞)}

end Prove2MeBabaiPathSpectrum
