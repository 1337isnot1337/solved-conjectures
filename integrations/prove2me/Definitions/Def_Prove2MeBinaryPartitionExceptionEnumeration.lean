import Mathlib

namespace Prove2MeBinaryPartitionExceptionEnumeration

noncomputable def binaryPartitions (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun counts : Fin (n+1) → Fin (n+1) =>
    (∑ i : Fin (n+1), (counts i).val*2^i.val)=n)).card

def exceptionIndices : Set ℕ :=
  {n | ¬ ∃ x y z : ℕ, binaryPartitions (2*n)=x^2+y^2+z^2}

def subsequences (m : ℕ) (f : ℕ → ℤ) : Set (ℕ → ℤ) :=
  {g | ∃ e r : ℕ, r < m ^ e ∧ g = (fun n => f (m ^ e * n + r))}

def Regular (m : ℕ) (f : ℕ → ℤ) : Prop :=
  (Submodule.span ℤ (subsequences m f)).FG

end Prove2MeBinaryPartitionExceptionEnumeration
