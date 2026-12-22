import Mathlib

namespace Prove2MePositiveFive

open scoped Classical

noncomputable def fibCount (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter fun t => ∃ i : ℕ, Nat.fib i = t).card

def hasSums (A : Finset ℕ) : Prop :=
  ∃ x : Fin 5 ↪ ℕ, (∀ i, 0 < x i) ∧ ∀ i j, i ≠ j → x i + x j ∈ A

end Prove2MePositiveFive
