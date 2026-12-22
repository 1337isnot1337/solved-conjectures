import Mathlib

namespace Prove2MeChaeLeeCyclic

def repeatedSum (n k : ℕ) (A : Finset (ZMod n)) (x : ZMod n) : Prop :=
  ∃ a : Fin k → ZMod n, (∀ i, a i ∈ A) ∧ ∑ i, a i = x

end Prove2MeChaeLeeCyclic
