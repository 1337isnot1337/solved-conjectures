import Mathlib

namespace Prove2MeBlazsikLemonsRainbowBlocks

def EqualPartition {V : Type*} (b : ℕ) (P : Finset (Finset V)) : Prop :=
  (∀ B ∈ P, B.card=b) ∧ ∀ v : V, ∃! B : Finset V, B ∈ P ∧ v ∈ B

end Prove2MeBlazsikLemonsRainbowBlocks
