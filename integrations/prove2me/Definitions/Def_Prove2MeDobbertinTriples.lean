import Mathlib

open scoped Classical

namespace Prove2MeDobbertinTriples

noncomputable def tripleCount {F : Type*} [Field F] [Fintype F] (d : ℕ) (b : F) : ℕ :=
  (Finset.univ.filter fun S : Finset F =>
    S.card = 3 ∧ (∑ x ∈ S, x) = 0 ∧ (∑ x ∈ S, x^d) = b).card

end Prove2MeDobbertinTriples
