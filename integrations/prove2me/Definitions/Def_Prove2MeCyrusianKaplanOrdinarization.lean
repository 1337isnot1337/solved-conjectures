import Mathlib

namespace Prove2MeCyrusianKaplanOrdinarization

def Semigroups (g r : ℕ) : Set (AddSubmonoid ℕ) :=
  {S | (S : Set ℕ)ᶜ.Finite ∧ (S : Set ℕ)ᶜ.ncard = g ∧
    ((S : Set ℕ) ∩ Set.Icc 1 g).ncard = r}

noncomputable def count (g r : ℕ) : ℕ :=
  (Semigroups g r).ncard

end Prove2MeCyrusianKaplanOrdinarization
