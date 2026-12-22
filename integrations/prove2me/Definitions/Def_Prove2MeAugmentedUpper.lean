import Mathlib

namespace Prove2MeAugmentedUpper

def containsCopy {n m : ℕ} (r : ℕ) (F : SimpleGraph (Fin m))
    (H : Finset (Finset (Fin n))) : Prop :=
  ∃ S : Finset (Fin n), S.card = r - 2 ∧
    ∃ f : Fin m ↪ Fin n, (∀ i, f i ∉ S) ∧
      ∀ i j, F.Adj i j → insert (f i) (insert (f j) S) ∈ H

end Prove2MeAugmentedUpper
