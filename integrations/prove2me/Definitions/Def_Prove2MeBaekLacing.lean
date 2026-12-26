import Mathlib

namespace Prove2MeBaekLacing

abbrev Coloring (N : ℕ) := Fin N → Fin N → Fin N → Bool

variable {N : ℕ}

def Chain (C : Coloring N) (b : Bool) (m : ℕ) (p q : Fin N) : Prop :=
  ∃ f : Fin (m + 1) → Fin N, StrictMono f ∧ f 0 = p ∧ f (Fin.last m) = q ∧
    ∀ i j k : Fin (m + 1), j.val = i.val + 1 → k.val = j.val + 1 →
      C (f i) (f j) (f k) = b

def Laced (C : Coloring N) (n : ℕ) (p q : Fin N) : Prop :=
  Chain C true (n - 2) p q ∧
    ∃ a b : ℕ, (a + 1) + (b + 1) = n - 1 ∧
      ∃ s t : Fin N, Chain C true a s p ∧ Chain C true b q t

end Prove2MeBaekLacing
