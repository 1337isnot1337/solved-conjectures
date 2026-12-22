import Definitions.Def_Prove2MeBinaryCyclicCode

open Prove2MeBinaryCyclicCode

theorem Prove2MeBinaryCyclicCode.classification (k : ℕ) (hk : 4 ≤ k) (E : Type) [Field E] [Fintype E]
    [CharP E 2] (hE : Fintype.card E = 2 ^ (2 * k)) :
    (spread k E).card = 2 ^ k + 1 ∧
    ∀ C : Finset (Finset E), cyclicCode k C ↔ C = spread k E := by sorry
