import Definitions.Def_Prove2MeBaekLacing

open Prove2MeBaekLacing

theorem Prove2MeBaekLacing.interweaving
    (n k N : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hN : Nat.choose (n - 1) 2 + k ≤ N) (C : Coloring N)
    (hcap : ∀ p q : Fin N, ¬ Chain C false 3 p q)
    (hcup : ∀ p q : Fin N, ¬ Chain C true (n - 1) p q) :
    ∃ p q : Fin k → Fin N, StrictMono p ∧ StrictMono q ∧
      (∀ i j : Fin k, p i ≤ q j) ∧
      ∀ i : Fin k, Laced C n (p i) (q i) := by sorry
