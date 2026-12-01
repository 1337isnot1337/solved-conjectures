import Definitions.Def_Prove2MeCyclicEventDeterminant

open Prove2MeCyclicEventDeterminant

open scoped BigOperators

theorem Prove2MeCyclicEventDeterminant.event_factorization (k r : ℕ) (hk : 2 ≤ k) (hr : 1 ≤ r) (hrk : r < k)
    (f : Fin (k-1) → Fin r) (hf : Function.Surjective f) (D : Finset (Fin (k-1)))
    (x : Fin k → ℤ) :
    totalWeight f D x =
      subsetFactor x^(r-1) * (∏ i ∈ D, x (lift i)) *
        (∏ i ∈ Finset.univ.filter (fun i => i ∉ D), (1+x (lift i))) := by sorry
