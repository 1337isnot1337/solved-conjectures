import Definitions.Def_Prove2MeNearestNeighbourProducts

open Prove2MeNearestNeighbourProducts

theorem Prove2MeNearestNeighbourProducts.no_product_bound (d k m t : ℕ) (hd : 3 ≤ d) (hk : 2 ≤ k) (hm : 1 ≤ m) :
    ∃ (n : ℕ) (p : Fin n → Space d) (N : Fin n → Finset (Fin n)),
      Function.Injective p ∧ Nearest k p N ∧
      ∀ (q : ℕ) (H : SimpleGraph (Fin q)), TreeWidthLE H t →
        ¬ ∃ f : Fin n → Fin q × (Fin m → ℤ), Function.Injective f ∧
          ∀ i j, j ∈ N i → ((f i).1 = (f j).1 ∨ H.Adj (f i).1 (f j).1) ∧
            ∀ a, |(f i).2 a - (f j).2 a| ≤ 1 := by sorry
