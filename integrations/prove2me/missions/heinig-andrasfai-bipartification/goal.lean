import Definitions.Def_Prove2MeAndrasfai

open Prove2MeAndrasfai

open scoped BigOperators

theorem Prove2MeAndrasfai.weighted_bipartification {V : Type} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (hk : 0 < k) (f : V → Fin (3*k-1))
    (hf : ∀ ⦃u v⦄, G.Adj u v → templateAdj k (f u) (f v))
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    ∃ color : V → Bool, (monochromaticWeight G w color) ≤ (∑ v, w v)^2 / 25 := by sorry
