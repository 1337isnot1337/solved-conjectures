import Definitions.Def_Prove2MeSharedNeighbourTrees

open Prove2MeSharedNeighbourTrees

theorem Prove2MeSharedNeighbourTrees.extremizers (r m k b : ℕ) (hr : 4 ≤ r) (hk : 3 ≤ k) (ho : Odd k)
    (T : SimpleGraph (Fin m)) [DecidableRel T.Adj] (A : Finset (Fin m))
    (ht : T.IsTree) (ha : 2*A.card ≤ m)
    (hp : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (hd : IsLeast {u : ℕ | ∃ x ∈ A, T.degree x = u} k)
    (hb : IsLeast {u : ℕ | ∃ y, Shared T A k y ∧ T.degree y = u} (b+2)) :
    let q := A.card - 1
    let c := q.choose 2 - q * (b-1) / 2
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ F : Family n,
      (Free T r F ∧ ∀ G : Family n, Free T r G → G.card ≤ F.card) ↔
        Construction r q k b (decide (1 ≤ b ∧ c < (k-1)/2)) F := by sorry
