import Definitions.Def_Prove2MeGridTreeTreewidth

open Prove2MeGridTreeTreewidth

theorem Prove2MeGridTreeTreewidth.bag_width (n k q : ℕ) (hn : 2 ≤ n) (G : SimpleGraph (Fin 3 → Fin n))
    (hg : Grid G) (T : SimpleGraph (Fin q)) (B : Fin q → Finset (Fin 3 → Fin n))
    (hd : Decomposition G T B)
    (hw : ∀ i, TreeWidthLE (G.induce (↑(B i) : Set (Fin 3 → Fin n))) k) :
    n ≤ 2*(k+1) := by sorry
