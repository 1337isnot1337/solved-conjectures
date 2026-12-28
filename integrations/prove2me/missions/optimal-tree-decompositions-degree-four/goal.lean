import Definitions.Def_Prove2MeOptimalTreeBags

open Prove2MeOptimalTreeBags

theorem Prove2MeOptimalTreeBags.optimal_bags {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hd : G.maxDegree ≤ 4) :
    ∃ (k q : ℕ) (T : SimpleGraph (Fin q)) (B : Fin q → Finset (Fin n)),
      Decomposition G T B ∧ (∀ i, (B i).card ≤ k + 1) ∧
      (∀ j, TreeWidthLE G j → k ≤ j) ∧
      ∀ i, TreeWidthLE (G.induce (↑(B i) : Set (Fin n))) 4 := by sorry
