import Definitions.Def_Prove2MeWeakDiameter

open Prove2MeWeakDiameter

theorem Prove2MeWeakDiameter.two_color_bound {n k : ℕ} (hk : 1 ≤ k) (G : SimpleGraph (Fin n)) (hG : TreeWidthLE G k) :
    ∃ c : Fin n → Bool, ∀ b : Bool, ∀ x y : {v // c v = b},
      (G.induce {v | c v = b}).Reachable x y →
      G.dist x.val y.val ≤ 4 * k ^ 2 + 3 * k - 2 := by sorry
