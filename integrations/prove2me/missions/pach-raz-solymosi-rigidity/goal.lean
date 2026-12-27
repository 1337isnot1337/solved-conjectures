import Definitions.Def_Prove2MePachRazSolymosi

open Prove2MePachRazSolymosi

theorem Prove2MePachRazSolymosi.dense_flexible_frameworks (m : ℕ) (hm : 2 ≤ m) :
    ∃ (G : SimpleGraph (Fin (4 * m))) (p : Fin (4 * m) → Plane),
      Function.Injective p ∧ G.Colorable 2 ∧
      G.edgeSet.ncard = 2 * m ^ 2 + 2 * m ∧
      (∀ v, ¬ Collinear ℝ (p '' G.neighborSet v)) ∧
      (∀ v x y, G.Adj v x → G.Adj v y → x ≠ y →
        ¬ Collinear ℝ ({p v, p x, p y} : Set Plane)) ∧
      ∀ H : G.Subgraph, 3 ≤ H.verts.ncard →
        Flexible H.coe (fun v => p v.val) := by sorry
