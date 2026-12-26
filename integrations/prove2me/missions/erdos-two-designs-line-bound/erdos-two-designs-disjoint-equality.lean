import Definitions.Def_Prove2MeErdosTwoDesigns

open Prove2MeErdosTwoDesigns

theorem Prove2MeErdosTwoDesigns.disjoint_equality_iff (n : ℕ) (hn : 5 ≤ n) :
    (∃ lines : LineFamily n, IsTwoDesignOn Finset.univ lines ∧
      lines.card = n ^ 2 + 3 * n + 1 ∧
      ∃ A ∈ lines, ∃ B ∈ lines,
        A ≠ B ∧ A.card = n + 1 ∧ B.card = n + 1 ∧ Disjoint A B) ↔
    (∃ plane : LineFamily (n + 1), IsProjectivePlane (n + 1) plane) := by sorry
