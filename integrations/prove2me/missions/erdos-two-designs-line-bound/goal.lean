import Definitions.Def_Prove2MeErdosTwoDesigns

open Prove2MeErdosTwoDesigns

theorem Prove2MeErdosTwoDesigns.line_bound (n : ℕ) (hn : 3 ≤ n)
    (lines : LineFamily n) (hdesign : IsTwoDesignOn Finset.univ lines)
    (hb : 2 ≤ lines.card) (hnear : ¬ IsNearPencil lines)
    (hplane : ¬ IsProjectivePlane n lines) (hbreak : ¬ IsOneLineBreak n lines) :
    n ^ 2 + 3 * n + 1 ≤ lines.card := by sorry
