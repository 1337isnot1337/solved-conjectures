import Definitions.Def_Prove2MeTorusSpine

open Prove2MeTorusSpine

theorem Prove2MeTorusSpine.spine_lower_bound (m d : ℕ) (hm : 3 ≤ m) (hd : 1 ≤ d)
    (S : Finset (Fin d → ZMod m)) (hS : Spine m d S) :
    Real.log (2 * (d : ℝ) + 1) /
        (4 + (10 * (d : ℝ) + 2) * Real.log (2 * (d : ℝ) + 1) / m) *
      (m : ℝ) ^ (d - 1) ≤ S.card := by sorry
