import Definitions.Def_Prove2MeRainbowStarGirth

open Prove2MeRainbowStarGirth

open scoped BigOperators

theorem Prove2MeRainbowStarGirth.four_cycle_required {V : Type} [Countable V] (G : SimpleGraph V) (hG : NoCycle G 4)
    (label : Sym2 V → ℕ) :
    ¬ RainbowStar (C := Bool) G label := by sorry
