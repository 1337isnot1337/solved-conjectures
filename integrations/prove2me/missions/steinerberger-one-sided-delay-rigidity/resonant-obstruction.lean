import Definitions.Def_Prove2MeSteinerbergerDelayPeriods

open Prove2MeSteinerbergerDelayPeriods

open scoped BigOperators

theorem Prove2MeSteinerbergerDelayPeriods.resonant_obstruction (T : ℝ) (hT : 0 < T) (hR : Resonant T) (f : ℝ → ℝ)
    (hf : ContDiff ℝ 1 f) (hp : Function.Periodic f T) (hE : OneSided f)
    (hn : ∃ x, f x < 0) : ∃ c : ℝ, ∀ x, f x=c := by sorry
