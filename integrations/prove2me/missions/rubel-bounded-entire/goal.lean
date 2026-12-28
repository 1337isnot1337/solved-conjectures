import Definitions.Def_Prove2MeRubelEntire

open Prove2MeRubelEntire

theorem Prove2MeRubelEntire.incompatible_bounds : IsClosed exceptional ∧
    (∃ f : ℂ → ℂ, TranscendentalEntire f ∧ BoundedOnSet f) ∧
    (∃ g : ℂ → ℂ, TranscendentalEntire g ∧ AwayOffSet g) ∧
    ∀ h : ℂ → ℂ, Differentiable ℂ h → BoundedOnSet h → AwayOffSet h →
      ∀ z, h z = h 0 := by sorry
