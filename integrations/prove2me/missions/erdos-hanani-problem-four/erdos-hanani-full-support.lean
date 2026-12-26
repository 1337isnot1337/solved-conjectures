import Definitions.Def_Prove2MeErdosHanani

open Prove2MeErdosHanani

theorem Prove2MeErdosHanani.full_support_even_limits :
    ∃ a : ℕ → ℕ, IsLSeries 1 (fun j => (a j : ℝ)) Nat.succ ∧
      Asymptotics.IsLittleO Filter.atTop
        (fun j : ℕ => (a j : ℝ)) (fun j : ℕ => (j : ℝ)) ∧
      cesaroAttainable (fun j => (a j : ℝ)) = Set.range (fun z : ℤ => 2 * (z : ℝ)) := by sorry
