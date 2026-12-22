import Definitions.Def_Prove2MeYanPengDensity

open scoped Classical

open Prove2MeYanPengDensity

theorem Prove2MeYanPengDensity.exact_value (r : ℕ) (hr : 3 ≤ r) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t → ∀ F : Edges t, uniform r F →
      (∀ e ∈ F, ∀ f ∈ F, e ≠ f → (e ∩ f).card ≤ 1) →
      IsGreatest (values r F) (((t - 1).descFactorial r : ℝ) / ((↑(t - 1) : ℝ)^r)) := by sorry
