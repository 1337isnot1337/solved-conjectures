import Definitions.Def_Prove2MeShiftedRunnerCertificates

open Prove2MeShiftedRunnerCertificates

open scoped BigOperators

theorem Prove2MeShiftedRunnerCertificates.uniform_margin_each_size (n : ℕ) (hl : 18 ≤ n) (hu : n ≤ 57) :
    ∃ v : Fin n ↪ ℕ, ∃ s : Fin n → ℚ, ∃ bound : ℝ,
      (∀ i, 0 < v i ∧ (s i : ℝ) ∈ Set.Ico (0 : ℝ) 1) ∧
      bound < 1/((n : ℝ)+1) ∧
      ∀ t : ℝ, ∃ i : Fin n, phaseDistance ((s i : ℝ)+(v i : ℝ)*t) ≤ bound := by sorry
