import Definitions.Def_Prove2MeQuasiSumSidon

open Prove2MeQuasiSumSidon

theorem Prove2MeQuasiSumSidon.quadratic_growth :
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ i, 0 < a i) ∧
      (∃ C : ℕ, ∀ i, a i ≤ C * (i + 1)^2) ∧
      Filter.Tendsto (fun N : ℕ => ((prefixSums a N).card : ℝ) / (N : ℝ)^2)
        Filter.atTop (nhds (1 / 2 : ℝ)) := by sorry
