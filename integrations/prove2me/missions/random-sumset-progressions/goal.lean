import Definitions.Def_Prove2MeRandomSumsetAP

open Filter

open Prove2MeRandomSumsetAP

theorem Prove2MeRandomSumsetAP.fixed_lengths (k : ℕ) (hk : 4 ≤ k) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, N.Prime → ∀ q ∈ Set.Icc (0 : ℝ) 1,
      |miss N k q - threshold N k q| < ε := by sorry
