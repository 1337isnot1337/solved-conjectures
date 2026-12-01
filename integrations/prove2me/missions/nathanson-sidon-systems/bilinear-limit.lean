import Definitions.Def_Prove2MeNathansonSidon

open Prove2MeNathansonSidon

open scoped BigOperators

theorem Prove2MeNathansonSidon.bilinear_limit (c : Fin 2 → ℤ) (_hnz : ∀ i, c i ≠ 0) :
    Filter.Tendsto (fun N : ℕ => (maxSize c N : ℝ)^2/(N : ℝ)) Filter.atTop
      (nhds (((c 0).natAbs + (c 1).natAbs : ℕ) /
        (Nat.gcd (c 0).natAbs (c 1).natAbs : ℝ))) := by sorry
