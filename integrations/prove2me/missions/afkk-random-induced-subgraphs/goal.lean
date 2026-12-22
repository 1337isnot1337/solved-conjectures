import Definitions.Def_Prove2MeAFKKRegular

open scoped Classical

open Prove2MeAFKKRegular

theorem Prove2MeAFKKRegular.regular_survival (ε : ℝ) (he : 0 < ε) (N : ℕ) :
    ∃ n k : ℕ, N < n ∧ 16384*k = n ∧ ∃ G : SimpleGraph (Fin n),
      (∀ x, 2 * G.degree x = n) ∧
      IsGreatest {j : ℕ | ∃ S : Finset (Fin n), S.card = j ∧ indep G S} k ∧
      (1 - ε) * (2 : ℝ)^n ≤ survives G k := by sorry
