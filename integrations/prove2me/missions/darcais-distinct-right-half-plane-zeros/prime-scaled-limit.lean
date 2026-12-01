import Definitions.Def_Prove2MeDArcaisDistinctZeros

open Prove2MeDArcaisDistinctZeros

open scoped BigOperators

theorem Prove2MeDArcaisDistinctZeros.prime_scaled_limit :
    ∃ M : ℕ, 0 < M ∧ ∃ z : ℂ, 0 < z.re ∧ ∃ w : ℕ → ℂ,
      (∃ P : ℕ, ∀ p ≥ P, p.Prime → value (w p) (M*p)=0) ∧
      Filter.Tendsto (fun p : ℕ => ((M*p : ℕ) : ℂ)*w p)
        (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime}) (nhds z) := by sorry
