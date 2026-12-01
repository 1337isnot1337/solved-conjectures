import Definitions.Def_Prove2MeFanTringaliPowerLengths

open Prove2MeFanTringaliPowerLengths

open scoped BigOperators

theorem Prove2MeFanTringaliPowerLengths.same_spectrum_both_monoids {H : Type*} [Monoid H] [DecidableEq H] [IsDedekindFiniteMonoid H]
    (_hH : ∃ u : H, (Set.range fun n : ℕ => u^(n+1)).Infinite)
    (S : Finset ℕ) (_hS : S.Nonempty) (_hmin : ∀ i ∈ S, 2 ≤ i) :
    ∃ A : Finset H, A.Nonempty ∧ MeetsUnits A ∧
      lengths A = (S : Set ℕ) ∧ restrictedLengths A = (S : Set ℕ) := by sorry
