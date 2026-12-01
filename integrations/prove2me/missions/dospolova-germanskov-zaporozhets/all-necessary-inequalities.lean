import Definitions.Def_Prove2MeIntrinsicVolumeCounterexamples

open Prove2MeIntrinsicVolumeCounterexamples

open scoped BigOperators

theorem Prove2MeIntrinsicVolumeCounterexamples.all_necessary_inequalities (c : ℝ) (_hc : 0 < c) :
    factorialSequence c 0=1 ∧ (∀ k, 0 < factorialSequence c k) ∧
    ∀ k : ℕ, 0<k →
      (factorialSequence c k)^2 =
        ((k : ℝ)+1)/(k : ℝ)*factorialSequence c (k-1)*factorialSequence c (k+1) := by sorry
