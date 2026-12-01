import Definitions.Def_Prove2MeIntrinsicVolumeCounterexamples

open Prove2MeIntrinsicVolumeCounterexamples

open scoped BigOperators

theorem Prove2MeIntrinsicVolumeCounterexamples.factorial_sequences_impossible {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (K : Set H)
    (_hne : K.Nonempty) (_hcpt : IsCompact K) (_hconvex : Convex ℝ K)
    (_hfinite : intrinsicVolume K 1 ≠ ⊤)
    (c : ℝ) (_hc : 0 < c) :
    ¬ ∀ k : ℕ, intrinsicVolume K k = ENNReal.ofReal (factorialSequence c k) := by sorry
