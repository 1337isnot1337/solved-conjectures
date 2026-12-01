import Definitions.Def_Prove2MeBabaiPathSpectrum

open Prove2MeBabaiPathSpectrum

open scoped BigOperators

theorem Prove2MeBabaiPathSpectrum.spectrum_eq_interval (n k : ℕ) (_hn : 2 ≤ n) (_hk : 1 ≤ k) (_hkn : k < n) :
    spectrum n k = Set.Icc ⌈(n : ℚ) / (n-k : ℕ)⌉₊ (k+1) := by sorry
