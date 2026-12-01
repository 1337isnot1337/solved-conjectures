import Definitions.Def_Prove2MePointDegreeSpectrum

open Prove2MePointDegreeSpectrum

open scoped BigOperators

theorem Prove2MePointDegreeSpectrum.uniform_linear_deficit (n : ℕ) (hn : 3 ≤ n) (lines : Finset (Finset (Fin n))) (h : LinearSpace lines) :
    17 * degreeSpectrum lines + 13 ≤ 16 * n := by sorry
