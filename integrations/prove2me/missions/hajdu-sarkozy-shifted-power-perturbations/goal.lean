import Definitions.Def_Prove2MeShiftedPowerPerturbations

open Prove2MeShiftedPowerPerturbations

open scoped BigOperators

theorem Prove2MeShiftedPowerPerturbations.sparse_perturbations (k : ℕ) (hk : 2 ≤ k) (c : ℤ) (hc : c ≠ 0) (R : Set ℕ)
    (hR : Positive R)
    (sparse : Filter.Tendsto
      (fun N : ℕ => (countThrough ((R \ shiftedPowers k c) ∪ (shiftedPowers k c \ R)) N : ℝ) /
        (N : ℝ) ^ (1 / (k : ℝ))) Filter.atTop (nhds 0)) :
    TotallyPrimitive R := by sorry
