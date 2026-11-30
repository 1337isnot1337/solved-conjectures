import Definitions.Def_Prove2MeCubeCovering

open Prove2MeCubeCovering

open scoped BigOperators

theorem Prove2MeCubeCovering.strict_cube_covering (d : ℕ) (hd : 3 ≤ d) :
    ∃ (m : ℕ) (corner : Fin m → Point d) (side : Fin m → ℝ),
      0 < m ∧ (∀ i, 0 < side i) ∧
      let allCubes := ⋃ i, cube (corner i) (side i)
      0 < MeasureTheory.volume allCubes ∧ MeasureTheory.volume allCubes < ⊤ ∧
      ∀ S : Finset (Fin m),
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (cube (corner i) (side i))
          (cube (corner j) (side j))) →
        MeasureTheory.volume (⋃ i ∈ S, cube (corner i) (side i)) ≤
          ENNReal.ofReal (1 / (2 : ℝ)^d - 1/1088 * (2/7 : ℝ)^(d-2)) *
            MeasureTheory.volume allCubes := by sorry
