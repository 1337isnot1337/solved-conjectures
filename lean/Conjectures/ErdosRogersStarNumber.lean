import Conjectures.ErdosRogersStarNumber.Cover
import Conjectures.ErdosRogersStarNumber.Grid
import Conjectures.ErdosRogersStarNumber.Translates

/-!
# The Erdős–Rogers star number

The star number of a family of sets is the largest number of members that meet one member, itself
included. Erdős and Rogers conjectured that every cover of `ℝⁿ` by closed sets of uniformly bounded
diameter has star number at least `2 ^ (n + 1) - 1`.

## Tilings below the conjectured bound

These results have no unproved hypothesis.

* `exists_tiling_of_six_le`: for `d ≥ 6` a periodic tiling of `ℝᵈ` by convex polytopes has star
  number at most `124 * 2 ^ (d - 6) - 1`.
* `not_erdosRogersBound`: the conjectured bound fails for every `n ≥ 6`, already for locally finite
  covers.
* `exists_symmetric_tiling`, `exists_symmetric_tiling_exponential`: centrally symmetric tiles, for
  `n ≥ 64` and with the exponential saving in dimension `8 r + t`.
* `exists_grid_tiling`, `exists_grid_counterexample`: the elementary example on the integer grid.
* `exists_fine_cover`, `not_lichtenbaumLower`: fine finite covers of the cube for `n ≥ 64`.

## Tilings by translates of one convex body

* `zonotope_weighted`, `zonotope_multiplicity`, `zonotope_contacts`: zonotopes in every dimension,
  without unproved hypotheses.
* `brick_star`: the brick tiling attains the bound in every dimension.
* `translates_multiplicity`, `translates_contacts`: all convex bodies in dimensions one through
  five. Two published theorems are hypotheses: `MinkowskiVenkovMcMullen` and, for dimension five,
  `GarberVoronoiFive`.
-/

namespace ErdosRogersStarNumber

open Set Metric Topology MeasureTheory Filter Pointwise

/-- The conjectured bound in its original wording: covers by closed sets of uniformly bounded
diameter, with no local finiteness clause and empty members allowed. -/
theorem not_bound_all_closed_covers {n : ℕ} (hn : 6 ≤ n) :
    ¬ ∀ T : Set (Set (EuclideanSpace ℝ (Fin n))), (∀ C ∈ T, IsClosed C) → ⋃₀ T = univ →
      (∃ R : ℝ, ∀ C ∈ T, ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ R) →
      ((2 ^ (n + 1) - 1 : ℕ) : ℕ∞) ≤ starNumber T := fun h =>
  not_erdosRogersBound hn fun T h1 h2 h3 _ => h T (fun C hC => (h1 C hC).1) h2 h3

/-- The brick centers are closed under subtraction, so they form an additive group. -/
theorem brickCenters_sub {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ brickCenters d)
    (hy : y ∈ brickCenters d) : x - y ∈ brickCenters d :=
  Brick.IsCenter.sub hx hy

/-- In the brick tiling every contact between different tiles has codimension one. -/
theorem brick_contactDim {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ brickCenters d)
    (hy : y ∈ starVectors (brickTile d) (brickCenters d) x) (hyx : y ≠ x) :
    contactDim (brickTile d) x y + 1 = d := by
  obtain ⟨s, H, hs, -, -, -, h, -⟩ :=
    zonotope_contacts (brick_tiling d) (brickTile_isZonotope d) hx
  rw [brick_star hx, Nat.cast_inj] at hs
  simpa using h.1 (by simpa using hs.symm) y hy hyx

/-- **Dimension 72.** With nine blocks the exponential estimate alone is below the conjectured
bound. -/
theorem exists_symmetric_tiling_72 :
    ∃ T : Set (Set (EuclideanSpace ℝ (Fin 72))), IsConvexTiling T ∧ AllSymmetric T ∧
      starNumber T < ((2 ^ 73 - 1 : ℕ) : ℕ∞) := by
  obtain ⟨T, h1, h2, -, S, hS, h3⟩ := exists_symmetric_tiling_exponential (r := 9) (by norm_num) 0
  refine ⟨T, h1, h2, ?_⟩
  rw [hS, Nat.cast_lt]
  norm_num at h3 ⊢
  omega

/-- The lower bound on the star of every zonotopal tile, stated alone. -/
theorem zonotope_star_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K X : Set E}
    (h : IsTranslativeTiling K X) (hK : IsZonotope K) {x : E} (hx : x ∈ X) :
    ((2 ^ (Module.finrank ℝ E + 1) - 1 : ℕ) : ℕ∞) ≤ (starVectors K X x).encard := by
  obtain ⟨s, H, hs, -, -, hle, -⟩ := zonotope_contacts h hK hx
  rw [hs]; exact_mod_cast hle

end ErdosRogersStarNumber
