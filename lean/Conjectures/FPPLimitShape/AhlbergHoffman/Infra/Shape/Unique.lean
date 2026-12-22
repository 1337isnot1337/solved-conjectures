/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
Source: https://github.com/LeanPool/lean-pool at 255c9f3c82f134464a161d2385fe3f61f53b3318,
  LeanPool/FPPLimitShape/AhlbergHoffman/Infra/Shape/Unique.lean. Changed here: the module keywords and import
  paths. Declarations not used here are removed.
  See ../LICENSE-lean-pool.
-/
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Conjectures.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
import Conjectures.FPPLimitShape.AhlbergHoffman.Infra.Convex.Basic

/-!
# Uniqueness of the shape-theorem norm

If two norms `μ, ν` both satisfy `IsShapeNorm P μ` for a probability measure `P`, pick a
configuration where both limits hold. Along `n • z` the two normalized errors tend to `0`, while
`|μ (n z) - ν (n z)| / |n z| = |μ z - ν z| / |z|` does not depend on `n`; hence `μ = ν` on the
lattice. By homogeneity and continuity, `μ = ν` everywhere.
-/

open MeasureTheory Filter Topology Set

namespace AhlbergHoffman.Shape

theorem toPlane_apply_zero (z : ℤ × ℤ) : toPlane z 0 = (z.1 : ℝ) := by
  simp [toPlane]

theorem toPlane_apply_one (z : ℤ × ℤ) : toPlane z 1 = (z.2 : ℝ) := by
  simp [toPlane]

theorem toPlane_nsmul (n : ℕ) (z : ℤ × ℤ) : toPlane (n • z) = (n : ℝ) • toPlane z := by
  rw [Convex.eq_iff]
  simp [toPlane_apply_zero, toPlane_apply_one]

theorem toPlane_ne_zero {z : ℤ × ℤ} (hz : z ≠ 0) : toPlane z ≠ 0 := by
  intro h
  apply hz
  have h0 := congrArg (fun v : Plane ↦ v 0) h
  have h1 := congrArg (fun v : Plane ↦ v 1) h
  simp only [toPlane_apply_zero, toPlane_apply_one] at h0 h1
  ext <;> simp_all

/-- Two seminorms on the plane which agree on the lattice are equal. -/
theorem seminorm_eq_of_eq_on_lattice {μ ν : Seminorm ℝ Plane}
    (h : ∀ z : ℤ × ℤ, μ (toPlane z) = ν (toPlane z)) : μ = ν := by
  ext x
  set y : ℕ → Plane := fun k ↦ ((k : ℝ) + 1)⁻¹ •
    toPlane (⌊((k : ℝ) + 1) * x 0⌋, ⌊((k : ℝ) + 1) * x 1⌋) with hy
  have hyx : Tendsto y atTop (𝓝 x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h2 : Tendsto (fun k : ℕ ↦ 2 * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) h2
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hcoord : ∀ i : Fin 2, |(y k - x) i| ≤ 1 / ((k : ℝ) + 1) := by
      intro i
      have hfl : ∀ a : ℝ, |((k : ℝ) + 1)⁻¹ * ⌊((k : ℝ) + 1) * a⌋ - a| ≤ 1 / ((k : ℝ) + 1) := by
        intro a
        have h1 := Int.floor_le (((k : ℝ) + 1) * a)
        have h2 := Int.lt_floor_add_one (((k : ℝ) + 1) * a)
        rw [abs_le]
        constructor
        · rw [← sub_nonneg]
          have : ((k : ℝ) + 1)⁻¹ * ⌊((k : ℝ) + 1) * a⌋ - a + 1 / ((k : ℝ) + 1) =
              ((k : ℝ) + 1)⁻¹ * (⌊((k : ℝ) + 1) * a⌋ - ((k : ℝ) + 1) * a + 1) := by
            field_simp
          rw [show ((k : ℝ) + 1)⁻¹ * ⌊((k : ℝ) + 1) * a⌋ - a - -(1 / ((k : ℝ) + 1)) =
            ((k : ℝ) + 1)⁻¹ * ⌊((k : ℝ) + 1) * a⌋ - a + 1 / ((k : ℝ) + 1) by ring, this]
          exact mul_nonneg (inv_nonneg.2 hk.le) (by linarith)
        · rw [← sub_nonneg]
          have : 1 / ((k : ℝ) + 1) - (((k : ℝ) + 1)⁻¹ * ⌊((k : ℝ) + 1) * a⌋ - a) =
              ((k : ℝ) + 1)⁻¹ * (((k : ℝ) + 1) * a - ⌊((k : ℝ) + 1) * a⌋ + 1) := by
            field_simp
            ring
          rw [this]
          exact mul_nonneg (inv_nonneg.2 hk.le) (by linarith)
      fin_cases i
      · simpa [hy, toPlane_apply_zero] using hfl (x 0)
      · simpa [hy, toPlane_apply_one] using hfl (x 1)
    have hn : ‖y k - x‖ ^ 2 ≤ (2 * (1 / ((k : ℝ) + 1))) ^ 2 := by
      rw [Convex.norm_sq_eq]
      have h0 := hcoord 0
      have h1 := hcoord 1
      have hp : 0 ≤ 1 / ((k : ℝ) + 1) := by positivity
      nlinarith [abs_nonneg ((y k - x) 0), abs_nonneg ((y k - x) 1), sq_abs ((y k - x) 0),
        sq_abs ((y k - x) 1)]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hn
  have hμ := ((Convex.continuous_seminorm μ).tendsto x).comp hyx
  have hν := ((Convex.continuous_seminorm ν).tendsto x).comp hyx
  refine tendsto_nhds_unique hμ (hν.congr fun k ↦ ?_)
  simp only [Function.comp_apply, hy, map_smul_eq_mul]
  rw [h]

theorem toPlane_zero : toPlane 0 = 0 := by
  rw [Convex.eq_iff]
  simp [toPlane_apply_zero, toPlane_apply_one]

end AhlbergHoffman.Shape
