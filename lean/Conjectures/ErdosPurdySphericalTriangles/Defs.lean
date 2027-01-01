import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Similar triangles on a round two-sphere: definitions

Sites are points of Euclidean three-space and lengths are straight chords.
-/

namespace ErdosPurdySphericalTriangles

open Finset

/-- A point of Euclidean three-space. -/
abbrev Site := EuclideanSpace ℝ (Fin 3)

/-- `U` is the vertex set of a triangle whose side lengths are proportional to `a, b, c`. -/
def SimilarTo (a b c : ℝ) (U : Finset Site) : Prop :=
  ∃ x y z : Site, U = {x, y, z} ∧ ∃ t : ℝ, 0 < t ∧
    dist x y = t * a ∧ dist y z = t * b ∧ dist z x = t * c

open Classical in
/-- The number of three-element subsets of `P` similar to a triangle with sides `a, b, c`. -/
noncomputable def triangleCount (P : Finset Site) (a b c : ℝ) : ℕ :=
  ((P.powersetCard 3).filter (SimilarTo a b c)).card

/-- The strict triangle inequalities, so that `a, b, c` are the sides of a nondegenerate
triangle. -/
def IsTriangle (a b c : ℝ) : Prop := a < b + c ∧ b < a + c ∧ c < a + b

/-- The written theorem. For every `ε > 0` one constant bounds the count by
`C * n ^ (12/7 + ε)` for every sphere, every finite set of sites on it and every shape. -/
def MainStatement : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (o : Site) (r : ℝ), 0 < r →
    ∀ P : Finset Site, (∀ p ∈ P, dist p o = r) →
      ∀ a b c : ℝ, IsTriangle a b c →
        (triangleCount P a b c : ℝ) ≤ C * (P.card : ℝ) ^ ((12 : ℝ) / 7 + ε)

/-- The dot product in coordinates. -/
def dot (x y : Site) : ℝ := x 0 * y 0 + x 1 * y 1 + x 2 * y 2

/-- The determinant of three vectors. -/
def det3 (x y z : Site) : ℝ :=
  x 0 * (y 1 * z 2 - y 2 * z 1) - x 1 * (y 0 * z 2 - y 2 * z 0) + x 2 * (y 0 * z 1 - y 1 * z 0)

/-- The unit sphere. -/
def OnSphere (x : Site) : Prop := dot x x = 1

theorem dot_comm (x y : Site) : dot x y = dot y x := by unfold dot; ring

theorem dot_add (x y z : Site) : dot x (y + z) = dot x y + dot x z := by
  simp only [dot, PiLp.add_apply]; ring

theorem dot_sub (x y z : Site) : dot x (y - z) = dot x y - dot x z := by
  simp only [dot, PiLp.sub_apply]; ring

theorem dot_smul (x y : Site) (c : ℝ) : dot x (c • y) = c * dot x y := by
  simp only [dot, PiLp.smul_apply, smul_eq_mul]; ring

theorem add_dot (x y z : Site) : dot (x + y) z = dot x z + dot y z := by
  simp only [dot, PiLp.add_apply]; ring

theorem sub_dot (x y z : Site) : dot (x - y) z = dot x z - dot y z := by
  simp only [dot, PiLp.sub_apply]; ring

theorem smul_dot (x y : Site) (c : ℝ) : dot (c • x) y = c * dot x y := by
  simp only [dot, PiLp.smul_apply, smul_eq_mul]; ring

theorem dist_sq (x y : Site) : dist x y ^ 2 = dot x x + dot y y - 2 * dot x y := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  simp only [Real.dist_eq, sq_abs, dot]; ring

theorem site_ext {x y : Site} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem dist_sq_sphere {x y : Site} (hx : OnSphere x) (hy : OnSphere y) :
    dist x y ^ 2 = 2 * (1 - dot x y) := by
  rw [dist_sq, hx, hy]; ring

theorem dot_lt_one {x y : Site} (hx : OnSphere x) (hy : OnSphere y) (h : x ≠ y) :
    dot x y < 1 := by
  have := dist_sq_sphere hx hy
  have h2 : 0 < dist x y ^ 2 := by have := dist_pos.mpr h; positivity
  linarith

/-- The square of the determinant is the Gram determinant. -/
theorem det3_sq (x y z : Site) :
    det3 x y z ^ 2 = dot x x * (dot y y * dot z z - dot y z ^ 2)
      - dot x y * (dot x y * dot z z - dot y z * dot x z)
      + dot x z * (dot x y * dot y z - dot y y * dot x z) := by
  unfold det3 dot; ring

/-- The cross product. -/
def cross (x y : Site) : Site :=
  !₂[x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

theorem cross_0 (x y : Site) : cross x y 0 = x 1 * y 2 - x 2 * y 1 := rfl
theorem cross_1 (x y : Site) : cross x y 1 = x 2 * y 0 - x 0 * y 2 := rfl
theorem cross_2 (x y : Site) : cross x y 2 = x 0 * y 1 - x 1 * y 0 := rfl

theorem dot_cross_left (x y : Site) : dot x (cross x y) = 0 := by
  simp only [dot, cross_0, cross_1, cross_2]; ring

theorem dot_cross_right (x y : Site) : dot y (cross x y) = 0 := by
  simp only [dot, cross_0, cross_1, cross_2]; ring

theorem dot_cross (x y z : Site) : dot z (cross x y) = det3 x y z := by
  simp only [dot, det3, cross_0, cross_1, cross_2]; ring

theorem cross_sq (x y : Site) :
    dot (cross x y) (cross x y) = dot x x * dot y y - dot x y ^ 2 := by
  simp only [dot, cross_0, cross_1, cross_2]; ring

theorem dot_self_nonneg (x : Site) : 0 ≤ dot x x := by
  unfold dot; nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1), mul_self_nonneg (x 2)]

theorem dot_self_eq_zero {x : Site} (h : dot x x = 0) : x = 0 := by
  unfold dot at h
  have h0 := mul_self_nonneg (x 0)
  have h1 := mul_self_nonneg (x 1)
  have h2 := mul_self_nonneg (x 2)
  exact site_ext (mul_self_eq_zero.mp (by linarith)) (mul_self_eq_zero.mp (by linarith))
    (mul_self_eq_zero.mp (by linarith))

/-- Expansion of a vector in `x, y, x × y`. -/
theorem expand (x y z : Site) :
    (dot x x * dot y y - dot x y ^ 2) • z = (dot y y * dot x z - dot x y * dot y z) • x
      + (dot x x * dot y z - dot x y * dot x z) • y + det3 x y z • cross x y := by
  apply site_ext <;>
  simp only [dot, det3, cross_0, cross_1, cross_2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
  ring

theorem det3_swap (x y z : Site) : det3 z y x = -det3 x y z := by unfold det3; ring

theorem det3_rot (x y z : Site) : det3 y z x = det3 x y z := by unfold det3; ring

end ErdosPurdySphericalTriangles
