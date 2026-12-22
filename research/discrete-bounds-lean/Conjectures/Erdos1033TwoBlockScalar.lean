import Conjectures.Erdos1033Defs

/-!
# The quadratic form and the discriminant of the associated quartic
-/

namespace Erdos1033

noncomputable section

/-- The parameter `δ_2 = 3/2 - y = 2 * deltaConst` from `two-block-scalar.md`. -/
def delta2 (y : ℝ) : ℝ := 3 / 2 - y

lemma delta2_yConst_bounds :
    (3612 / 10 ^ 5 : ℝ) < delta2 yConst ∧ delta2 yConst < (3613 / 10 ^ 5 : ℝ) := by
  unfold delta2
  have h1 := yConst_gt; have h2 := yConst_lt
  constructor <;> linarith

/-- Determinant of the `2 × 2` Hessian `H_Q` in `two-block-scalar.md`. -/
def detHQ (r : ℝ) : ℝ :=
  8 * r ^ 2 * (6 * r + 2) - (2 * r ^ 2 + 3 * r - 1) ^ 2

lemma detHQ_eq (r : ℝ) : detHQ r = 4 * r ^ 3 * (9 - r) + 11 * r ^ 2 + 6 * r - 1 := by
  unfold detHQ
  ring

lemma detHQ_pos {r : ℝ} (hr1 : 1 ≤ r) (hr8 : r ≤ 8) : 0 < detHQ r := by
  rw [detHQ_eq]
  have h1 : 0 ≤ r ^ 3 * (9 - r) := mul_nonneg (pow_nonneg (by linarith) _) (by linarith)
  nlinarith

/-- The quartic `F(δ, r)` governing the unconstrained minimum of `Q` on `1 ≤ r ≤ 8`. -/
def Fquartic (δ r : ℝ) : ℝ :=
  4 * δ ^ 2 * r ^ 2 * (2 * r - 1) ^ 2 - 8 * δ * r ^ 3 - 20 * δ * r ^ 2 +
    2 * r ^ 2 - 2 * r + 1

/-- Coefficients of `Fquartic δ r = q4 r^4 + q3 r^3 + q2 r^2 + q1 r + q0`. -/
def q4 (δ : ℝ) : ℝ := 16 * δ ^ 2
def q3 (δ : ℝ) : ℝ := -16 * δ ^ 2 - 8 * δ
def q2 (δ : ℝ) : ℝ := 4 * δ ^ 2 - 20 * δ + 2
def q1 : ℝ := -2
def q0 : ℝ := 1

lemma Fquartic_coeffs (δ r : ℝ) :
    Fquartic δ r = q4 δ * r ^ 4 + q3 δ * r ^ 3 + q2 δ * r ^ 2 + q1 * r + q0 := by
  unfold Fquartic q4 q3 q2 q1 q0
  ring

/-- Exact quartic discriminant identity from `two-block-scalar.md`:
`disc(Fquartic (3/2 - y), r) = 1024 * (3/2 - y)^2 * P(y)`. -/
theorem Fquartic_discriminant (y : ℝ) :
    let d := delta2 y
    let a := q4 d
    let b := q3 d
    let c := q2 d
    let e := q1
    let f := q0
    256 * a ^ 3 * f ^ 3 - 192 * a ^ 2 * b * e * f ^ 2 - 128 * a ^ 2 * c ^ 2 * f ^ 2 +
      144 * a ^ 2 * c * e ^ 2 * f - 27 * a ^ 2 * e ^ 4 + 144 * a * b ^ 2 * c * f ^ 2 -
      6 * a * b ^ 2 * e ^ 2 * f - 80 * a * b * c ^ 2 * e * f + 18 * a * b * c * e ^ 3 +
      16 * a * c ^ 4 * f - 4 * a * c ^ 3 * e ^ 2 - 27 * b ^ 4 * f ^ 2 +
      18 * b ^ 3 * c * e * f - 4 * b ^ 3 * e ^ 3 - 4 * b ^ 2 * c ^ 3 * f +
      b ^ 2 * c ^ 2 * e ^ 2 =
    1024 * d ^ 2 * P y := by
  dsimp only [delta2, q4, q3, q2, q1, q0, P]
  ring

/-- Endpoint signs of `Fquartic` at `r = 0, 1, 8` for `δ = 3/2 - yConst`. -/
lemma Fquartic_zero (δ : ℝ) : Fquartic δ 0 = 1 := by
  unfold Fquartic; ring

lemma Fquartic_one_neg : Fquartic (delta2 yConst) 1 < 0 := by
  unfold Fquartic
  have ⟨h1, h2⟩ := delta2_yConst_bounds
  nlinarith

lemma Fquartic_eight_neg : Fquartic (delta2 yConst) 8 < 0 := by
  unfold Fquartic
  have ⟨h1, h2⟩ := delta2_yConst_bounds
  nlinarith

/-- Completing the square for the quadratic form `Q(r, z, t)` with Hessian `H_Q`,
linear coefficients `(l1, l2) = (2δr^2 + δr - r + 1/2, -δ - 1/2)`, and constant `c0 = δ^2 r + δ/2`. -/
def Qform (δ r z t : ℝ) : ℝ :=
  4 * r ^ 2 * z ^ 2 + (2 * r ^ 2 + 3 * r - 1) * z * t + (3 * r + 1) * t ^ 2 +
    (2 * δ * r ^ 2 + δ * r - r + 1 / 2) * z + (-δ - 1 / 2) * t +
    (δ ^ 2 * r + δ / 2)

theorem Qform_square (δ r z t : ℝ) (hr : r ≠ 0) :
    let l1 := 2 * δ * r ^ 2 + δ * r - r + 1 / 2
    let l2 := -δ - 1 / 2
    2 * detHQ r * Qform δ r z t =
      ((8 * r ^ 2 * z + (2 * r ^ 2 + 3 * r - 1) * t + l1) ^ 2 * detHQ r +
       (detHQ r * t + (8 * r ^ 2 * l2 - (2 * r ^ 2 + 3 * r - 1) * l1)) ^ 2) / (8 * r ^ 2) -
      2 * r * Fquartic δ r := by
  dsimp only [Qform, detHQ, Fquartic]
  field_simp [hr]
  ring

theorem Qform_lower_bound (δ r z t : ℝ) (hr1 : 1 ≤ r) (hr8 : r ≤ 8) :
    -(2 * r * Fquartic δ r) ≤ 2 * detHQ r * Qform δ r z t := by
  have hh := detHQ_pos hr1 hr8
  have hr : 0 < r := by linarith
  rw [Qform_square _ _ _ _ hr.ne']
  rw [sub_eq_add_neg]
  exact le_add_of_nonneg_left (by positivity)

end

end Erdos1033
