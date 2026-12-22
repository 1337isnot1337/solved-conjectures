import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Root separation and the integer determinant bound

The field calculation and the statements about integral points on an ellipse use separate hypotheses.
-/

namespace RuzsaSlowBases

section Parabola

variable {F : Type*} [Field F]

/-- Completing the square for `c₀ x^2 / u + c₀ y^2 / v = b` with `x + y = a`. -/
theorem parabola_discriminant_scaled {u v c₀ a b x y : F}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u + v ≠ 0) (hc₀ : c₀ ≠ 0) (hxy : x + y = a) :
    c₀ * x ^ 2 / u + c₀ * y ^ 2 / v = b ↔
      ((u + v) * x / u - a) ^ 2 = (v / u) * ((u + v) * (b / c₀) - a ^ 2) := by
  have hy : y = a - x := by linear_combination hxy
  subst hy
  have hid : ((u + v) * x / u - a) ^ 2 - (v / u) * ((u + v) * (b / c₀) - a ^ 2) =
      ((u + v) * v / (u * c₀)) * (c₀ * x ^ 2 / u + c₀ * (a - x) ^ 2 / v - b) := by
    field_simp
    ring
  rw [← sub_eq_zero (a := ((u + v) * x / u - a) ^ 2), hid, mul_eq_zero,
    or_iff_right (div_ne_zero (mul_ne_zero huv hv) (mul_ne_zero hu hc₀)), sub_eq_zero]

/-- Two-root symmetry lemma (`endpoint/small-labels.md` §3):
suppose `char F ≠ 2`, `u ≠ 0`, `v ≠ 0`, `c₀ ≠ 0`, and `(x, y)`, `(x', y')` are
two solutions to `x + y = a`, `c₀ x^2 / u + c₀ y^2 / v = b` with `x ≠ x'`.
Then there exist `c : F` and `t : F` with `t ≠ 0` such that
`(x / u, x' / u) = (c + v * t, c - v * t)` and `(y / v, y' / v) = (c - u * t, c + u * t)`. -/
theorem parabola_two_roots_symmetric {u v c₀ a b x y x' y' : F}
    (h2 : (2 : F) ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (hc₀ : c₀ ≠ 0)
    (hsum1 : x + y = a) (hsum2 : x' + y' = a)
    (hquad1 : c₀ * x ^ 2 / u + c₀ * y ^ 2 / v = b)
    (hquad2 : c₀ * x' ^ 2 / u + c₀ * y' ^ 2 / v = b)
    (hne : x ≠ x') :
    ∃ c t : F, t ≠ 0 ∧
      x / u = c + v * t ∧ x' / u = c - v * t ∧
      y / v = c - u * t ∧ y' / v = c + u * t := by
  have hdx : x - x' ≠ 0 := sub_ne_zero.mpr hne
  have hdy : y - y' = -(x - x') := by linear_combination hsum1 - hsum2
  -- Subtract the two quadratic equations and factor out `c₀ * (x - x') ≠ 0`.
  have hsub : c₀ * ((x ^ 2 - x' ^ 2) / u + (y ^ 2 - y' ^ 2) / v) = 0 := by
    have : (c₀ * x ^ 2 / u + c₀ * y ^ 2 / v) - (c₀ * x' ^ 2 / u + c₀ * y' ^ 2 / v) = 0 := by
      rw [hquad1, hquad2, sub_self]
    convert this using 1
    ring
  have hsub' : (x - x') * ((x + x') / u - (y + y') / v) = 0 := by
    have hq : (x ^ 2 - x' ^ 2) / u + (y ^ 2 - y' ^ 2) / v = 0 :=
      (mul_eq_zero.mp hsub).resolve_left hc₀
    have hfac : (x - x') * ((x + x') / u - (y + y') / v) =
        (x ^ 2 - x' ^ 2) / u + (y ^ 2 - y' ^ 2) / v := by
      have hy2 : y ^ 2 - y' ^ 2 = -(x - x') * (y + y') := by
        calc y ^ 2 - y' ^ 2 = (y - y') * (y + y') := by ring
          _ = -(x - x') * (y + y') := by rw [hdy]
      rw [hy2]
      ring
    rw [hfac, hq]
  have hmid : (x + x') / u = (y + y') / v :=
    sub_eq_zero.mp ((mul_eq_zero.mp hsub').resolve_left hdx)
  refine ⟨(x + x') / (2 * u), (x - x') / (2 * u * v), ?_, ?_, ?_, ?_, ?_⟩
  · exact div_ne_zero hdx (mul_ne_zero (mul_ne_zero h2 hu) hv)
  · field_simp; ring
  · field_simp; ring
  · have h1 : y = ((y + y') + (y - y')) / 2 := by field_simp; ring
    have h2' : (y + y') / v = (x + x') / u := hmid.symm
    rw [h1, hdy]
    calc (y + y' + -(x - x')) / 2 / v
        = ((y + y') / v) / 2 - (x - x') / (2 * v) := by field_simp; ring
      _ = ((x + x') / u) / 2 - (x - x') / (2 * v) := by rw [h2']
      _ = (x + x') / (2 * u) - u * ((x - x') / (2 * u * v)) := by field_simp
  · have h1 : y' = ((y + y') - (y - y')) / 2 := by field_simp; ring
    have h2' : (y + y') / v = (x + x') / u := hmid.symm
    rw [h1, hdy]
    calc (y + y' - -(x - x')) / 2 / v
        = ((y + y') / v) / 2 + (x - x') / (2 * v) := by field_simp; ring
      _ = ((x + x') / u) / 2 + (x - x') / (2 * v) := by rw [h2']
      _ = (x + x') / (2 * u) + u * ((x - x') / (2 * u * v)) := by field_simp

/-- Symmetric-pair separation condition on a field `F` up to bound `H` (`endpoint/coloring.md`). -/
def SeparatesSymmetric {Color : Type*} (H : ℕ) (f : F → Color) : Prop :=
  ∀ (a b : ℕ), 1 ≤ a → a < b → b ≤ H → ∀ (c t : F), t ≠ 0 →
    f (c - (b : F) * t) ≠ f (c + (b : F) * t) ∨ f (c - (a : F) * t) ≠ f (c + (a : F) * t)

/-- If `f` separates symmetric pairs up to `H`, and `1 ≤ u, v ≤ H` with `u ≠ v` are nonzero in `F`,
then any two solutions `(x, y)` and `(x', y')` of the parabola sum system with the same ordered
color pair `(f(x/u), f(y/v)) = (f(x'/u), f(y'/v))` must coincide. -/
theorem color_separates_distinct_labels {Color : Type*} {H : ℕ} {f : F → Color}
    (hf : SeparatesSymmetric H f)
    {u v : ℕ} (hu1 : 1 ≤ u) (huH : u ≤ H) (hv1 : 1 ≤ v) (hvH : v ≤ H) (huv_ne : u ≠ v)
    (hu0 : (u : F) ≠ 0) (hv0 : (v : F) ≠ 0) (h2 : (2 : F) ≠ 0) {c₀ a b x y x' y' : F}
    (hc₀ : c₀ ≠ 0)
    (hsum1 : x + y = a) (hsum2 : x' + y' = a)
    (hquad1 : c₀ * x ^ 2 / (u : F) + c₀ * y ^ 2 / (v : F) = b)
    (hquad2 : c₀ * x' ^ 2 / (u : F) + c₀ * y' ^ 2 / (v : F) = b)
    (hcol1 : f (x / (u : F)) = f (x' / (u : F)))
    (hcol2 : f (y / (v : F)) = f (y' / (v : F))) :
    x = x' ∧ y = y' := by
  by_contra hne
  have hxne : x ≠ x' := by
    intro hx
    apply hne
    exact ⟨hx, by linear_combination hsum1 - hsum2 - hx⟩
  obtain ⟨c, t, ht0, hx1, hx2, hy1, hy2⟩ :=
    parabola_two_roots_symmetric h2 hu0 hv0 hc₀ hsum1 hsum2 hquad1 hquad2 hxne
  rcases lt_or_gt_of_ne huv_ne with hlt | hgt
  · rcases hf u v hu1 hlt hvH c t ht0 with hbad | hbad
    · exact hbad (by rw [← hx2, ← hx1, hcol1])
    · exact hbad (by rw [← hy1, ← hy2, hcol2])
  · rcases hf v u hv1 hgt huH c t ht0 with hbad | hbad
    · exact hbad (by rw [← hy1, ← hy2, hcol2])
    · exact hbad (by rw [← hx2, ← hx1, hcol1])

end Parabola

/-! ### Primitive Representations `X^2 + D Y^2 = R^2` (`endpoint/small-labels.md` §1) -/

/-- Brahmagupta–Fibonacci area bound: if `X₁^2 + D Y₁^2 = R^2` and `X₂^2 + D Y₂^2 = R^2`
with `D ≥ 1`, then `D * (X₁ Y₂ - X₂ Y₁)^2 ≤ R^4`. -/
theorem brahmagupta_det_bound {D R X₁ Y₁ X₂ Y₂ : ℤ}
    (h1 : X₁ ^ 2 + D * Y₁ ^ 2 = R ^ 2) (h2 : X₂ ^ 2 + D * Y₂ ^ 2 = R ^ 2) :
    D * (X₁ * Y₂ - X₂ * Y₁) ^ 2 ≤ R ^ 4 := by
  have hid : (X₁ * X₂ + D * Y₁ * Y₂) ^ 2 + D * (X₁ * Y₂ - X₂ * Y₁) ^ 2 =
      (X₁ ^ 2 + D * Y₁ ^ 2) * (X₂ ^ 2 + D * Y₂ ^ 2) := by ring
  have hsq : 0 ≤ (X₁ * X₂ + D * Y₁ * Y₂) ^ 2 := sq_nonneg _
  rw [h1, h2] at hid
  linarith [hid, hsq]

/-- Determinant trichotomy (`endpoint/small-labels.md` §1, `check_solution.py:square_classes`):
if `X₁^2 + D Y₁^2 = R^2`, `X₂^2 + D Y₂^2 = R^2`, `D ≥ 1`, `R > 0`, and
`R^2 ∣ (X₁ Y₂ - X₂ Y₁)`, then `X₁ Y₂ - X₂ Y₁ ∈ {-R^2, 0, R^2}`. -/
theorem primitive_quad_det_dichotomy {D R X₁ Y₁ X₂ Y₂ : ℤ}
    (hD : 1 ≤ D) (hR : 0 < R)
    (h1 : X₁ ^ 2 + D * Y₁ ^ 2 = R ^ 2) (h2 : X₂ ^ 2 + D * Y₂ ^ 2 = R ^ 2)
    (hdvd : R ^ 2 ∣ X₁ * Y₂ - X₂ * Y₁) :
    X₁ * Y₂ - X₂ * Y₁ = 0 ∨ X₁ * Y₂ - X₂ * Y₁ = R ^ 2 ∨ X₁ * Y₂ - X₂ * Y₁ = -(R ^ 2) := by
  obtain ⟨k, hk⟩ := hdvd
  have hbd := brahmagupta_det_bound h1 h2
  rw [hk] at hbd
  have hR4 : (0 : ℤ) < R ^ 4 := by positivity
  have hk2 : D * k ^ 2 ≤ 1 := by
    have : D * (R ^ 2 * k) ^ 2 = (D * k ^ 2) * R ^ 4 := by ring
    rw [this] at hbd
    nlinarith
  have hk_sq : k ^ 2 ≤ 1 := by nlinarith [sq_nonneg k]
  have hk_cases : k = 0 ∨ k = 1 ∨ k = -1 := by
    have h₁ : -1 ≤ k := by nlinarith
    have h₂ : k ≤ 1 := by nlinarith
    omega
  rcases hk_cases with rfl | rfl | rfl
  · left; simp [hk]
  · right; left; simp [hk]
  · right; right; simp [hk]

/-- When `X₁ Y₂ - X₂ Y₁ = 0` on the ellipse `X^2 + D Y^2 = R^2` (`D ≥ 1`),
the two vectors are equal or opposite: `(X₂, Y₂) = ±(X₁, Y₁)`. -/
theorem ellipse_parallel_eq_or_neg {D R X₁ Y₁ X₂ Y₂ : ℤ}
    (hD : 1 ≤ D) (h1 : X₁ ^ 2 + D * Y₁ ^ 2 = R ^ 2) (h2 : X₂ ^ 2 + D * Y₂ ^ 2 = R ^ 2)
    (hdet : X₁ * Y₂ - X₂ * Y₁ = 0) :
    (X₂ = X₁ ∧ Y₂ = Y₁) ∨ (X₂ = -X₁ ∧ Y₂ = -Y₁) := by
  have hid : (X₁ * X₂ + D * Y₁ * Y₂) ^ 2 + D * (X₁ * Y₂ - X₂ * Y₁) ^ 2 =
      (X₁ ^ 2 + D * Y₁ ^ 2) * (X₂ ^ 2 + D * Y₂ ^ 2) := by ring
  rw [h1, h2, hdet] at hid
  have hdot : (X₁ * X₂ + D * Y₁ * Y₂) ^ 2 = (R ^ 2) ^ 2 := by linarith
  have hcases : X₁ * X₂ + D * Y₁ * Y₂ = R ^ 2 ∨ X₁ * X₂ + D * Y₁ * Y₂ = -(R ^ 2) :=
    sq_eq_sq_iff_eq_or_eq_neg.mp hdot
  rcases hcases with hpos | hneg
  · left
    have hnorm : (X₂ - X₁) ^ 2 + D * (Y₂ - Y₁) ^ 2 = 0 := by linarith
    have hx : (X₂ - X₁) ^ 2 = 0 := by nlinarith [sq_nonneg (X₂ - X₁), sq_nonneg (Y₂ - Y₁)]
    have hy : (Y₂ - Y₁) ^ 2 = 0 := by nlinarith [sq_nonneg (X₂ - X₁), sq_nonneg (Y₂ - Y₁)]
    exact ⟨by nlinarith, by nlinarith⟩
  · right
    have hnorm : (X₂ + X₁) ^ 2 + D * (Y₂ + Y₁) ^ 2 = 0 := by linarith
    have hx : (X₂ + X₁) ^ 2 = 0 := by nlinarith [sq_nonneg (X₂ + X₁), sq_nonneg (Y₂ + Y₁)]
    have hy : (Y₂ + Y₁) ^ 2 = 0 := by nlinarith [sq_nonneg (X₂ + X₁), sq_nonneg (Y₂ + Y₁)]
    exact ⟨by nlinarith, by nlinarith⟩

/-- When `|X₁ Y₂ - X₂ Y₁| = R^2` on `X^2 + D Y^2 = R^2` (`D ≥ 1`, `R > 0`),
we must have `D = 1` and `(X₂, Y₂) = ±(-Y₁, X₁)`. Combined with `ellipse_parallel_eq_or_neg`,
every root class of `k^2 ≡ -D [ZMOD R^2]` contains at most 4 solutions! -/
theorem ellipse_perp_eq_or_neg {D R X₁ Y₁ X₂ Y₂ : ℤ}
    (hD : 1 ≤ D) (hR : 0 < R)
    (h1 : X₁ ^ 2 + D * Y₁ ^ 2 = R ^ 2) (h2 : X₂ ^ 2 + D * Y₂ ^ 2 = R ^ 2)
    (hdet : X₁ * Y₂ - X₂ * Y₁ = R ^ 2 ∨ X₁ * Y₂ - X₂ * Y₁ = -(R ^ 2)) :
    D = 1 ∧ ((X₂ = -Y₁ ∧ Y₂ = X₁) ∨ (X₂ = Y₁ ∧ Y₂ = -X₁)) := by
  have hid : (X₁ * X₂ + D * Y₁ * Y₂) ^ 2 + D * (X₁ * Y₂ - X₂ * Y₁) ^ 2 =
      (X₁ ^ 2 + D * Y₁ ^ 2) * (X₂ ^ 2 + D * Y₂ ^ 2) := by ring
  have hdet2 : (X₁ * Y₂ - X₂ * Y₁) ^ 2 = R ^ 4 := by
    rcases hdet with h | h <;> rw [h] <;> ring
  rw [h1, h2, hdet2] at hid
  have hR4 : (0 : ℤ) < R ^ 4 := by positivity
  have hD1 : D = 1 := by nlinarith [sq_nonneg (X₁ * X₂ + D * Y₁ * Y₂)]
  subst hD1
  have hdot : X₁ * X₂ + Y₁ * Y₂ = 0 := by nlinarith [sq_nonneg (X₁ * X₂ + 1 * Y₁ * Y₂)]
  refine ⟨rfl, ?_⟩
  rcases hdet with hpos | hneg
  · left
    have hnorm : (X₂ + Y₁) ^ 2 + (Y₂ - X₁) ^ 2 = 0 := by linarith
    exact ⟨by nlinarith [sq_nonneg (X₂ + Y₁), sq_nonneg (Y₂ - X₁)],
      by nlinarith [sq_nonneg (X₂ + Y₁), sq_nonneg (Y₂ - X₁)]⟩
  · right
    have hnorm : (X₂ - Y₁) ^ 2 + (Y₂ + X₁) ^ 2 = 0 := by linarith
    exact ⟨by nlinarith [sq_nonneg (X₂ - Y₁), sq_nonneg (Y₂ + X₁)],
      by nlinarith [sq_nonneg (X₂ - Y₁), sq_nonneg (Y₂ + X₁)]⟩

end RuzsaSlowBases
