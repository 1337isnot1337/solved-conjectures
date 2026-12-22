import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# Positivity of the curvature polynomial

The polynomial inequality behind `LocalSRG.finite_of_l_small`. The variable `θ` stands for a
Rayleigh quotient of the adjacency operator of the link, which satisfies `θ² ≤ (l - m) θ + (k - m)`.
-/

namespace WeetmanLocalFinite

/-- The part of the curvature polynomial that does not contain `θ`. -/
def curvK (m k l : ℝ) : ℝ :=
  (2 * m ^ 2 - 2) * k ^ 2 + (3 * m ^ 3 + 4 * m ^ 2 + m + 2 - (2 * m ^ 2 + 4 * m - 2) * l) * k
    + 6 * m ^ 3 + 2 * m

/-- Up to the factor `-4 m`, the coefficient of `θ` in the curvature polynomial. -/
noncomputable def curvW (m k l : ℝ) : ℝ := 2 * k + 3 * m - 1 / 2 + l ^ 2 - 5 * l

/-- The case `l ≤ m`. The difference is concave in `l`, so the ends `l = 0` and `l = m` suffice. -/
theorem curv_poly_small {m k l θ : ℝ} (hm : 2 ≤ m) (hk : 0 ≤ k) (hl0 : 0 ≤ l) (hl : l ≤ m)
    (hθ0 : 0 ≤ θ) (hθ : θ ^ 2 ≤ k) : 1 + 4 * m * θ * curvW m k l ≤ curvK m k l := by
  have hm1 : 0 < m ^ 2 - 1 := by nlinarith
  have h1 : 8 * m * k * θ ≤ 2 * (m ^ 2 - 1) * k ^ 2 + 11 * k := by
    have e4 : (m ^ 2 - 1) * (8 * m * k * θ) ≤ 2 * (m ^ 2 - 1) ^ 2 * k ^ 2 + 8 * m ^ 2 * k := by
      nlinarith [mul_nonneg hk (sq_nonneg ((m ^ 2 - 1) * θ - 2 * m)),
        mul_nonneg (mul_nonneg hk (sq_nonneg (m ^ 2 - 1))) (sub_nonneg.2 hθ)]
    have e5 : 8 * m ^ 2 * k ≤ (m ^ 2 - 1) * (11 * k) := by
      nlinarith [mul_nonneg hk (by nlinarith : 0 ≤ 3 * m ^ 2 - 11)]
    nlinarith
  have hl0' : 1 + 4 * m * θ * curvW m k 0 ≤ curvK m k 0 := by
    have e1 : 4 * θ ≤ k + 4 := by nlinarith [sq_nonneg (θ - 2)]
    have e2 : 3 * m ^ 2 * (4 * θ) ≤ 3 * m ^ 2 * (k + 4) := by gcongr
    have e3 : 0 ≤ k * (3 * m ^ 3 + m ^ 2 + m + 2 - 11) := mul_nonneg hk (by nlinarith)
    have e4 : 0 ≤ m * θ := by positivity
    simp only [curvK, curvW]
    nlinarith [mul_nonneg (sq_nonneg m) (sub_nonneg.2 hm)]
  have hlm : 1 + 4 * m * θ * curvW m k m ≤ curvK m k m := by
    have e1 : 4 * θ ≤ k + 4 := by nlinarith [sq_nonneg (θ - 2)]
    have e2 : m ^ 2 * (m - 2) * (4 * θ) ≤ m ^ 2 * (m - 2) * (k + 4) :=
      mul_le_mul_of_nonneg_left e1 (mul_nonneg (sq_nonneg m) (by linarith))
    have e3 : 0 ≤ k * (2 * m ^ 2 + 3 * m + 2 - 11) := mul_nonneg hk (by nlinarith)
    have e4 : 0 ≤ m * θ := by positivity
    have e5 : 0 ≤ m ^ 3 := by positivity
    simp only [curvK, curvW]
    nlinarith [mul_nonneg (sq_nonneg m) (sub_nonneg.2 hm)]
  have e1 : m * (curvK m k l - 4 * m * θ * curvW m k l - 1)
      = (m - l) * (curvK m k 0 - 4 * m * θ * curvW m k 0 - 1)
        + l * (curvK m k m - 4 * m * θ * curvW m k m - 1)
        + 4 * m * θ * (m * (l * (m - l))) := by simp only [curvK, curvW]; ring
  have e2 : 0 ≤ m * (curvK m k l - 4 * m * θ * curvW m k l - 1) := by
    rw [e1]
    have a1 := mul_nonneg (sub_nonneg.2 hl) (sub_nonneg.2 hl0')
    have a2 := mul_nonneg hl0 (sub_nonneg.2 hlm)
    have a3 : 0 ≤ 4 * m * θ * (m * (l * (m - l))) :=
      mul_nonneg (by positivity) (mul_nonneg (by linarith) (mul_nonneg hl0 (sub_nonneg.2 hl)))
    linarith
  have := nonneg_of_mul_nonneg_right e2 (by linarith)
  linarith

/-- The inequality of `curv_poly_large` in the shifted variables `a = m - 2`, `b = l - m - 1` and
`e = √k - l`, with the denominator `2 √k` cleared. The expression is a polynomial with nonnegative
coefficients plus a positive quartic in `b`. -/
theorem curv_poly_shift {a b e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e) :
    0 ≤ (curvK (2 + a) ((2 + a + 1 + b + e) ^ 2) (2 + a + 1 + b) - 1) * (2 * (2 + a + 1 + b + e))
      - 4 * (2 + a) * curvW (2 + a) ((2 + a + 1 + b + e) ^ 2) (2 + a + 1 + b)
        * ((2 + a + 1 + b + e) ^ 2 - (2 + a) + ((b + 1) / 2 + (2 + a + 1 + b + e)) ^ 2) := by
  have e0 : 0 ≤ 74 * b ^ 4 - 113 * b ^ 2 + 44 := by nlinarith [sq_nonneg (148 * b ^ 2 - 113)]
  have e1 : (curvK (2 + a) ((2 + a + 1 + b + e) ^ 2) (2 + a + 1 + b) - 1)
        * (2 * (2 + a + 1 + b + e))
      - 4 * (2 + a) * curvW (2 + a) ((2 + a + 1 + b + e) ^ 2) (2 + a + 1 + b)
        * ((2 + a + 1 + b + e) ^ 2 - (2 + a) + ((b + 1) / 2 + (2 + a + 1 + b + e)) ^ 2)
      = a * (a * (a * (a * (a * (a * (4 * a + 20 * b + 20 * e + 78) + b * (40 * b + 80 * e +
        322) + e * (40 * e + 326) + 614) + b * (b * (40 * b + 120 * e + 514) + e * (120 * e +
        1040) + 1992) + e * (e * (40 * e + 526) + 2080) + 2524) + b * (b * (b * (20 * b + 80 * e
        + 390) + e * (120 * e + 1182) + 2355) + e * (e * (80 * e + 1194) + 4952) + 5950) + e *
        (e * (e * (20 * e + 402) + 2578) + 6568) + 5773) + b * (b * (b * (b * (4 * b + 20 * e +
        136) + e * (40 * e + 548) + 1202) + e * (e * (40 * e + 828) + 3828) + 4572) + e * (e *
        (e * (20 * e + 556) + 4004) + 10444) + 8588) + e * (e * (e * (e * (4 * e + 140) + 1384)
        + 5738) + 10512) + 7120) + b * (b * (b * (b * (16 * b + 80 * e + 237) + e * (160 * e +
        1016) + 1223) + e * (e * (160 * e + 1598) + 4462) + 6283/2) + e * (e * (e * (80 * e +
        1104) + 5050) + 8902) + 4798) + e * (e * (e * (e * (16 * e + 284) + 1838) + 5460) +
        7516) + 8145/2) + b * (b * (b * (b * (12 * b + 60 * e) + e * (120 * e + 412) + 98) + e *
        (e * (120 * e + 736) + 1076)) + e * (e * (e * (60 * e + 548) + 1632) + 1544) + 2) + e *
        (e * (e * (e * (12 * e + 148) + 684) + 1440) + 1402) + 591
        + (74 * b ^ 4 - 113 * b ^ 2 + 44) := by
    unfold curvK curvW; ring
  rw [e1]
  positivity

/-- The case `m + 1 ≤ l` and `l² ≤ k`. -/
theorem curv_poly_large {m k l θ : ℝ} (hm : 2 ≤ m) (hl : m + 1 ≤ l) (hlk : l ^ 2 ≤ k)
    (hθ : θ ^ 2 ≤ (l - m) * θ + (k - m)) : 1 + 4 * m * θ * curvW m k l ≤ curvK m k l := by
  obtain ⟨a, rfl⟩ : ∃ a, m = 2 + a := ⟨m - 2, by ring⟩
  obtain ⟨b, rfl⟩ : ∃ b, l = 2 + a + 1 + b := ⟨l - (2 + a + 1), by ring⟩
  have ha : 0 ≤ a := by linarith
  have hb : 0 ≤ b := by linarith
  have hk : 0 ≤ k := (sq_nonneg _).trans hlk
  have hr := Real.sq_sqrt hk
  obtain ⟨e, he⟩ : ∃ e, Real.sqrt k = 2 + a + 1 + b + e := ⟨Real.sqrt k - (2 + a + 1 + b), by ring⟩
  have he0 : 0 ≤ e := by
    have := Real.le_sqrt_of_sq_le hlk
    linarith
  rw [he] at hr
  subst hr
  set r := 2 + a + 1 + b + e with hr
  have hr0 : 0 < r := by positivity
  have h1 : θ * (2 * r) ≤ r ^ 2 - (2 + a) + ((b + 1) / 2 + r) ^ 2 := by
    nlinarith [sq_nonneg (θ - ((b + 1) / 2 + r))]
  have hW : 0 ≤ 4 * (2 + a) * curvW (2 + a) (r ^ 2) (2 + a + 1 + b) := by
    have : 4 * (2 + a) * curvW (2 + a) (r ^ 2) (2 + a + 1 + b)
      = 4 * (2 + a) * (2 * (r ^ 2 - (2 + a + 1 + b) ^ 2) + 3 * (2 + a) - 1 / 2
        + 3 * ((2 + a + 1 + b) - 5 / 6) ^ 2 - 25 / 12) := by simp only [curvW]; ring
    rw [this]
    have := sub_nonneg.2 hlk
    have := sq_nonneg ((2 + a + 1 + b) - 5 / 6)
    exact mul_nonneg (by positivity) (by linarith)
  have h2 := mul_le_mul_of_nonneg_left h1 hW
  have h3 : 0 ≤ (curvK (2 + a) (r ^ 2) (2 + a + 1 + b) - 1) * (2 * r)
      - 4 * (2 + a) * curvW (2 + a) (r ^ 2) (2 + a + 1 + b)
        * (r ^ 2 - (2 + a) + ((b + 1) / 2 + r) ^ 2) := by
    have := curv_poly_shift ha hb he0
    rwa [← hr] at this
  have h4 : 0 ≤ (curvK (2 + a) (r ^ 2) (2 + a + 1 + b) - 1
      - 4 * (2 + a) * θ * curvW (2 + a) (r ^ 2) (2 + a + 1 + b)) * (2 * r) := by linarith
  have := nonneg_of_mul_nonneg_left h4 (by positivity)
  linarith

end WeetmanLocalFinite
