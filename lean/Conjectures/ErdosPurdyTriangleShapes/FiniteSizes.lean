import Conjectures.ErdosPurdyTriangleShapes.SixSizes

/-!
# Finite comparisons in dimension six

The leading and constant coefficients of the isosceles counts are compared for all deviations of
modulus at most six.
-/

namespace ErdosPurdyTriangleShapes

open Finset

/-- The constant term of the exceptional score. -/
def tt3 (J : ℤ) : ℤ := if J = 3 then 2 else if J = -3 then 6 else 0

/-- The size of one unit circle differs by this sign from a multiple of four. -/
def sg (J : ℤ) : ℤ := if J = 3 then 1 else if J = -3 then -1 else 0

lemma finite_tie : ∀ J ∈ Icc (-6 : ℤ) 6, ∀ x ∈ Icc (-6 : ℤ) 6, ∀ y ∈ Icc (-6 : ℤ) 6,
    -6 ≤ J - x - y → J - x - y ≤ 6 → ¬ 4 ∣ J - x - y →
    (cf ![x, y, J - x - y] = cf (bZ J) - 1 →
      0 < 3 * (kf (bZ J) - kf ![x, y, J - x - y] - x - y) + J + 72) ∧
    (cf ![x, y, J - x - y] = cf (bZ J) → ∀ i,
      0 < 3 * (kf (bZ J) - kf ![x, y, J - x - y] - x - y + ![x, y, J - x - y] i) + J + 72) := by
  decide +kernel

lemma finite_survivor : ∀ J ∈ Icc (-6 : ℤ) 6, ∀ x ∈ Icc (-6 : ℤ) 6, ∀ y ∈ Icc (-6 : ℤ) 6,
    -6 ≤ J - x - y → J - x - y ≤ 6 → ¬ 4 ∣ J - x - y → cf ![x, y, J - x - y] = cf (bZ J) →
    -5 ≤ x - y ∧ x - y ≤ 5 ∧ ∀ s ∈ Icc (-1 : ℤ) 1, ∀ t ∈ Icc (-1 : ℤ) 1, (s = 0 ↔ 4 ∣ x) →
      (t = 0 ↔ 4 ∣ y) → x - s = y - t → 4 ∣ x - s →
      x = s ∧ J ≠ 0 ∧ -3 ≤ J ∧ J ≤ 3 ∧ cf (bZ J) = -2 ∧ kf ![x, y, J - x - y] + x + y ≤ tt3 J := by
  decide +kernel

lemma finite_win : ∀ J ∈ Icc (-3 : ℤ) 3, ∀ x ∈ Icc (-1 : ℤ) 1, ∀ y ∈ Icc (-1 : ℤ) 1, J ≠ 0 →
    ¬ 4 ∣ J - x - y → cf ![x, y, J - x - y] = -2 → tt3 J ≤ kf ![x, y, J - x - y] + x + y →
      (x = 0 ∧ y = sg J) ∨ (x = sg J ∧ y = 0) := by
  decide +kernel

/-- Deviations are small when the quadratic loss is at most linear. -/
lemma quad_bound {m J : ℤ} {b : Fin 3 → ℤ} (hm : 10000 ≤ m) (hJ : -6 ≤ J ∧ J ≤ 6)
    (hb : b 0 + b 1 + b 2 = J) (hlin : ∀ i, |1000 * b i| ≤ 2 * m + 3000)
    (h : -2 * m - 3000 ≤ (b 0 * b 1 + b 0 * b 2 + b 1 * b 2) * m +
      2 * (b 0 * b 1 + b 0 * b 2 + b 1 * b 2) + b 0 * b 1 * b 2 + 2 * m + b 0 + b 1) :
    ∀ i, -6 ≤ b i ∧ b i ≤ 6 := by
  set V := b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 with hV
  have hV0 : 0 ≤ V := by positivity
  have h2 : 2 * (b 0 * b 1 + b 0 * b 2 + b 1 * b 2) = J ^ 2 - V := by rw [← hb, hV]; ring
  have hJ2 : J ^ 2 ≤ 36 := by nlinarith
  have hsq : ∀ x : ℤ, x ≤ x ^ 2 := fun x => by nlinarith [Int.le_self_sq x]
  have h3 : 2000 * (b 0 * b 1 * b 2) ≤ (2 * m + 3000) * V := by
    have a1 : 2 * |b 1 * b 2| ≤ V := by
      rw [abs_mul]
      have := sq_nonneg (|b 1| - |b 2|)
      have e1 := sq_abs (b 1)
      have e2 := sq_abs (b 2)
      nlinarith [sq_nonneg (b 0)]
    have a2 := hlin 0
    have a3 : 2000 * (b 0 * b 1 * b 2) ≤ |1000 * b 0| * (2 * |b 1 * b 2|) := by
      have := le_abs_self (1000 * b 0 * (2 * (b 1 * b 2)))
      rw [abs_mul, abs_mul 2] at this
      have e : |(2 : ℤ)| = 2 := rfl
      rw [e] at this
      linarith
    exact a3.trans (mul_le_mul a2 a1 (by positivity) (by omega))
  have h4 : V ≤ 45 := by
    by_contra hV45
    have hV46 : 46 ≤ V := by omega
    have b0 := hsq (b 0)
    have b1 := hsq (b 1)
    have b2 := sq_nonneg (b 2)
    have key : 0 ≤ 1000 * (J ^ 2 - V) * (m + 2) + (2 * m + 3000) * V + 2000 * V + 8000 * m +
        6000000 := by
      have e : (b 0 * b 1 + b 0 * b 2 + b 1 * b 2) * m +
        2 * (b 0 * b 1 + b 0 * b 2 + b 1 * b 2) =
          (b 0 * b 1 + b 0 * b 2 + b 1 * b 2) * (m + 2) := by ring
      rw [e] at h
      have e' : 1000 * (J ^ 2 - V) * (m + 2) =
        2000 * ((b 0 * b 1 + b 0 * b 2 + b 1 * b 2) * (m + 2)) := by rw [← h2]; ring
      rw [e']
      linarith
    have c1 : 1000 * J ^ 2 * (m + 2) ≤ 36000 * (m + 2) := by
      have := mul_le_mul_of_nonneg_right hJ2 (show 0 ≤ 1000 * (m + 2) by omega)
      linarith
    have c2 : 46 * (998 * m - 3000) ≤ V * (998 * m - 3000) :=
      mul_le_mul_of_nonneg_right hV46 (by omega)
    nlinarith
  have hi : ∀ i, b i ^ 2 ≤ 45 := by
    intro i
    have : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
    have a0 := sq_nonneg (b 0)
    have a1 := sq_nonneg (b 1)
    have a2 := sq_nonneg (b 2)
    rcases this with rfl | rfl | rfl <;> linarith
  intro i
  have := hi i
  constructor <;> nlinarith

end ErdosPurdyTriangleShapes
