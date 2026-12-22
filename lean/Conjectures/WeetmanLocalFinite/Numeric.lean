import Mathlib.Tactic

/-!
# The numerical contradiction

`numeric` says that, for `q = 2` or `q ≥ 3` and `k ≥ q (q + 1)`, the inequality forced by an
infinite graph fails at `s = √((q - 1) (k - q) / 2)`. After clearing denominators the difference is
affine in `d = (s - 1) / k`, and `0 ≤ d ≤ 21 / 100`. At both ends of this interval it becomes a
polynomial with nonnegative coefficients in shifted variables. This replaces the monotonicity
argument of Section 5 of the written proof, and it covers `q = 2` too.
-/

namespace WeetmanLocalFinite

/-- The bound `(s - 1) / k ≤ 21 / 100`. -/
theorem d_le {q k s : ℝ} (hq : 2 ≤ q) (hk : q * (q + 1) ≤ k)
    (hs : s ^ 2 = (q - 1) * (k - q) / 2) : s ≤ 1 + 21 / 100 * k := by
  have hk0 : 0 < k := by nlinarith
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [hs]
  obtain ⟨w, rfl⟩ : ∃ w, k = q * (q + 1) + w := ⟨k - q * (q + 1), by ring⟩
  have hw : 0 ≤ w := by linarith
  have h1 : 0 ≤ w * (882 * q ^ 2 - 4118 * q + 9200) :=
    mul_nonneg hw (by nlinarith [sq_nonneg (q - 5 / 2)])
  have h2 : 0 ≤ q ^ 2 * (441 * q ^ 2 - 4118 * q + 9641) :=
    mul_nonneg (sq_nonneg q) (by nlinarith [sq_nonneg (441 * q - 2059)])
  nlinarith [sq_nonneg w]

/-- Positivity of the cleared difference at the two ends of the range of `d`. -/
theorem poly_pos {q k θ d v : ℝ} (hq : q = 2 ∨ 3 ≤ q) (hk : q * (q + 1) ≤ k) (h0 : 0 < θ)
    (hθ : θ ^ 2 = (q - 2) * θ + (k - 1)) (hv : v = 1 + k + k * (k - q))
    (hd : d = 0 ∨ d = 21 / 100) :
    0 < (31 / 32 + 2 * d) * k * (k - θ) ^ 2
      - θ * (31 / 32 * k + (q - 1) * (k - q) / 2) * (k - θ) - d * θ ^ 2 * v := by
  have hk' : k = θ ^ 2 - (q - 2) * θ + 1 := by linarith
  subst hv
  rcases hq with rfl | hq
  · have h1 : 2.2 ≤ θ := by nlinarith
    obtain ⟨y, rfl⟩ : ∃ y, θ = 2.2 + y := ⟨θ - 2.2, by ring⟩
    have hy : 0 ≤ y := by linarith
    subst hk'
    rcases hd with rfl | rfl <;> ring_nf <;> positivity
  · have h1 : 1.61 * q - 1 ≤ θ := by
      by_contra! hc
      nlinarith [mul_pos (sub_pos.2 hc) (by nlinarith : 0 < θ + (1.61 * q - 1) - (q - 2))]
    obtain ⟨x, rfl⟩ : ∃ x, q = 3 + x := ⟨q - 3, by ring⟩
    obtain ⟨y, rfl⟩ : ∃ y, θ = 1.61 * (3 + x) - 1 + y := ⟨θ - (1.61 * (3 + x) - 1), by ring⟩
    have hy : 0 ≤ y := by linarith
    have hx : 0 ≤ x := by linarith
    subst hk'
    rcases hd with rfl | rfl <;> ring_nf <;> positivity

/-- The numerical inequality behind the contradiction. -/
theorem numeric {q k θ s v : ℝ} (hq : q = 2 ∨ 3 ≤ q) (hk : q * (q + 1) ≤ k) (h0 : 0 < θ)
    (hθ : θ ^ 2 = (q - 2) * θ + (k - 1)) (hθk : 2 * θ < k) (hv : v = 1 + k + k * (k - q))
    (hs1 : 1 ≤ s) (hs : s ^ 2 = (q - 1) * (k - q) / 2) :
    θ / (k - θ) * (s - 1) ^ 2 + (θ / (k - θ)) ^ 2 * v / k * (s - 1)
      < (31 / 32 * k + 2 * s - 1) * (1 - θ / (k - θ)) := by
  have hq2 : 2 ≤ q := by rcases hq with rfl | h <;> linarith
  have hk0 : 0 < k := by linarith
  have hκ : 0 < k - θ := by linarith
  have hd := d_le hq2 hk hs
  obtain ⟨d, rfl⟩ : ∃ d, s = 1 + d * k := ⟨(s - 1) / k, by field_simp; ring⟩
  have hd0 : 0 ≤ d := by
    by_contra! hc; nlinarith
  have hd1 : d ≤ 21 / 100 := by
    by_contra! hc; nlinarith
  have p0 := poly_pos hq hk h0 hθ hv (Or.inl rfl)
  have p1 := poly_pos hq hk h0 hθ hv (Or.inr rfl)
  have hP : 0 < (31 / 32 + 2 * d) * k * (k - θ) ^ 2
      - θ * (31 / 32 * k + (q - 1) * (k - q) / 2) * (k - θ) - d * θ ^ 2 * v := by
    have e : (31 / 32 + 2 * d) * k * (k - θ) ^ 2
      - θ * (31 / 32 * k + (q - 1) * (k - q) / 2) * (k - θ) - d * θ ^ 2 * v
      = (1 - d * (100 / 21)) * ((31 / 32 + 2 * 0) * k * (k - θ) ^ 2
      - θ * (31 / 32 * k + (q - 1) * (k - q) / 2) * (k - θ) - 0 * θ ^ 2 * v)
      + d * (100 / 21) * ((31 / 32 + 2 * (21 / 100)) * k * (k - θ) ^ 2
      - θ * (31 / 32 * k + (q - 1) * (k - q) / 2) * (k - θ) - 21 / 100 * θ ^ 2 * v) := by ring
    rw [e]
    rcases hd0.eq_or_lt with h | h
    · rw [← h]; simpa using p0
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) p0.le) (mul_pos (by linarith) p1)
  rw [← sub_pos]
  have e : (31 / 32 * k + 2 * (1 + d * k) - 1) * (1 - θ / (k - θ))
      - (θ / (k - θ) * (1 + d * k - 1) ^ 2 + (θ / (k - θ)) ^ 2 * v / k * (1 + d * k - 1))
      = (((31 / 32 + 2 * d) * k * (k - θ) ^ 2
      - θ * (31 / 32 * k + (q - 1) * (k - q) / 2) * (k - θ) - d * θ ^ 2 * v)
        + (k - θ) ^ 2) / (k - θ) ^ 2 := by
    rw [← hs]; field_simp; ring
  rw [e]; positivity

end WeetmanLocalFinite
