import Mathlib.Tactic

/-!
# The volume constant of the stages with options

In the stages with an options position the index bound is `X0 = 2^h / (c n S P (∏ b) R)` and the
volume constant is `2c`. The condition `64 U ≤ D D` (with `D = c n S P (∏ b) R`) holds for `c = 32 a`,
`128 a`, ... when `46 p ≤ a n` and `Rd ≤ 512 R²`, so the volume constants are bounded when `p / n` is.
-/

namespace CillerueloQuasiSidon

/-- `p² Rd` against the square of `a n R`. -/
lemma opt_pq_le (p a n Rd R : ℕ) (hap : 46 * p ≤ a * n) (hRd16 : Rd ≤ 512 * R ^ 2) :
    4 * (p ^ 2 * Rd) ≤ (a * n * R) ^ 2 := by
  have h1 : (46 * p) ^ 2 ≤ (a * n) ^ 2 := Nat.pow_le_pow_left hap 2
  have h2 : (a * n) ^ 2 * Rd ≤ (a * n) ^ 2 * (512 * R ^ 2) := Nat.mul_le_mul_left _ hRd16
  have h3 : (46 * p) ^ 2 * Rd ≤ (a * n) ^ 2 * Rd := Nat.mul_le_mul_right _ h1
  have e1 : (46 * p) ^ 2 * Rd = 2116 * (p ^ 2 * Rd) := by ring
  have e2 : (a * n) ^ 2 * (512 * R ^ 2) = 512 * (a * n * R) ^ 2 := by ring
  omega

/-- A positive `a` from `46 p ≤ a n`. -/
lemma opt_a_pos {p a n : ℕ} (hp : 0 < p) (hap : 46 * p ≤ a * n) : 0 < a := by
  rcases Nat.eq_zero_or_pos a with h | h
  · rw [h, zero_mul] at hap; omega
  · exact h

end CillerueloQuasiSidon
