import Mathlib.NumberTheory.Bertrand

/-!
# Choosing the field size for a suffix construction

A small alphabet needs only the product construction. For a larger
alphabet, Bertrand's postulate supplies a prime field with at least r
evaluation points, using more than half the alphabet after scaling by Q.
-/

namespace Stars

variable {r n Q p i : ℕ}

/-- Choose a prime just above the quotient of n by 2Q. -/
theorem suffix_scale (hr : 2 ≤ r) (hq : 0 < Q) :
    n ≤ (2 * r) * Q ∨
      ∃ p, Nat.Prime p ∧ r ≤ p ∧ p * Q ≤ n ∧ n ≤ (2 * p) * Q := by
  by_cases small : n ≤ (2 * r) * Q
  · exact .inl small
  have pos : 0 < 2 * Q := Nat.mul_pos (by decide) hq
  have lo : r ≤ n / (2 * Q) := by
    rw [Nat.le_div_iff_mul_le pos, ← Nat.mul_assoc, Nat.mul_comm r 2]
    exact (lt_of_not_ge small).le
  obtain ⟨p, prime, gt, le⟩ := Nat.exists_prime_lt_and_le_two_mul (n / (2 * Q)) (by omega)
  refine .inr ⟨p, prime, lo.trans gt.le, ?_, ?_⟩
  · refine (Nat.mul_le_mul_right Q le).trans ?_
    rw [Nat.mul_comm 2, Nat.mul_assoc]
    exact Nat.div_mul_le_self _ _
  rw [Nat.mul_comm 2, Nat.mul_assoc]
  exact ((Nat.div_lt_iff_lt_mul pos).mp gt).le

private theorem volume_le {a : ℕ} (hi : i ≤ r) (h : n ≤ a * Q) :
    n ^ i * Q ^ (r - i) ≤ a ^ i * Q ^ r := by
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h i)).trans_eq ?_
  rw [Nat.mul_pow, Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le hi]

/-- The product construction has size Q^r. -/
theorem suffix_scale_small (hi : i ≤ r) (h : n ≤ (2 * r) * Q) :
    n ^ i * Q ^ (r - i) ≤ (2 * r) ^ i * Q ^ r :=
  volume_le hi h

/-- The field construction alone loses a factor of at most 2^i. -/
theorem suffix_scale_field (hi : i ≤ r) (h : n ≤ (2 * p) * Q) :
    n ^ i * Q ^ (r - i) ≤ 2 ^ i * (p ^ i * Q ^ r) := by
  simpa only [Nat.mul_pow, Nat.mul_assoc] using volume_le hi h

/-- A common comparison factor for the two constructions. -/
theorem suffix_scale_prime (hr : 2 ≤ r) (hi : i ≤ r) (h : n ≤ (2 * p) * Q) :
    n ^ i * Q ^ (r - i) ≤ (2 * r) ^ i * (p ^ i * Q ^ r) :=
  (suffix_scale_field hi h).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right 2 (by omega)) i))

end Stars
