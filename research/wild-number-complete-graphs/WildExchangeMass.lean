import WildExchangeBudget

/-! Translating the external estimates on a finite layout space into a
lower bound on the number passing the local test. The charges may be
rescaled to clear denominators. -/

namespace WildExchange
open Finset

variable {P : Type*}

/-- score p / threshold p is the normalized charge for p. The hypothesis
on their sum is supplied by the marked block count. Units are chosen so
that scale divided by each positive threshold is integral. -/
theorem pass_count (E : Finset P) (score threshold : P → ℕ)
    (W N scale ppm : ℕ) (pos : 0 < scale)
    (divide : ∀ p ∈ E, scale / threshold p * threshold p = scale)
    (mass : ppm * N * scale +
      1000000 * ∑ p ∈ E, (scale / threshold p * score p) ≤
        1000000 * scale * (2 * W + E.card)) :
    ppm * N ≤ 1000000 * (2 * W + (E.filter fun p => score p < threshold p).card) := by
  have h : ∑ p ∈ E, (if ¬score p < threshold p then scale else 0) ≤
      ∑ p ∈ E, (scale / threshold p * score p) := by
    refine sum_le_sum fun p hp => ?_
    split
    · exact (divide p hp).symm.le.trans (Nat.mul_le_mul_left _ (le_of_not_gt ‹_›))
    · exact Nat.zero_le _
  simp only [← sum_filter, sum_const, Nat.nsmul_eq_mul] at h
  have eq := card_filter_add_card_filter_not (s := E) (fun p => score p < threshold p)
  have he := congrArg (fun t => t * scale) eq
  rw [Nat.add_mul] at he
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.mul_assoc 1000000, Nat.add_mul]
  rw [Nat.mul_assoc 1000000 scale, Nat.mul_comm scale, Nat.add_mul] at mass
  omega

end WildExchange
