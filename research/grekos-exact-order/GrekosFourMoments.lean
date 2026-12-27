import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Int.Sqrt
import Mathlib.Tactic.Ring

/-!
# Reading a pair of words in the order-four construction

A reading digit gives a sum of two entries or two products, with an
unknown multiple of the base and a bounded error. The recovered sums
determine both words up to one common interchange of the words.
-/

namespace GrekosFour.Moments

/-- The mixed measurement after subtracting the product of the two sums. -/
theorem mixed_identity (u v a b : ℤ) :
    2 * (u * a + v * b) - (u + v) * (a + b) = (u - v) * (a - b) := by
  ring

/-- The diagonal measurement gives the square of a symbol difference. -/
theorem diagonal_identity (u v : ℤ) :
    2 * (u * u + v * v) - (u + v) ^ 2 = (u - v) ^ 2 := by
  simpa only [sq] using mixed_identity u v u v

/-- A pivot with its larger symbol first recovers the first symbol at
any other position. Both divisions in the displayed expression are exact. -/
theorem pivot_read (u v a b : ℤ) (pivot : b < a) :
    (u + v + (2 * (u * a + v * b) - (u + v) * (a + b)) /
      Int.sqrt (2 * (a * a + b * b) - (a + b) ^ 2)) / 2 = u := by
  have root : Int.sqrt (2 * (a * a + b * b) - (a + b) ^ 2) = a - b := by
    rw [diagonal_identity, sq, Int.sqrt_eq]
    omega
  rw [root, mixed_identity, Int.mul_ediv_cancel _ (by omega : a - b ≠ 0)]
  omega

/-- No condition at any other position is needed to use the equal-symbol rule. -/
theorem equal_symbol {u v : ℤ} (zero : 2 * (u * u + v * v) - (u + v) ^ 2 = 0) :
    u = (u + v) / 2 ∧ v = (u + v) / 2 := by
  rw [diagonal_identity, sq_eq_zero_iff] at zero
  omega

private theorem words_eq {ι : Type*} {u v w z : ι → ℤ}
    (sums : ∀ i, u i + v i = w i + z i)
    (diff : ∀ i, u i - v i = w i - z i) : u = w ∧ v = z := by
  have eq (i : ι) : u i = w i ∧ v i = z i := by
    have := diff i
    have := sums i
    omega
  exact ⟨funext fun i => (eq i).1, funext fun i => (eq i).2⟩

/-- Equality of all sums of symbols and all sums of mixed products
determines the unordered pair of entire words, including their headers. -/
theorem words_unique {ι : Type*} {u v w z : ι → ℤ}
    (sums : ∀ i, u i + v i = w i + z i)
    (mixed : ∀ i j, u i * u j + v i * v j = w i * w j + z i * z j) :
    (u = w ∧ v = z) ∨ (u = z ∧ v = w) := by
  have prod (i j : ι) :
      (u i - v i) * (u j - v j) = (w i - z i) * (w j - z j) := by
    rw [← mixed_identity, ← mixed_identity, mixed, sums, sums]
  have diag (i : ι) : (u i - v i) ^ 2 = (w i - z i) ^ 2 := by
    simpa only [sq] using prod i i
  by_cases same : u = v
  · left
    apply words_eq sums
    intro i
    have h := diag i
    rw [same, sub_self, zero_pow (by decide : 2 ≠ 0)] at h
    rw [same, sub_self, sq_eq_zero_iff.mp h.symm]
  obtain ⟨p, hp⟩ := Function.ne_iff.mp same
  have nz : u p - v p ≠ 0 := sub_ne_zero.mpr hp
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (diag p) with h | h
  · left
    apply words_eq sums
    intro i
    apply mul_right_cancel₀ nz
    rw [prod, h]
  · right
    apply words_eq (fun i => (sums i).trans (add_comm _ _))
    intro i
    apply mul_right_cancel₀ nz
    rw [prod, h, ← neg_sub (w i) (z i), neg_mul_neg]

private theorem read_agreement {Q e s t c d : ℤ}
    (hs : 0 ≤ 1000 * s ∧ 1000 * s ≤ Q / 10)
    (ht : 0 ≤ 1000 * t ∧ 1000 * t ≤ Q / 10)
    (left : |1000 * s - e - Q * c| ≤ 50)
    (right : |1000 * t - e - Q * d| ≤ 50) :
    s = t ∧ (100 < Q → c = d) := by
  rw [abs_le] at left right
  have pos : 0 ≤ Q := by omega
  rcases lt_trichotomy c d with h | rfl | h
  · have gap := mul_le_mul_of_nonneg_left (show c + 1 ≤ d by omega) pos
    rw [mul_add, mul_one] at gap
    omega
  · omega
  · have gap := mul_le_mul_of_nonneg_left (show d + 1 ≤ c by omega) pos
    rw [mul_add, mul_one] at gap
    omega

/-- A reading determines the sum uniquely, even allowing different
outgoing carries. The endpoints of the display range are included. -/
theorem read_unique {Q e s t c d : ℤ}
    (hs : 0 ≤ 1000 * s ∧ 1000 * s ≤ Q / 10)
    (ht : 0 ≤ 1000 * t ∧ 1000 * t ≤ Q / 10)
    (left : |1000 * s - e - Q * c| ≤ 50)
    (right : |1000 * t - e - Q * d| ≤ 50) : s = t :=
  (read_agreement hs ht left right).1

/-- The outgoing carry is also determined when the base exceeds the
diameter of the allowed error interval. -/
theorem read_unique_with_carry {Q e s t c d : ℤ} (large : 100 < Q)
    (hs : 0 ≤ 1000 * s ∧ 1000 * s ≤ Q / 10)
    (ht : 0 ≤ 1000 * t ∧ 1000 * t ≤ Q / 10)
    (left : |1000 * s - e - Q * c| ≤ 50)
    (right : |1000 * t - e - Q * d| ≤ 50) : s = t ∧ c = d := by
  obtain ⟨eq, carries⟩ := read_agreement hs ht left right
  exact ⟨eq, carries large⟩

/-- A candidate entry sum or product sum s fits a reading e if the
display is in range and a carry leaves error at most 50. -/
def Reading (Q e s : ℤ) : Prop :=
  (0 ≤ 1000 * s ∧ 1000 * s ≤ Q / 10) ∧ ∃ c : ℤ, |1000 * s - e - Q * c| ≤ 50

/-- Two pairs fitting the same entry and product readings coincide up
to one global swap. Each reading may use its own carry. -/
theorem words_of_reads {ι : Type*} {Q : ℤ} {e : ι → ℤ} {f : ι → ι → ℤ}
    {u v w z : ι → ℤ}
    (uv : ∀ i, Reading Q (e i) (u i + v i))
    (wz : ∀ i, Reading Q (e i) (w i + z i))
    (uvp : ∀ i j, Reading Q (f i j) (u i * u j + v i * v j))
    (wzp : ∀ i j, Reading Q (f i j) (w i * w j + z i * z j)) :
    (u = w ∧ v = z) ∨ (u = z ∧ v = w) := by
  have unique {a s t : ℤ} (hs : Reading Q a s) (ht : Reading Q a t) : s = t := by
    obtain ⟨rangeS, _, left⟩ := hs
    obtain ⟨rangeT, _, right⟩ := ht
    exact read_unique rangeS rangeT left right
  exact words_unique (fun i => unique (uv i) (wz i)) (fun i j => unique (uvp i j) (wzp i j))

end GrekosFour.Moments
