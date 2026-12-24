import Conjectures.KauersKoutschanSupplement

/-!
# Matching the expanded recurrence for A189281

The fourteen coefficients below follow Doron Zeilberger's recurrence as
printed by Manuel Kauers in OEIS A189281, in ascending shift order.
The shared proof uses Mark van Hoeij's factorization. Its last factor
has leading coefficient four, whereas the printed recurrence is monic.
-/

namespace KauersKoutschanCertificate

/-- The degree-three, order-thirteen operator from the Formula section of A189281. -/
def expandedOrderThirteen (n : ℚ) (a : ℕ → ℚ) : ℚ :=
  (n - 1)^2 * n / 4 * a 0 +
  n * (-16 + 38*n + 11*n^2) / 16 * a 1 +
  (3/2 + 139*n/16 + 29*n^2/8 + 3*n^3/16) * a 2 +
  (-21/4 - 51*n/4 - 79*n^2/16 - 5*n^3/8) * a 3 +
  (-15/2 - n/8 + 5*n^2/4 + n^3/8) * a 4 +
  (603/4 + 307*n/4 + 49*n^2/4 + 11*n^3/16) * a 5 +
  (-41 - 533*n/16 - 49*n^2/8 - 5*n^3/16) * a 6 +
  (-911/2 - 161*n - 303*n^2/16 - 3*n^3/4) * a 7 +
  (-363 - 417*n/4 - 37*n^2/4 - n^3/4) * a 8 +
  (-993/4 - 53*n - 11*n^2/4) * a 9 +
  (-130 - 93*n/4 - n^2) * a 10 +
  (-71/4 - 2*n) * a 11 + (-10 - n) * a 12 + a 13

/-- Operator identity before substituting any counting sequence. -/
theorem orderThirteen_eq_four_mul_expanded (n : ℚ) (a : ℕ → ℚ) :
    orderThirteen n a = 4 * expandedOrderThirteen n a := by
  let b (i : ℕ) := a (i+3) + a (i+2) +
    (1/2) * ((n+i+4) * a (i+1) + (n+i-1) * a i)
  let c (i : ℕ) := b (i+4) + (1/2) * ((n+i+4) * b (i+2) - b (i+1) + (1-(n+i)) * b i)
  change 4*c 6 - 4*(n+11)*c 5 - (8*n+75)*c 4 + (3-n)*c 3 -
    2*c 2 - (7*n+22)*c 1 - 4*n*c 0 = _
  norm_num only [c, b, expandedOrderThirteen, Nat.reduceAdd, Nat.cast_ofNat,
    Nat.cast_zero, Nat.cast_one]
  ring

end KauersKoutschanCertificate

namespace KauersKoutschan

open KauersKoutschanCertificate

/-- Spahn–Zeilberger Challenge 1 in the printed normalization, including n = 0. -/
theorem permutationCount_expandedOrderThirteen (n : ℕ) :
    expandedOrderThirteen n (fun j => (permutationCount (n + j) : ℚ)) = 0 := by
  have h := permutationCount_orderThirteen n
  rw [orderThirteen_eq_four_mul_expanded] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

end KauersKoutschan
