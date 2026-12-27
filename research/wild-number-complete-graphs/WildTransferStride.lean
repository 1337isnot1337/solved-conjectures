import WildExtensions

/-!
# Mixed-radix digit masks

The quotient of two all-ones words places one bit at the start of each
period. Multiplication by a word shorter than a period repeats that word
without carries. A shifted run of ones then tests a single digit.
-/

namespace WildFour.Factorization.Rooted.Transfer
open WildExtensions

private def starts (width : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => 2^width * starts width n + 1

private theorem ones_add (a b : Nat) : ones (a + b) = 2^a * ones b + ones a := by
  have tail : ones b + 1 = 2^b := by
    simp only [ones,Nat.one_shiftLeft]
    have := Nat.two_pow_pos b
    omega
  have high : 2^(a+b) = 2^a * ones b + 2^a := by
    rw [Nat.pow_add,← tail,Nat.mul_add,Nat.mul_one]
  simp only [ones,Nat.one_shiftLeft] at high ⊢
  have := Nat.two_pow_pos a
  omega

private theorem quotient {width : Nat} (hw : 0 < width) (n : Nat) :
    ones (width*n) / ones width = starts width n := by
  have pos : 0 < ones width := by
    rw [ones,Nat.one_shiftLeft]
    have := Nat.one_lt_two_pow (n := width) (by omega)
    omega
  apply Nat.div_eq_of_eq_mul_left pos
  induction n with
  | zero => simp [starts,ones]
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm,ones_add,ih,starts,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]

private theorem repeated_bit {word width n i : Nat} (fits : word < 2^width)
    (inside : i < width*n) :
    (starts width n * word).testBit i = word.testBit (i % width) := by
  induction n generalizing i with
  | zero => simp at inside
  | succ n ih =>
    rw [starts,Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.testBit_two_pow_mul_add _ fits]
    by_cases low : i < width
    · rw [ite_eq_left low,Nat.mod_eq_of_lt low]
    rw [Nat.mul_succ] at inside
    rw [ite_eq_right low,ih (by omega),← Nat.mod_eq_sub_mod (by omega : i ≥ width)]

/-- In the row with lower digits lo, current digit j and higher digits hi,
the mask for k has its bit set exactly when the current digit equals k. -/
theorem column_bit {stride radix hi j lo total k : Nat}
    (hj : j < radix) (hl : lo < stride) (hk : k < radix)
    (lt : stride*radix*hi + stride*j + lo < total) (dvd : stride*radix ∣ total) :
    (((ones total / ones (stride * radix)) * ones stride) <<< (stride*k)).testBit
      (stride*radix*hi + stride*j + lo) = decide (j = k) := by
  obtain ⟨n,rfl⟩ := dvd
  have pos := Nat.mul_pos (show 0 < stride by omega) (show 0 < radix by omega)
  have fits : (ones stride <<< (stride*k)) < 2^(stride*radix) := by
    have small : ones stride < 2^stride := by
      rw [ones,Nat.one_shiftLeft]
      have := Nat.two_pow_pos stride
      omega
    rw [Nat.shiftLeft_eq]
    apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right small (Nat.two_pow_pos _))
    rw [← Nat.pow_add,Nat.add_comm,← Nat.mul_succ]
    exact Nat.pow_le_pow_right Nat.zero_lt_two (Nat.mul_le_mul_left stride hk)
  have offset : stride*j + lo < stride*radix := by
    have := Nat.mul_le_mul_left stride hj
    rw [Nat.mul_succ] at this
    omega
  rw [quotient pos,Nat.shiftLeft_eq,Nat.mul_assoc,← Nat.shiftLeft_eq,
    repeated_bit fits lt,Nat.add_assoc,Nat.mul_add_mod,Nat.mod_eq_of_lt offset,
    Nat.testBit_shiftLeft,ones,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,ge_iff_le]
  constructor
  · intro pair
    rcases Nat.lt_trichotomy j k with he | he | he
    · have := Nat.mul_le_mul_left stride he
      rw [Nat.mul_succ] at this
      omega
    · exact he
    have := Nat.mul_le_mul_left stride he
    rw [Nat.mul_succ] at this
    omega
  rintro rfl
  omega

end WildFour.Factorization.Rooted.Transfer
