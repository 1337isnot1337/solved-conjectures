import StarSharpDefs

/-!
# The change in the ratio under restriction

The ratio is (s n + E)/(s h), where E is the excess over the threshold.
All comparisons below are cross-multiplied in the natural numbers.
-/

namespace Stars.Extras.Sharp

/-- Restricting at a column of high degree cannot decrease the ratio.
First keep the old omission bound s. The smaller actual bound s' can
only increase the correction from the excess. -/
theorem column_ratio {q j h n s k D h' n' s' : ℕ} (many : h+q+j ≤ n)
    (_ps : 1 ≤ s) (pk : 1 ≤ k) (kh : k ≤ h) (miss : h ≤ k+s)
    (high : k+q+j ≤ D) (weight : n*k ≤ h*D) (cut : h'+1=k) (count : n'+1=D)
    (_positive : 1 ≤ s') (mono : s' ≤ s) :
    num q j h n s * den h' s' ≤ num q j h' n' s' * den h s := by
  subst k D
  have enough : h'+q+j ≤ n' := by omega
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le many
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le enough
  have fixed : (s*(h+q+j+a)+a)*h' ≤ (s*(h'+q+j+b)+b)*h := by
    linarith only [Nat.mul_le_mul_left (s+1) weight, Nat.mul_le_mul_left (q+j) miss,
      Nat.zero_le ((s+1)*a)]
  simp only [num, den, Nat.add_sub_cancel_left]
  linarith only [Nat.mul_le_mul_right s' fixed, Nat.mul_le_mul_right (b*h) mono]

/-- Removing a row with s omissions and reducing the shift by one
increases the excess by exactly s. This pays for the removed row. -/
theorem row_ratio {q j h n s h' n' s' : ℕ} (hj : 1 ≤ j) (many : h+q+j ≤ n)
    (ps : 1 ≤ s) (cut : h'+s=h) (count : n'+1=n) (_positive : 1 ≤ s') (mono : s' ≤ s) :
    num q j h n s * s' ≤ num q (j-1) h' n' s' * s := by
  have gain : n'-(h'+q+(j-1)) = n-(h+q+j)+s := by omega
  simp only [num, gain]
  linarith only [congrArg (fun m => m*s*s') count, Nat.mul_le_mul_right (n-(h+q+j)+s) mono]

/-- At a heavy incidence below the degree threshold, the omissions
pay for the excess plus one. -/
theorem heavy_bound {q j h n s k D : ℕ} (many : h+q+j ≤ n) (_kh : k ≤ h)
    (miss : h ≤ k+s) (low : D < k+q+j) (weight : n*k ≤ h*D) :
    h*(n-(h+q+j)+1) ≤ s*(n-h) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le many
  have excess : h+q+j+a-h = q+j+a := by omega
  rw [Nat.add_sub_cancel_left, excess]
  linarith only [weight, Nat.mul_le_mul_left h (show D+1 ≤ k+q+j from low),
    Nat.mul_le_mul_left (q+j+a) miss]

end Stars.Extras.Sharp
