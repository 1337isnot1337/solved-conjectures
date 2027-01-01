import HookListTransfer

/-! # Induction from a logarithmic derivative and a convolution bound -/

namespace HookAudit.Forms
open Finset

private theorem extend_sum {k n : ℕ} (le : k ≤ n) (f : ℕ → ℤ) :
    ∑ i ∈ range k, f i = ∑ i ∈ range n, if i < k then f i else 0 := by
  rw [← sum_filter]
  congr 1
  ext i
  simp only [mem_filter,mem_range]
  omega

theorem conv_assoc (a b c : Seq) : conv (conv a b) c = conv a (conv b c) := by
  funext n
  simp only [conv,sum_mul]
  trans ∑ i ∈ range (n+1), ∑ j ∈ range (n+1),
    if j < i+1 then a j * b (i-j) * c (n-i) else 0
  · apply sum_congr rfl
    intro i hi
    exact extend_sum (mem_range.mp hi) _
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hj
  have e : (range (n+1)).filter (fun i => j < i+1) = Ico j (n+1) := by
    ext i
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  rw [← sum_filter,e,sum_Ico_eq_sum_range,show n+1-j = n-j+1 by omega,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Nat.add_sub_cancel_left,show n-(j+i) = n-j-i by omega,mul_assoc]

variable {K : ℕ} {a b c : Seq}

/-- The kernel b carries an extra factor of four to use integer arithmetic. -/
theorem conv_induction (ha : 0 ≤ a 0) (hb : 0 ≤ b) (zero : b 0 = 0) (cz : c 0 = 0)
    (recurrence : ∀ k ≤ K, (k:ℤ) * a k = conv c a k)
    (bound : ∀ i ≤ K, (4*(K:ℤ)) * (2*b i-4*c i) ≤ conv b b i) :
    ∀ k ≤ K, 0 ≤ a k ∧ conv b a k ≤ 4*(k:ℤ)*a k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro le
    by_cases z : k = 0
    · subst k
      exact ⟨ha,by simp [conv,zero]⟩
    have kp : 0 < (k:ℤ) := by omega
    have sign : 0 ≤ conv b a k := by
      apply sum_nonneg
      intro j _
      by_cases h : j = 0
      · simp [h,zero]
      exact mul_nonneg (hb j) (ih (k-j) (by omega) (by omega)).1
    have hi : conv b (conv b a) k ≤ 4*(K:ℤ) * conv b a k := by
      rw [conv,conv,mul_sum]
      apply sum_le_sum
      intro j _
      by_cases h : j = 0
      · simp [h,zero]
      obtain ⟨pos,t⟩ := ih (k-j) (by omega) (by omega)
      rw [mul_left_comm (4*(K:ℤ))]
      apply mul_le_mul_of_nonneg_left _ (hb j)
      exact t.trans (mul_le_mul_of_nonneg_right (by omega) pos)
    have lo : 4*(K:ℤ) * (2*conv b a k-4*conv c a k) ≤ conv (conv b b) a k := by
      rw [conv,conv,conv,mul_sum,mul_sum,← sum_sub_distrib,mul_sum]
      apply sum_le_sum
      intro j hj
      have low : j ≤ K := (Nat.le_of_lt_succ (mem_range.mp hj)).trans le
      have bh := bound j low
      by_cases h : j = 0
      · subst j
        simp [zero,cz,conv]
      rw [← mul_assoc,← mul_assoc 4 (c j),← sub_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right bh (ih (k-j) (by omega) (by omega)).1
    rw [conv_assoc] at lo
    have r := le_of_mul_le_mul_left (lo.trans hi) (by omega : 0 < 4*(K:ℤ))
    have big : conv b a k ≤ 4*(k:ℤ)*a k := by
      rw [mul_assoc,recurrence k le]
      omega
    exact ⟨nonneg_of_mul_nonneg_right (sign.trans big) (by omega : 0 < 4*(k:ℤ)),big⟩

end HookAudit.Forms
