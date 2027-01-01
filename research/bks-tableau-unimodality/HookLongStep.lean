import HookLongPower

/-! # Splitting off the small residual indices in the recurrence -/

namespace HookAudit.Long
open Finset Forms

def cost (n : ℕ) (e : Seq) : Seq := fun t => ((n:ℤ)+4*t)*e t
def lowSum (n : ℕ) (e a : Seq) (k : ℕ) :=
  ∑ t ∈ range (k+1), if 4*(k-t) < n then e t * a (k-t) else 0

variable {a b e : Seq} {k n : ℕ}

theorem high_sum (n : ℕ) (ep : 0 ≤ e) (ez : e 0 = 0)
    (prev : ∀ j < k, 0 ≤ a j ∧ (j:ℤ)*a j ≤ conv b a j) :
    (n:ℤ)*k*(conv e a k-lowSum n e a k) ≤ conv (conv (cost n e) b) a k := by
  rw [conv_assoc,conv,conv,lowSum,← sum_sub_distrib,mul_sum]
  apply sum_le_sum
  intro t ht
  by_cases zero : t = 0
  · simp [zero,cost,ez]
  have x : t ≤ k := Nat.lt_succ_iff.mp (mem_range.mp ht)
  obtain ⟨pos,upper⟩ := prev (k-t) (by omega)
  have c : 0 ≤ cost n e t := by
    rw [cost]
    exact mul_nonneg (by positivity) (ep t)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left upper c)
  split
  · rw [sub_self,mul_zero]
    exact mul_nonneg c (mul_nonneg (by positivity) pos)
  next far =>
    have h : (n:ℤ)*k ≤ ((n:ℤ)+4*t)*(k-t:ℕ) := by
      have l : (n:ℤ) ≤ 4*(k-t:ℕ) := by omega
      rw [Nat.cast_sub x] at l ⊢
      nlinarith only [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℤ) t)]
    rw [sub_zero,cost]
    nlinarith only [mul_le_mul_of_nonneg_right h (mul_nonneg (ep t) pos)]

private theorem low_high {k n b l h w : ℤ} (kp : 0 < k) (np : 0 < n)
    (lo : 4*(2*k)^8*l ≤ w) (far : 8*(2*k)^7*(n*k*(h-l)) ≤ n*w)
    (gain : w ≤ (2*k)^8*b) :
    2*h ≤ b := by
  have low : 4*l ≤ b := by
    apply le_of_mul_le_mul_left _ (show 0 < (2*k)^8 by positivity)
    nlinarith only [lo,gain]
  have high : 4*(h-l) ≤ b := by
    apply le_of_mul_le_mul_left _ (show 0 < n*(2*k)^8 by positivity)
    nlinarith only [far,mul_le_mul_of_nonneg_left gain np.le]
  omega

theorem strong_recurrence (np : 0 < n) (bp : 0 ≤ b) (bz : b 0 = 0)
    (ep : 0 ≤ e) (ez : e 0 = 0) (const : a 0 = 1)
    (recurrence_eq : euler a = conv (b-e) a)
    (low : ∀ j, 0 < j → j ≤ k → (∀ u < j, 0 ≤ a u) →
        4*(2*(j:ℤ))^8 * lowSum n e a j ≤ conv (iterate b 8) a j)
    (high : ∀ j, 0 < j → j ≤ k → ∀ i, 8*(2*(j:ℤ))^7 * conv (cost n e) b i ≤
      (n:ℤ)*iterate b 8 i) :
    ∀ j ≤ k, 0 ≤ a j ∧ conv b a j ≤ 2*(j:ℤ)*a j ∧ (j:ℤ)*a j ≤ conv b a j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro lj
    by_cases z : j = 0
    · simp [z,conv,bz,const]
    have pj : 0 < j := by omega
    have lower (u) (h : u < j) := (ih u h (by omega)).1
    have gain := iterate_upper bp bz (a := a) (k := j) (fun u h =>
      (ih u h (by omega)).2.1.trans (mul_le_mul_of_nonneg_right (by omega) (lower u h))) 8
    have short := low j pj lj lower
    have long : 8*(2*(j:ℤ))^7 * ((n:ℤ)*j*(conv e a j-lowSum n e a j)) ≤
        (n:ℤ)*conv (iterate b 8) a j := by
      have h := high_sum n ep ez (k := j) (a := a)
        (fun u hu => ⟨lower u hu,(ih u hu (by omega)).2.2⟩)
      refine (mul_le_mul_of_nonneg_left h (show 0 ≤ 8*(2*(j:ℤ))^7 by positivity)).trans ?_
      rw [conv,conv,mul_sum,mul_sum]
      apply sum_le_sum
      intro i _
      by_cases r : i = 0
      · simp [r,iterate_zero bz,conv,cost,ez]
      rw [← mul_assoc,← mul_assoc (n:ℤ) (iterate b 8 i)]
      exact mul_le_mul_of_nonneg_right (high j pj lj i) (lower _ (by omega))
    have bound := low_high (by omega) (by omega) short long gain
    have positive : 0 ≤ conv e a j := by
      apply sum_nonneg
      intro i _
      by_cases r : i = 0
      · simp [r,ez]
      exact mul_nonneg (ep i) (lower _ (by omega))
    rw [conv_sub] at recurrence_eq
    have eq := congrFun recurrence_eq j
    rw [Pi.sub_apply,euler] at eq
    refine ⟨nonneg_of_mul_nonneg_right (a := (j:ℤ)) ?_ (by omega),?_,?_⟩
    all_goals nlinarith only [eq,bound,positive]

end HookAudit.Long
