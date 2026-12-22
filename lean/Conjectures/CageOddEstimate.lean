import Conjectures.CageOddBasic
import Conjectures.CageMassBasic

/-! Uniform control of the diagonal kernel, including the extreme roots. -/

namespace MooreGap.Cage.Odd
open Finset Roots
noncomputable section

variable {s : ℕ} {b x : ℝ}

theorem K_eq (s : ℕ) (a x : ℝ) : K s a x = Mass.K s a x :=
  Fin.sum_univ_eq_sum_range (fun j => p j a * p j x) s

theorem diagonal (hs : 0 < s) (x : ℝ) :
    (4-x^2)*K s x x = 2*(s:ℝ) + 2*p (s-1) x^2 - x*p s x*p (s-1) x := by
  obtain _|n := s
  · omega
  rw [K_eq,Mass.square,Nat.add_sub_cancel,Nat.cast_succ]
  ring

theorem factor (hs : 0 < s) (hf : F b s x = 0) :
    (1+b^2+b*x)*p (s-1) x^2 = 1 := by
  have eq := Mass.invariant x (s-1)
  rw [Nat.sub_add_cancel hs,show p s x = -(b*p (s-1) x) from eq_neg_of_add_eq_zero_left hf]
    at eq
  linear_combination eq

theorem remainder (hs : 0 < s) (hf : F b s x = 0) :
    (4-x^2)*K s x x = 2*(s:ℝ) + (2+b*x)*p (s-1) x^2 := by
  rw [diagonal hs,show p s x = -(b*p (s-1) x) from eq_neg_of_add_eq_zero_left hf]
  ring

theorem estimate (hs : 0 < s) (hb : 0 ≤ b) (h1 : b ≤ 3/4) (hx : |x| ≤ 2)
    (hf : F b s x = 0) :
    2*(s:ℝ) ≤ (4-x^2)*K s x x ∧ (4-x^2)*K s x x ≤ 2*(s:ℝ)+8 ∧
      (s:ℝ)/2 ≤ K s x x := by
  have pos : 0 ≤ b*(x+2) := mul_nonneg hb (by linarith [(abs_le.mp hx).1])
  have c : 0 ≤ 2+b*x := by linarith
  have bound : 2+b*x ≤ 8*(1+b^2+b*x) := by
    have e := mul_nonneg (show 0 ≤ 1-b by linarith) (show 0 ≤ 3-4*b by linarith)
    linarith only [e,pos]
  have lo : 2*(s:ℝ) ≤ (4-x^2)*K s x x := by
    rw [remainder hs hf]
    exact le_add_of_nonneg_right (mul_nonneg c (sq_nonneg _))
  refine ⟨lo,?_,?_⟩
  · rw [remainder hs hf]
    apply add_le_add_right
    have up := mul_le_mul_of_nonneg_right bound (sq_nonneg (p (s-1) x))
    rwa [mul_assoc, factor hs hf, mul_one] at up
  · linarith only [lo,mul_nonneg (sq_nonneg x) (zero_le_one.trans (K_diag hs x))]

end
end MooreGap.Cage.Odd
