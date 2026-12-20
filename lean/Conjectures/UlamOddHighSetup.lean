import Conjectures.UlamOddHighTerms
import Conjectures.UlamOddHighBranch

/-! Resource inequalities with natural edge and vertex counts, retaining the exact ceiling in the round size. -/

namespace Ulam.Odd.High
open Finset Filter
open scoped Classical
noncomputable section

open Ulam.Duo Real
variable {n m d r j k i h b : ℕ} {A B J : System (Fin n)}
  {S T I U : Finset (Fin n)} {x : Fin n} {t z C N : ℝ}

open Align
variable (s : Level d n t)
include s

theorem Level.full (mass : (n:ℝ)^d*t^(d+1) = m) :
    (rules (arity d)+4)*n^(d-1)*(arity d*height n t)^(d+2) < m := by
  have pn := s.pos
  have bd := mul_lt_mul_of_pos_right s.space (by positivity : 0 < (n:ℝ)^(d-1))
  have id : (n:ℝ)^(d-1)*n = (n:ℝ)^d := by
    rw [← pow_succ,Nat.sub_add_cancel (by have := s.hd; omega)]
  have b : ((rules (arity d):ℝ)+4)*n^(d-1)*((arity d:ℝ)*height n t)^(d+2) < m := by
    rw [← mass]
    conv_rhs => lhs; rw [← id]
    linarith only [bd]
  exact_mod_cast b

theorem Level.trimming (mass : (n:ℝ)^d*t^(d+1) = m) (low : h ≤ height n t) :
    2*(2*(arity d*height n t)*n^(d-1)*(arity d*h)^(d+1)) ≤ m := by
  calc
    _ ≤ 2*(2*(arity d*height n t)*n^(d-1)*(arity d*height n t)^(d+1)) := by gcongr
    _ = 4*n^(d-1)*(arity d*height n t)^(d+2) := by rw [pow_succ _ (d+1)]; ring
    _ ≤ _ := (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.le_add_left 4 (rules (arity d))))).trans (s.full mass).le

theorem Level.target (mass : (n:ℝ)^d*t^(d+1) = m) :
    8*(arity d)^(d+2)*(height n t)^(d+3)*(n^d)^2 ≤ m^2 := by
  have l := mul_le_mul_of_nonneg_right s.loss_bound (sq_nonneg ((n:ℝ)^d))
  rw [← mul_pow,mul_comm (t^_),mass] at l
  exact_mod_cast l

theorem Level.expensive (mass : (n:ℝ)^d*t^(d+1) = m) (low : h ≤ height n t) :
    (rules (2*d):ℝ)*(n:ℝ)^d*((arity d:ℝ)*h)^d < m*(Real.log n)^(d+2)/t := by
  have pt := s.pt
  have pn := s.pos
  rw [lt_div_iff₀ pt,← mass]
  calc
    _ ≤ (rules (2*d):ℝ)*(n:ℝ)^d*((arity d:ℝ)*height n t)^d*t := by gcongr
    _ = ((rules (2*d):ℝ)*((arity d:ℝ)*height n t)^d)*((n:ℝ)^d*t) := by ring
    _ < (t^d*(Real.log n)^(d+2))*((n:ℝ)^d*t) := mul_lt_mul_of_pos_right s.spend (by positivity)
    _ = _ := by rw [pow_succ t]; ring

end
end Ulam.Odd.High
