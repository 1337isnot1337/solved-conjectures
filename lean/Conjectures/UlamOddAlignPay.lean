import Conjectures.UlamOddAlignQuota

namespace Ulam.Odd.Align
open Finset Function Real
open scoped Classical
noncomputable section

variable {d n K : ℕ} {C t z N : ℝ}

def amount (d n : ℕ) (C t z : ℝ) := η d C/(8*C)*t*log n/W d n t z

theorem amount_height (s : Scale d K n C t z N) :
    amount d n C t z ≤ height n t := by
  have pc := s.cpos
  have pt := s.tpos
  have pl := s.lpos
  have pw : 0 < W d n t z := s.wpos
  have e : η d C/(8*C) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [ηle d s.one,s.one]
  refine le_trans ?_ (Nat.le_ceil (t * log n))
  rw [amount,div_le_iff₀ pw]
  have h := mul_le_mul_of_nonneg_right e (mul_pos pt pl).le
  linarith only [h,mul_le_mul_of_nonneg_left (show 1 ≤ W d n t z from s.wlo) (mul_pos pt pl).le]

theorem amount_quota (s : Scale d K n C t z N)
    (J : Finset (Fin n)) (F : Fin n → System (Fin n))
    (a : t^(d+1) ≤ 8*C * ∑ y ∈ J, ((F y).card:ℝ)) :
    amount d n C t z ≤ ((∑ y ∈ J, quota d n C t z (F y).card : ℕ):ℝ) := by
  have pc := s.cpos
  have pt := s.tpos
  have pl := s.lpos
  have pw : 0 < W d n t z := s.wpos
  have pe := ηpos d s.one
  let v := η d C * log n / (t^d*W d n t z)
  have small (y : Fin n) : v * (F y).card ≤ (quota d n C t z (F y).card:ℝ) := by
    refine le_trans ?_ (Nat.le_ceil _)
    unfold v due
    exact le_of_eq (by ring)
  have hv : 0 ≤ v := by unfold v; positivity
  rw [Nat.cast_sum]
  refine le_trans ?_ (sum_le_sum (s:=J) fun y _ => small y)
  rw [← mul_sum]
  have b := (div_le_iff₀' (by positivity : 0 < 8*C)).mpr a
  refine le_trans ?_ (mul_le_mul_of_nonneg_left b hv)
  unfold amount v
  rw [pow_succ]
  exact le_of_eq (by field_simp)

theorem amount_eq (d n : ℕ) (C t z : ℝ) :
    η d C/(8*C*4^(d+1))*t*log n/(denom d n t+2*log z) =
      amount d n C t z/4^(d+1) := by
  unfold amount W
  ring

end
end Ulam.Odd.Align
