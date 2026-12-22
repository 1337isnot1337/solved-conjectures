import Conjectures.UlamOddAlignDefs

namespace Ulam.Odd.Align
open Finset Function Real Filter
open scoped Classical
noncomputable section

/-- Small powers of the order absorb fixed constants and logarithms.
The factors of t are kept explicit at the critical density. -/
structure Scale (d K n : ℕ) (C t z N : ℝ) : Prop where
  hd : 2 ≤ d
  big : 100 ≤ N
  npos : 0 < (n:ℝ)
  low : N^10000 ≤ t
  lower : (n:ℝ) ≤ N*t^(arity d)
  upper : t^(arity d) ≤ n*N
  one : 1 ≤ C
  cap : C ≤ N
  dim : ((d:ℝ)+1)^d ≤ N
  loglo : 1 ≤ log n
  loghi : log n ≤ N
  hcap : ∀ j ≤ d+1, (height n t:ℝ)^j ≤ N*t^j
  zlo : 1 ≤ z
  zhi : z ≤ (log n)^K
  labels : (log n)^K ≤ N
  price : exp (1-(denom d n t + 2*log z)) = t^(arity d)/((n:ℝ)*log n*z^2)
  root : exp (alpha d/1000 * log n) = N

variable {d K n : ℕ} {C t z N : ℝ}

variable (s : Scale d K n C t z N)
include s

theorem Scale.ge : 1 ≤ N := by linarith only [s.big]
theorem Scale.pos : 0 < N := zero_lt_one.trans_le s.ge
theorem Scale.cpos : 0 < C := zero_lt_one.trans_le s.one
theorem Scale.tpos : 0 < t := (pow_pos s.pos _).trans_le s.low
theorem Scale.tge : 1 ≤ t := (one_le_pow₀ s.ge).trans s.low
theorem Scale.lpos : 0 < log n := zero_lt_one.trans_le s.loglo
theorem Scale.zpos : 0 < z := zero_lt_one.trans_le s.zlo
theorem Scale.zcap : z ≤ N := s.zhi.trans s.labels
theorem Scale.wlo : 1 ≤ denom d n t + 2*log z :=
  (denom_one _ _ _).trans (le_add_of_nonneg_right (mul_nonneg (by norm_num)
    (log_nonneg s.zlo)))
theorem Scale.wpos : 0 < denom d n t + 2*log z := zero_lt_one.trans_le s.wlo

theorem Scale.dcap : (d:ℝ)+1 ≤ N := by
  refine le_trans ?_ s.dim
  simpa using pow_le_pow_right₀ (by simp : (1:ℝ) ≤ d+1)
    (show 1 ≤ d by have := s.hd; omega)

theorem Scale.hi : (height n t:ℝ) ≤ N*t := by simpa using s.hcap 1 (by omega)

theorem Scale.pow {i j : ℕ} (h : i ≤ j) : N^i ≤ N^j := pow_le_pow_right₀ s.ge h

theorem Scale.room {i j : ℕ} (h : i < j) : 100*N^i ≤ N^j := by
  refine le_trans ?_ (s.pow (show i+1 ≤ j from h))
  rw [pow_succ,mul_comm]
  exact mul_le_mul_of_nonneg_left s.big (pow_nonneg s.pos.le _)

theorem Scale.short : t^(d+2)*N^9999 ≤ (n:ℝ) := by
  have hn := s.pos
  have ht := s.tpos
  refine le_of_mul_le_mul_right ?_ hn
  rw [mul_assoc,show N^9999*N=N^10000 from (pow_succ _ 9999).symm]
  calc
    _ ≤ t^(d+2)*t := mul_le_mul_of_nonneg_left s.low (by positivity)
    _ = t^(d+3) := (pow_succ _ _).symm
    _ ≤ t^(arity d) := pow_le_pow_right₀ s.tge (by unfold arity; have := s.hd; omega)
    _ ≤ _ := s.upper

end
end Ulam.Odd.Align
