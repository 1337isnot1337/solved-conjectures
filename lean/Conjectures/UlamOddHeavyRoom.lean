import Conjectures.UlamOddHeavyDefs

namespace Ulam.Odd.Align.Heavy
open Finset Function Real PCF
open scoped Classical
noncomputable section

variable {d K n j : ℕ} {C t z N : ℝ}

variable (s : Scale d K n C t z N)
include s

theorem layers : (⌈N^2000⌉₊:ℝ) ≤ N^2001 := by
  have p := s.pos
  have l : (⌈N^2000⌉₊:ℝ) < N^2000 + 1 := Nat.ceil_lt_add_one (by positivity)
  linarith only [l,s.room (by decide : 2000 < 2001),(show 1 ≤ N^2000 from one_le_pow₀ s.ge)]

theorem cap (h : j ≤ d+1) :
    C*(height n t:ℝ)^j ≤ N^2*t^j := by
  have w := mul_le_mul s.cap (s.hcap _ h) (by positivity) s.pos.le
  rw [sq,mul_assoc]
  exact w

theorem dimension (h : j ≤ d+1) : (j:ℝ) ≤ N := by
  refine le_trans ?_ s.dcap
  exact_mod_cast h

theorem small_side {B : ℕ} (size : (B:ℝ) ≤ N^2002) :
    2*C*(B:ℝ)*(N^2*t^d) < t^(d+1) := by
  have p := s.pos
  have t' := s.tpos
  have c := s.cpos
  calc
    _ ≤ 2*N*N^2002*(N^2*t^d) := by gcongr; exact s.cap
    _ = 2*N^2005*t^d := by ring
    _ < t*t^d := by
      refine mul_lt_mul_of_pos_right ?_ (by positivity)
      linarith only [s.room (by decide : 2005 < 10000),s.low,pow_pos p 2005]
    _ = _ := (pow_succ' _ _).symm

theorem light_side {A : ℕ} (hi : j ≤ d) (size : (A:ℝ) ≤ N^2*t^j) :
    2*C*(A:ℝ)*(t^(d+1-j)/N^5) < t^(d+1) := by
  have p := s.pos
  have t' := s.tpos
  have c := s.cpos
  calc
    _ ≤ 2*N*(N^2*t^j)*(t^(d+1-j)/N^5) := by gcongr; exact s.cap
    _ = (2*N^3*t^(d+1))/N^5 := by
      conv_rhs => rw [show t^(d+1) = t^j*t^(d+1-j) by rw [← pow_add,Nat.add_sub_of_le (by omega)]]
      ring
    _ < _ := by
      rw [div_lt_iff₀ (by positivity),mul_comm (t^(d+1))]
      exact mul_lt_mul_of_pos_right (by
        linarith only [s.room (by decide : 3 < 5),pow_pos p 3]) (by positivity)

end
end Ulam.Odd.Align.Heavy
