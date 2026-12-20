import Conjectures.UlamOddHighScales

/-! Absorb the polynomial losses in the two counting arguments using the strict power gap for d at least two. -/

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

theorem Level.loss_bound :
    8*(arity d:ℝ)^(d+2)*(height n t:ℝ)^(d+3) ≤ (t^(d+1))^2 := by
  have ht := s.pt
  have pl := s.pl
  calc
    _ ≤ 8*(arity d:ℝ)^(d+2)*(2*t*Real.log n)^(d+3) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) s.upper _) (by positivity)
    _ = (8*(arity d:ℝ)^(d+2)*2^(d+3)*(Real.log n)^(d+3))*t^(d+3) := by
      rw [mul_pow,mul_pow]
      ring
    _ ≤ t*t^(d+3) := mul_le_mul_of_nonneg_right
      ((s.limit s.loss (by omega)).trans s.low.le) (by positivity)
    _ ≤ _ := by
      rw [← pow_succ',← pow_mul]
      exact pow_le_pow_right₀ s.ht (by have := s.hd; omega)

theorem Level.space :
    ((rules (arity d):ℝ)+4)*((arity d:ℝ)*height n t)^(d+2) < n*t^(d+1) := by
  have ht := s.pt
  have pl := s.pl
  calc
    _ ≤ ((rules (arity d):ℝ)+4)*((arity d:ℝ)*(2*t*Real.log n))^(d+2) := by
      gcongr
      exact s.upper
    _ = (((rules (arity d):ℝ)+4)*((arity d:ℝ)*2)^(d+2)*(Real.log n)^(d+2))*t*t^(d+1) := by
      rw [mul_pow,mul_pow,mul_pow,mul_pow]
      ring
    _ < _ := mul_lt_mul_of_pos_right
      ((mul_le_mul_of_nonneg_right (s.limit s.growth (by omega)) ht.le).trans_lt s.high)
      (by positivity)

theorem Level.spend :
    (rules (2*d):ℝ)*((arity d:ℝ)*height n t)^d < t^d*(Real.log n)^(d+2) := by
  have ht := s.pt
  have pl := s.pl
  calc
    _ ≤ (rules (2*d):ℝ)*((arity d:ℝ)*(2*t*Real.log n))^d := by
      gcongr
      exact s.upper
    _ = t^d*((rules (2*d):ℝ)*((arity d:ℝ)*2)^d)*(Real.log n)^d := by
      rw [mul_pow,mul_pow,mul_pow,mul_pow]
      ring
    _ ≤ t^d*Real.log n*(Real.log n)^d := by gcongr; exact s.branch
    _ = t^d*(Real.log n)^(d+1) := by rw [pow_succ]; ring
    _ < _ := mul_lt_mul_of_pos_left (pow_lt_pow_right₀ s.log (by omega)) (by positivity)

theorem Level.light :
    4*(arity d:ℝ)^2*height n t*(Real.log n)^2 < t^(2*d) := by
  have ht := s.pt
  have pl := s.pl
  calc
    _ ≤ 4*(arity d:ℝ)^2*(2*t*Real.log n)*(Real.log n)^2 := by gcongr; exact s.upper
    _ = 8*(arity d:ℝ)^2*(Real.log n)^3*t := by ring
    _ < t*t := mul_lt_mul_of_pos_right ((s.limit s.base (by omega)).trans_lt s.low) ht
    _ ≤ _ := by rw [← sq]; exact pow_le_pow_right₀ s.ht (by have := s.hd; omega)

theorem Level.room : arity d * height n t ≤ n := by
  have ht := s.pt
  have pl := s.pl
  have a : (arity d:ℝ)*2 ≤ Real.log n := by
    have p : (1:ℝ) ≤ arity d := by unfold arity; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) d]
    nlinarith [s.base]
  have calc_le : (arity d:ℝ)*height n t ≤ n := calc
    _ ≤ (arity d:ℝ)*(2*t*Real.log n) := by gcongr; exact s.upper
    _ = (arity d:ℝ)*2*(Real.log n)^1*t := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (s.limit a (by omega)) ht.le).trans s.high.le
  exact_mod_cast calc_le

end
end Ulam.Odd.High
