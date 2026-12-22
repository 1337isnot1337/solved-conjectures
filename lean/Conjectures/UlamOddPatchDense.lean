import Conjectures.UlamOddPatchWidths

namespace Ulam.Odd.Low
open Real
noncomputable section

variable {n d h : ℕ} {t : ℝ} (s : Window d n t)
include s

theorem Window.dense (hh : h ≤ Align.height n t) :
    (((d*((arity d*petals d n)^d) + arity d*h)*n^(d-1):ℕ):ℝ) <
      (n:ℝ)^d / (log n)^(budget d) := by
  have nt := s.positive
  have nn := s.pn
  have lg := s.pl
  have h1 : (h:ℝ) ≤ t*(log n)^2 := by
    have g : (Align.height n t:ℝ) < t*log n + 1 := Nat.ceil_lt_add_one (by positivity)
    refine (Nat.cast_le.mpr hh).trans (g.le.trans ?_)
    have l : 1 ≤ t*log n := one_le_mul_of_one_le_of_one_le s.pt s.ge
    nlinarith only [l,mul_le_mul_of_nonneg_left s.large (by positivity : 0 ≤ t*log n)]
  have m : (arity d:ℝ)*h ≤ t*(log n)^(budget d) := by
    calc
      _ ≤ log n*(t*(log n)^2) := mul_le_mul s.ar h1 (by positivity) lg.le
      _ = t*(log n)^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ s.ge
        (by have := bud d; omega)) nt.le
  have l : (d:ℝ)*(((arity d*petals d n)^d:ℕ):ℝ) ≤ t*(log n)^(budget d) :=
    s.labels.trans (le_mul_of_one_le_left (by positivity) s.pt)
  have thick : ((d:ℝ)*(((arity d*petals d n)^d:ℕ):ℝ) + arity d*h)*(log n)^(budget d) <
      (n:ℝ) := by
    refine lt_of_le_of_lt ?_ s.short
    calc
      _ ≤ 2*(t*(log n)^(budget d))*(log n)^(budget d) :=
        mul_le_mul_of_nonneg_right (by linarith only [l,m]) (by positivity)
      _ = t*(log n)^(2*budget d)*2 := by rw [mul_comm 2 (budget d),pow_mul]; ring
      _ ≤ _ := by
        rw [pow_add,mul_assoc t]
        have k : (2:ℝ) ≤ (log n)^10 :=
          le_trans (by linarith only [s.large]) (le_self_pow₀ s.ge (by decide))
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k (by positivity)) nt.le
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow n,
    lt_div_iff₀ (by positivity),mul_right_comm]
  have h2 := mul_lt_mul_of_pos_right thick (by positivity : 0 < (n:ℝ)^(d-1))
  rwa [← pow_succ',Nat.sub_add_cancel (by have := s.hd; omega)] at h2

end
end Ulam.Odd.Low
