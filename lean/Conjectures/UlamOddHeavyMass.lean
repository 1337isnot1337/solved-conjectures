import Conjectures.UlamOddHeavyError

namespace Ulam.Odd.Align.Heavy
open Finset Function Real PCF
open scoped Classical
noncomputable section

variable {d K n j : ℕ} {C t z N : ℝ}

variable {R Q F : System (Fin n)} {P : Batch (Fin n)}
    {l : Finset (Fin n) → Finset (Fin n)}

theorem income (s : Scale d K n C t z N) (r : Target d K C t z R l)
    (hi : j ≤ d) (c : N^1995*t^(d+1-j) ≤ (P.card:ℝ)) :
    (height n t:ℝ) ≤ P.card*((R.card*(t/n)^j/N^1000)/(n:ℝ)^(d+1-j)/2) := by
  have p := s.pos
  have t' := s.tpos
  have h := s.npos
  have v : 2*N^2 ≤ N^992 := by
    linarith only [s.room (by decide : 2 < 992),pow_pos p 2]
  calc
    _ ≤ N*t := s.hi
    _ ≤ N^992*t*t^(arity d)/n/2 := by
      rw [le_div_iff₀ (by norm_num),le_div_iff₀ h]
      calc
        _ ≤ N*t*2*(N*t^(arity d)) := mul_le_mul_of_nonneg_left s.lower (by positivity)
        _ = 2*N^2*t*t^(arity d) := by ring
        _ ≤ _ := by gcongr
    _ = N^992*t^(d+1)*((n:ℝ)^d*t^(d+1))/n^(d+1)/2 := by
      have eq : t*t^(arity d) = t^(d+1)*t^(d+1) := by
        rw [← pow_add,← pow_succ',show arity d+1 = d+1+(d+1) by unfold arity; omega]
      rw [mul_assoc (N^992),eq,pow_succ (n:ℝ)]
      field_simp
    _ ≤ N^992*t^(d+1)*(N^3*R.card)/n^(d+1)/2 := by
      exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (target_mass s r) (by positivity)) (by positivity))
        (by norm_num)
    _ = N^1995*t^(d+1-j)*((R.card*(t/n)^j/N^1000)/(n:ℝ)^(d+1-j)/2) := by
      have eq : d+1 = d+1-j+j := (Nat.sub_add_cancel (by omega)).symm
      conv_lhs => rw [eq,pow_add,pow_add]
      rw [div_pow,show N^1995 = N^992*N^3*N^1000 by rw [← pow_add,← pow_add]]
      have H : N^1000 ≠ 0 := (pow_pos p _).ne'
      simp only [div_eq_mul_inv,mul_inv]
      generalize N^1000 = w at H ⊢
      conv_lhs => rw [← mul_one (N^992),← mul_inv_cancel₀ H]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right c (by positivity)

end
end Ulam.Odd.Align.Heavy
