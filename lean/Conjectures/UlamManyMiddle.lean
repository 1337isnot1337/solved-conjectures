import Conjectures.UlamManyFar

/-! On the middle window the logarithmic loss in the simultaneous estimate is absorbed by the cube of the sixth-root ratio. -/

namespace Ulam.Many
open Finset Filter
open scoped Classical
noncomputable section

open Function Real Examples
variable {k n m : ℕ} {H : Fin k → System (Fin n)}
  {A B' F : System (Fin n)} {x t z : ℝ}


def factor (k : ℕ) : ℝ := 1+((6*(k-1)+4:ℕ):ℝ)

theorem factor_pos (k : ℕ) : 0 < factor k := by unfold factor; positivity

theorem ratio_weight (hn : 1 < (n:ℝ)) (hm : 0 < m) (hi : (m:ℝ) ≤ pivot k n) :
    ratio k n m ^ 3 * W k n m ≤ factor k := by
  have pu := ratio_pos hn hm k
  have pl := log_pos hn
  have small := ratio_le hn hi
  let d := 6*(k-1)+4
  let v := ratio k n m
  have one : 1 ≤ v⁻¹ := (one_le_inv₀ pu).mpr small
  have iden : W k n m = 1+(d:ℝ)*log (v⁻¹) := by
    have eq : log n / μ k n m = (v⁻¹)^d := by
      rw [scale_mu hn,inv_pow]
      change log n / (v^d*log n) = (v^d)⁻¹
      have pv : 0 < v := pu
      field_simp
    rw [W,eq,log_pow]
  have inc : W k n m ≤ factor k*v⁻¹ := by
    rw [iden]
    change _ ≤ (1+(d:ℝ))*v⁻¹
    linarith only [one,mul_le_mul_of_nonneg_left
      (log_le_self (show 0 ≤ v⁻¹ by linarith)) (Nat.cast_nonneg (α:=ℝ) d)]
  change v^3*W k n m ≤ _
  have pv : 0 < v := pu
  calc
    _ ≤ v^3*(factor k*v⁻¹) := mul_le_mul_of_nonneg_left inc (by positivity)
    _ = factor k*v^2 := by field_simp
    _ ≤ _ := mul_le_of_le_one_right (factor_pos k).le (pow_le_one₀ pv.le small)

theorem middle_need (hk : 4 ≤ k) (hn : 1 < (n:ℝ)) (hl : 1 ≤ log n)
    (hm : 0 < m) (win : Window k n m) :
    need m (pivot k n) (rate k n) ≤ factor k*(s m*log n/W k n m) := by
  have pl := log_pos hn
  have ps := s_pos hm
  have pw : 0 < W k n m := by linarith [win.weight hk hn hl hm]
  rw [scaled_need hk hn hm win.2,← mul_div_assoc,le_div_iff₀ pw]
  linarith only [mul_le_mul_of_nonneg_left (ratio_weight hn hm win.2)
    (show 0 ≤ s m*log n by positivity)]

end
end Ulam.Many
