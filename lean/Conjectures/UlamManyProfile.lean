import Conjectures.UlamManyAlgebra

/-! Uniform alignment bounds throughout the intermediate window. -/

namespace Ulam.Many
open Finset Filter
open scoped Classical
noncomputable section

open Function Real Examples
variable {k n m : ℕ} {H : Fin k → System (Fin n)}
  {A B' F : System (Fin n)} {x t z : ℝ}


theorem ratio_le (hn : 1 < (n:ℝ)) (hi : (m:ℝ) ≤ pivot k n) :
    ratio k n m ≤ 1 :=
  rpow_le_one (div_nonneg (Nat.cast_nonneg _) (pivot_pos hn k).le)
    ((div_le_one (pivot_pos hn k)).mpr hi) (by norm_num)

theorem Window.alignment (win : Window k n m) (hk : 4 ≤ k)
    (hn : 1 < (n:ℝ)) (hl : 1 ≤ log n) (hm : 0 < m) :
    (log n)^(-(2*(k:ℝ))) ≤ μ k n m ∧ μ k n m ≤ log n := by
  have pp := pivot_pos hn k
  have lo := ratio_pos hn hm k
  have hi := ratio_le hn win.2
  have pl : 0 < log n := by linarith
  have third : (log n)⁻¹^2 ≤ ratio k n m ^ 6 := by
    rw [inv_pow,← one_div,div_le_iff₀ (by positivity)]
    apply (mul_le_mul_iff_right₀ pp).mp
    have b := (div_le_iff₀ (by positivity : 0 < (log n)^2)).mp win.1
    rw [← ratio_six hn k m] at b
    linarith only [b]
  rw [scale_mu hn]
  constructor
  · calc
      _ = ((log n)⁻¹^2)^k := by
        rw [rpow_neg pl.le,show (2:ℝ)*k = ((2*k:ℕ):ℝ) by push_cast; rfl,
          rpow_natCast,pow_mul,inv_pow,inv_pow]
      _ ≤ (ratio k n m ^ 6)^k := pow_le_pow_left₀ (by positivity) third _
      _ ≤ ratio k n m ^ (6*(k-1)+4) := by
        rw [← pow_mul]
        exact pow_le_pow_of_le_one lo.le hi (by omega)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hl
  exact mul_le_of_le_one_left pl.le (pow_le_one₀ lo.le hi)

theorem Window.weight (win : Window k n m) (hk : 4 ≤ k)
    (hn : 1 < (n:ℝ)) (hl : 1 ≤ log n) (hm : 0 < m) : 1 ≤ W k n m := by
  have pl : 0 < log n := by linarith
  obtain ⟨lo,hi⟩ := win.alignment hk hn hl hm
  have pos : 0 < μ k n m := lt_of_lt_of_le (by positivity) lo
  exact le_add_of_nonneg_right (log_nonneg ((one_le_div pos).mpr hi))

end
end Ulam.Many
