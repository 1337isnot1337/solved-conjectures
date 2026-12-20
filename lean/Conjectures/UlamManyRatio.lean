import Conjectures.UlamManyPower
import Conjectures.UlamManyProfile

/-! The powers used both for the high-codegree matching and for the concentrated links. -/

namespace Ulam.Many
open Finset Filter
open scoped Classical
noncomputable section

open Function Real Examples
variable {k n m : ℕ} {H : Fin k → System (Fin n)}
  {A B' F : System (Fin n)} {x t z : ℝ}


theorem margins (hk : 4 ≤ k) :
    0 < a k ∧ 0 < b k ∧ b k ≤ a k ∧ 12*a k+7*b k ≤ lam k ∧
    lam k+b k ≤ 3/5 ∧ (a k+b k)*((k-1:ℕ):ℝ) ≤ 1/100 ∧ a k ≤ 1/100 := by
  have pk : (4:ℝ) ≤ k := by exact_mod_cast hk
  have pn : 0 < (k:ℝ) := by linarith
  have pa : 0 < a k := by unfold a; positivity
  obtain ⟨_,l,pb⟩ := coefficient hk
  have ba : b k ≤ a k := div_le_self pa.le (by linarith)
  have small : a k*k ≤ 1/1000 := by
    rw [a,div_mul_eq_mul_div]
    field_simp
    linarith
  have maxa : a k ≤ 1/100 := by nlinarith
  refine ⟨pa,pb,ba,?_,by linarith,?_,maxa⟩
  · rw [lam,le_div_iff₀ (by linarith)]
    linarith only [small,pa,pb,mul_le_mul_of_nonneg_right ba pn.le]
  push_cast [Nat.cast_sub (show 1 ≤ k by omega)]
  linarith only [small,pa,pb,mul_le_mul_of_nonneg_right ba pn.le]

theorem power_six (hn : 1 < (n:ℝ)) (m : ℕ) :
    B n m ^ 6 = s m ^ 6 * p n m := by
  have pn : 0 < (n:ℝ) := by linarith
  rw [B,mul_pow,show 6 = 2*3 by rfl,pow_mul (sqrt _),sq_sqrt (by unfold p; positivity),
    show 2*3 = (3*2:ℕ) by rfl,pow_mul (s m),cube,p]
  field_simp
  ring

theorem elementary_window (hk : 4 ≤ k) :
    ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ}, Window k n m →
    (n:ℝ)^(12/5:ℝ) ≤ m ∧ (n:ℝ)^(4/5:ℝ) ≤ s m ∧ s m ≤ n ∧
    (n:ℝ)^(7/5:ℝ) ≤ B n m ^ 2 ∧ B n m*(n:ℝ)^(2*a k+b k) ≤ s m := by
  obtain ⟨pa,pb,_,gap,lp,_⟩ := margins hk
  filter_upwards [window_power hk,eventually_gt_atTop 1] with n win hn
  intro m w
  have nn : 1 < (n:ℝ) := by exact_mod_cast hn
  have pn : 0 < (n:ℝ) := by linarith
  obtain ⟨lo,hi⟩ := win w
  have low : (n:ℝ)^(-(3/5:ℝ)) ≤ p n m :=
    (rpow_le_rpow_of_exponent_le nn.le (by linarith : -(3/5:ℝ) ≤ -lam k-b k)).trans lo
  have high : p n m ≤ 1 :=
    hi.trans (rpow_le_one_of_one_le_of_nonpos nn.le (by linarith))
  have mass : (n:ℝ)^(12/5:ℝ) ≤ m := by
    rw [p,le_div_iff₀ (by positivity),← rpow_natCast (n:ℝ) 3,← rpow_add pn] at low
    norm_num at low
    exact low
  refine ⟨mass,?_,?_,?_,?_⟩
  · apply (pow_le_pow_iff_left₀ (by positivity) (by unfold s; positivity) (by decide : 3 ≠ 0)).mp
    rw [cube,← rpow_mul_natCast pn.le]
    norm_num
    exact mass
  · apply (pow_le_pow_iff_left₀ (by unfold s; positivity) pn.le (by decide : 3 ≠ 0)).mp
    rw [cube]
    exact (div_le_one (by positivity : 0 < (n:ℝ)^3)).mp high
  · rw [B,mul_pow,sq_sqrt (by unfold p; positivity)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left low (sq_nonneg (n:ℝ)))
    rw [← rpow_natCast (n:ℝ) 2,← rpow_add pn]
    norm_num
  have h : 0 ≤ B n m := by unfold B; positivity
  apply (pow_le_pow_iff_left₀ (by positivity) (by unfold s; positivity) (by decide : 6 ≠ 0)).mp
  rw [mul_pow,power_six nn,mul_assoc]
  refine mul_le_of_le_one_right (by positivity) ?_
  refine (mul_le_mul_of_nonneg_right hi (by positivity :
    0 ≤ ((n:ℝ)^(2*a k+b k))^6)).trans ?_
  rw [← rpow_mul_natCast pn.le,← rpow_add pn]
  apply rpow_le_one_of_one_le_of_nonpos nn.le
  push_cast
  linarith

end
end Ulam.Many
