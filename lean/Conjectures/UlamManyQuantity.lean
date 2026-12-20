import Conjectures.UlamManyAsymptotic

/-! Choose the number of matched pairs with fixed exponent 1/10. The density losses in the k−1 subsequent rows have total exponent at most 1/100. -/

namespace Ulam.Many
open Finset Filter
open scoped Classical
noncomputable section

open Function Real Examples
variable {k n m : ℕ} {H : Fin k → System (Fin n)}
  {A B' F : System (Fin n)} {x t z : ℝ}


theorem quantity (hk : 4 ≤ k) :
    ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ}, Window k n m →
    ∃ q : ℕ, 16*q*n^2 ≤ m ∧ 4*(q:ℝ) ≤ s m/(100*(log n)^2) ∧
      4*(q:ℝ) ≤ (n:ℝ)^(1-a k) ∧
      s m*log n ≤ q*(s m/(100*(log n)^2)/2)*((n:ℝ)^(-a k)/2)^(k-1) := by
  have ksmall := (a_small hk).1
  have tail := dominates (200*2^(k-1)) 3 (by norm_num : (1:ℝ)/100 < 1/10)
  filter_upwards [tail,dominates 32 0 (by norm_num : (21:ℝ)/10 < 12/5),
    dominates 800 2 (by norm_num : (1:ℝ)/10 < 4/5),elementary_window hk,
    log_large,eventually_gt_atTop 1] with n cost room cap scale hl hn
  intro m win
  obtain ⟨mass,low,_,_,_⟩ := scale win
  have nn : 1 < (n:ℝ) := by exact_mod_cast hn
  have pn : 0 < (n:ℝ) := by positivity
  have pl : 0 < log n := by linarith
  have ps : 0 < s m := lt_of_lt_of_le (by positivity) low
  let q := ⌈(n:ℝ)^(1/10:ℝ)⌉₊
  have lo : (n:ℝ)^(1/10:ℝ) ≤ q := Nat.le_ceil _
  have hi : (q:ℝ) ≤ 2*(n:ℝ)^(1/10:ℝ) := by
    unfold q
    linarith only [one_le_rpow nn.le (by norm_num : (0:ℝ) ≤ 1/10),
      Nat.ceil_lt_add_one (show 0 ≤ (n:ℝ)^(1/10:ℝ) by positivity)]
  refine ⟨q,?_,?_,?_,?_⟩
  · rw [pow_zero,mul_one] at room
    have eq : (n:ℝ)^(21/10:ℝ) = (n:ℝ)^(1/10:ℝ)*(n:ℝ)^2 := by
      rw [← rpow_natCast (n:ℝ) 2,← rpow_add pn]
      norm_num
    rw [eq] at room
    have ok : 16*(q:ℝ)*(n:ℝ)^2 ≤ m := by
      linarith only [mass,room,mul_le_mul_of_nonneg_right hi (sq_nonneg (n:ℝ))]
    exact_mod_cast ok
  · rw [le_div_iff₀ (by positivity)]
    linarith only [low,cap,mul_le_mul_of_nonneg_right hi (sq_nonneg (log n))]
  · have amax := (margins hk).2.2.2.2.2.2
    have room' := rpow_le_rpow_of_exponent_le nn.le (show 4/5 ≤ 1-a k by linarith)
    have big : 1 ≤ (log n)^2 := one_le_pow₀ hl
    linarith only [room',hi,cap,mul_le_mul_of_nonneg_right big
      (show 0 ≤ (n:ℝ)^(1/10:ℝ) by positivity),show 0 < (n:ℝ)^(1/10:ℝ) by positivity]
  have used : (n:ℝ)^(a k*(↑(k-1:ℕ):ℝ)) ≤ (n:ℝ)^(1/100:ℝ) :=
    rpow_le_rpow_of_exponent_le nn.le ksmall
  have budget : 200*2^(k-1)*(log n)^3*(n:ℝ)^(a k*(↑(k-1:ℕ):ℝ)) ≤ q :=
    (mul_le_mul_of_nonneg_left used (by positivity)).trans (cost.trans lo)
  rw [div_pow,← rpow_mul_natCast pn.le,neg_mul,rpow_neg pn.le]
  field_simp
  linarith only [budget]

end
end Ulam.Many
