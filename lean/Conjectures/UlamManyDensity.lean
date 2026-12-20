import Conjectures.UlamManySpokes

/-! The support of a typical link is small enough for the last alignment. Its guaranteed density offsets all k−1 preceding alignment losses. -/

namespace Ulam.Many
open Finset Filter
open scoped Classical
noncomputable section

open Function Real Examples
variable {k n m : ℕ} {H : Fin k → System (Fin n)}
  {A B' F : System (Fin n)} {x t z : ℝ}


theorem corner_scales (hk : 4 ≤ k) :
    ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ}, Window k n m →
    width k n m ≤ 3*s m*log n ∧
    s m*log n ≤ B n m^2/8*discount k n^(k-1)*(1/(54*(log n)^3)) := by
  have lim : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have tail := dominates (432*512^(k-1)) 4 (by norm_num : (51:ℝ)/50 < 7/5)
  filter_upwards [elementary_window hk,tail,lim.eventually (eventually_ge_atTop 3),
    eventually_gt_atTop 1] with n scale high hl hn
  intro m w
  obtain ⟨_,_,top,low,gap⟩ := scale w
  have nn : 1 < (n:ℝ) := by exact_mod_cast hn
  have pn : 0 < (n:ℝ) := by positivity
  have pl : 0 < log n := by linarith
  have ps : 0 ≤ s m := by unfold s; positivity
  have pb : 0 ≤ B n m := by unfold B; positivity
  have pa := (margins hk).1
  constructor
  · have h : (n:ℝ)^(a k+b k) ≤ (n:ℝ)^(2*a k+b k) :=
      rpow_le_rpow_of_exponent_le nn.le (by linarith)
    rw [width]
    linarith only [gap,mul_le_mul_of_nonneg_left h pb,mul_le_mul_of_nonneg_left hl ps,ps]
  have h := (a_small hk).2
  have inc : (n:ℝ)*(n:ℝ)^(2*(a k+b k)*((k-1:ℕ):ℝ)) ≤ (n:ℝ)^(51/50:ℝ) := by
    conv_lhs => lhs; rw [← rpow_one (n:ℝ)]
    rw [← rpow_add pn]
    exact rpow_le_rpow_of_exponent_le nn.le (by linarith)
  have bound := (mul_le_mul_of_nonneg_left inc (show 0 ≤
    432*(512:ℝ)^(k-1)*(log n)^4 by positivity)).trans (high.trans low)
  have cap := mul_le_mul_of_nonneg_right top (show 0 ≤
    432*(512:ℝ)^(k-1)*(log n)^4*(n:ℝ)^(2*(a k+b k)*((k-1:ℕ):ℝ)) by positivity)
  rw [discount,div_pow,← rpow_mul_natCast pn.le,neg_mul,rpow_neg pn.le]
  field_simp
  linarith only [bound,cap]

end
end Ulam.Many
