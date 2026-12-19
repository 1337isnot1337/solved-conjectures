import Conjectures.SumCurveCompare

namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}
open Rohrbach

theorem Profile.upper (h : Profile n w) (hn : 0 < n)
    (ha : 1 ≤ a) (hw : total n w ≤ c * Real.sqrt n * a) :
    score n w ≤ curve c * n * a^2 := by
  have hp : 0 < a := by linarith
  refine (score_div w n ha).trans (mul_le_mul_of_nonneg_right
    ((h.shrink hp.le).le_curve hn ?_) (sq_nonneg a))
  rwa [total_div,div_le_iff₀ hp]

theorem cost_estimate (hn : 0 < n) (hk : k ≤ n) (ha : 1 ≤ a)
    (hf : (k:ℝ) / Real.sqrt n ≤ c*a) :
    ratio n k ≤ curve c * a^2 + (k:ℝ)/n/2 := by
  obtain ⟨A,h,hc,hu⟩ := optimum hk
  have h₁ := h.marks_profile.upper hn ha (c:=c) (by
    rw [h.total_marks,hc,mul_right_comm]
    exact (div_le_iff₀ (by positivity : 0 < Real.sqrt n)).mp hf)
  have h₂ := h.score
  rw [hu,hc] at h₂
  rw [ratio,div_le_iff₀ (by positivity : 0 < (n:ℝ)),add_mul,div_right_comm,
    div_mul_cancel₀ _ (by positivity)]
  linarith only [h₁,h₂]

variable {k : ℕ → ℕ}

theorem freq_over_root (k : ℕ → ℕ) (n : ℕ) :
    freq k n / Real.sqrt n = k n / (n:ℝ) := by
  rw [freq,div_div,← sq,Real.sq_sqrt (by positivity)]

theorem Density.cost (hk : Density k c) :
    ∀ᶠ n in atTop, ratio n (k n) ≤ curve c * (max 1 (freq k n / c))^2 +
      freq k n / Real.sqrt n / 2 := by
  filter_upwards [hk.fits,eventually_gt_atTop 0] with n hh hn
  rw [freq_over_root]
  apply cost_estimate hn hh (le_max_left _ _)
  rw [mul_comm,← div_le_iff₀ hk.pos]
  exact le_max_right _ _

end
end SumCurve
