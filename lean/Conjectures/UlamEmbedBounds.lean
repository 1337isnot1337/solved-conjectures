import Conjectures.UlamEmbedThresh

namespace Ulam.Embed
open Finset Function Real
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {N t L z W b : ℝ}

def goal (t L W b : ℝ) := (b^2/800)*t*L/W

theorem Scale.price_le (s : Scale V N t L z W b) : goal t L W b ≤ N^336 := by
  have hb := s.bpos
  have ht := s.tpos
  have hl := s.lpos
  have hn := s.pos
  unfold goal
  refine (div_le_self (by positivity) s.wlo).trans ?_
  have e : b^2/800 ≤ 1 := by nlinarith only [s.bhi,hb]
  calc
    _ ≤ 1*N^334*N := by gcongr <;> first | exact s.high | exact s.logcap
    _ = N^335 := by ring
    _ ≤ _ := s.pow (by decide)

theorem Scale.payment (s : Scale V N t L z W b) {Y : Finset V} {B : V → Finset V}
    {m : ℕ} (mass : b*t^2/2 ≤ ∑ y ∈ Y, ((B y).card:ℝ))
    (size : m = ∑ y ∈ Y, quota t L W b (B y).card) : goal t L W b ≤ m/4 := by
  have hb := s.bpos
  have ht := s.tpos
  have hl := s.lpos
  have hw := s.wpos
  have h : b*L*(∑ y ∈ Y, ((B y).card:ℝ))/(100*W*t) ≤ m := by
    rw [size,Nat.cast_sum,mul_sum,div_eq_mul_inv,sum_mul]
    exact sum_le_sum fun i _ => by rw [← div_eq_mul_inv]; exact Nat.le_ceil _
  calc
    _ = (b*L*(b*t^2/2)/(100*W*t))/4 := by unfold goal; field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left mass (by positivity : 0 ≤ b*L)) (by positivity)).trans h)
      (by norm_num)

end
end Ulam.Embed
