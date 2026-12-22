import Conjectures.GrinshpanShortBases

/-!
# Loss from a factor of size three or four

The two real estimates for the exterior coefficients give
4 − Re a₄ ≤ 11δ in the rotation with a₂ nonnegative.
A weighted square proves the shift comparison directly on the closed disk.
-/

namespace Grinshpan.Linear
open PowerSeries Flow Flow.Radial Flow.Generating
noncomputable section

variable {f : Series} {G : ℕ → ℝ → Series} {d : ℕ → ℝ → ℂ} {r : ℂ}

/-- The direct coefficients after rotation and division by the Koebe values. -/
def part (f : Series) (r : ℂ) (j : ℕ) := r^(j-1) * coeff j f / (j:ℂ)

def loss (v : ℂ) := 1-v.re

theorem part_norm (hf : Major f koebe) (hr : ‖r‖ = 1) (j : ℕ) :
    ‖part f r j‖ ≤ 1 := by
  by_cases hj : 0 < j
  · rw [part,norm_div,norm_mul,norm_pow,hr,one_pow,one_mul,Complex.norm_natCast,
      div_le_one (by positivity)]
    exact direct_bound hf _
  obtain rfl : j = 0 := by omega
  simp [part]

theorem third_loss (h : Approximates G d f) (hr : ‖r‖ = 1)
    (he : r*coeff 2 f = (‖coeff 2 f‖:ℂ)) :
    loss (part f r 3) ≤ 4/3 * (2-‖coeff 2 f‖) := by
  have hb : (r^2 * first f).re ≤ 1 := by
    apply (Complex.re_le_norm _).trans
    rw [norm_mul,norm_pow,hr,one_pow,one_mul]
    exact first_norm h
  have hh : r^2 * coeff 3 f = (‖coeff 2 f‖:ℂ)^2 - r^2 * first f := by
    rw [← he,first]
    ring
  rw [loss,part,show (3:ℕ)-1 = 2 by decide,hh]
  generalize r^2 * first f = b at hb ⊢
  rw [Complex.div_natCast_re,Complex.sub_re,← Complex.ofReal_pow,Complex.ofReal_re]
  norm_num
  nlinarith only [hb,sq_nonneg (2-‖coeff 2 f‖)]

theorem fourth_deficit (h : Approximates G d f) (hf : Major f koebe) (hr : ‖r‖ = 1)
    (he : r*coeff 2 f = (‖coeff 2 f‖:ℂ)) :
    4-(r^3*coeff 4 f).re ≤ 11*(2-‖coeff 2 f‖) := by
  by_cases hl : 1 ≤ ‖coeff 2 f‖
  · have ha : ‖coeff 2 f‖ ≤ 2 := by simpa using direct_bound hf 2
    have hb : (r^2 * first f).re ≤ 1 := by
      apply (Complex.re_le_norm _).trans
      rw [norm_mul,norm_pow,hr,one_pow,one_mul]
      exact first_norm h
    have hc := (real_bounds h hr).2
    rw [he,Complex.ofReal_re] at hc
    have hh : r^3 * coeff 4 f = (‖coeff 2 f‖:ℂ)^3 -
        2*(‖coeff 2 f‖:ℂ)*(r^2*first f) - r^3*secondTerm f := by
      rw [← he,secondTerm]
      ring
    rw [hh]
    generalize r^2*first f = b at hb hc ⊢
    generalize r^3*secondTerm f = c at hc ⊢
    rw [Complex.sub_re,Complex.sub_re,← Complex.ofReal_pow,Complex.ofReal_re]
    norm_num [Complex.mul_re,Complex.mul_im]
    have hp : ‖coeff 2 f‖^2+2*‖coeff 2 f‖+2 ≤ 10 := by nlinarith [norm_nonneg (coeff 2 f)]
    linarith only [hc,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hb),
      mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr ha)]
  have hp := (abs_le.mp (Complex.abs_re_le_norm (r^3*coeff 4 f))).1
  rw [norm_mul,norm_pow,hr,one_pow,one_mul] at hp
  have ha : ‖coeff 4 f‖ ≤ 4 := by simpa using direct_bound hf 4
  linarith only [hp,hl,ha]

theorem fourth_loss (h : Approximates G d f) (hf : Major f koebe) (hr : ‖r‖ = 1)
    (he : r*coeff 2 f = (‖coeff 2 f‖:ℂ)) :
    loss (part f r 4) ≤ 9/2 * (2-‖coeff 2 f‖) := by
  have hh := fourth_deficit h hf hr he
  have ha : ‖coeff 2 f‖ ≤ 2 := by simpa using direct_bound hf 2
  rw [loss,part,show (4:ℕ)-1 = 3 by decide]
  generalize r^3 * coeff 4 f = z at hh ⊢
  rw [Complex.div_natCast_re]
  norm_num
  linarith only [hh,ha]

private theorem near_one {v : ℂ} (hv : ‖v‖ ≤ 1) :
    ‖1-v‖^2 ≤ 2*loss v := by
  have hs := pow_le_pow_left₀ (norm_nonneg _) hv 2
  simp only [loss,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im] at hs ⊢
  linarith only [hs]

/-- The comparison rule in the quadratic and linear splitting arguments. -/
theorem shift_loss {v w : ℂ} (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) {L : ℝ} (hl : 1 < L) :
    loss v ≤ L*loss (v*w) + L/(L-1)*loss w := by
  have he : loss (v*w) = loss v + loss w - ((1-v)*(1-w)).re := by
    simp only [loss,Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
    ring
  have hb := Complex.re_le_norm ((1-v)*(1-w))
  rw [norm_mul] at hb
  have h₀ : 0 < L - 1 := sub_pos.mpr hl
  have h₁ : 0 < L := by linarith
  rw [he]
  apply le_of_mul_le_mul_right _ h₀
  rw [add_mul,mul_right_comm (L/(L-1)),div_mul_cancel₀ _ h₀.ne']
  linarith only [sq_nonneg ((L-1)*‖1-v‖-L*‖1-w‖),
    mul_le_mul_of_nonneg_left (near_one hv) (sq_nonneg (L-1)),
    mul_le_mul_of_nonneg_left (near_one hw) (sq_nonneg L),
    mul_le_mul_of_nonneg_left hb (mul_nonneg h₁.le h₀.le)]

end
end Grinshpan.Linear
