import Conjectures.CageOddBound

/-! Uniform truncated even moment estimate, valid for both boundary conditions. -/

namespace MooreGap.Cage.Odd
open Finset Roots Real
noncomputable section

variable {s : ℕ} {b x t z : ℝ}

theorem average (hs : 0 < s) (hb : 0 ≤ b) (h1 : b ≤ 3/4) (hx : |x| ≤ 2)
    (hf : F b s x = 0) (ht : 0 ≤ t) (ht1 : t ≤ 3/4) :
    |(∑ j ∈ range s, p j x * (if Even j then t^j else 0)) -
      (1+t^2)/((1+t^2)^2-t^2*x^2)| ≤ 128*t^s := by
  have labs : |t| ≤ 3/4 := by rwa [abs_of_nonneg ht]
  have pos := series_bound hs hb h1 hx hf labs
  have neg := series_bound hs hb h1 hx hf (t:=-t) (by rwa [abs_neg])
  rw [abs_neg] at neg
  rw [abs_of_nonneg ht] at pos neg
  rw [even_series,← even_limit hx labs]
  obtain ⟨p₁,p₂⟩ := abs_le.mp pos
  obtain ⟨n₁,n₂⟩ := abs_le.mp neg
  exact abs_le.mpr (by constructor <;> linarith only [p₁,p₂,n₁,n₂])

theorem average_z (hs : 0 < s) (hb : 0 ≤ b) (h1 : b ≤ 3/4) (hx : |x| ≤ 2)
    (hf : F b s x = 0) (hz : 2 ≤ z) :
    |(∑ j ∈ range s, p j x * (if Even j then ((√z)⁻¹)^j else 0)) -
      z*(z+1)/((z+1)^2-z*x^2)| ≤ 128*((√z)⁻¹)^s := by
  have zp : 0 < z := by linarith
  have up : (√z)⁻¹ ≤ 3/4 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith [sq_sqrt zp.le,sqrt_nonneg z]
  have eq : (1+((√z)⁻¹)^2)/((1+((√z)⁻¹)^2)^2-((√z)⁻¹)^2*x^2) =
      z*(z+1)/((z+1)^2-z*x^2) := by
    rw [inv_pow,sq_sqrt zp.le]
    have den : (1+z⁻¹)^2-z⁻¹*x^2 = ((z+1)^2-z*x^2)/z^2 := by
      rw [eq_div_iff (pow_ne_zero _ zp.ne')]
      calc
        _ = ((1+z⁻¹)*z)^2 - (z⁻¹*z)*z*x^2 := by ring
        _ = _ := by rw [add_mul,inv_mul_cancel₀ zp.ne']; ring
    have num : 1+z⁻¹ = z*(z+1)/z^2 := by
      rw [eq_div_iff (pow_ne_zero _ zp.ne'),sq,mul_comm z (z+1),← mul_assoc,
        add_mul,one_mul,inv_mul_cancel₀ zp.ne']
    rw [den,num,div_div_div_cancel_right₀ (by positivity)]
  rw [← eq]
  exact average hs hb h1 hx hf (by positivity) up

end
end MooreGap.Cage.Odd
