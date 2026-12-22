import Conjectures.CageEnergyPair

namespace MooreGap.Cage.Energy
open Finset
open scoped ComplexConjugate
noncomputable section

def mode (z x : ℝ) : ℝ := x^2/(2*z)-1

theorem lift {z x : ℝ} (hz : 0 < z) (hx : |x| ≤ 2 * Real.sqrt z) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ x = Real.sqrt z * (2*u.re) ∧ (u^2).re = mode z x := by
  have hs := Real.sqrt_pos.mpr hz
  have he : |x / Real.sqrt z| ≤ 2 := by
    rw [abs_div,abs_of_pos hs]
    exact (div_le_iff₀ hs).mpr hx
  obtain ⟨u,hu,h,e⟩ := Log.on_circle he
  refine ⟨u,hu,?_,?_⟩
  · rw [h,mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num),mul_div_cancel₀ _ hs.ne']
  · rw [e,Complex.sub_re,Complex.re_ofReal_mul,Complex.one_re,h,mode]
    congr 1
    calc
      _ = (x/Real.sqrt z)^2 / 2 := by ring
      _ = _ := by rw [div_pow,Real.sq_sqrt hz.le]; ring

theorem omitted {z r : ℝ} (hz : 1 ≤ z) (hr : 0 < r) (hr' : r < 1)
    {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    0 ≤ (Real.log z / 2 - Real.log r) + damped r u v - 2*Real.log (1-r) := by
  linarith only [Real.log_nonneg hz, Real.log_nonpos hr.le hr'.le,
    damped_lower hr hr' hu hv]

end
end MooreGap.Cage.Energy
