import Conjectures.UlamLowFactors

namespace Ulam.Low
open Finset Function Real Filter Ulam.Many UnavoidablePartite UnavoidableBranching
open scoped Classical
noncomputable section

variable {n m k : ℕ} {i j : Fin k} {S : Fin k → Side n}

variable (g : Good k n m)
include g

theorem cost_one (raw : Raw m i S) (j : Fin k) :
    2*(n:ℝ)^(k-1)*n/(S j).card * (∏ t ∈ univ.erase j, xCost n m i t) ≤
      400*800^(k-1)/(s m*log n) := by
  have pn := g.pn
  have pp := g.pp
  have ps := g.ps
  have pl := g.pl
  have pm := g.pm
  have big : (m:ℝ) ≤ 200*(S j).card := by exact_mod_cast raw.size j
  have pos : (0:ℝ) < (S j).card := by
    have y := raw.size j
    exact_mod_cast (show 0 < (S j).card by omega)
  have e : (m:ℝ) = p n m*(n:ℝ)^3 := by rw [p,div_mul_cancel₀ _ (by positivity)]
  have first : 2*(n:ℝ)^(k-1)*n/(S j).card ≤ 400*(n:ℝ)^(k-1)*n/m := by
    rw [div_le_div_iff₀ pos (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left big (show 0 ≤ (n:ℝ)^(k-1)*n by positivity)]
  calc
    _ ≤ 400*(n:ℝ)^(k-1)*n/m*((800*(n:ℝ)^b k/n)^(k-1)*(p n m)⁻¹) :=
      mul_le_mul first (x_product g i j)
        (prod_nonneg fun _ _ => by unfold xCost; split <;> positivity) (by positivity)
    _ = 400*800^(k-1)*((n:ℝ)^b k)^(k-1)/((n:ℝ)^2*(p n m)^2) := by
      rw [e,div_pow,mul_pow]
      field_simp
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left g.one (show 0 ≤ (400:ℝ)*800^(k-1) by positivity)]

end
end Ulam.Low
