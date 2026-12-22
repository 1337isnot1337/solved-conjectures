import Conjectures.UlamLowFactors

namespace Ulam.Low
open Finset Function Real Filter Ulam.Many UnavoidablePartite UnavoidableBranching
open scoped Classical
noncomputable section

variable {n m k : ℕ} {i j : Fin k} {S : Fin k → Side n}

variable (g : Good k n m)
include g

theorem cost_two (raw : Raw m i S) (j : Fin k) :
    (n:ℝ)^(2*(k-1))/(S j).card * (∏ t ∈ univ.erase j, pairCost n m i t) ≤
      200*200^(k-1)/(s m*log n) := by
  have pn := g.pn
  have pp := g.pp
  have ps := g.ps
  have pl := g.pl
  have pm := g.pm
  have big : (m:ℝ) ≤ 200*(S j).card := by exact_mod_cast raw.size j
  have pos : (0:ℝ) < (S j).card := by
    have y := raw.size j
    exact_mod_cast (show 0 < (S j).card by omega)
  have first : (n:ℝ)^(2*(k-1))/(S j).card ≤ 200*(n:ℝ)^(2*(k-1))/m := by
    rw [div_le_div_iff₀ pos (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left big (show 0 ≤ (n:ℝ)^(2*(k-1)) by positivity)]
  calc
    _ ≤ 200*(n:ℝ)^(2*(k-1))/m*((200*(n:ℝ)/m)^(k-1)*(n:ℝ)^(-a k)) :=
      mul_le_mul first (pair_product g i j)
        (prod_nonneg fun _ _ => by unfold pairCost; split <;> positivity) (by positivity)
    _ = 200*200^(k-1)*(n:ℝ)^(-a k)/(m*(p n m)^(k-1)) := by
      unfold p
      rw [pow_mul,div_pow,div_pow,mul_pow,pow_succ _ 2,mul_pow]
      field_simp
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have z := g.two
      unfold μ at z
      rw [← cube m]
      linarith only [mul_le_mul_of_nonneg_left z
        (show 0 ≤ (200:ℝ)*200^(k-1)*s m by positivity)]

end
end Ulam.Low
