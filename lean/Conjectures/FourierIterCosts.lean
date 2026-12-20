import Conjectures.FourierCircuitBasic

namespace FourierDim.Iter
open Real

/-- A possible answer retaining at least ℓ²/s coefficients is large
enough to apply the projection theorem, and the resulting rate controls
the cost as a function of the original class count. -/
theorem rate {s l k N : ℕ} (hs : 0 < s)
    (above : ((N:ℝ)+1)*sqrt s < l) (retained : l^2 ≤ s*k) :
    N ≤ k ∧ ((l:ℝ)/sqrt s)^(1.0005:ℝ) ≤ (k:ℝ)^(0.50025:ℝ) := by
  have hp : 0 < sqrt s := by positivity
  have size : ((l:ℝ)/sqrt s)^2 ≤ k := by
    rw [div_pow,sq_sqrt (by positivity)]
    apply (div_le_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact_mod_cast retained
  constructor
  · have high : (N:ℝ) + 1 < (l:ℝ)/sqrt s := (lt_div_iff₀ hp).mpr above
    have l1 : (1:ℝ) ≤ (l:ℝ)/sqrt s := by linarith [(Nat.cast_nonneg (α:=ℝ) N)]
    exact Nat.cast_le.mp (le_trans (by nlinarith : (N:ℝ) ≤ ((l:ℝ)/sqrt s)^2) size)
  · rw [show (1.0005:ℝ) = (↑(2:ℕ):ℝ) * 0.50025 by norm_num,
      rpow_mul (by positivity),rpow_natCast]
    exact rpow_le_rpow (sq_nonneg _) size (by norm_num)

end FourierDim.Iter
