import Conjectures.Asides.Xkcd2529Rational

/-! # Rational generating functions for the perfect-line event -/

namespace MarbleWalk.Perfect
open PowerSeries Sweep
noncomputable section

def G (N : ℕ) : PowerSeries ℤ := PowerSeries.mk fun n => (H N (n+2) : ℤ)
theorem G_coeff (N n : ℕ) : coeff n (G N) = H N (n+2) := coeff_mk n _

private theorem add_three :
    G 3 = PowerSeries.C 2 * directional A3.rep + PowerSeries.C 4 * directional B3.rep := by
  apply PowerSeries.ext
  intro n
  rw [G_coeff,map_add,coeff_C_mul,coeff_C_mul,directional_at,directional_at,three]
  push_cast
  rfl

private theorem add_four :
    G 4 = PowerSeries.C 2 * directional C4.rep + PowerSeries.C 2 * directional D4.rep +
      PowerSeries.C 4 * directional E4.rep := by
  apply PowerSeries.ext
  intro n
  rw [G_coeff,map_add,map_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,directional_at,directional_at,
    directional_at,four]
  push_cast
  rfl

/-- Denominators cleared. The coefficient of degree n counts 3(n+2)-step walks. -/
theorem series_three :
    (poly A3.denom * poly B3.denom) * G 3 =
      2 * poly A3.numer * poly B3.denom + 4 * poly B3.numer * poly A3.denom := by
  rw [add_three,← A3.identity,← B3.identity]
  norm_num
  ring

/-- The quadratic coefficient of G 4 counts four-in-line walks in the comic. -/
theorem series_four :
    (poly C4.denom * poly D4.denom * poly E4.denom) * G 4 =
      2 * poly C4.numer * poly D4.denom * poly E4.denom +
      2 * poly D4.numer * poly C4.denom * poly E4.denom +
      4 * poly E4.numer * poly C4.denom * poly D4.denom := by
  rw [add_four,← C4.identity,← D4.identity,← E4.identity]
  norm_num
  ring

end
end MarbleWalk.Perfect
