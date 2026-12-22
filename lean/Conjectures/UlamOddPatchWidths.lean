import Conjectures.UlamOddPolylog

namespace Ulam.Odd.Low
open Real
noncomputable section

variable {n d : ℕ} {t : ℝ} (s : Window d n t)
include s

theorem Window.light : (((arity d * petals d n)^d:ℕ):ℝ) ≤ (log n)^(budget d) := by
  rw [Nat.cast_pow,Nat.cast_mul]
  refine (pow_le_pow_left₀ (by positivity) s.rate d).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ s.ge (by unfold budget; nlinarith)

theorem Window.labels : (d:ℝ)*(((arity d * petals d n)^d:ℕ):ℝ) ≤ (log n)^(budget d) := by
  rw [Nat.cast_pow,Nat.cast_mul]
  have le : (d:ℝ) ≤ log n := by linarith only [s.dim]
  refine (mul_le_mul le (pow_le_pow_left₀ (by positivity) s.rate d) (by positivity) s.pl.le).trans ?_
  rw [← pow_mul,← pow_succ']
  exact pow_le_pow_right₀ s.ge (by unfold budget; nlinarith)

end
end Ulam.Odd.Low
