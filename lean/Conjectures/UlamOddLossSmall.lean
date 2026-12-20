import Conjectures.UlamOddLossScale
import Conjectures.UlamOddRate

namespace Ulam.Odd.Low
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {d n m : ℕ} {A B : System (Fin n)} {W C : Finset (Fin n)} {t : ℝ}

theorem rules_below (h : Limits d n t) (ht : t = scale d n m)
    (left : m ≤ 2*(Duo.avoid A W).card) :
    rules (arity d) * n^d * (arity d * petals d n)^(d+1) < (Duo.avoid A W).card := by
  have hl := h.pl
  have pn : (0:ℝ) < n := by exact_mod_cast h.pos
  have x : 1 ≤ (rules (arity d):ℝ) := by exact_mod_cast (show 1 ≤ rules (arity d) from rules_pos _)
  have y : 1 ≤ 2*(rules (arity d):ℝ) := by linarith
  have s : 2*(rules (arity d):ℝ)*(arity d*(petals d n:ℝ)) < t := by
    refine lt_of_le_of_lt ?_ h.growth
    calc
      _ ≤ 2*(rules (arity d):ℝ)*(arity d*(2*(log n)^(2*d+8))) := by
          gcongr
          exact h.petals_le
      _ = (4*(rules (arity d):ℝ)*arity d)*(log n)^(2*d+8) := by ring
      _ ≤ log n*(log n)^(2*d+8) := mul_le_mul_of_nonneg_right h.size (by positivity)
      _ = _ := by ring
  have val : (n:ℝ)^d * t^(d+1) = m := ht ▸ scale_pow h.pos d m
  have b : 2*(rules (arity d):ℝ)*(n:ℝ)^d*(arity d*(petals d n:ℝ))^(d+1) < m := calc
    _ = (n:ℝ)^d * (2*(rules (arity d):ℝ)*(arity d*(petals d n:ℝ))^(d+1)) := by ring
    _ ≤ (n:ℝ)^d * ((2*(rules (arity d):ℝ))^(d+1)*(arity d*(petals d n:ℝ))^(d+1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (le_self_pow₀ y (by omega)) (by positivity)) (by positivity)
    _ < (n:ℝ)^d * t^(d+1) := by
      rw [← mul_pow]
      exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ s (by positivity) (by omega)) (by positivity)
    _ = _ := val
  have q : 2 * (rules (arity d)*n^d*(arity d*petals d n)^(d+1)) < m := by
    rw [← mul_assoc,← mul_assoc]
    exact_mod_cast b
  omega

end
end Ulam.Odd.Low
