import Conjectures.CompoundTraceRounding

namespace CompoundTrace
open Finset
noncomputable section

variable {n b t N : ℕ} {s y r : ℝ}

/-- Rational bisection with a fixed iteration count and rational power
comparisons. Keep the upper endpoint. -/
def bisect (t : ℕ) (w : ℚ) : ℕ → ℚ → ℚ → ℚ
  | 0, _, u => u
  | m+1, l, u =>
    let a := (l+u)/2
    if w ≤ a^t then bisect t w m l a else bisect t w m a u

theorem bisect_bounds {w : ℚ} {x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) (he : x ^ t = (w:ℝ))
    (m : ℕ) (l u : ℚ) (h0 : 0 ≤ l) (hl : (l:ℝ) ≤ x) (hu : x ≤ u) :
    x ≤ (bisect t w m l u : ℝ) ∧ (bisect t w m l u : ℝ) ≤ x + ((u:ℝ) - l) / 2 ^ m := by
  induction m generalizing l u with
  | zero =>
    rw [bisect,pow_zero,div_one]
    exact ⟨hu,by linarith⟩
  | succ m ih =>
    let a := (l+u)/2
    have ha : (a:ℝ) = ((l:ℝ)+u)/2 := by simp [a]
    have h0' : (0:ℝ) ≤ (l:ℝ) := by exact_mod_cast h0
    have hp : (0:ℝ) ≤ a := by linarith
    rw [bisect]
    by_cases hm : w ≤ a^t
    · rw [ite_eq_left hm]
      have hd : x ≤ (a:ℝ) := by
        apply (pow_le_pow_iff_left₀ hx hp ht.ne').mp
        rw [he]
        exact_mod_cast hm
      have h := ih l a h0 hl hd
      rw [show ((a:ℝ)-l)/2^m = ((u:ℝ)-l)/2^(m+1) by rw [ha,pow_succ]; ring] at h
      exact h
    rw [ite_eq_right hm]
    have hd : (a:ℝ) ≤ x := by
      apply (pow_le_pow_iff_left₀ hp hx ht.ne').mp
      rw [he]
      exact_mod_cast le_of_not_ge hm
    have h := ih a u (by exact_mod_cast hp) hd hu
    rw [show ((u:ℝ)-a)/2^m = ((u:ℝ)-l)/2^(m+1) by rw [ha,pow_succ]; ring] at h
    exact h

end
end CompoundTrace
