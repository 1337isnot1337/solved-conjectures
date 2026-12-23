import Conjectures.DukesRevstackAllOrders.Endpoint
import Conjectures.DukesRevstackNormalization

/-! `RemainderDominated n` for every `n ≥ 128`: the two regimes cover `t ≥ 0`,
the reflection covers `t < 0`, and `x = -e^(-t)` covers every negative `x`. -/

open Polynomial

namespace DukesRevstackAllOrders

open DukesRevstack RossiPermutohedron

/-- The estimate at every nonnegative zero of `F_n`. -/
theorem dominated_nonneg {n : ℕ} (hn : 128 ≤ n) {t : ℝ} (h0 : 0 ≤ t)
    (hF : S n t + S (leftSize n) t * S (rightSize n) t = 0) :
    |S (leftSize n) t * S (rightSize n + 1) t| <
      |S (n + 1) t + S (leftSize n + 1) t * S (rightSize n) t +
        S (leftSize n) t * S (rightSize n + 1) t| := by
  have hnr : (128 : ℝ) ≤ n := by exact_mod_cast hn
  rcases le_total (9 * (n : ℝ)) (t ^ 2) with h | h
  · have ht : 0 < t := by
      rcases h0.eq_or_lt with rfl | h1
      · norm_num at h; linarith
      · exact h1
    exact endpoint_dominated hn ht h hF
  · refine bulk_dominated hn h0 ?_ hF
    rw [rad_sq]
    push_cast
    have h1 : Real.pi ^ 2 ≤ (315 / 100) ^ 2 := by
      have := Real.pi_lt_d2
      exact pow_le_pow_left₀ Real.pi_pos.le (by linarith) 2
    norm_num at h1
    linarith

/-- The estimate at every real zero of `F_n`. -/
theorem dominated_real {n : ℕ} (hn : 128 ≤ n) (t : ℝ)
    (hF : S n t + S (leftSize n) t * S (rightSize n) t = 0) :
    |S (leftSize n) t * S (rightSize n + 1) t| <
      |S (n + 1) t + S (leftSize n + 1) t * S (rightSize n) t +
        S (leftSize n) t * S (rightSize n + 1) t| := by
  rcases le_total 0 t with h0 | h0
  · exact dominated_nonneg hn h0 hF
  have hsz := split_size_add (show 0 < n by omega)
  obtain ⟨a, ha⟩ : ∃ a, leftSize n = a + 1 := ⟨leftSize n - 1, by unfold leftSize; omega⟩
  obtain ⟨b, hb⟩ : ∃ b, rightSize n = b + 1 := ⟨rightSize n - 1, by unfold rightSize; omega⟩
  obtain ⟨u, rfl⟩ : ∃ u, t = -u := ⟨-t, by ring⟩
  have h := dominated_nonneg hn (show 0 ≤ u by linarith)
  rw [ha, hb] at hF h ⊢
  obtain rfl : n = a + b + 2 + 1 := by omega
  simp only [S_neg] at hF ⊢
  have e1 : (-1 : ℝ) ^ (a + b + 2) * S (a + b + 2 + 1) u +
      (-1) ^ a * S (a + 1) u * ((-1) ^ b * S (b + 1) u) =
      (-1) ^ (a + b) * (S (a + b + 2 + 1) u + S (a + 1) u * S (b + 1) u) := by ring
  rw [e1] at hF
  have h2 := h ((mul_eq_zero.mp hF).resolve_left (pow_ne_zero _ (by norm_num)))
  have e2 : (-1 : ℝ) ^ a * S (a + 1) u * ((-1) ^ (b + 1) * S (b + 1 + 1) u) =
      (-1) ^ (a + b + 1) * (S (a + 1) u * S (b + 1 + 1) u) := by ring
  have e3 : (-1 : ℝ) ^ (a + b + 2 + 1) * S (a + b + 2 + 1 + 1) u +
      (-1) ^ (a + 1) * S (a + 1 + 1) u * ((-1) ^ b * S (b + 1) u) +
      (-1) ^ a * S (a + 1) u * ((-1) ^ (b + 1) * S (b + 1 + 1) u) =
      (-1) ^ (a + b + 1) * (S (a + b + 2 + 1 + 1) u + S (a + 1 + 1) u * S (b + 1) u +
        S (a + 1) u * S (b + 1 + 1) u) := by ring
  rw [e3, e2, abs_mul, abs_mul _ (S (a + b + 2 + 1 + 1) u + _ + _)]
  simpa using h2

/-- Inequality (5) of the written proof, extended by reflection to `t < 0`, in the form
`RemainderDominated n`: it holds at every negative root of the reduced polynomial. -/
theorem remainderDominated (n : ℕ) (hn : 128 ≤ n) : RemainderDominated n := by
  intro x hx hRoot
  have hxt : negativeExp (-Real.log (-x)) = x := by
    unfold negativeExp
    rw [neg_neg, Real.exp_log (by linarith), neg_neg]
  set t := -Real.log (-x)
  rw [← hxt] at hRoot ⊢
  refine norm_logisticRemainder_at_root (by omega) hRoot ?_
  have hF := logisticRevstack_zero_of_root (show 0 < n by omega) hRoot
  have hd : HasDerivAt (logisticRevstack n)
      (-S (n + 1) t + (-S (leftSize n + 1) t * S (rightSize n) t +
        S (leftSize n) t * -S (rightSize n + 1) t)) t :=
    (hasDerivAt_signedLogisticDerivative n t).add
      ((hasDerivAt_signedLogisticDerivative (leftSize n) t).mul
        (hasDerivAt_signedLogisticDerivative (rightSize n) t))
  rw [hd.deriv]
  refine (dominated_real hn t hF).trans_eq ?_
  rw [← abs_neg]
  congr 1
  ring

end DukesRevstackAllOrders
