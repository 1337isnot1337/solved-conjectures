import Conjectures.MooreLimitMain
import Conjectures.MooreApproxResult

/-! Root localization for the parity version of the walk polynomial.
Without the penultimate term the unperturbed roots are exact centers. -/

namespace MooreGap.Even
open Filter Real Topology Roots
noncomputable section

variable {k : ℕ} {t a r : ℝ}

theorem located (hk : 0 < k) (pos : 0 < t) (h : |P (t^2) k a| ≤ r) :
    |a - t * alpha (slot hk (a/t))| ≤ r/t^(k-1) := by
  let i := slot hk (a/t)
  have m := (slot_bound hk (a/t)).1
  have s := delta k (alpha i) (a/t)
  rw [root,zero_sub] at s
  have le : |a/t - alpha i| ≤ |p k (a/t)| := by
    rw [abs_sub_comm,← abs_neg (p k (a/t)),s,abs_mul]
    exact le_mul_of_one_le_right (abs_nonneg _) m
  have eq := scale t (a/t) k
  rw [mul_div_cancel₀ _ pos.ne'] at eq
  rw [eq,abs_mul,abs_of_pos (pow_pos pos _)] at h
  rw [show a-t*alpha i = t*(a/t-alpha i) by rw [mul_sub,mul_div_cancel₀ _ pos.ne'],
    abs_mul,abs_of_pos pos,le_div_iff₀ (by positivity)]
  calc
    _ = (t^(k-1)*t)*|a/t-alpha i| := by ring
    _ ≤ r := by
      rw [← pow_succ,Nat.sub_add_cancel hk]
      exact (mul_le_mul_of_nonneg_left le (by positivity)).trans h

theorem squared {i : Fin k} (ht : 1 ≤ t)
    (near : |a-t*alpha i| ≤ r/t^(k-1)) (small : |a-t*alpha i| ≤ 2) :
    t^2 * |a^2 - t^2 * alpha i ^ 2| ≤ t^2 * (r/t^(k-1) * (6*t)) := by
  have p := zero_lt_one.trans_le ht
  have b : |a+t*alpha i| ≤ 6*t := by
    have u : |t*alpha i| ≤ t*2 := by
      rw [abs_mul,abs_of_pos p]
      exact mul_le_mul_of_nonneg_left (abs_alpha i) p.le
    have v := abs_le.mp u
    have w := abs_le.mp small
    rw [abs_le]
    constructor <;> linarith
  rw [← mul_pow, sq_sub_sq,mul_comm (a+_),abs_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul near b (abs_nonneg _) ((abs_nonneg _).trans near))
    (sq_nonneg _)

end
end MooreGap.Even
