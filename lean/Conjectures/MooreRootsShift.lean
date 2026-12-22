import Conjectures.MooreRootsChoice

/-! Extracting the constant term of the cluster center without choosing
a root of the perturbed polynomial. -/

namespace MooreGap.Roots
noncomputable section

variable {k : ℕ} {t x : ℝ} {i : Fin k}

theorem Near.shift (h : Near i t x) (one : 1 ≤ t) (small : |value k t x| ≤ 1/t) :
    |t*(x-alpha i)+weight i| ≤ (1+4*8^k+2*8^(k-1))/t := by
  have pos := zero_lt_one.trans_le one
  have zz : |alpha i| ≤ 4 := (abs_alpha i).trans (by norm_num)
  have lin : |p (k-1) (alpha i) - p (k-1) x| ≤ 8^(k-1)*(2/t) := by
    rw [abs_sub_comm]
    exact (p_close (h.bound one) zz _).trans
      (mul_le_mul_of_nonneg_left (h.diff pos) (by positivity))
  have slopeErr : |slope k (alpha i) (alpha i) - slope k (alpha i) x| ≤ 8^k*(2/t) := by
    rw [abs_sub_comm]
    have le := slope_close zz (h.bound one) zz k
    rw [sub_self,abs_zero,zero_add] at le
    exact le.trans (mul_le_mul_of_nonneg_left (h.diff pos) (by positivity))
  let d := t*(x-alpha i)
  let Q := slope k (alpha i) (alpha i)
  let R := Q - slope k (alpha i) x
  have eq : (d+weight i)*Q = value k t x + d*R + (p (k-1) (alpha i) - p (k-1) x) := by
    rw [first_order i,← derivative_weight i]
    unfold d R Q
    ring
  have err : |d*R| ≤ 2*(8^k*(2/t)) := by
    rw [abs_mul]
    exact mul_le_mul (show |d| ≤ 2 from h) slopeErr (abs_nonneg _) (by norm_num)
  calc
    |d+weight i| ≤ |(d+weight i)*Q| := by
      rw [abs_mul]
      exact le_mul_of_one_le_right (abs_nonneg _) (simple_bound i)
    _ ≤ 1/t + 2*(8^k*(2/t)) + 8^(k-1)*(2/t) := by
      rw [eq]
      exact (abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add small err)) lin)
    _ = _ := by ring

end
end MooreGap.Roots
