import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith

/-!
# Cost of reserving vertices in the larger side of a maximum cut

At step `m`, compare the consecutive binomial coefficients by marking a
chosen vertex. The uniform weight is the lower bound on the proportion
remaining when the step index approaches `n / 14`.
-/

namespace Boyer

/-- Each of the first ⌈n/14⌉ reservations costs at most a factor of 1/w. -/
theorem omissions {n k b m : ℕ} (hk : 0 < k) (hp : 2*n ≤ 5*k) (hlt : 2*k<n)
    (hb : n ≤ 2*b) (hm : m ≤ ⌈(n:ℝ)/14⌉₊)
    {w : ℝ} (hw : w = 23*(n:ℝ)/(5*(14*(b:ℝ)-n))) :
    (b.choose k : ℝ)*w^m ≤ ((b-m).choose (k-m) : ℝ) := by
  have hn : (0 : ℝ) < n := by
    exact_mod_cast (lt_trans (Nat.mul_pos (by decide : 0 < 2) hk) hlt)
  have hnb : (n : ℝ) ≤ 2*b := by exact_mod_cast hb
  have hpk : 2*(n : ℝ) ≤ 5*k := by exact_mod_cast hp
  have den : 0 < 14*(b : ℝ) - n := by linarith
  have hw₀ : 0 ≤ w := by
    rw [hw]
    exact div_nonneg (by linarith) (by linarith)
  induction m with
  | zero => simp
  | succ m ih =>
    have hceil : (m : ℝ) < n/14 := Nat.lt_ceil.mp hm
    have hmn : 14*m < n := by exact_mod_cast (show 14*(m : ℝ) < n by linarith)
    have hmk : m < k := by omega
    have hmb : m < b := by omega
    have hratio : w * ((b-m : ℕ) : ℝ) ≤ ((k-m : ℕ) : ℝ) := by
      rw [hw, Nat.cast_sub hmb.le, Nat.cast_sub hmk.le, div_mul_eq_mul_div]
      apply (div_le_iff₀ (by linarith : 0 < 5*(14*(b:ℝ)-n))).mpr
      -- The gap is (5k - 2n)(14b - n) + (n - 14m)(5b - 2n).
      have h₁ := mul_nonneg (sub_nonneg.mpr hpk) den.le
      have h₂ := mul_nonneg (show 0 ≤ (n:ℝ)-14*m by linarith)
        (show 0 ≤ 5*(b:ℝ)-2*n by linarith)
      linarith only [h₁, h₂]
    have count := Nat.add_one_mul_choose_eq (b - (m + 1)) (k - (m + 1))
    rw [show b - (m + 1) + 1 = b - m by omega,
        show k - (m + 1) + 1 = k - m by omega] at count
    have hpos : (0 : ℝ) < (b - m : ℕ) := by
      exact_mod_cast Nat.sub_pos_of_lt hmb
    rw [pow_succ, ← mul_assoc]
    apply le_trans (mul_le_mul_of_nonneg_right (ih (by omega)) hw₀)
    apply le_of_mul_le_mul_right _ hpos
    rw [mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg _)) ?_
    rw [mul_comm _ ((b - m : ℕ) : ℝ)]
    exact le_of_eq (by exact_mod_cast count.symm)

end Boyer
