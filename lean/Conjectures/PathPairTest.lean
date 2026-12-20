import Conjectures.PathPairMinimum

/-! Even test orders for the inverse question. Choosing a power of k
makes the logarithmic rounding loss explicit. -/

namespace PathPair
open Finset Filter SimpleGraph
open scoped Classical
noncomputable section

open Real

def test (ε : ℝ) (k : ℕ) := 2*k^⌊(1-ε)*(k:ℝ)⌋₊

theorem test_even (ε : ℝ) (k : ℕ) : Even (test ε k) := even_two_mul _

theorem test_size {ε : ℝ} (pe : 0 < ε) (small : ε ≤ 1/4) :
    ∀ᶠ k : ℕ in atTop,
      k < test ε k ∧ (1-2*ε)*k*log k ≤ log (test ε k) ∧
      (k:ℝ) ≤ log (test ε k) ∧ log (test ε k) ≤ (1-ε/2)*k*log k := by
  filter_upwards [log_large 2,eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/ε)))]
    with k big pk wide
  have ek : 1 ≤ ε*k := (div_le_iff₀' pe).mp wide
  let m := ⌊(1-ε)*(k:ℝ)⌋₊
  have eq : log (test ε k) = log 2 + m*log k := by
    unfold test
    push_cast
    rw [log_mul (by norm_num) (by positivity),log_pow]
  have lo : (1-2*ε)*k ≤ (m:ℝ) := by
    unfold m
    linarith only [ek,Nat.sub_one_lt_floor ((1-ε)*(k:ℝ))]
  have hi : (m:ℝ) ≤ (1-ε)*k :=
    Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg _))
  have lk : 0 < log k := by linarith
  have lower : (1-2*ε)*k*log k ≤ log (test ε k) := by
    rw [eq]
    exact le_add_of_nonneg_of_le (log_nonneg (by norm_num)) (mul_le_mul_of_nonneg_right lo lk.le)
  have base : (k:ℝ) ≤ log (test ε k) := by
    refine le_trans ?_ lower
    have le := mul_le_mul (by linarith : (1:ℝ)/2 ≤ 1-2*ε) big (by norm_num) (by linarith)
    linarith only [mul_le_mul_of_nonneg_left le (Nat.cast_nonneg k)]
  have pos : 0 < test ε k := by unfold test; positivity
  have large : (k:ℝ) < test ε k := by
    linarith only [base,log_le_sub_one_of_pos (show (0:ℝ) < test ε k by positivity)]
  refine ⟨by exact_mod_cast large,lower,base,?_⟩
  rw [eq]
  have gap := mul_le_mul ek big (by norm_num) (by linarith)
  linarith only [gap,mul_le_mul_of_nonneg_right hi lk.le,log_le_sub_one_of_pos
    (show (0:ℝ) < 2 by norm_num)]

end
end PathPair
