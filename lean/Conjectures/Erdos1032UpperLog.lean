import Conjectures.Erdos1032UpperDefs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace Erdos1032.Upper
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {n d k : ℕ} {G : SimpleGraph (Fin n)}

variable {I J K : Finset (ID n)} {f : ID n → Paint n}
    {S A : Finset (Fin n)} {p : Paint n} {x y : Fin n}
    {D : Finset (ID n) → Prop}


open Real

theorem log_degree {e : ℕ} (pn : 0 < n) (pd : 0 < d) (le : d ≤ n)
    (price : d ≤ 30*9^e) (cost : e*d ≤ 9*n) :
    (d:ℝ)*log n ≤ 112*n := by
  have n0 : 0 < (n:ℝ) := by exact_mod_cast pn
  have d0 : 0 < (d:ℝ) := by exact_mod_cast pd
  have l : (d:ℝ) ≤ n := by exact_mod_cast le
  have a : (e:ℝ)*d ≤ 9*n := by exact_mod_cast cost
  have upper : (d:ℝ) ≤ 30*9^e := by exact_mod_cast price
  have ex := log_le_log d0 upper
  rw [log_mul (by norm_num) (by positivity),log_pow] at ex
  have first : log d ≤ 30+(e:ℝ)*9 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 30)
    have g := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 9)
    have nine : log 9 ≤ 9 := by linarith
    linarith [mul_le_mul_of_nonneg_left nine (Nat.cast_nonneg (α:=ℝ) e)]
  have second : (d:ℝ)*log ((n:ℝ)/d) ≤ n := by
    rw [mul_comm,← le_div_iff₀ d0]
    have := log_le_sub_one_of_pos (div_pos n0 d0)
    linarith
  rw [log_div n0.ne' d0.ne'] at second
  linarith [mul_le_mul_of_nonneg_left first d0.le]

theorem log_bound (pn : 0 < n) (le : d ≤ n)
    (price : 2 ≤ d → d ≤ 30*9^(3*n/(d/2))) :
    (d:ℝ)*log n ≤ 112*n := by
  by_cases hd : 2 ≤ d
  · apply log_degree pn (by omega) le (price hd)
    let e := 3*n/(d/2)
    have h := Nat.div_mul_le_self (3*n) (d/2)
    have a := Nat.mul_le_mul_left e (show d ≤ 3*(d/2) by omega)
    rw [mul_left_comm] at a
    change e*d ≤ 9*n
    change e*(d/2) ≤ 3*n at h
    omega
  have n0 : 0 < (n:ℝ) := by exact_mod_cast pn
  have a : (d:ℝ) ≤ 1 := by exact_mod_cast (show d ≤ 1 by omega)
  have b : log n ≤ n := by linarith [log_le_sub_one_of_pos n0]
  exact (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg d)).trans
    (mul_le_mul_of_nonneg_right (by linarith) n0.le)
end
end Erdos1032.Upper
