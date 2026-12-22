import Conjectures.CompoundTraceExponents
import Conjectures.CompoundTraceApproximate

namespace CompoundTrace
open Finset
noncomputable section

open scoped Classical

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {R C S T : Finset I} {M N : Finset (I × I)} {i j k l : I}
  {E F : I → I → ℝ} {r c u v : I → ℝ}

variable [Fintype I] [Fintype J] [Fintype K]
  {a b : J ↪ I}

variable {k m : Degree I} {b : ℕ}

variable {t : ℕ}

def Accurate (E : I → I → ℝ) (t : ℕ) (s z : ℝ) :=
  3/4 * grand (stretch E s) t ≤ z ∧ z ≤ 5/4 * grand (stretch E s) t

def score (k t : ℕ) (s z : ℝ) := z / (s ^ k) ^ t

variable {s z : ℝ}

theorem score_lower (hE : Positive E) (ht : 0 < t) (hk : 0 < k.val) (hs : 0 < s)
    (hz : Accurate E t s z) :
    rho E k ^ t ≤ 2 ^ (4*Fintype.card I) * score k.val t s z := by
  let n := Fintype.card I
  have hn : 1 ≤ n := hk.trans_le (Nat.le_of_lt_succ k.isLt)
  have h := hE.stretch hs
  have hu : grand (stretch E s) t ≤ 2*z := by linarith [hz.1,grand_nn h t]
  have hnz : 0 ≤ z := by linarith [hz.1,grand_nn h t]
  rw [score,← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm,← mul_pow]
  calc
    _ ≤ peak (stretch E s) ^ t := pow_le_pow_left₀
      (mul_nonneg (pow_pos hs _).le (rho_nn _ _)) (peak_lower E k hs) _
    _ ≤ 2 ^ n * grand (stretch E s) t := (two_sided h ht).1
    _ ≤ 2 ^ n * (2*z) := mul_le_mul_of_nonneg_left hu (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc,← pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
        (show n+1 ≤ 4*n by omega)) hnz

theorem score_upper (hE : Positive E) (ht : 0 < t) (hk : 0 < k.val) (hs : 0 < s)
    (h : peak (stretch E s) ≤ ratio t ^ Fintype.card I * (s ^ k.val * rho E k))
    (hz : Accurate E t s z) :
    score k.val t s z ≤ 2 ^ (4*Fintype.card I) * rho E k ^ t := by
  let n := Fintype.card I
  have hn : 0 < n := hk.trans_le (Nat.le_of_lt_succ k.isLt)
  have he := hE.stretch hs
  have hr : 0 ≤ peak (stretch E s) := by rw [peak_eq]; exact radius_nn _
  rw [score,div_le_iff₀ (by positivity)]
  calc
    z ≤ 2 * grand (stretch E s) t := by linarith [hz.2,grand_nn he t]
    _ ≤ 2 * (2 ^ n * peak (stretch E s) ^ t) :=
      mul_le_mul_of_nonneg_left (two_sided he ht).2 (by norm_num)
    _ ≤ 2 * (2 ^ n * (ratio t ^ n * (s ^ k.val * rho E k))^t) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr h _) (by positivity)) (by norm_num)
    _ = 2 * 2 ^ n * (ratio t ^ n)^t * (rho E k ^ t * (s ^ k.val)^t) := by
      rw [mul_pow,mul_pow]
      ring
    _ ≤ _ := by
      rw [mul_assoc ((2:ℝ)^(4*Fintype.card I))]
      exact mul_le_mul_of_nonneg_right (budget_error hn ht)
        (mul_nonneg (pow_nonneg (rho_nn E k) t) (by positivity))

end
end CompoundTrace
