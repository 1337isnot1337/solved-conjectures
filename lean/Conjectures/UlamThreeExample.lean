import Conjectures.UlamThreeBound
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Ulam
open Finset Function Filter
open scoped Classical
noncomputable section

variable {V X Y I : Type} {a n k m : ℕ}

theorem three_example :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∃ (m : ℕ) (H : Fin 3 → System (Fin n)), Inputs H m ∧ c*(n:ℝ)^2 ≤ m ∧
        ∀ F, Piece H F → (F.card:ℝ) ≤ C*Real.sqrt n := by
  refine ⟨1/144,3,by norm_num,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop 3] with n hn
  let a := Nat.sqrt (n/3)
  have ha : 1 ≤ a := Nat.le_sqrt'.mpr (by norm_num; omega)
  have lo : 3*a^2 ≤ n := by
    have h : a^2 ≤ n/3 := Nat.sqrt_le' _
    omega
  have hi : n ≤ 12*a^2 := by
    have h : n/3 < a.succ^2 := Nat.lt_succ_sqrt' _
    have u : a.succ^2 ≤ (2*a)^2 := Nat.pow_le_pow_left (by omega) 2
    rw [mul_pow] at u
    norm_num at u h
    omega
  obtain ⟨H,h,t⟩ := Examples.three_finite ha lo
  refine ⟨a^4,H,h,?_,?_⟩
  · have v : (n:ℝ) ≤ 12*(a:ℝ)^2 := by exact_mod_cast hi
    have v' := pow_le_pow_left₀ (Nat.cast_nonneg n) v 2
    rw [Nat.cast_pow]
    linarith only [v']
  · intro F hf
    have s : (a:ℝ) ≤ Real.sqrt n := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      exact_mod_cast (show a^2 ≤ n by omega)
    exact le_trans (show (F.card:ℝ) ≤ 3*a by exact_mod_cast t _ hf)
      (mul_le_mul_of_nonneg_left s (by norm_num))
end
end Ulam
