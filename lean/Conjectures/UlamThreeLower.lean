import Conjectures.UlamThreeExample
import Conjectures.UlamPotential

namespace Ulam
open Finset Function Filter
open scoped Classical
noncomputable section

variable {V X Y I : Type} {a n k m : ℕ}

theorem three_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∃ (m : ℕ) (H : Fin 3 → System (Fin n)), Inputs H m ∧ 0 < m ∧
        ∀ F, Piece H F → c * rate 3 n * F.card ≤ m := by
  obtain ⟨c,C,hc,hC,t⟩ := three_example
  refine ⟨c/C,by positivity,?_⟩
  filter_upwards [t,eventually_gt_atTop 0] with n h hn
  obtain ⟨m,H,g,b,a⟩ := h
  have h' : (0:ℝ) < n := by exact_mod_cast hn
  have pos : (0:ℝ) < m := lt_of_lt_of_le (by positivity) b
  refine ⟨m,H,g,by exact_mod_cast pos,?_⟩
  intro F hf
  have s : rate 3 n * Real.sqrt n = (n:ℝ)^2 := by
    norm_num only [rate,show (3:ℕ) ≠ 2 by omega,↓reduceIte,Real.sqrt_eq_rpow]
    rw [← Real.rpow_add h', show (3/2:ℝ)+1/2 = (2:ℕ) by norm_num, Real.rpow_natCast]
  have p : 0 ≤ rate 3 n := by norm_num [rate]; positivity
  refine (mul_le_mul_of_nonneg_left (a _ hf) (show 0 ≤ c/C * rate 3 n by positivity)).trans ?_
  rw [show c/C * rate 3 n * (C * Real.sqrt n) = c * (rate 3 n * Real.sqrt n) by
    field_simp, s]
  exact b
end
end Ulam
