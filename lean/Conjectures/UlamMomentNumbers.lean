import Conjectures.UlamMomentRegime
import Conjectures.UlamManyPower
import Conjectures.UlamManyProfile

namespace Ulam.Moment
open Finset Function Real Filter Ulam.Many
open scoped Classical
noncomputable section

variable {n m r k K : ℕ} {A : Link n} {R : Fin K → Fin n → Link n}

theorem exponents (hk : 4 ≤ k) :
    0 < a k ∧ a k ≤ 1/1000 ∧ 0 < b k ∧ b k ≤ a k/100 ∧ 2*b k*k ≤ a k/2 := by
  have x : (4:ℝ) ≤ k := by exact_mod_cast hk
  have p : 0 < (k:ℝ) := by linarith
  have y : 0 < a k := by unfold a; positivity
  have z := (coefficient hk).2.2
  refine ⟨y,?_,z,?_,?_⟩
  · unfold a
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · unfold b
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  unfold b
  field_simp
  linarith

theorem B_sq (n m : ℕ) : B n m ^ 2 = (n:ℝ)^2 * p n m := by
  unfold B p
  rw [mul_pow,sq_sqrt (by positivity)]

theorem B_eq (hn : 0 < n) (m : ℕ) : (n:ℝ)*B n m^2 = m := by
  rw [B_sq,p]
  field_simp

theorem coarse (hk : 4 ≤ k) (hn : 1 < (n:ℝ)) (low : (n:ℝ)^(-lam k-b k) ≤ p n m) :
    (n:ℝ)^(1/4:ℝ) ≤ B n m ∧ (n:ℝ)^(1/4:ℝ) ≤ s m := by
  have hp : 0 < (n:ℝ) := by linarith
  have x : 0 < n := Nat.cast_pos.mp hp
  obtain ⟨_,a',_,b',_⟩ := exponents hk
  have y : (n:ℝ)^(1/4:ℝ) ≤ B n m := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by unfold B p; positivity) (by decide : 2 ≠ 0)).mp
    rw [B_sq,← rpow_mul_natCast hp.le]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left low (sq_nonneg _))
    rw [← rpow_natCast (n:ℝ) 2,← rpow_add hp]
    apply rpow_le_rpow_of_exponent_le hn.le
    push_cast
    linarith [(coefficient hk).2.1]
  refine ⟨y,?_⟩
  apply (pow_le_pow_iff_left₀ (by positivity) (by unfold s; positivity) (by decide : 3 ≠ 0)).mp
  rw [cube,← B_eq x m]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) y 2) hp.le)
  rw [pow_succ _ 2, mul_comm (n:ℝ)]
  exact mul_le_mul_of_nonneg_left
    (rpow_le_self_of_one_le hn.le (by norm_num)) (by positivity)

end
end Ulam.Moment
