import Conjectures.UlamManyExample

namespace Ulam
open Finset Function Filter
open scoped Classical
noncomputable section

variable {V X Y I : Type} {a n k m : ℕ}

open Real Examples

theorem many_lower (hk : 4 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∃ (m : ℕ) (H : Fin k → System (Fin n)), Inputs H m ∧ 0 < m ∧
        ∀ F, Piece H F → c * rate k n * F.card ≤ m := by
  obtain _ | k := k
  · omega
  have f : 0 < factor k := by unfold factor; positivity
  refine ⟨(4*(factor k+1))⁻¹,by positivity,?_⟩
  have t : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [many_example (show 3 ≤ k by omega),t.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 1] with n h hl hn
  obtain ⟨a,H,ok,ha,r,hF⟩ := h
  refine ⟨a^3,H,ok,by positivity,?_⟩
  intro F hf
  have l := many_rate (show (1:ℝ) < n by exact_mod_cast hn) (show 3 ≤ k by omega)
  have ar : (1:ℝ) ≤ a := by exact_mod_cast ha
  have pr : 0 ≤ rate (k+1) n := by
    exact nonneg_of_mul_nonneg_left (l.trans_ge (sq_nonneg _)) (by linarith : 0 < log n)
  have p : 0 ≤ threshold k n := by
    have : 0 < log n := by linarith
    unfold threshold
    positivity
  have u : (F.card:ℝ) ≤ (factor k + 1) * a * log n :=
    by linarith only [hF F hf, one_le_mul_of_one_le_of_one_le ar hl]
  rw [mul_assoc,inv_mul_le_iff₀ (by positivity),Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_left u pr).trans ?_
  have z := (l.le.trans (pow_le_pow_left₀ p r 2))
  linarith only [mul_le_mul_of_nonneg_left z (show 0 ≤ (factor k+1)*a by positivity)]
end
end Ulam
