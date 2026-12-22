import Conjectures.UlamManyAlgebra

/-! Power margins for the intermediate density, uniform over every integer edge count in the window. -/

namespace Ulam.Many
open Finset Filter
open scoped Classical
noncomputable section

open Function Real Examples
variable {k n m : ℕ} {H : Fin k → System (Fin n)}
  {A B' F : System (Fin n)} {x t z : ℝ}


theorem coefficient (hk : 4 ≤ k) : 0 < lam k ∧ lam k ≤ 6/11 ∧ 0 < b k := by
  have h : (4:ℝ) ≤ k := by exact_mod_cast hk
  have d : 0 < 3*(k:ℝ)-1 := by linarith
  have pk : 0 < (k:ℝ) := by linarith
  unfold lam b a
  exact ⟨by positivity,(div_le_div_iff₀ d (by norm_num)).mpr (by linarith),by positivity⟩

theorem pivot_formula (hk : 4 ≤ k) (hn : 1 < (n:ℝ)) :
    pivot k n/(n:ℝ)^3 = (n:ℝ)^(-lam k) * (log n)^(lam k/2) := by
  have pl := log_pos hn
  have pn : 0 < (n:ℝ) := by linarith
  have h : (4:ℝ) ≤ k := by exact_mod_cast hk
  have d : 0 < 3*(k:ℝ)-1 := by linarith
  have l : 1 ≤ k := by omega
  have d' : 0 < 3*((k:ℝ)-1)+2 := by linarith
  rw [pivot,threshold,← rpow_mul_natCast (by positivity),
    mul_rpow (by positivity) pl.le,← rpow_natCast_mul pn.le,
    mul_div_right_comm,← rpow_natCast (n:ℝ) 3,← rpow_sub pn]
  push_cast [Nat.cast_sub l]
  have e : 1/(3*((k:ℝ)-1)+2)*3 = lam k/2 := by
    unfold lam
    field_simp
    ring
  rw [e]
  congr 2
  unfold lam
  field_simp
  ring

theorem window_power (hk : 4 ≤ k) :
    ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ}, Window k n m →
      (n:ℝ)^(-lam k - b k) ≤ p n m ∧ p n m ≤ (n:ℝ)^(-lam k + b k) := by
  obtain ⟨lp,lu,bp⟩ := coefficient hk
  have lim : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h := (isLittleO_log_rpow_rpow_atTop (2:ℝ) bp).bound (by norm_num : (0:ℝ) < 1)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,lim.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 1] with n ln hl hn
  intro m win
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have pn : 0 < (n:ℝ) := by positivity
  have pl : 0 < log n := by linarith
  have sq : (log n)^2 ≤ (n:ℝ)^b k := by
    simpa only [rpow_two,one_mul,Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (rpow_nonneg pn.le _)] using ln
  have bound : 1 ≤ (log n)^(lam k/2) := one_le_rpow hl (by positivity)
  have upper : (log n)^(lam k/2) ≤ (n:ℝ)^b k :=
    (rpow_le_rpow_of_exponent_le hl (by linarith : lam k/2 ≤ 2)).trans
      (by rw [rpow_two]; exact sq)
  rw [rpow_sub pn,rpow_add pn,p]
  constructor
  · refine le_trans ?_ (div_le_div_of_nonneg_right win.1 (by positivity))
    rw [div_right_comm,pivot_formula hk hn']
    exact div_le_div₀ (by positivity) (le_mul_of_one_le_right (by positivity) bound)
      (by positivity) sq
  refine (div_le_div_of_nonneg_right win.2 (by positivity)).trans ?_
  rw [pivot_formula hk hn']
  exact mul_le_mul_of_nonneg_left upper (by positivity)

end
end Ulam.Many
