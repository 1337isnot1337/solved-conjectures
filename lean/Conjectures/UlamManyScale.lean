import Conjectures.UlamManyRoot

namespace Ulam
open Finset Function Filter
open scoped Classical
noncomputable section

variable {V X Y I : Type} {a n k m : ℕ}

namespace Examples
open Real
variable {M u S L : ℕ}

theorem threshold_large {x : ℝ} (hn : 8 ≤ x) (hl : 1 ≤ log x) (hk : 3 ≤ k) :
    2 ≤ threshold k x := by
  have hx : 0 < x := by linarith
  have p : 0 < log x := by linarith
  by_contra! h
  have b := pow_lt_pow_left₀ h (show 0 ≤ threshold k x by unfold threshold; positivity)
    (show 3*k+2 ≠ 0 by omega)
  rw [threshold_pow (by linarith)] at b
  have r : (2:ℝ)^(3*k+2) ≤ x^(3*k) := by
    refine (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show 3*k+2 ≤ 3*(3*k) by omega)).trans ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num; exact hn) _
  exact b.not_ge (r.trans (le_mul_of_one_le_right (by positivity) hl))

theorem threshold_small {x : ℝ} (hn : 1 < x) (hk : (8:ℝ)^(3*k+2) ≤ x) :
    8 * threshold k x ≤ x := by
  have hx : 0 < x := by linarith
  have p := log_pos hn
  by_contra! h
  have b := pow_lt_pow_left₀ h hx.le (show 3*k+2 ≠ 0 by omega)
  rw [mul_pow,threshold_pow hn.le] at b
  have t := mul_le_mul hk (log_le_self hx.le) p.le hx.le
  rw [pow_add,sq] at b
  linarith only [b,mul_le_mul_of_nonneg_left t (show 0 ≤ x^(3*k) by positivity)]

theorem many_parameters (hk : 3 ≤ k) :
    ∀ᶠ n : ℕ in atTop, 8 ≤ n ∧ 1 ≤ log n ∧
      ∃ a : ℕ, 0 < a ∧ (a:ℝ) ≤ threshold k n ∧ threshold k n ≤ 2*a ∧ 8*a ≤ n := by
  have t : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 8,t.eventually (eventually_ge_atTop 1),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((8:ℝ)^(3*k+2)))]
    with n hn hl high
  have x : (8:ℝ) ≤ n := by exact_mod_cast hn
  have h := threshold_large x hl hk
  have s := threshold_small (by linarith : (1:ℝ)<n) high
  let a := ⌊threshold k n⌋₊
  have ha : 1 ≤ a := Nat.le_floor (by norm_num; linarith)
  have ar : (1:ℝ) ≤ a := by exact_mod_cast ha
  have low : (a:ℝ) ≤ threshold k n := Nat.floor_le (by linarith)
  have high : threshold k n ≤ 2*(a:ℝ) := by linarith only [Nat.lt_floor_add_one (threshold k n),ar]
  exact ⟨hn,hl,a,ha,low,high,by exact_mod_cast (show 8*(a:ℝ) ≤ n by linarith)⟩

end Examples
end
end Ulam
