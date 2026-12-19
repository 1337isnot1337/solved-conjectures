import Conjectures.Asides.Xkcd2529Gaps

/-! # A growing window inside any sufficiently long walk -/

namespace MarbleWalk.Quantitative
open Filter
noncomputable section

def inner (n : ℕ) := ⌊Real.exp (Real.log n/8)⌋₊
def width (n : ℕ) := 10 * (inner n)^3

theorem inner_top : Tendsto inner atTop atTop := by
  apply tendsto_atTop.mpr
  intro m
  have h := Real.tendsto_exp_atTop.comp (log_nat_top.atTop_div_const (show (0:ℝ)<8 by norm_num))
  filter_upwards [h.eventually (eventually_ge_atTop (m:ℝ))] with n hn
  exact Nat.le_floor hn

theorem slow (t : ℝ) : ∀ᶠ n : ℕ in atTop, stretch t n ≤ inner n := by
  filter_upwards [scale_top.eventually (eventually_ge_atTop (8*(t+1))),
    scale_top.eventually (eventually_ge_atTop 8),eventually_gt_atTop (0:ℕ)] with n hn hp h
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast h)
  have he : (scale n)^2 = Real.log n := Real.sq_sqrt hl
  have hv : stretch t n + 1 ≤ Real.exp (Real.log n/8) := by
    by_cases ht : 0 ≤ t
    · have hb := Real.one_le_exp_iff.mpr (mul_nonneg ht (show 0 ≤ scale n by linarith))
      calc
        _ ≤ 2 * stretch t n := by unfold stretch;linarith
        _ ≤ Real.exp 1 * stretch t n :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1]) (stretch_pos _ _).le
        _ ≤ _ := by
          rw [stretch,← Real.exp_add,Real.exp_le_exp]
          nlinarith [mul_le_mul_of_nonneg_right hn (show 0 ≤ scale n by linarith)]
    have h' : stretch t n ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (not_le.mp ht).le (by linarith))
    nlinarith [Real.add_one_le_exp (Real.log n/8)]
  unfold inner
  linarith [Nat.lt_floor_add_one (Real.exp (Real.log n/8))]

theorem inner_power (n : ℕ) (hn : 0 < n) : ((inner n:ℝ)^8) ≤ n := by
  have he : (inner n:ℝ) ≤ Real.exp (Real.log n/8) := Nat.floor_le (Real.exp_pos _).le
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) he 8).trans_eq
  rw [← Real.exp_nat_mul,show (↑(8:ℕ):ℝ)*(Real.log n/8) = Real.log n by ring,
    Real.exp_log (by positivity)]

theorem log_inner {n : ℕ} (hn : 0 < n) (hi : 1 ≤ inner n) :
    scale n ≤ 4*scale (4*inner n) := by
  have h : Real.log n / 8 ≤ Real.log (↑(4*inner n : ℕ):ℝ) := by
    rw [← Real.exp_le_exp,Real.exp_log (by positivity)]
    have hf : Real.exp (Real.log n/8) < (inner n:ℝ)+1 := Nat.lt_floor_add_one _
    have ht : (1:ℝ) ≤ inner n := by exact_mod_cast hi
    push_cast
    linarith
  have hp := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast hn)
  have hu : 0 ≤ Real.log (↑(4*inner n:ℕ):ℝ) := by linarith
  rw [← sq_le_sq₀ (by unfold scale;positivity) (by unfold scale;positivity),mul_pow]
  unfold scale
  rw [Real.sq_sqrt hp,Real.sq_sqrt hu]
  linarith

theorem width_le (a : ℝ) :
    ∀ᶠ n : ℕ in atTop, (width n:ℝ) * stretch a n ≤ n ∧ stretch a n ≤ n := by
  filter_upwards [slow a,inner_top.eventually (eventually_ge_atTop 10),
    eventually_gt_atTop (0:ℕ)] with n hx hh hn
  have h : 10 ≤ (inner n:ℝ) := by exact_mod_cast hh
  have ht : 10 ≤ (inner n:ℝ)^4 := h.trans (le_self_pow₀ (by linarith) (by decide))
  constructor
  · unfold width
    push_cast
    calc
      _ ≤ 10*(inner n:ℝ)^3 * inner n := by gcongr
      _ = 10*(inner n:ℝ)^4 := by ring
      _ ≤ (inner n:ℝ)^4 * (inner n:ℝ)^4 := by gcongr
      _ = (inner n:ℝ)^8 := by ring
      _ ≤ _ := inner_power _ hn
  exact hx.trans ((le_self_pow₀ (by linarith) (by decide)).trans (inner_power _ hn))

end
end MarbleWalk.Quantitative
