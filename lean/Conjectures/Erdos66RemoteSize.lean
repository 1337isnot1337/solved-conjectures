module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/RemoteSize.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66RemoteNetwork

/-! The binary band cutoff and both counts share the same logarithm.
All estimates include the last possible dyadic endpoint. -/

@[expose] public section

open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

open Grid

variable {B : ℕ → ℕ} {i j k y z : ℕ} {h ε : ℝ}

theorem step_ge (B : ℕ → ℕ) (j : ℕ) :
    8 ≤ (schedule B (j+2)).h ∧ 8*(schedule B (j+2)).h ≤ bits B j :=
  ⟨(valid B _).big.trans (valid B _).d_le,
    (Nat.mul_le_mul_right _ (valid B (j+2)).big).trans (schedule B (j+2)).m_lo⟩

theorem step_le (B : ℕ → ℕ) (j : ℕ) : bits B (j+1) + 1 ≤ 2*bits B j := by
  obtain ⟨ha,hb⟩ := step_ge B j
  rw [bits_step]
  omega

theorem steps_le (B : ℕ → ℕ) (j : ℕ) : 8*j ≤ bits B j := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    rw [bits_step]
    have := (step_ge B j).1
    omega

theorem double_log (B : ℕ → ℕ) (j : ℕ) : (bits B j : ℝ) ≤ 2*L B j := by
  rw [L,log_X]
  linarith only [mul_le_mul_of_nonneg_left log_two_lower (Nat.cast_nonneg (α := ℝ) (bits B j))]

theorem many_old (B : ℕ → ℕ) (j k : ℕ) : ((oldBands B j k).card : ℝ) ≤ (L B j)^2 := by
  obtain ⟨ha,hb⟩ := step_ge B j
  have hb' : bits B j+1 ≤ 2*bits B j := by omega
  have hn : (oldBands B j k).card ≤ j*(bits B j+1) :=
    (card_filter_le _ _).trans_eq (by rw [card_product,card_range,card_range])
  have hh : (j:ℝ) ≤ L B j/4 := by
    have ht : 8*(j:ℝ) ≤ bits B j := by exact_mod_cast steps_le B j
    linarith only [ht,double_log B j]
  have hy : (bits B j:ℝ)+1 ≤ 4*L B j := by
    have ht : (bits B j:ℝ)+1 ≤ 2*(bits B j:ℝ) := by exact_mod_cast hb'
    linarith only [ht,double_log B j]
  refine (Nat.cast_le.mpr hn).trans ?_
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  exact (mul_le_mul hh hy (by positivity) ((Nat.cast_nonneg _).trans hh)).trans_eq (by ring)

theorem many_new (B : ℕ → ℕ) (j : ℕ) : ((newBands B j).card : ℝ) ≤ (L B j)^2 := by
  obtain ⟨ha,hb⟩ := step_ge B j
  have hn : (newBands B j).card ≤ (schedule B (j+2)).h := by
    refine card_image_le.trans_eq ?_
    rw [Nat.card_Ioc,bits_step,Nat.add_sub_cancel_left]
  have ht : 8*((schedule B (j+2)).h:ℝ) ≤ bits B j := by exact_mod_cast hb
  have hu : 8 ≤ ((schedule B (j+2)).h:ℝ) := by exact_mod_cast ha
  have hL : 1 ≤ L B j := by linarith only [ht,hu,double_log B j]
  exact (Nat.cast_le.mpr hn).trans ((show ((schedule B (j+2)).h:ℝ) ≤ L B j by
    linarith only [ht, hu, double_log B j]).trans (le_self_pow₀ hL (by decide)))

theorem target_count (B : ℕ → ℕ) (j : ℕ) :
    (↑(2*X B (j+1) : ℕ) : ℝ) ≤ exp (2*L B j) := by
  have hp := X_pos B (j+1)
  rw [← log_le_iff_le_exp (by positivity),mul_comm (2:ℕ),X,← pow_succ,
    log_power_two,L,log_X,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast step_le B j) log_two_pos.le

def cutoff (h : ℝ) : ℕ := ⌊h^80/log 2⌋₊

theorem cutoff_lo (h : ℝ) : (↑(2^cutoff h:ℕ):ℝ) ≤ exp (h^80) := by
  rw [← log_le_iff_le_exp (by positivity),log_power_two,← le_div_iff₀ log_two_pos]
  exact Nat.floor_le (div_nonneg (by positivity) log_two_pos.le)

theorem cutoff_hi (hy : cutoff h < y) : h^80 ≤ (y:ℝ) * log 2 := by
  rw [← div_le_iff₀ log_two_pos]
  exact (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast hy)

theorem cutoff_before (H : LargeScale (L B (j+1)) h 27 ε) : 2^cutoff h ≤ X B j := by
  have hr : L B (j+1) ≤ 2*L B j := by
    rw [L,L,log_X,log_X,← mul_assoc]
    have he := (Nat.le_succ _).trans (step_le B j)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast he) log_two_pos.le
  have hg := gain H.large (by decide : 80 < 100)
  rw [H.eq] at hg
  have hs : h^80 ≤ L B j := by linarith only [hr,hg,pow_nonneg (zero_le_one.trans H.h_one) 80]
  exact (Nat.cast_le (α := ℝ)).mp ((cutoff_lo h).trans
    ((le_log_iff_exp_le (Nat.cast_pos.mpr (X_pos B j))).mp hs))

end Erdos66.Remote
