module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/RemoteSeparation.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66RemoteSize

/-! Separation holds uniformly over the initial dyadic endpoint and
the age of the earlier stage. The step count appears only at the final
stage, via monotonicity. -/

@[expose] public section

open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

open Grid

variable {B : ℕ → ℕ} {i j y z : ℕ} {h : ℝ}

theorem old_before (hij : i+2 ≤ j) (hs : Spans B i y) :
    y ≤ (schedule B j).m + (schedule B j).h := by
  rw [← step]
  exact hs.2.trans ((strict_m B).monotone (show i+1+2 ≤ j+1 by omega))

theorem earlier_exponent (hij : i+2 ≤ j) (hs : Spans B i y) (hz : Spans B j z) :
    y ≤ z :=
  hs.2.trans (((strict_bits B).monotone (by omega : i+1 ≤ j)).trans hz.1.le)

theorem free_at_least (hs : Spans B i y) :
    3*(schedule B i).h ≤ (schedule B i).freeBits y := by
  rw [freeBits_top _ hs.lower.le]
  have h₁ := (m_bounds B i).1
  have h₂ := hs.1
  omega

theorem earlier_free (hij : i+2 ≤ j) (hs : Spans B i y) (hy : cutoff h < y) :
    exp (4*h^80/(9*(schedule B j).d)) ≤ freeStrings (schedule B i) y := by
  have hd := (schedule B j).d_pos
  have hm : 4*y ≤ (9*(schedule B j).d)*(schedule B i).freeBits y := by
    calc
      _ ≤ 4*(3*(schedule B i).d*(schedule B i).h) :=
        Nat.mul_le_mul_left _ (hs.2.trans (bits_bounds B i).2)
      _ = (4*(schedule B i).d)*(3*(schedule B i).h) := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (by decide) (mono_d B (by omega))) (free_at_least hs)
  rw [← le_log_iff_exp_le (freeStrings_pos _ _),freeStrings,log_pow,div_le_iff₀' (by positivity)]
  refine (mul_le_mul_of_nonneg_left (cutoff_hi hy) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [← mul_assoc,← mul_assoc (9*_ : ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) log_two_pos.le

theorem step_log (B : ℕ → ℕ) (j : ℕ) :
    L B j/(4*(schedule B j).d) ≤ ((schedule B j).h:ℝ)*log 2 := by
  have hd := (schedule B j).d_pos
  have hm : bits B j ≤ 4*(schedule B j).d*(schedule B j).h :=
    ((strict_bits B).monotone (Nat.le_succ j)).trans ((bits_bounds B j).2.trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))))
  rw [L,log_X,div_le_iff₀' (by positivity),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) log_two_pos.le

theorem later_free (hz : Spans B j z) :
    exp (L B j/(4*(schedule B j).d)) ≤ freeStrings (schedule B j) z := by
  rw [← le_log_iff_exp_le (freeStrings_pos _ _),freeStrings,log_pow]
  exact (step_log B j).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 3)).trans (free_at_least hz))) log_two_pos.le)

theorem top_gap (hij : i+2 ≤ j) (hs : Spans B i y) (hz : Spans B j z) :
    topRatio (schedule B j) y z ≤ exp (-(L B j/(4*(schedule B j).d))) := by
  let g := schedule B j
  have he : y-g.m + g.h ≤ z-g.m := by
    have h₁ := old_before hij hs
    have h₂ := (m_bounds B j).1
    have h₃ := hz.1
    unfold g
    omega
  have hlog : ((g.h:ℝ)*log 2) ≤ (↑(z-g.m):ℝ)*log 2 - (↑(y-g.m):ℝ)*log 2 := by
    rw [le_sub_iff_add_le',← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast he) log_two_pos.le
  rw [topRatio,← log_le_iff_le_exp (by positivity), log_div (by positivity) (by positivity),
    log_pow,log_pow]
  simpa only [neg_sub] using neg_le_neg ((step_log B j).trans hlog)

end Erdos66.Remote
