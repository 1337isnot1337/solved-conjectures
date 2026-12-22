import Conjectures.MooreGapChoice

namespace MooreGap.EvenWalk
open SimpleGraph Real Filter

noncomputable def logBound (d : ℕ) : ℝ := (1/4:ℝ) * (log ((d:ℝ)-1))^(1/8:ℝ)

def NoSmall (m : ℕ) : Prop :=
  ∀ᶠ d : ℕ in atTop,
    ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.Coloring (Fin 2)) (σ : ℝ),
      |σ| = 1 → Data G d m c σ → (d-1)^m+1 ≤ Fintype.card V →
      (m = 4 ∨ Fintype.card V ≠ 2*T d m) →
      |(Fintype.card V:ℝ) - 2*T d m| ≤ logBound d → False

theorem logBound_pos {d : ℕ} (hd : 3 ≤ d) : 0 < logBound d := by
  have h : (3:ℝ) ≤ d := by exact_mod_cast hd
  exact mul_pos (by norm_num) (rpow_pos_of_pos (log_pos (by linarith)) _)

theorem logBound_le {d : ℕ} (hd : 4 ≤ d) : logBound d < ((d-2 : ℕ) : ℝ) := by
  have h : (4:ℝ) ≤ d := by exact_mod_cast hd
  have h1 := log_nonneg (show 1 ≤ (d:ℝ)-1 by linarith)
  have h2 := log_le_sub_one_of_pos (show 0 < (d:ℝ)-1 by linarith)
  have lim := rpow_le_rpow h1 h2 (show (0:ℝ) ≤ 1/8 by norm_num)
  have up := rpow_le_rpow_of_exponent_le (show 1 ≤ (d:ℝ)-1-1 by linarith)
    (show (1/8:ℝ) ≤ 1 by norm_num)
  unfold logBound
  rw [Nat.cast_sub (by omega),Nat.cast_ofNat]
  rw [rpow_one] at up
  linarith

end MooreGap.EvenWalk
