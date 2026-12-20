import Conjectures.PCFSurviveStep
import Conjectures.PCFScaleDefs
import Conjectures.PCFFine

namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

variable {R q m r J Q i j : ℕ} {a α ε : ℝ}

def remain (R i : ℕ) := 1 - (i:ℝ)/R

theorem remain_anti (R : ℕ) : Antitone (remain R) := by
  intro i j h
  exact sub_le_sub_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr h)
    (Nat.cast_nonneg _)) _

theorem remain_step (R i : ℕ) : remain R (i+1) = remain R i - 1/R := by
  unfold remain
  push_cast
  rw [add_div]
  ring

namespace Scale

theorem alpha_pos (z : Scale a α ε R q m r J) : 0 < α := z.pos.trans_le z.small

theorem alpha_max (z : Scale a α ε R q m r J) : α ≤ 1/100000 := by
  nlinarith [z.alpha,z.apos,z.asmall]

theorem remain_ge (z : Scale a α ε R q m r J) (h : i ≤ r) : ε ≤ remain R i :=
  z.r_time.symm.le.trans (remain_anti R h)

theorem slice_step (z : Scale a α ε R q m r J) (h : i ≤ r) :
    1 / R / remain R i ≤ α := by
  have p := z.pos
  have le := z.remain_ge h
  have m : ε ≤ 1 := z.small.trans (z.alpha_max.trans (by norm_num))
  rw [div_le_iff₀ (p.trans_le le)]
  calc
    _ ≤ ε^4 := z.mesh
    _ ≤ ε^2 := pow_le_pow_of_le_one p.le m (by norm_num)
    _ ≤ _ := by rw [sq]; exact mul_le_mul z.small le p.le z.alpha_pos.le

end Scale

end
end PCF
