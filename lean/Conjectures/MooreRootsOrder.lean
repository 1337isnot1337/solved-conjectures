import Conjectures.MooreRootsBasic

namespace MooreGap.Roots
open Real
noncomputable section

variable {k : ℕ}

theorem theta_pos (i : Fin k) : 0 < theta i := by
  unfold theta
  positivity

theorem theta_lt (i : Fin k) : theta i < π := by
  rw [theta,div_lt_iff₀ (by positivity),mul_comm π]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast Nat.succ_lt_succ i.isLt) pi_pos

theorem sine_pos (i : Fin k) : 0 < sin (theta i) :=
  sin_pos_of_pos_of_lt_pi (theta_pos i) (theta_lt i)

theorem weight_pos (i : Fin k) : 0 < weight i := by
  have := sine_pos i
  unfold weight
  positivity

theorem theta_mono (k : ℕ) : StrictMono (theta (k:=k)) := by
  intro i j hij
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right
    (by exact_mod_cast Nat.succ_lt_succ hij) pi_pos) (by positivity)

theorem alpha_anti (k : ℕ) : StrictAnti (alpha (k:=k)) := by
  intro i j hij
  exact mul_lt_mul_of_pos_left (cos_lt_cos_of_nonneg_of_le_pi (theta_pos i).le
    (theta_lt j).le (theta_mono k hij)) (by norm_num)

theorem alpha_injective (k : ℕ) : Function.Injective (alpha (k:=k)) :=
  (alpha_anti k).injective

theorem theta_rev (i : Fin k) : theta i.rev = π - theta i := by
  have e : i.rev.val + (i.val+1) = k := by rw [Fin.val_rev]; omega
  have ce : (i.rev.val:ℝ) + (i.val+1) = k := by exact_mod_cast e
  unfold theta
  field_simp
  linarith [congrArg (fun z => z*π) ce]

theorem alpha_rev (i : Fin k) : alpha i = -alpha i.rev := by
  rw [alpha,alpha,theta_rev,cos_pi_sub]
  ring

theorem weight_rev (i : Fin k) : weight i = weight i.rev := by
  rw [weight,weight,theta_rev,sin_pi_sub]

end
end MooreGap.Roots
