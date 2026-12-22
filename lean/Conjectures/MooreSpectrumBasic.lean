import Conjectures.MooreWalkBasic
import Conjectures.MooreRootsBasic

/-! Matrix walk polynomials act by the corresponding scalar recurrence
on every eigenvector. -/

namespace MooreGap.Spectrum
open Finset Matrix
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {A : Matrix V V ℝ} {v : V → ℝ} {a : ℝ}

theorem mul_walk (ev : A *ᵥ v = a • v) (z : ℝ) (j : ℕ) :
    Walk.P z A j *ᵥ v = Roots.P z j a • v := by
  induction j using Nat.twoStepInduction with
  | zero => rw [Walk.P_zero,Roots.P_zero,one_mulVec,one_smul]
  | one => rw [Walk.P_one,Roots.P_one,ev]
  | more j ih jh =>
    rw [Walk.P_step,Roots.P_step,sub_mulVec,← mulVec_mulVec,smul_mulVec,jh,ih,
      mulVec_smul,ev,smul_smul,smul_smul,sub_smul,mul_comm a]

theorem mul_ball (ev : A *ᵥ v = a • v) (z : ℝ) (k : ℕ) :
    (Walk.P z A k + Walk.P z A (k-1)) *ᵥ v = Roots.F z k a • v := by
  rw [add_mulVec,mul_walk ev,mul_walk ev,Roots.F,add_smul]

end
end MooreGap.Spectrum
