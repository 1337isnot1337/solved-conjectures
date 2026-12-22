import Conjectures.MooreFactorRank
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Cancellation of the growing part of a symmetric trace. -/

namespace MooreGap.Factor
open Finset Filter Topology
noncomputable section

variable {k : ℕ} {α c : Fin k → ℝ}

theorem cancel (hα : ∀ i, α i = -α i.rev) (v : Fin k → ℚ) (symm : ∀ i, v i = v i.rev) :
    ∑ i, (v i:ℝ) * α i = 0 := by
  have each (i : Fin k) : (v i:ℝ) * α i = -((v i.rev:ℝ) * α i.rev) := by
    rw [symm i,hα i,mul_neg]
  have eq : ∑ i, (v i:ℝ) * α i = -(∑ i, (v i:ℝ) * α i) := calc
    _ = ∑ i, -((v i.rev:ℝ) * α i.rev) := sum_congr rfl fun i _ => each i
    _ = _ := by
      rw [sum_neg_distrib]
      exact congrArg Neg.neg (Equiv.sum_comp Fin.revPerm (fun i => (v i:ℝ) * α i))
  linarith only [eq]

theorem constant_trace (hα : ∀ i, α i = -α i.rev) (v : Fin k → ℚ)
    (symm : ∀ i, v i = v i.rev) (c : Fin k → ℝ) (r : ℝ) :
    (∑ i, (v i:ℝ) * (r*α i - c i)) = -(∑ i, (v i:ℝ) * c i) := by
  simp only [mul_sub,sum_sub_distrib]
  have eq (i : Fin k) : (v i:ℝ) * (r*α i) = r*((v i:ℝ) * α i) := mul_left_comm _ _ _
  simp only [eq,← mul_sum,cancel hα v symm,mul_zero,zero_sub]

theorem ones_trace (u : Filter ℕ) (t : ℕ → ℝ) (hα : ∀ i, α i = -α i.rev)
    (hc : ∑ i, c i = 1) :
    ∃ z : ℕ → ℤ, Tendsto (fun n => (z n:ℝ) -
      ∑ i, ((1 : Fin k → ℚ) i:ℝ) * (t n*α i - c i)) u (𝓝 0) := by
  refine ⟨fun _ => -1,?_⟩
  simp_rw [constant_trace hα (1 : Fin k → ℚ) (fun _ => rfl)]
  simpa [hc] using (tendsto_const_nhds (x := (0:ℝ)) (f := u))

end
end MooreGap.Factor
