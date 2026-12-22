import Conjectures.MooreWalkMatrix

namespace MooreGap.Walk
open SimpleGraph
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ}

theorem B_rec (hd : 1 ≤ d) (reg : G.IsRegularOfDegree d) (n : ℕ) :
    B G (n+2) = G.adjMatrix ℝ * B G (n+1) - ((d:ℝ)-1) • B G n := by
  induction n with
  | zero =>
    rw [B_step _ 1,W_rec hd reg 0,B_step _ 0,B_zero,W_zero,W_one,
      mul_add,mul_one]
    simp only [ite_true,sub_zero]
    rw [sub_smul,one_smul]
    abel
  | succ n ih =>
    calc
      B G (n+3) = B G (n+2) + W G (n+3) := B_step _ _
      _ = (G.adjMatrix ℝ * B G (n+1) - ((d:ℝ)-1) • B G n) +
          (G.adjMatrix ℝ * W G (n+2) - ((d:ℝ)-1) • W G (n+1)) := by
        rw [ih,W_rec hd reg (n+1)]
        simp
      _ = _ := by
        conv_rhs => rw [B_step G (n+1),mul_add,show B G (n+1) = _ from B_step G n,smul_add]
        rw [B_step G n]
        abel

/-- The sum through radius k+1 is P_(k+1) + P_k.
The length-two correction subtracts d. -/
theorem polynomial (hd : 1 ≤ d) (reg : G.IsRegularOfDegree d) (k : ℕ) :
    B G (k+1) = P ((d:ℝ)-1) (G.adjMatrix ℝ) (k+1) +
      P ((d:ℝ)-1) (G.adjMatrix ℝ) k := by
  induction k using Nat.twoStepInduction with
  | zero => rw [B_step,B_zero,W_one,P_zero,P_one,add_comm]
  | one =>
    rw [B_rec hd reg 0,B_step,B_zero,W_one,P_step,P_zero,P_one,mul_add,mul_one]
    abel
  | more k ih ih' =>
    rw [B_rec hd reg (k+1),ih,ih',P_step _ _ k,P_step _ _ (k+1)]
    rw [mul_add,smul_add,P_step _ _ k]
    abel

end
end MooreGap.Walk
