import Conjectures.MooreWalkPoly

namespace MooreGap.Walk
open SimpleGraph
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

theorem P_commute (z : ℝ) (A : Matrix V V ℝ) (n : ℕ) :
    A * P z A n = P z A n * A := by
  induction n using Nat.twoStepInduction with
  | zero => rw [P_zero,mul_one,one_mul]
  | one => rw [P_one]
  | more n ih ih' =>
    rw [P_step,mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,ih,mul_assoc,ih']

theorem adj_symm (z : ℝ) (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) :
    (P z (G.adjMatrix ℝ) n).transpose = P z (G.adjMatrix ℝ) n := by
  induction n using Nat.twoStepInduction with
  | zero => rw [P_zero,Matrix.transpose_one]
  | one => rw [P_one,SimpleGraph.transpose_adjMatrix]
  | more n ih ih' =>
    rw [P_step,Matrix.transpose_sub,Matrix.transpose_smul,Matrix.transpose_mul,
      SimpleGraph.transpose_adjMatrix,ih,ih',P_commute]

theorem ball_symm {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d)
    (reg : G.IsRegularOfDegree d) (k : ℕ) (u v : V) :
    (ball G k u v).card = (ball G k v u).card := by
  have sym : (B G k).transpose = B G k := by
    cases k with
    | zero => rw [B_zero,Matrix.transpose_one]
    | succ n => rw [polynomial hd reg n,Matrix.transpose_add,adj_symm,adj_symm]
  exact Nat.cast_injective (R := ℝ) (congrArg (fun A : Matrix V V ℝ => A v u) sym)

end
end MooreGap.Walk
