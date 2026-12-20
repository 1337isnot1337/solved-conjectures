import Conjectures.MooreGapBound

namespace MooreGap.EvenWalk
open Finset SimpleGraph Walk
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d m : ℕ}

theorem row_poly (hd : 1 ≤ d) (reg : G.IsRegularOfDegree d) (j : ℕ) (u v : V) :
    P ((d:ℝ)-1) (G.adjMatrix ℝ) j u v = ((row G j u v).card:ℝ) := by
  induction j with
  | zero => simp [P_zero,row_zero,Matrix.one_apply]
  | succ j ih =>
    have h := congrArg (fun A : Matrix V V ℝ => A u v) (polynomial hd reg j)
    change ((ball G (j+1) u v).card:ℝ) =
      P ((d:ℝ)-1) (G.adjMatrix ℝ) (j+1) u v + P ((d:ℝ)-1) (G.adjMatrix ℝ) j u v at h
    rw [row_pair,Nat.cast_add,ih] at h
    exact (add_right_cancel h).symm

theorem row_symm (hd : 1 ≤ d) (reg : G.IsRegularOfDegree d) (j : ℕ) (u v : V) :
    (row G j u v).card = (row G j v u).card := by
  apply Nat.cast_injective (R := ℝ)
  rw [← row_poly hd reg,← row_poly hd reg]
  exact congrArg (fun A : Matrix V V ℝ => A v u) (adj_symm ((d:ℝ)-1) G j)

end
end MooreGap.EvenWalk
