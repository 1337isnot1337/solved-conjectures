import Conjectures.MooreWalkCount
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

/-! Matrices counting nonbacktracking walks, first by exact length
and then through a given radius. -/

namespace MooreGap.Walk
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj]

def W (n : ℕ) : Matrix V V ℝ := Matrix.of fun u v => (count G n u v:ℝ)

def B (k : ℕ) : Matrix V V ℝ := Matrix.of fun u v => ((ball G k u v).card:ℝ)

theorem W_zero : W G 0 = 1 := by
  ext u v
  simp [W,count_zero,Matrix.one_apply]

theorem W_one : W G 1 = G.adjMatrix ℝ := by
  ext u v
  simp [W,count_one]

theorem B_zero : B G 0 = 1 := by
  rw [← W_zero G]
  ext u v
  have eq : ball G 0 u v = paths G 0 u v := by ext p; simp [mem_paths,mem_ball]
  simp [B,W,eq,count]

theorem ball_step (k : ℕ) (u v : V) :
    (ball G (k+1) u v).card = (ball G k u v).card + count G (k+1) u v := by
  have eq : ball G (k+1) u v = ball G k u v ∪ paths G (k+1) u v := by
    ext p
    simp only [mem_ball,mem_union,mem_paths]
    grind only
  rw [eq,card_union_of_disjoint]
  · rfl
  rw [Finset.disjoint_left]
  intro p hp h
  have a := (mem_ball.mp hp).1
  have b := (mem_paths.mp h).1
  omega

theorem B_step (k : ℕ) : B G (k+1) = B G k + W G (k+1) := by
  ext u v
  simp [B,W,ball_step]

variable {G} {d : ℕ}

theorem W_rec (hd : 1 ≤ d) (reg : G.IsRegularOfDegree d) (n : ℕ) :
    W G (n+2) = G.adjMatrix ℝ * W G (n+1) -
      ((d:ℝ) - (if n = 0 then 0 else 1)) • W G n := by
  rw [eq_sub_iff_add_eq]
  ext u v
  have h := congrArg Nat.cast (α := ℕ) (β := ℝ) (recurrence G n u v)
  have le : (if n = 0 then 0 else 1) ≤ d := by split <;> omega
  rw [reg u,Nat.cast_add,Nat.cast_mul,Nat.cast_sub le,Nat.cast_sum] at h
  simpa [W,smul_eq_mul] using h

end
end MooreGap.Walk
