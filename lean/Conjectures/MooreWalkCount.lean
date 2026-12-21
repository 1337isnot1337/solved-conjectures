import Conjectures.MooreWalkStep

namespace MooreGap.Walk
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj]

theorem count_one (u v : V) : count G 1 u v = if G.Adj u v then 1 else 0 := by
  rw [count_step G 0]
  have eq (w : V) (hw : w ∈ G.neighborFinset u) :
      tailCount G 0 u w v = if w = v then 1 else 0 :=
    tail_zero ((G.mem_neighborFinset _ _).mp hw).symm.ne
  rw [sum_congr rfl eq]
  simp

theorem split (n : ℕ) {u w : V} (v : V) (h : G.Adj u w) :
    tailCount G (n+1) w u v + tailCount G n u w v = count G (n+1) u v := by
  rw [count_step,tail_step]
  exact sum_erase_add _ _ ((G.mem_neighborFinset _ _).mpr h)

/-- For positive length exactly one neighbor is the first vertex visited.
For the empty walk no neighbor is excluded. -/
theorem tails (n : ℕ) (u v : V) :
    ∑ w ∈ G.neighborFinset u, tailCount G n w u v =
      (G.degree u - (if n = 0 then 0 else 1))*count G n u v := by
  cases n with
  | zero =>
    have eq (w) (hw : w ∈ G.neighborFinset u) :
        tailCount G 0 w u v = count G 0 u v := by
      rw [tail_zero ((G.mem_neighborFinset _ _).mp hw).ne,count_zero]
    rw [sum_congr rfl eq]
    simp
  | succ n =>
    have h : (∑ w ∈ G.neighborFinset u, tailCount G (n+1) w u v) + count G (n+1) u v =
        G.degree u * count G (n+1) u v := by
      conv_lhs => rhs; rw [count_step]
      rw [← sum_add_distrib]
      rw [sum_congr rfl (fun _ hw => split G n v ((G.mem_neighborFinset _ _).mp hw))]
      simp
    simp [Nat.sub_mul]
    omega

theorem recurrence (n : ℕ) (u v : V) :
    count G (n+2) u v + (G.degree u - (if n = 0 then 0 else 1))*count G n u v =
      ∑ w ∈ G.neighborFinset u, count G (n+1) w v := by
  rw [count_step G (n+1),← tails,← sum_add_distrib]
  exact sum_congr rfl fun _ hw => split G n v ((G.mem_neighborFinset _ _).mp hw).symm

end
end MooreGap.Walk
