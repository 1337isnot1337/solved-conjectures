import Conjectures.PostageMoments

namespace Postage.Place.Stage
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  (G : Stage pos h n m S T X)


variable [Fintype T]

theorem removed (hh : 0 < h) (hn : 0 < n) (h1 : G.RoomOne) (h2 : G.RoomTwo) :
    (∑ ω, num (fun e => ¬ G.Clean ω e)) ≤ Fintype.card G.Ω * (2*G.P.K*G.b^h) := by
  apply Nat.le_of_mul_le_mul_left _ hn
  rw [num_comm (fun ω e => ¬ G.Clean ω e),mul_sum]
  refine (sum_max (G.deletions hh hn h1 h2)).trans ?_
  exact (Nat.mul_le_mul_right _ G.edges_le).trans_eq (by ring)

theorem account : (∑ ω, ∑ i, G.Y ω i) + (∑ ω, num (fun e => ¬ G.Clean ω e)) =
    Fintype.card G.Ω * Fintype.card G.Edge := by
  simp only [G.total_Y,← sum_add_distrib,num_eq,sum_const,card_univ,smul_eq_mul]

theorem first (hh : 0 < h) (hn : 0 < n) (ht : G.Tight) (h1 : G.RoomOne) (h2 : G.RoomTwo) :
    Fintype.card G.Ω * (n*G.P.K*G.b^h) ≤
      (∑ ω, ∑ i, G.Y ω i) + Fintype.card G.Ω * ((G.P.d+3)*G.P.K*G.b^h) := by
  refine (Nat.mul_le_mul_left _ (G.shortfall ht)).trans ?_
  rw [mul_add,← G.account]
  exact (Nat.add_le_add_right (Nat.add_le_add_left (G.removed hh hn h1 h2) _) _).trans_eq
    (by ring)

end
end Postage.Place.Stage
