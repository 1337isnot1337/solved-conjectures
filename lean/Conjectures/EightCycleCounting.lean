import Conjectures.EightCycleVolume
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace EightCycle
open Finset
noncomputable section

open scoped Classical

variable {α β γ : Type*} {G H : SimpleGraph α}
  {a b c d e f g h i j p q r s t u v w x y z : α}
  {A B C P S T U V X Y Z : Finset α} {m n k l D L K N : ℕ}

variable [Fintype α]

theorem degree (G : SimpleGraph α) [DecidableRel G.Adj] (x : α) :
    deg G univ x = G.degree x := by
  have h : nbr G univ x = G.neighborFinset x := by ext y; simp [mem_nbr]
  rw [deg,h,G.card_neighborFinset_eq_degree]

theorem edges_eq (G : SimpleGraph α) [DecidableRel G.Adj] :
    edges G = G.edgeFinset.card := by
  unfold edges vol
  simp only [degree,← Nat.cast_sum,G.sum_degrees_eq_twice_card_edges,Nat.cast_mul,Nat.cast_ofNat]
  ring

end
end EightCycle
