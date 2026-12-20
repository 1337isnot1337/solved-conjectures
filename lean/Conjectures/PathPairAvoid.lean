import Conjectures.PathPairEmbed

namespace PathPair.Packing
open Finset Function SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type}

/-- The two intersection tests used when exchanging labels at x and z. -/
structure Free (G H : SimpleGraph V) (x y z : V) : Prop where
  left : z ≠ x
  right : z ≠ y
  first : ∀ w, G.Adj x w → ¬ H.Adj z w
  second : ∀ w, H.Adj x w → ¬ G.Adj z w

variable [Fintype V]

def forbidden (G H : SimpleGraph V) (x : V) :=
  (G.neighborFinset x).biUnion (fun w => H.neighborFinset w)

theorem forbidden_size (G H : SimpleGraph V) (x : V) :
    (forbidden G H x).card ≤ G.maxDegree * H.maxDegree := by
  unfold forbidden
  refine card_biUnion_le.trans ((sum_le_sum fun w _ =>
    H.degree_le_maxDegree w).trans ?_)
  rw [sum_const,smul_eq_mul,card_neighborFinset_eq_degree]
  exact Nat.mul_le_mul_right _ (G.degree_le_maxDegree x)

theorem forbidden_mem {G H : SimpleGraph V} {x w z : V} (a : G.Adj x w) (c : H.Adj z w) :
    z ∈ forbidden G H x := by
  exact mem_biUnion.mpr ⟨w,(mem_neighborFinset _ _ _).mpr a,
    (mem_neighborFinset _ _ _).mpr c.symm⟩

theorem avoid (G H : SimpleGraph V)
    (room : 2 + 2*G.maxDegree*H.maxDegree < Fintype.card V) (x y : V) :
    ∃ z, Free G H x y z := by
  classical
  let S := insert x (insert y (forbidden G H x ∪ forbidden H G x))
  have small : S.card < (univ : Finset V).card := by
    rw [card_univ]
    refine lt_of_le_of_lt ?_ room
    refine (card_insert_le _ _).trans ?_
    refine (Nat.add_le_add_right (card_insert_le _ _) _).trans ?_
    have h := (card_union_le _ _).trans
      (Nat.add_le_add (forbidden_size G H x) (forbidden_size H G x))
    exact (Nat.add_le_add_right (Nat.add_le_add_right h _) _).trans_eq (by ring)
  obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card small
  simp only [S,mem_insert,mem_union,not_or] at hz
  exact ⟨z,hz.1,hz.2.1,fun _ a c => hz.2.2.1 (forbidden_mem a c),
    fun _ a c => hz.2.2.2 (forbidden_mem a c)⟩

end
end PathPair.Packing
