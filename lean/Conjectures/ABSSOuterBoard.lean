import Conjectures.ABSSOuterGroup
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! Place the triangle-free graph on either side of the assignment problem. -/

namespace ABSS.Outer
open Finset
open scoped Classical
noncomputable section

open Real Filter Equiv

variable {V : Type} [Fintype V] [DecidableEq V]
open SimpleGraph

omit [Fintype V] [DecidableEq V] in
private theorem third {G : SimpleGraph V} (free : G.CliqueFree 3)
    {x y z : V} (a : G.Adj x y) (b : G.Adj x z) (c : G.Adj y z) : False :=
  (isIndepSet_neighborSet_of_triangleFree G free x) a b c.ne c

def setup (g : V → V) (F H : SimpleGraph V) (free : F.CliqueFree 3 ∨ H.CliqueFree 3) :
    Board V where
  g := g
  R := F.Adj
  L := H.Adj
  rs := fun h => h.symm
  ls := fun h => h.symm
  ri := fun _ h => h.ne rfl
  li := fun _ h => h.ne rfl
  tri := Or.inl <| free.imp (fun a {_ _ _} => third a) (fun a {_ _ _} => third a)

omit [DecidableEq V] in
theorem degree (F : SimpleGraph V) (x : V) : (univ.filter (F.Adj x)).card ≤ F.maxDegree := by
  rw [← neighborFinset_eq_filter,card_neighborFinset_eq_degree]
  exact F.degree_le_maxDegree _

end
end ABSS.Outer
