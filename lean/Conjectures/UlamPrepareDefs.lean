import Conjectures.UlamMomentRow
import Conjectures.UlamMomentRegime
import Conjectures.UlamColorCosts
import Conjectures.UlamManyHigh

/-! Orienting triples and deleting small rows. -/

namespace Ulam.Moment
open Finset Function Filter Real Ulam.Many UnavoidablePartite UnavoidableBranching
open scoped Classical
noncomputable section

variable {n m k K : ℕ} {S T : Finset (Fin 3 → Fin n)} {Q : System (Fin n)}
    {z d : ℝ} {x y w : Fin n}

structure InHost (S : Finset (Fin 3 → Fin n)) (Q : System (Fin n)) : Prop where
  part : Partite S
  edge_mem : ∀ e ∈ S, edge e ∈ Q

def Protected (Q : System (Fin n)) (z : ℝ) (e : Fin 3 → Fin n) : Prop :=
  (codegree Q {e 0,e 1}:ℝ) ≤ z ∧ (codegree Q {e 1,e 2}:ℝ) ≤ z

def trim (S : Finset (Fin 3 → Fin n)) (z : ℝ) :=
  S.filter fun e => z ≤ ((row S (e 1)).card:ℝ)

theorem vec_edge (x y w : Fin n) : edge ![x,y,w] = {x,y,w} := by
  rw [Pairs.triple_edge,Pairs.headPair]
  change insert w ({x,y} : Finset (Fin n)) = {x,y,w}
  rw [insert_comm w x,pair_comm w y]

theorem hit_coordinate {V : Type} (e : Fin 3 → V) (i : Fin 3) : e i ∈ edge e :=
  mem_image_of_mem _ (mem_univ i)

end
end Ulam.Moment
