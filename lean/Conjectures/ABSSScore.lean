import Conjectures.ABSSMean
import Conjectures.ABSSIndex

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

namespace State
variable (S : State G)

def neighbors (x : V) := S.X.filter (G.R x)
def foes (i t : V) := (S.part true t).filter (G.L i)

abbrev Arc (V : Type) := Σ _ : V, Cell V

def arcs (b : Bool) (x : V) : Finset (Arc V) :=
  (S.line b x).sigma fun i => S.clash (cell b x i)

theorem arc {b : Bool} {x : V} {u : Arc V} :
    u ∈ S.arcs b x ↔ u.1 ∈ S.line b x ∧ S.allowed u.2 ∧ G.edge (cell b x u.1) u.2 := by
  rw [arcs,mem_sigma,S.mem_clash]

def score (b : Bool) (x : V) :=
  ∑ u ∈ S.arcs b x, S.w (cell b x u.1)*S.w u.2

end State

namespace Round
variable {S : State G} (A : Round S)

def pairsTest (b : Bool) (x : V) : Trial V (State.Arc V) where
  T := S.arcs b x
  c u := A.clip (cell b x u.1) * A.clip u.2
  E u := edgeTest G b (cell b x u.1) u.2
  scale := A.B*A.d*A.Q

end Round

end
end ABSS
