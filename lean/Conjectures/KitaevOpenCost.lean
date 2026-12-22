import Conjectures.KitaevCosts

/-! An open list has no closing step. Leaving a neighbor of the
independent set across an edge costs one extra copy. -/

namespace KitaevTours.OpenList
open scoped Classical
noncomputable section

variable {V : Type*}

def step (G : SimpleGraph V) (S : Finset V) (F : Costs V) (u v : V) : ℕ :=
  F.c v u + if u ∈ S ∧ G.Adj u v then 1 else 0

def cost (G : SimpleGraph V) (S : Finset V) (F : Costs V) (u : V) : List V → ℕ
  | [] => 0
  | v :: vs => step G S F u v + cost G S F v vs

def price (G : SimpleGraph V) (S : Finset V) (F : Costs V) : List V → ℕ
  | [] => 0
  | u :: vs => cost G S F u vs

end
end KitaevTours.OpenList
