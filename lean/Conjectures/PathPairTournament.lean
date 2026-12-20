import Conjectures.PathPairDefs

namespace PathPair
open Finset Function SimpleGraph
open scoped Classical
noncomputable section

variable {I V W : Type} {G H : SimpleGraph V} {x y a c : I → V}

namespace Reserve

def allow (i j : Fin 7) : Prop := j - i = 1 ∨ j - i = 2 ∨ j - i = 4

instance (i j : Fin 7) : Decidable (allow i j) := by unfold allow; infer_instance

theorem common (i j : Fin 7) : ∃ k, allow i k ∧ allow j k := by
  revert i j
  decide

theorem asym {i j : Fin 7} (h : allow i j) : ¬ allow j i := by
  revert h i j
  decide

theorem irrel (i : Fin 7) : ¬allow i i := fun h => asym h h

end Reserve

end
end PathPair
