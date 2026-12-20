import Conjectures.ABSSDriftLine

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V} {S : State G}



def State.excess (S : State G) (p : ℝ) (i : V) :=
  ∑ j ∈ S.part true (G.g i), max (S.correlation i j - p*((G.group (G.g i)).card:ℝ)) 0

theorem State.excess_nn (S : State G) (p : ℝ) (i : V) : 0 ≤ S.excess p i :=
  sum_nonneg fun _ _ => le_max_right _ _

namespace Round

variable (A : Round S)

/-- The joint hazards shared by the two entries of a column product. -/
def common (i j : V) :=
  ∑ x ∈ S.line true i, A.both (x,i) (x,j)

theorem common_nonneg (i j : V) : 0 ≤ A.common i j :=
  sum_nonneg fun _ _ => A.M.risk_nonneg _

end Round
end
end ABSS
