import Conjectures.MooreGapResult

namespace MooreGap.Cage.Graph
open Finset SimpleGraph EvenWalk
open scoped Classical
noncomputable section

def slack (d m : ℕ) : ℝ := ((d:ℝ)-1)^(((m:ℝ)+1)/2048)

variable {V : Type} [Fintype V] [DecidableEq V]

structure Data (G : SimpleGraph V) [DecidableRel G.Adj] (d m : ℕ) : Prop where
  regular : G.IsRegularOfDegree d
  size : |(Fintype.card V:ℝ) - 2*T d m| ≤ slack d m
  diag : ∀ j ≤ m, ∀ u, Walk.P ((d:ℝ)-1) (G.adjMatrix ℝ) j u u = if Even j then 1 else 0
  error : ∀ u, ∑ v, |(d:ℝ) - (((d:ℝ) • (1 : Matrix V V ℝ) + G.adjMatrix ℝ) *
    Walk.P ((d:ℝ)-1) (G.adjMatrix ℝ) m) u v| ≤ d * slack d m

end
end MooreGap.Cage.Graph
