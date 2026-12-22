import Conjectures.MooreBiDefs

namespace MooreGap.Bi
open Finset Matrix EvenWalk
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (c : G.Coloring (Fin 2))

theorem positive (reg : G.IsRegularOfDegree d) :
    G.adjMatrix ℝ *ᵥ (1 : V → ℝ) = (d:ℝ) • (1 : V → ℝ) := by
  funext u
  exact SimpleGraph.adjMatrix_mulVec_const_apply_of_regular (v := u) (a := (1:ℝ)) reg

theorem negative (reg : G.IsRegularOfDegree d) :
    G.adjMatrix ℝ *ᵥ signs c = (-(d:ℝ)) • signs c := by
  funext u
  rw [G.adjMatrix_mulVec_apply]
  calc
    _ = ∑ _v ∈ G.neighborFinset u, -signs c u := by
      exact sum_congr rfl fun v hv => tag_opposite (c u) (c v)
        (c.valid (G.mem_neighborFinset _ _ |>.mp hv))
    _ = _ := by simp [reg u]

end
end MooreGap.Bi
