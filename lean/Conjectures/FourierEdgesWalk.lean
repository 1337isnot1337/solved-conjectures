import Conjectures.FourierEdgesSwap
import Conjectures.FourierEdgesBounds

/-! Constructing the stationary labeled walk from the dense induced subgraph. -/

namespace FourierDim.Edges
open Finset Info
noncomputable section

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G] [DecidableEq G]
variable {S X : Finset G} {s : ℝ}

def Core.walk (h : Core S s X) : Walk ↥X (Quad G) ↥S where
  p := vertex S s
  law := h.vertex_law
  edge := fun u => uniform (row (cut S s X) u.val)
  edge_law := fun u => uniform_law (h.degree u)
  dest := target S s
  label := h.first
  stationary := h.stationary

theorem Core.bound (h : Core S s X) (large : 250000 ≤ s^(0.49975:ℝ))
    (gain : Energy.Gain S (s^(0.50025:ℝ))) :
    (∀ u j, push (h.walk.edge u) (h.first u) j ≤ 40000*s^(-0.506:ℝ)) ∧
    (∀ u j, push (h.walk.edge u) (h.second u) j ≤ 40000*s^(-0.506:ℝ)) ∧
    (∀ u v, h.walk.step u v ≤ 8/25) ∧
    (∀ u, h.walk.p u ≤ 20000*s^(-0.99575:ℝ)) := by
  have sub : cut S s X ⊆ edges S s := cut_sub
  refine ⟨?_,?_,?_,?_⟩
  · intro u j
    exact (h.first_push u j).trans_le
      (label_ratio h.pos (left_bound sub h.pos u.val j.val) (h.lower u.val u.property))
  · intro u j
    exact (h.second_push u j).trans_le
      (label_ratio h.pos (right_bound sub h.pos u.val j.val) (h.lower u.val u.property))
  · intro u v
    exact (target_push S s u v).trans_le
      (dest_ratio h.pos large (dest_bound sub h.pos gain u.val v.val) (h.lower u.val u.property))
  intro u
  exact vertex_ratio h.pos (degree_bound sub h.pos u.val) h.total

end
end FourierDim.Edges
