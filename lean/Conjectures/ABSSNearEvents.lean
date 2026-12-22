import Conjectures.ABSSNearReject
import Conjectures.ABSSNearTrial

namespace ABSS
open Finset Real
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V} {S : State G}
namespace Round
variable (A : Round S) {τ γ t r : ℝ} {b : Bool} {x i j C D : V}
variable {ω η : V → Option V}

theorem row_local (x : V) (eq : G.Agrees (G.g x) ω η) :
    A.rowTest γ x ω ↔ A.rowTest γ x η := by
  refine A.track_local false (fun y hy => ?_) eq
  exact Board.reach_linked (Board.across (mem_filter.mp hy).2)

theorem col_local (i : V) (eq : G.Agrees (G.g i) ω η) :
    A.colTest γ i ω ↔ A.colTest γ i η := by
  refine and_congr (forall_congr' fun D => forall_congr' fun hd => ?_)
    (forall_congr' fun j => forall_congr' fun _ => A.gram_local i j eq)
  refine A.track_local true (fun y hy => ?_) eq
  have e : G.g y = D := (G.mem_pool.mp (mem_filter.mp hy).1).2
  rw [e]
  exact Board.reach_linked hd

theorem node_local (hx : x ∈ S.live b) (eq : G.Agrees (G.g x) ω η) :
    A.nodeTest γ b x ω ↔ A.nodeTest γ b x η := by
  refine and_congr (and_congr (A.strength_local hx eq) (A.pairs_local hx eq)) ?_
  cases b
  · exact A.row_local x eq
  · exact A.col_local x eq

theorem side_local (b : Bool) (eq : G.Agrees C ω η) :
    A.sideTest γ C b ω ↔ A.sideTest γ C b η := by
  refine and_congr (A.track_local b (fun y hy => ?_) eq)
    (forall_congr' fun x => forall_congr' fun hx => A.node_local (G.mem_pool.mp hx).1 ?_)
  · rw [(G.mem_pool.mp hy).2]
    exact G.reach_refl _ _
  rw [(G.mem_pool.mp hx).2]
  exact eq

theorem group_local (γ : ℝ) (C : V) : G.Reads 3 C (A.groupTest γ C) := fun _ _ eq =>
  and_congr (A.side_local false eq) (A.side_local true eq)

end Round

end
end ABSS
