import Conjectures.ABSSNearReads

namespace ABSS
open Finset Real
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V} {S : State G}
namespace Round
variable (A : Round S) {τ γ t r : ℝ} {b : Bool} {x i j C D : V}
variable {ω η : V → Option V}

theorem strength_local (hx : x ∈ S.live b) (eq : G.Agrees (G.g x) ω η) :
    (A.strength b x).near A γ ω ↔ (A.strength b x).near A γ η := by
  refine A.trial_local _ ?_ eq
  intro i hi a va e
  have v := S.valid.mpr (show x ∈ S.live b ∧ i ∈ S.line b x from ⟨hx,hi⟩)
  have center : G.g x = G.g (cell b x i).1 := by
    simpa only [side_cell] using State.group_side v b
  rw [center]
  rcases e with h | h
  · exact Board.reach_mono (Board.edge_reach h) (by decide)
  rw [State.group_index va h,State.group_side v]
  exact G.reach_refl _ _

theorem gram_local (i j : V)
    (eq : G.Agrees (G.g i) ω η) :
    (A.gram i j).near A γ ω ↔ (A.gram i j).near A γ η := by
  refine A.trial_local _ ?_ eq
  intro x hx a va e
  have center := (S.mem_line (b:=true) (x:=i) (i:=x) |>.mp hx).2
  rw [← center]
  rcases e with (h | h) | h
  · exact Board.reach_mono (Board.edge_reach h) (by decide)
  · exact Board.reach_mono (Board.edge_reach h) (by decide)
  rw [State.group_index va h]
  exact G.reach_refl _ _

theorem pairs_local (hx : x ∈ S.live b) (eq : G.Agrees (G.g x) ω η) :
    (A.pairsTest b x).near A γ ω ↔ (A.pairsTest b x).near A γ η := by
  refine A.trial_local _ ?_ eq
  intro u hu z vz e
  obtain ⟨hi,vc,edge⟩ := (S.arc (b:=b) (x:=x) (u:=u)).mp hu
  have v := S.valid.mpr ⟨hx,hi⟩
  have center : G.g x = G.g (cell b x u.1).1 := by
    simpa only [side_cell] using State.group_side v b
  have step := Board.edge_reach edge
  rw [center]
  rcases e with (((h | h) | h) | h) | h
  · exact Board.reach_mono (Board.edge_reach h) (by decide)
  · exact Board.reach_mono (Board.reach_trans step (Board.edge_reach h)) (by decide)
  · rw [State.group_index vz h,State.group_side v]
    exact G.reach_refl _ _
  · rw [State.group_index vz h]
    exact Board.reach_mono step (by decide)
  · rw [State.group_index vz h,← vc.2.2]
    exact Board.reach_mono step (by decide)

end Round

end
end ABSS
