import Conjectures.PathPairCompare
import Conjectures.PathPairUnite
import Conjectures.PathPairMainUpper
import Conjectures.PathPairReserveUpper

namespace PathPair
open Finset Filter SimpleGraph
open scoped Classical
noncomputable section

/-- The same degree bound works for partial matchings at odd orders. -/
theorem upper_all {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ W : SimpleGraph (Fin n), PathPairable W ∧
      (W.maxDegree:ℝ) ≤ (1+ε)*D n := by
  have eta : 0 < ε/2 := half_pos he
  obtain ⟨δ,pd,sd,reserve⟩ := reserve_upper eta
  filter_upwards [main_upper eta pd sd,reserve,Packing.room eta] with n main extra room
  obtain ⟨G,a,first⟩ := main
  obtain ⟨H,c,last⟩ := extra
  have fit : 2 + 2*G.maxDegree*H.maxDegree < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact room _ _ a c
  obtain ⟨W,pair,bound⟩ := Packing.together (G:=G) (H:=H) (u:=10*δ*n) first last fit
  refine ⟨W,pair,?_⟩
  have h : (W.maxDegree:ℝ) ≤ G.maxDegree + (H.maxDegree:ℝ) := by exact_mod_cast bound
  linarith only [a,c,h]

theorem upper : Upper := by
  intro ε he
  filter_upwards [upper_all he] with n h
  exact fun _ => h

end
end PathPair
