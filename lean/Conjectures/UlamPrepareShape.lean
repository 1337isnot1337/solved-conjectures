import Conjectures.UlamPrepareDefs

namespace Ulam.Moment
open Finset Function Filter Real Ulam.Many UnavoidablePartite UnavoidableBranching
open scoped Classical
noncomputable section

variable {n m k K : ℕ} {S T : Finset (Fin 3 → Fin n)} {Q : System (Fin n)}
    {z d : ℝ} {x y w : Fin n}

theorem protectable {e : Finset (Fin n)} (tr : e.card = 3)
    (clear : ¬corner Q z e) :
    ∃ t : Fin 3 → Fin n, edge t = e ∧ Protected Q z t := by
  obtain ⟨x,y,w,xy,xw,yw,rfl⟩ := card_eq_three.mp tr
  by_cases p : z ≤ (codegree Q {x,y}:ℝ)
  · have l : (codegree Q {x,w}:ℝ) < z := lt_of_not_ge fun a =>
      clear ⟨x,y,w,xy,xw,yw,rfl,p,a⟩
    have r : (codegree Q {y,w}:ℝ) < z := lt_of_not_ge fun a =>
      clear ⟨y,x,w,xy.symm,yw,xw,insert_comm _ _ _,by rw [pair_comm]; exact p,a⟩
    exact ⟨![x,w,y],by rw [vec_edge,pair_comm w y],l.le,
      show (codegree Q {w,y}:ℝ) ≤ z by rw [pair_comm]; exact r.le⟩
  by_cases q : z ≤ (codegree Q {x,w}:ℝ)
  · have r : (codegree Q {y,w}:ℝ) < z := lt_of_not_ge fun a =>
      clear ⟨w,x,y,xw.symm,yw.symm,xy,by rw [insert_comm w x, pair_comm w y],
        by rw [pair_comm]; exact q,by rw [pair_comm]; exact a⟩
    exact ⟨![x,y,w],vec_edge x y w,(lt_of_not_ge p).le,r.le⟩
  exact ⟨![y,x,w],by rw [vec_edge,insert_comm y x],
    show (codegree Q {y,x}:ℝ) ≤ z by rw [pair_comm]; exact (lt_of_not_ge p).le,
    (lt_of_not_ge q).le⟩

end
end Ulam.Moment
