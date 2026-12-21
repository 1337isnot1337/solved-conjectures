import Conjectures.EightCycleBoundaryDegree
import Conjectures.EightCycleBoundaryHits
import Conjectures.EightCycleBoundarySparse
import Conjectures.EightCycleBoundaryMiddles

namespace EightCycle.Boundary.Random
open Finset PCF Quad
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {t C D K E F : ℕ}

def Conditions (R : A → B → Prop) (t D K E F : ℕ) :=
  Degrees R t D ∧ Sparse R t ∧ Middles R t K ∧ Hits R t E F

theorem estimate (ha : Fintype.card A = t^192) (hb : Fintype.card B = t^192)
    (ht : 400 ≤ t) (hp : 1 ≤ C) (hc : C ≤ t) (hd : 8*C ≤ D)
    (hk : 8*D^2*C^2 ≤ K) (hf : 768*(E+2) ≤ F) :
    prob (fun w : A × B → Fin ((t^64)^2) => ¬Conditions (draw C t w) t D K E F) ≤ 1/8 := by
  have hD : 0 < D := by omega
  have hK : 1 ≤ K := le_trans (by positivity : 0 < 8*D^2*C^2) hk
  let G := fun w : A × B → Fin ((t^64)^2) => draw C t w
  let degrees := fun w => ¬Degrees (G w) t D
  let sparse := fun w => ¬Sparse (G w) t
  let hits := fun w => ¬Hits (G w) t E F
  let middles := fun w => Degrees (G w) t D ∧ ¬Middles (G w) t K
  have a : prob degrees ≤ 1/32 := degree_probability ha hb ht hp hc hd
  have b : prob sparse ≤ 1/32 := sparse_probability ha hb ht hc
  have c : prob hits ≤ 1/32 := hits_probability ha hb ht hc hf
  have d : prob middles ≤ 1/32 := middle_probability ha ht hc hk hK
  refine (prob_mono ?_).trans ((prob_or (fun w => degrees w ∨ sparse w)
    (fun w => middles w ∨ hits w)).trans ?_)
  · intro w bad
    by_contra! h
    have yes : Degrees (G w) t D := of_not_not h.1.1
    exact bad ⟨yes,of_not_not h.1.2,by_contra (fun no => h.2.1 ⟨yes,no⟩),of_not_not h.2.2⟩
  · linarith only [prob_or degrees sparse,prob_or middles hits,a,b,c,d]

theorem estimate_flip (ha : Fintype.card A = t^192) (hb : Fintype.card B = t^192)
    (ht : 400 ≤ t) (hp : 1 ≤ C) (hc : C ≤ t) (hd : 8*C ≤ D)
    (hk : 8*D^2*C^2 ≤ K) (hf : 768*(E+2) ≤ F) :
    prob (fun w : A × B → Fin ((t^64)^2) => ¬Conditions (flip (draw C t w)) t D K E F) ≤ 1/8 := by
  let e := (Equiv.prodComm A B).arrowCongr (Equiv.refl (Fin ((t^64)^2)))
  have h := estimate hb ha ht hp hc hd hk hf
  rw [← prob_equiv e] at h
  exact h

end
end EightCycle.Boundary.Random
