import Conjectures.ABSSBudget
import Conjectures.ABSSProbTail

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

namespace Trial
open Real
variable {I : Type} {S : State G} {D : Trial V I} {A : Round S} {τ : ℝ}

theorem Sparse.rare (h : D.Sparse A τ) {η t : ℝ} (ht : 0 ≤ t) (hp : 0 ≤ τ)
    (ht' : t*τ*A.K^2 ≤ 1) (hη : 2*t*τ*A.K^4 ≤ η) :
    chance (law (prop A.P A.θ)) (fun ω => ¬D.near A η ω) ≤
      2*exp (-(t*η)/2) := by
  have s := h.pos
  have u : 0 ≤ τ * D.scale * A.K^2 := by positivity
  have l : t / D.scale * (τ * D.scale * A.K^2) ≤ 1 := by
    convert ht' using 1
    field_simp
  have main := survive_tail (p:=prop A.P A.θ) A.prop_pos (prop_sum _ _)
    (fun i hi => (h.bounded i hi).1) (h.loss hp) h.charge u
    (div_nonneg ht s.le) l (η * D.scale)
  rw [← total_eq,mean] at main
  refine (chance_mono (law_nonneg A.prop_pos)
    (fun ω hx => (not_le.mp (show ¬ (|D.total A ω - D.expected A| ≤ η * D.scale) from hx)).le)).trans
      (main.trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [exp_le_exp]
  calc
    _ = t^2*τ*A.K^4 - t*η := by field_simp
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hη ht]

end Trial

end
end ABSS
