import Conjectures.FourierEdgesPrune
import Conjectures.FourierInfoObservation

/-! The law uniform on a finite subset has coordinate marginals given
by counting fibers. We will use its ambient type even on empty rows. -/

namespace FourierDim.Edges
open Finset Info
open scoped Classical
noncomputable section

variable {E G : Type} [DecidableEq E] [Fintype E]

def uniform (T : Finset E) (e : E) : ℝ :=
  if e ∈ T then (T.card:ℝ)⁻¹ else 0

theorem uniform_law {T : Finset E} (pos : 0 < (T.card:ℝ)) : Law (uniform T) := by
  refine ⟨fun e => ?_,?_⟩
  · unfold uniform
    split <;> positivity
  simp only [uniform,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  exact mul_inv_cancel₀ pos.ne'

theorem uniform_push [DecidableEq G] {Y : Finset G}
    (T : Finset E) (f : E → ↥Y) (π : E → G) (eq : ∀ e ∈ T, (f e).val = π e) (y : ↥Y) :
    push (uniform T) f y = ((T.filter fun e => π e = y.val).card:ℝ) / T.card := by
  calc
    _ = ∑ e, if e ∈ (T.filter fun e => π e = y.val) then (T.card:ℝ)⁻¹ else 0 := by
      refine sum_congr rfl fun e _ => ?_
      by_cases he : e ∈ T
      · simp [uniform,he,Subtype.ext_iff,eq e he]
      · simp [uniform,he]
    _ = _ := by
      simp only [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,div_eq_mul_inv]

end
end FourierDim.Edges
