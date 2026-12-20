import Conjectures.ABSSRejectDefs
import Conjectures.ABSSProbLinear

namespace ABSS.Reject
open Finset Real
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {P : V → V → ℝ}
variable {L : Cell V → Cell V → Prop} {U : Finset (Cell V)} {θ H u γ : ℝ}

omit [DecidableEq V] in
theorem positive (hp : ∀ z i, 0 ≤ P z i) (hr : ∀ z, ∑ i, P z i ≤ 1)
    (ht : 0 ≤ θ) (ht' : θ ≤ 1) (z : V) (o : Option V) :
    0 ≤ prop P θ z o := by
  cases o with
  | none =>
    rw [prop,sub_nonneg]
    exact (mul_le_mul_of_nonneg_left (hr z) ht).trans (by simpa using ht')
  | some i => exact mul_nonneg ht (hp _ _)

omit [DecidableEq V] in
theorem restricted (P : V → V → ℝ) (U : Finset (Cell V)) (E : Cell V → Prop) :
    risk P (fun a => a ∈ U ∧ E a) = ∑ a ∈ U, if E a then P a.1 a.2 else 0 := by
  nth_rw 2 [show U = univ.filter (· ∈ U) by ext; simp]
  rw [sum_filter,Fintype.sum_prod_type,risk]
  refine sum_congr rfl fun z _ => sum_congr rfl fun i _ => ?_
  by_cases h : (z,i) ∈ U <;> simp [h]

omit [DecidableEq V] in
theorem risk_set (P : V → V → ℝ) (U : Finset (Cell V)) :
    risk P (fun a => a ∈ U) = ∑ a ∈ U, P a.1 a.2 := by
  simpa using restricted P U (fun _ => True)

omit [DecidableEq V] in
theorem risk_bound (hp : ∀ z i, 0 ≤ P z i) (U : Finset (Cell V)) {E F : Cell V → Prop}
    (sub : ∀ a, E a → F a) :
    (∑ a ∈ U, if E a then P a.1 a.2 else 0) ≤ risk P F := by
  rw [← restricted, risk,risk]
  refine sum_le_sum fun z _ => sum_le_sum fun i _ => ?_
  split
  · next h => exact le_of_eq (ite_eq_left (sub _ h.2)).symm
  · split
    · exact hp _ _
    · exact le_rfl

end
end ABSS.Reject
