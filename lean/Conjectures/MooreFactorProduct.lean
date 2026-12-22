import Conjectures.MooreFactorBasic
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! For a split monic factor, the resultant with its derivative is the
product of the signed differences over ordered pairs of distinct roots. -/

namespace MooreGap.Factor
open Finset Polynomial
noncomputable section

theorem ordered_product {q : ℝ[X]} (hm : q.Monic) (sp : q.Splits) {S : Finset ℝ}
    (roots : q.roots = S.val) :
    resultant q q.derivative = ∏ x ∈ S, ∏ y ∈ S.erase x, (x-y) := by
  rw [resultant_eq_prod_eval q _ _ le_rfl sp,hm.leadingCoeff,one_pow,one_mul,roots]
  change (∏ x ∈ S, eval x q.derivative) = _
  refine prod_congr rfl fun x hx => ?_
  have root : x ∈ q.roots := by rw [roots]; exact hx
  rw [sp.eval_root_derivative hm root,roots]
  rfl

theorem product_integer {p : ℤ[X]} (hm : p.Monic) (sp : (p.map (Int.castRingHom ℝ)).Splits)
    {S : Finset ℝ} (roots : (p.map (Int.castRingHom ℝ)).roots = S.val) :
    ∃ z : ℤ, ∏ x ∈ S, ∏ y ∈ S.erase x, (x-y) = (z:ℝ) := by
  let q := p.map (Int.castRingHom ℝ)
  refine ⟨resultant p p.derivative q.natDegree q.derivative.natDegree,?_⟩
  rw [← ordered_product (hm.map _) sp roots]
  change resultant q q.derivative q.natDegree q.derivative.natDegree =
    (Int.castRingHom ℝ) (resultant p p.derivative q.natDegree q.derivative.natDegree)
  rw [← resultant_map_map,← derivative_map]

end
end MooreGap.Factor
