import Conjectures.OddEquationSites

namespace OddEquation.Design
open Finset
noncomputable section

variable {B : Type} [Fintype B] {E : B → Law} (P : Design E)

variable (θ : B → ℝ) (e : Law)

omit [Fintype B] in
theorem site_form (s : Choice E e) (x : e.I → Arm P.k) :
    form e.a (fun i => P.location (s i,x i)) =
      score e.a s P.center + P.ρ*wave e.a (marks s) x := by
  rw [score,form,form,wave,marks,sum_filter,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Function.comp_apply,location]
  split <;> ring

omit [Fintype B] in
theorem site_product (s : Choice E e) (x : e.I → Arm P.k) :
    ∏ i, P.jump θ (s i,x i) =
      scaleProd θ s * phase (marks s) x * P.unitWeight^(e.d+1) := by
  simp only [jump,prod_mul_distrib,prod_const,card_univ,e.size,← prod_filter]
  rfl

def norm (b : B) : ℝ := P.unitWeight^((E b).d+1)

omit [Fintype B] in
theorem norm_pos (b : B) : 0 < P.norm b := pow_pos P.unit_pos _

theorem expansion (b : B) :
    volume (E b).a (E b).d P.location (P.jump θ) = P.norm b * P.total θ b := by
  classical
  let R := Equiv.arrowProdEquivProdArrow (E b).I (fun _ => Slot (Center E)) (fun _ => Arm P.k)
  rw [volume,← R.symm.sum_comp,Fintype.sum_prod_type,total,mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [weight,term,signed,mul_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  change (∏ i, P.jump θ (s i,x i)) * (signProduct (E b).a *
    cutPow (E b).d (-form (E b).a (fun i => P.location (s i,x i)))) = _
  rw [P.site_product θ (E b),P.site_form (E b),norm]
  ring

end
end OddEquation.Design
