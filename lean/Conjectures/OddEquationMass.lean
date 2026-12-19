import Conjectures.OddEquationSites

namespace OddEquation.Design
open Finset
noncomputable section

variable {B : Type} [Fintype B] {E : B → Law} (P : Design E)

variable (θ : B → ℝ)

omit [Fintype B] in
theorem marked_moment {d : ℕ} (hd : d < P.k) (j : Center E) :
    ∑ x, P.jump θ (.inr j,x)*(P.location (.inr j,x))^d = 0 := by
  simp only [jump,location,base,marked,ite_true]
  simp_rw [show ∀ a b c t : ℝ, a*b*c*t = a*c*(b*t) by intros;ring]
  rw [← mul_sum,affine_moment hd,mul_zero]

theorem jump_moment {d : ℕ} (hd : d ≤ 1) :
    ∑ u, P.jump θ u * (P.location u)^d = -1 + 0^d := by
  rw [P.site_sum]
  have h : ∀ j : Center E, (∑ x, P.jump θ (.inr j,x)*(P.location (.inr j,x))^d) = 0 :=
    fun j => P.marked_moment θ (by have := P.large j.1;have := (E j.1).lower;omega) j
  simp only [h,sum_const_zero,add_zero]
  simp only [jump,location,front,marked,base,bit_true,bit_false,Bool.false_eq_true,
    ite_true,ite_false,add_zero,neg_neg,one_pow,mul_one,one_mul,neg_one_mul,
    sum_const,card_univ,nsmul_eq_mul,mul_neg,← mul_assoc,P.unit_mass]

theorem jump_sum : ∑ u, P.jump θ u = 0 := by
  simpa using P.jump_moment θ (d:=0) (by decide)

theorem jump_first : ∑ u, P.jump θ u * P.location u = -1 := by
  simpa using P.jump_moment θ (d:=1) le_rfl

def perturb (θ : B → ℝ) (u : P.Site) := P.jump θ u - P.jump 0 u

theorem perturb_sum : ∑ u, P.perturb θ u = 0 := by
  simp only [perturb,sum_sub_distrib,P.jump_sum,sub_zero]

theorem perturb_first : ∑ u, P.perturb θ u * P.location u = 0 := by
  simp only [perturb,sub_mul,sum_sub_distrib,P.jump_first,sub_self]

omit [Fintype B] in
theorem jump_scale (t : ℝ) (u : P.Site) :
    P.jump (fun b => t*θ b) u = P.jump 0 u + t*P.perturb θ u := by
  rcases u with ⟨u,x⟩
  cases u <;> simp [perturb,jump,front,marked]
  ring

theorem eval_zero {n : ℕ} (j : Fin n) : eval P.location (P.jump 0) n j = 1 := by
  rw [eval,P.site_sum]
  simp [jump,location,front,base,marked,grid,after,j.isLt]
  simpa using P.unit_mass

theorem eval_scale (t : ℝ) {n : ℕ} (j : Fin n) :
    eval P.location (P.jump (fun b => t*θ b)) n j =
      1 + t*eval P.location (P.perturb θ) n j := by
  simp only [eval,P.jump_scale,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  exact congrArg (· + _) (P.eval_zero j)

end
end OddEquation.Design
