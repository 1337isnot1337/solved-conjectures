import Conjectures.OddEquationMass

namespace OddEquation.Design
open Finset
noncomputable section

variable {B : Type} [Fintype B] {E : B → Law} (P : Design E)

variable {θ : B → ℝ} {ε : ℝ}

omit [Fintype B] in
theorem unit_le : P.unitWeight ≤ 1 := by
  have h : 1 ≤ (Fintype.card (Arm P.k):ℝ) := by exact_mod_cast (Fintype.card_pos (α:=Arm P.k))
  exact inv_le_one_of_one_le₀ h

omit [Fintype B] in
theorem perturb_le (hε : 0 ≤ ε) (hθ : ∀ b, |θ b| ≤ ε) (u : P.Site) :
    |P.perturb θ u| ≤ ε := by
  rcases u with ⟨u,x⟩
  cases u with
  | inl b => simpa [perturb,jump,front] using hε
  | inr j =>
    have h : |(E j.1).eps j.2| = 1 := by unfold Law.eps;split <;> simp
    simp only [perturb,jump,front,Pi.zero_apply,mul_zero,zero_mul,sub_zero,marked,ite_true,
      abs_mul,h,abs_alt,one_mul,mul_one,abs_of_pos P.unit_pos]
    exact (mul_le_of_le_one_right (abs_nonneg _) P.unit_le).trans (hθ _)

omit [Fintype B] in
theorem jump_le (hθ : ∀ b, |θ b| ≤ 1) (u : P.Site) : |P.jump θ u| ≤ 1 := by
  rcases u with ⟨u,x⟩
  cases u with
  | inl b =>
    simp only [jump,front,marked,Bool.false_eq_true,ite_false,mul_one,abs_mul,abs_neg,abs_bit,
      one_mul,abs_of_pos P.unit_pos]
    exact P.unit_le
  | inr j =>
    simpa [perturb,jump,front] using P.perturb_le zero_le_one hθ (.inr j,x)

theorem small {τ : ℝ} (ht : 0 < τ) (hu : τ ≤ 1) :
    ∃ θ, RationalVec θ ∧ (∀ b, |θ b| ≤ 1) ∧ (∑ u, |P.perturb θ u|) ≤ τ ∧
      ∀ b, 0 < P.gain θ b := by
  let m : ℝ := Fintype.card P.Site
  have hm : 1 ≤ m := by unfold m;exact_mod_cast (Fintype.card_pos (α:=P.Site))
  have hp : 0 < m := zero_lt_one.trans_le hm
  have he : 0 < τ / m := by positivity
  obtain ⟨θ,h,g⟩ := P.amplitudes he
  have hs (b : B) : |θ b| ≤ τ/m := by rw [abs_of_pos (h b).2.1];exact (h b).2.2
  refine ⟨θ,fun b => (h b).1,fun b => (hs b).trans ?_,?_,g⟩
  · exact (div_le_self ht.le hm).trans hu
  · calc
      _ ≤ ∑ _u : P.Site, τ/m := sum_le_sum fun u _ => P.perturb_le he.le hs u
      _ = τ := by rw [sum_const,card_univ,nsmul_eq_mul];exact mul_div_cancel₀ τ hp.ne'

end
end OddEquation.Design
