import Conjectures.KMMApprox

/-! # Intertwining relations pass through the functional calculus -/

namespace KMM

open ContinuousLinearMap Filter Set Polynomial
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H} {f g : ℝ → ℝ} {K : Set ℝ}

omit [CompleteSpace H] in
theorem aeval_intertwine {T : H →L[ℂ] H} (h : A*T = T*B) (p : ℝ[X]) :
    aeval A p*T = T*aeval B p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, add_mul, mul_add, hp, hq]
  | monomial n c =>
    have hn : A^n*T = T*B^n := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, mul_assoc, h, ← mul_assoc, ih, mul_assoc, ← pow_succ]
    rw [aeval_monomial, aeval_monomial, mul_assoc, hn, ← mul_assoc, ← mul_assoc,
      Algebra.commutes c T]

/-- An intertwining relation passes through the calculus. -/
theorem cfc_intertwine (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) {T : H →L[ℂ] H}
    (h : A*T = T*B) (hf : ContinuousOn f (spectrum ℝ A ∪ spectrum ℝ B)) :
    cfc f A*T = T*cfc f B := by
  have hK : IsCompact (spectrum ℝ A ∪ spectrum ℝ B) :=
    (ContinuousFunctionalCalculus.isCompact_spectrum A).union
      (ContinuousFunctionalCalculus.isCompact_spectrum B)
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let δ := ε/(2*(‖T‖+1))
  have ht : 0 < 2*(‖T‖+1) := by positivity
  have hδ : 0 < δ := div_pos hε ht
  obtain ⟨p, hp⟩ := cfc_near_polynomial (H := H) hK hf hδ
  have h1 := hp A hA subset_union_left
  have h2 := hp B hB subset_union_right
  have e : cfc f A*T-T*cfc f B = (cfc f A-aeval A p)*T-T*(cfc f B-aeval B p) := by
    rw [sub_mul, mul_sub, aeval_intertwine h p]; abel
  rw [e]
  calc
    _ ≤ ‖cfc f A-aeval A p‖*‖T‖+‖T‖*‖cfc f B-aeval B p‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ ≤ δ*‖T‖+‖T‖*δ := by gcongr
    _ ≤ δ*(2*(‖T‖+1)) := by nlinarith
    _ = 0+ε := by rw [zero_add]; exact div_mul_cancel₀ _ ht.ne'

end KMM
