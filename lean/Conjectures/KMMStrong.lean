import Conjectures.KMMApprox

/-! # The functional calculus preserves strong limits -/

namespace KMM

open ContinuousLinearMap Filter Set Polynomial
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H} {f g : ℝ → ℝ} {K : Set ℝ}

section Strong

variable {a : ℕ → H →L[ℂ] H}

omit [CompleteSpace H] in
theorem strong_mul {b : ℕ → H →L[ℂ] H} {C : ℝ} (hC : ∀ n, ‖a n‖ ≤ C)
    (ha : ∀ x, Tendsto (fun n => a n x) atTop (𝓝 (A x)))
    (hb : ∀ x, Tendsto (fun n => b n x) atTop (𝓝 (B x))) (x : H) :
    Tendsto (fun n => a n (b n x)) atTop (𝓝 (A (B x))) := by
  have h1 : Tendsto (fun n => a n (b n x-B x)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => C*‖b n x-B x‖) (fun n => ?_) ?_
    · exact ((a n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _))
    · have := (tendsto_iff_norm_sub_tendsto_zero.mp (hb x)).const_mul C
      rwa [mul_zero] at this
  have := h1.add (ha (B x))
  rw [zero_add] at this
  exact this.congr fun n => by rw [map_sub, sub_add_cancel]

omit [CompleteSpace H] in
theorem strong_aeval {C : ℝ} (hC : ∀ n, ‖a n‖ ≤ C)
    (ha : ∀ x, Tendsto (fun n => a n x) atTop (𝓝 (A x))) (p : ℝ[X]) (x : H) :
    Tendsto (fun n => aeval (a n) p x) atTop (𝓝 (aeval A p x)) := by
  induction p using Polynomial.induction_on' generalizing x with
  | add p q hp hq => simpa only [map_add, add_apply] using (hp x).add (hq x)
  | monomial n c =>
    have hn : ∀ x, Tendsto (fun m => (a m^n) x) atTop (𝓝 ((A^n) x)) := by
      induction n with
      | zero => intro x; simp
      | succ n ih =>
        intro x
        simp only [pow_succ']
        exact strong_mul hC ha ih x
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact (hn x).const_smul c

/-- The calculus preserves strong limits when all spectra lie in one compact
set. -/
theorem strong_cfc (hK : IsCompact K) (hf : ContinuousOn f K) (hA : IsSelfAdjoint A)
    (hAK : spectrum ℝ A ⊆ K) (hs : ∀ n, IsSelfAdjoint (a n)) (hsK : ∀ n, spectrum ℝ (a n) ⊆ K)
    (ha : ∀ x, Tendsto (fun n => a n x) atTop (𝓝 (A x))) (x : H) :
    Tendsto (fun n => cfc f (a n) x) atTop (𝓝 (cfc f A x)) := by
  obtain ⟨C, hC⟩ : ∃ C, ∀ n, ‖a n‖ ≤ C := by
    obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
    refine ⟨max C 0, fun n => ?_⟩
    rw [← cfc_id ℝ (a n) (hs n)]
    exact norm_cfc_le (le_max_right _ _) fun s hs => (hC s (hsK n hs)).trans (le_max_left _ _)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hx : 0 < 3*(‖x‖+1) := by positivity
  obtain ⟨p, hp⟩ := cfc_near_polynomial (H := H) hK hf (div_pos hε hx)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (strong_aeval hC ha p x) (ε/3) (by positivity)
  have key : ε/(3*(‖x‖+1))*‖x‖ < ε/3 := by
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ hx (by norm_num)]
    nlinarith
  refine ⟨N, fun n hn => ?_⟩
  have h1 : ‖(cfc f (a n)-aeval (a n) p) x‖ < ε/3 :=
    ((le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hp _ (hs n) (hsK n))
      (norm_nonneg _))).trans_lt key
  have h2 : ‖(cfc f A-aeval A p) x‖ < ε/3 :=
    ((le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hp _ hA hAK) (norm_nonneg _))).trans_lt key
  have h3 := hN n hn
  rw [dist_eq_norm] at h3 ⊢
  have e : cfc f (a n) x-cfc f A x = (cfc f (a n)-aeval (a n) p) x
      +(aeval (a n) p x-aeval A p x)-(cfc f A-aeval A p) x := by
    simp only [sub_apply]; abel
  rw [e]
  calc
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ < ε := by linarith

end Strong

end KMM
