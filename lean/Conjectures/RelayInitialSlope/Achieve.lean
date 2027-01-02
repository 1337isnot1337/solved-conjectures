import Conjectures.RelayInitialSlope.Blockcode

/-!
# Achievable rates from a block test

For an input block law and a deterministic report `J` of the relay block, the rate
`I(X^n; Y^n, J) / n` is achievable at pipe rate `H(J ∣ Y^n) / n`, also with time sharing.
-/

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace RelayInitialSlope

section entropy
variable {𝒳 𝒴 𝒵 𝒥 : Type*} [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵] [Fintype 𝒥]
  {W : 𝒳 → 𝒴 → ℝ} {V : 𝒳 → 𝒵 → ℝ} {P : 𝒳 → ℝ}

lemma push_tri_fst (hW : IsChannel W) (hV : IsChannel V) (P : 𝒳 → ℝ) :
    push (triLaw P W V) Prod.fst = P := by
  funext x₀
  unfold push
  rw [Fintype.sum_prod_type, sum_eq_single x₀]
  · simp only [ite_true, triLaw, Fintype.sum_prod_type, ← mul_sum, (hV _).sum_one, mul_one,
      (hW _).sum_one]
  · intro x _ hx; simp [hx]
  · simp

/-- Any report of the relay observation satisfies the channel and Markov conditions. -/
lemma tri_letter (hW : IsChannel W) (hV : IsChannel V) (hP : IsLaw P) (J : 𝒵 → 𝒥) :
    Letter W V (triLaw P W V) Prod.fst (fun ω => ω.2.1) (fun ω => ω.2.2) fun ω => J ω.2.2 := by
  have hp := triLaw_isLaw hP hW hV
  refine Letter.ofChannel hW hV (a := fun _ => ()) hp ?_ ?_
  · intro x₀ a₀ y₀ z₀
    have e1 : push (triLaw P W V) (Prod.fst ⋈ fun _ => ()) (x₀, a₀) = P x₀ := by
      rw [← congrFun (push_tri_fst hW hV P) x₀]
      unfold push; simp [pr, Prod.ext_iff]
    have e2 : push (triLaw P W V) (Prod.fst ⋈ (fun _ => ()) ⋈ (fun ω => ω.2.1) ⋈ fun ω => ω.2.2)
        (x₀, a₀, y₀, z₀) = triLaw P W V (x₀, y₀, z₀) := by
      unfold push
      rw [sum_eq_single (x₀, y₀, z₀)]
      · simp [pr]
      · rintro ⟨x, y, z⟩ _ h
        refine ite_eq_right fun h1 => h ?_
        simp only [pr_apply, Prod.mk.injEq] at h1 ⊢
        exact ⟨h1.1, h1.2.2.1, h1.2.2.2⟩
      · simp
    rw [e1, e2]; rfl
  · unfold Lq MIc Hc
    have e1 : H (triLaw P W V) ((fun ω => J ω.2.2) ⋈ Prod.fst ⋈ (fun _ => ()) ⋈ fun ω => ω.2.2) =
        H (triLaw P W V) (Prod.fst ⋈ (fun _ => ()) ⋈ fun ω => ω.2.2) := H_congr _ fun ω ω' => by
      simp only [pr_apply, Prod.mk.injEq]
      exact ⟨fun h => h.2, fun h => ⟨by rw [h.2.2], h⟩⟩
    have e2 : H (triLaw P W V) ((fun ω => J ω.2.2) ⋈ (fun ω => ω.2.1) ⋈ Prod.fst ⋈ (fun _ => ()) ⋈
        fun ω => ω.2.2) = H (triLaw P W V) ((fun ω => ω.2.1) ⋈ Prod.fst ⋈ (fun _ => ()) ⋈
        fun ω => ω.2.2) := H_congr _ fun ω ω' => by
      simp only [pr_apply, Prod.mk.injEq]
      exact ⟨fun h => h.2, fun h => ⟨by rw [h.2.2.2], h⟩⟩
    rw [e1, e2]; ring

/-- The information of the input and the destination block together with the report. -/
noncomputable def reportInfo (P : 𝒳 → ℝ) (W : 𝒳 → 𝒴 → ℝ) (V : 𝒳 → 𝒵 → ℝ) (J : 𝒵 → 𝒥) : ℝ :=
  MI (triLaw P W V) Prod.fst ((fun ω => ω.2.1) ⋈ fun ω => J ω.2.2)

/-- The conditional entropy of the report given the destination block. -/
noncomputable def reportCost (P : 𝒳 → ℝ) (W : 𝒳 → 𝒴 → ℝ) (V : 𝒳 → 𝒵 → ℝ) (J : 𝒵 → 𝒥) : ℝ :=
  Hc (triLaw P W V) (fun ω => J ω.2.2) fun ω => ω.2.1

/-- The conditional entropy of the report given the input block. -/
noncomputable def reportNoise (P : 𝒳 → ℝ) (W : 𝒳 → 𝒴 → ℝ) (V : 𝒳 → 𝒵 → ℝ) (J : 𝒵 → 𝒥) : ℝ :=
  Hc (triLaw P W V) (fun ω => J ω.2.2) Prod.fst

/-- **Identity (4)**, before subtracting the capacity. -/
theorem reportInfo_eq (hW : IsChannel W) (hV : IsChannel V) (hP : IsLaw P) (J : 𝒵 → 𝒥) :
    reportInfo P W V J = mutInfo P W + reportCost P W V J - reportNoise P W V J := by
  have h := tri_letter hW hV hP J
  have h1 := h.mutInfo_eq hW hV
  rw [push_tri_fst hW hV] at h1
  have h2 := h.markov
  have hp := h.law
  have h3 : Hc (triLaw P W V) (fun ω => ω.2.1) (Prod.fst ⋈ fun ω => J ω.2.2) =
      Hc (triLaw P W V) (fun ω => ω.2.1) Prod.fst := le_antisymm
    (Hc_anti hp _ fun _ _ e => (Prod.ext_iff.1 e).1) (h2.symm.le.trans
      (Hc_anti hp _ fun _ _ e => by simp only [pr_apply, Prod.mk.injEq] at e ⊢; tauto))
  rw [← h1]
  unfold reportInfo reportCost reportNoise MI
  unfold Hc at *
  have e1 : H (triLaw P W V) (Prod.fst ⋈ (fun ω => ω.2.1) ⋈ fun ω => J ω.2.2) =
      H (triLaw P W V) ((fun ω => ω.2.1) ⋈ Prod.fst ⋈ fun ω => J ω.2.2) := by hc
  have e2 : H (triLaw P W V) ((fun ω => J ω.2.2) ⋈ fun ω => ω.2.1) =
      H (triLaw P W V) ((fun ω => ω.2.1) ⋈ fun ω => J ω.2.2) := by hc
  have e3 : H (triLaw P W V) ((fun ω => J ω.2.2) ⋈ Prod.fst) =
      H (triLaw P W V) (Prod.fst ⋈ fun ω => J ω.2.2) := by hc
  have e4 : H (triLaw P W V) (Prod.fst ⋈ fun ω => ω.2.1) =
      H (triLaw P W V) ((fun ω => ω.2.1) ⋈ Prod.fst) := by hc
  rw [e1, e2, e3, e4]; linarith

lemma exists_weights (hW : IsChannel W) (hV : IsChannel V) (hP : IsLaw P) (J : 𝒵 → 𝒥) :
    ∃ G h, Weights P W V J G h ∧
      mean (triLaw P W V) (fun ω => Real.logb 2 (G ω.1 ω.2.1 (J ω.2.2))) = reportInfo P W V J ∧
      mean (triLaw P W V) (fun ω => -Real.logb 2 (h ω.2.1 (J ω.2.2))) = reportCost P W V J := by
  set p := triLaw P W V with hpd
  have hp : IsLaw p := triLaw_isLaw hP hW hV
  let x : 𝒳 × 𝒴 × 𝒵 → 𝒳 := Prod.fst
  let y : 𝒳 × 𝒴 × 𝒵 → 𝒴 := fun ω => ω.2.1
  let j : 𝒳 × 𝒴 × 𝒵 → 𝒥 := fun ω => J ω.2.2
  have hx : ∀ ω, mass p x ω = P ω.1 := fun ω => by
    rw [mass_eq_push, push_tri_fst hW hV]
  have s1 : ∀ y₀ j₀, ∑ x₀, push p (x ⋈ y ⋈ j) (x₀, y₀, j₀) = push p (y ⋈ j) (y₀, j₀) :=
    fun y₀ j₀ => by
      unfold push
      rw [sum_comm]
      refine sum_congr rfl fun ω _ => ?_
      by_cases h1 : y ω = y₀ ∧ j ω = j₀
      · simp [pr, h1]
      · simp [pr, h1]
  have s2 : ∀ y₀, ∑ j₀, push p (j ⋈ y) (j₀, y₀) = push p y y₀ := fun y₀ => by
    unfold push
    rw [sum_comm]
    refine sum_congr rfl fun ω _ => ?_
    by_cases h1 : y ω = y₀
    · simp [pr, h1]
    · simp [pr, h1]
  have n1 := (push_isLaw hp (y ⋈ j)).nonneg
  have n2 := (push_isLaw hp (j ⋈ y)).nonneg
  have n3 := (push_isLaw hp y).nonneg
  have n4 := (push_isLaw hp (x ⋈ y ⋈ j)).nonneg
  refine ⟨fun x₀ y₀ j₀ => push p (x ⋈ y ⋈ j) (x₀, y₀, j₀) / (P x₀ * push p (y ⋈ j) (y₀, j₀)),
    fun y₀ j₀ => push p (j ⋈ y) (j₀, y₀) / push p y y₀, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact fun x₀ y₀ j₀ => div_nonneg (n4 _) (mul_nonneg (hP.nonneg _) (n1 _))
  · intro y₀ j₀
    have h1 : ∀ x₀, P x₀ * (push p (x ⋈ y ⋈ j) (x₀, y₀, j₀) / (P x₀ * push p (y ⋈ j) (y₀, j₀))) ≤
        push p (x ⋈ y ⋈ j) (x₀, y₀, j₀) / push p (y ⋈ j) (y₀, j₀) := fun x₀ => by
      by_cases h0 : P x₀ = 0
      · rw [h0, zero_mul]; exact div_nonneg (n4 _) (n1 _)
      · rw [← mul_div_assoc, mul_div_mul_left _ _ h0]
    refine (sum_le_sum fun x₀ _ => h1 x₀).trans ?_
    rw [← sum_div, s1]; exact div_self_le_one _
  · exact fun y₀ j₀ => div_nonneg (n2 _) (n3 _)
  · intro y₀
    rw [← sum_div, s2]; exact div_self_le_one _
  · intro x₀ y₀ z₀ h0
    have h1 := mass_pos hp (x ⋈ y ⋈ j) (ω := (x₀, y₀, z₀)) h0
    have h2 := mass_pos hp (y ⋈ j) (ω := (x₀, y₀, z₀)) h0
    have h3 := mass_pos hp x (ω := (x₀, y₀, z₀)) h0
    rw [hx] at h3
    exact div_pos h1 (mul_pos h3 h2)
  · intro x₀ y₀ z₀ h0
    exact div_pos (mass_pos hp (j ⋈ y) (ω := (x₀, y₀, z₀)) h0) (mass_pos hp y (ω := (x₀, y₀, z₀)) h0)
  · have h1 : ∀ ω, p ω * Real.logb 2 (push p (x ⋈ y ⋈ j) (ω.1, ω.2.1, J ω.2.2) /
        (P ω.1 * push p (y ⋈ j) (ω.2.1, J ω.2.2))) = p ω * Real.logb 2 (mass p (x ⋈ y ⋈ j) ω) -
        p ω * Real.logb 2 (mass p x ω) - p ω * Real.logb 2 (mass p (y ⋈ j) ω) := fun ω => by
      rcases (hp.nonneg ω).eq_or_lt with h0 | h0
      · simp [← h0]
      · have h1 := mass_pos hp (x ⋈ y ⋈ j) h0
        have h2 := mass_pos hp (y ⋈ j) h0
        have h3 := mass_pos hp x h0
        rw [← hx, show push p (x ⋈ y ⋈ j) (ω.1, ω.2.1, J ω.2.2) = mass p (x ⋈ y ⋈ j) ω from rfl,
          show push p (y ⋈ j) (ω.2.1, J ω.2.2) = mass p (y ⋈ j) ω from rfl,
          Real.logb_div h1.ne' (mul_pos h3 h2).ne', Real.logb_mul h3.ne' h2.ne']; ring
    unfold mean
    rw [sum_congr rfl fun ω _ => h1 ω, sum_sub_distrib, sum_sub_distrib]
    unfold reportInfo MI H
    ring
  · unfold reportCost
    rw [Hc_eq hp]
    unfold mean
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun ω _ => by rw [mul_neg]; rfl

end entropy

end RelayInitialSlope
