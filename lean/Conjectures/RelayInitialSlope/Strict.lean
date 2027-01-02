import Conjectures.RelayInitialSlope.Compare

/-!
# The strict linear converse

When the unit-slope test fails, a single-letter inequality bounds both the capacity and the
one-auxiliary threshold by `C + s R` with `s < 1`.
-/

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace RelayInitialSlope

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
  {W : X → Y → ℝ} {V : X → Z → ℝ} {T : Y → Z → ℝ} {Ps : X → ℝ}

section average
variable {Ω S 𝒰 : Type*} [Fintype Ω] [Fintype S] [Fintype 𝒰] {p : Ω → ℝ}

/-- The conditional law of `f` given the value `w` of `u`, uniform when this value has probability
zero. -/
noncomputable def given (p : Ω → ℝ) (f : Ω → S) (u : Ω → 𝒰) (w : 𝒰) : S → ℝ := cond p f u w (unif S)

lemma given_isLaw [Nonempty S] (hp : IsLaw p) (f : Ω → S) (u : Ω → 𝒰) (w : 𝒰) : IsLaw (given p f u w) :=
  cond_isLaw hp f u w unif_isLaw

lemma push_mul_given (hp : IsLaw p) (f : Ω → S) (u : Ω → 𝒰) (w : 𝒰) (s : S) :
    push p u w * given p f u w s = push p (f ⋈ u) (s, w) := by
  have h := cond_mul hp f u w (unif S) s
  refine h.trans (sum_congr rfl fun ω _ => ?_)
  by_cases h1 : f ω = s <;> by_cases h2 : u ω = w <;> simp [pr, h1, h2]

/-- Averages of functions of `f` and `u` through the conditional laws. -/
lemma sum_given (hp : IsLaw p) (f : Ω → S) (u : Ω → 𝒰) (φ : S → 𝒰 → ℝ) :
    ∑ w, push p u w * ∑ s, given p f u w s * φ s w = ∑ ω, p ω * φ (f ω) (u ω) := by
  have h := sum_push p (f ⋈ u) fun v => φ v.1 v.2
  rw [Fintype.sum_prod_type_right] at h
  refine Eq.trans (sum_congr rfl fun w _ => ?_) h
  rw [mul_sum]
  exact sum_congr rfl fun s _ => by rw [← push_mul_given hp, mul_assoc]

lemma given_apply (hp : IsLaw p) (f : Ω → S) (u : Ω → 𝒰) {ω : Ω} (h : 0 < p ω) :
    given p f u (u ω) (f ω) = mass p (f ⋈ u) ω / mass p u ω := cond_apply hp f u (unif S) h

/-- The average divergence of the conditional laws from references depending on the condition. -/
lemma avg_dv (hp : IsLaw p) (f : Ω → S) (u : Ω → 𝒰) (b : 𝒰 → S → ℝ)
    (hb : ∀ ω, 0 < p ω → b (u ω) (f ω) ≠ 0) :
    ∑ w, push p u w * dv (given p f u w) (b w) =
      -Hc p f u - ∑ ω, p ω * Real.logb 2 (b (u ω) (f ω)) := by
  have h := sum_given hp f u fun s w => Real.logb 2 (given p f u w s / b w s)
  refine Eq.trans h ?_
  rw [Hc_eq hp, neg_neg, ← sum_sub_distrib]
  refine sum_congr rfl fun ω _ => ?_
  rcases (hp.nonneg ω).eq_or_lt with h0 | h0
  · simp [← h0]
  · rw [given_apply hp f u h0, Real.logb_div (div_pos (mass_pos hp _ h0) (mass_pos hp _ h0)).ne'
      (hb ω h0)]; ring

end average

section letter
variable {Ω 𝒰 : Type*} [Fintype Ω] [Fintype 𝒰] {p : Ω → ℝ} {x : Ω → X} {y : Ω → Y} {z : Ω → Z}
  {u : Ω → 𝒰}

lemma Letter.y_given (h : Letter W V p x y z u) (hW : IsChannel W) (hV : IsChannel V) :
    Hc p y x = -∑ ω, p ω * Real.logb 2 (W (x ω) (y ω)) := by
  refine Hc_eq_cross h.law _ fun ω _ => ?_
  have e1 : mass p (y ⋈ x) ω = push p (x ⋈ y) (x ω, y ω) := by
    rw [show (x ω, y ω) = (x ⋈ y) ω from rfl, ← mass_eq_push]
    exact congrFun (mass_congr _ fun _ _ => by simp only [pr_apply, Prod.mk.injEq]; tauto) _
  rw [e1, h.xy hW hV, mass_eq_push]; rfl

lemma Letter.z_given (h : Letter W V p x y z u) (hW : IsChannel W) (hV : IsChannel V) :
    Hc p z x = -∑ ω, p ω * Real.logb 2 (V (x ω) (z ω)) := by
  refine Hc_eq_cross h.law _ fun ω _ => ?_
  have e1 : mass p (z ⋈ x) ω = push p (x ⋈ z) (x ω, z ω) := by
    rw [show (x ω, z ω) = (x ⋈ z) ω from rfl, ← mass_eq_push]
    exact congrFun (mass_congr _ fun _ _ => by simp only [pr_apply, Prod.mk.injEq]; tauto) _
  rw [e1, h.xz hW hV, mass_eq_push]; rfl

lemma Letter.pos (h : Letter W V p x y z u) {ω : Ω} (hω : 0 < p ω) :
    W (x ω) (y ω) ≠ 0 ∧ V (x ω) (z ω) ≠ 0 := by
  have h1 := mass_pos h.law (x ⋈ y ⋈ z) hω
  rw [mass_eq_push] at h1
  have h2 : push p (x ⋈ y ⋈ z) ((x ⋈ y ⋈ z) ω) = push p x (x ω) * (W (x ω) (y ω) * V (x ω) (z ω)) :=
    h.joint _ _ _
  rw [h2] at h1
  have h3 := right_ne_zero_of_mul h1.ne'
  exact ⟨left_ne_zero_of_mul h3, right_ne_zero_of_mul h3⟩

/-- Given the auxiliary, the destination letter is the output of `W` for the conditional input law. -/
lemma Letter.given_y (h : Letter W V p x y z u) (hW : IsChannel W) (hV : IsChannel V) {w : 𝒰}
    (hw : push p u w ≠ 0) : given p y u w = out (given p x u w) W := by
  have hp := h.law
  have hm : Hc p y (x ⋈ u) = Hc p y x := le_antisymm
    (Hc_anti hp _ fun _ _ e => (Prod.ext_iff.1 e).1) (h.markov.symm.le.trans
      (Hc_anti hp _ fun _ _ e => by simp only [pr_apply, Prod.mk.injEq] at e ⊢; tauto))
  have hcr : -∑ ω, p ω * Real.logb 2 (W (x ω) (y ω)) ≤ Hc p y (x ⋈ u) := by
    rw [hm, h.y_given hW hV]
  -- the joint law factorizes
  have hle : ∀ x₀, ∀ y₀ ∈ (univ : Finset Y), push p (y ⋈ x ⋈ u) (y₀, x₀, w) ≤
      push p (x ⋈ u) (x₀, w) * W x₀ y₀ := by
    intro x₀ y₀ _
    have h0 := (push_isLaw hp (y ⋈ x ⋈ u)).nonneg (y₀, x₀, w)
    rcases h0.eq_or_lt with h0 | h0
    · rw [← h0]; exact mul_nonneg ((push_isLaw hp _).nonneg _) ((hW _).nonneg _)
    obtain ⟨ω, -, h5⟩ := exists_ne_zero_of_sum_ne_zero h0.ne'
    have h6 : (y ⋈ x ⋈ u) ω = (y₀, x₀, w) := by
      by_contra h; exact h5 (ite_eq_right h)
    rw [ite_eq_left h6] at h5
    have hω : 0 < p ω := (hp.nonneg _).lt_of_ne h5.symm
    have := mass_eq_of_cross hp (f := y) (g := x ⋈ u) (fun y xa => W xa.1 y)
      (fun yz xa => (hW _).nonneg _) (fun xa t => (hW _).sum_le t)
      (fun ω hω => ((hW _).nonneg _).lt_of_ne (h.pos hω).1.symm) hcr hω
    rw [mass_eq_push, mass_eq_push, h6] at this
    simp only [pr_apply, Prod.mk.injEq] at h6
    rw [this]
    simp only [pr_apply, h6.1, h6.2.1, h6.2.2, le_refl]
  have hsum : ∀ x₀, ∑ y₀, push p (y ⋈ x ⋈ u) (y₀, x₀, w) = push p (x ⋈ u) (x₀, w) := fun x₀ => by
    unfold push
    rw [sum_comm]
    refine sum_congr rfl fun ω _ => ?_
    by_cases h1 : x ω = x₀ ∧ u ω = w
    · simp [pr, h1]
    · simp [pr, h1]
  funext y₀
  refine mul_left_cancel₀ hw ?_
  rw [push_mul_given hp]
  unfold out
  rw [mul_sum]
  have h1 : push p (y ⋈ u) (y₀, w) = ∑ x₀, push p (y ⋈ x ⋈ u) (y₀, x₀, w) := by
    unfold push
    rw [sum_comm]
    refine sum_congr rfl fun ω _ => ?_
    by_cases h1 : y ω = y₀ ∧ u ω = w
    · simp [pr, h1]
    · have h2 : ∀ x₀, ¬ (y ω = y₀ ∧ x ω = x₀ ∧ u ω = w) := fun z₀ h => h1 ⟨h.1, h.2.2⟩
      simp [pr, h1, h2]
  rw [h1]
  refine sum_congr rfl fun x₀ _ => ?_
  have h2 := eq_of_sum_le (hle x₀) (by rw [hsum, ← mul_sum, (hW _).sum_one, mul_one]) (mem_univ y₀)
  rw [← h2, ← push_mul_given hp, mul_assoc]

/-- The average divergence of the relay letter from the output of `V` for the conditional input law is
at most `I(U; Z ∣ X)`. -/
lemma Letter.avg_relay (h : Letter W V p x y z u) (hW : IsChannel W) (hV : IsChannel V) :
    ∑ w, push p u w * dv (given p z u w) (out (given p x u w) V) ≤ MIc p u z x := by
  have hp := h.law
  have hX : Nonempty X := by
    obtain ⟨ω, -, -⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := p)
      (by rw [hp.sum_one]; exact one_ne_zero)
    exact ⟨x ω⟩
  have lp : ∀ ω, 0 < p ω → 0 < given p x u (u ω) (x ω) := fun ω hω => by
    rw [given_apply hp x u hω]; exact div_pos (mass_pos hp _ hω) (mass_pos hp _ hω)
  have vp : ∀ ω, 0 < p ω → 0 < V (x ω) (z ω) := fun ω hω =>
    ((hV _).nonneg _).lt_of_ne (h.pos hω).2.symm
  have ol := fun w => out_isLaw (given_isLaw hp x u w) hV
  have op : ∀ ω, 0 < p ω → 0 < out (given p x u (u ω)) V (z ω) := fun ω hω =>
    sum_pos' (fun x₀ _ => mul_nonneg ((given_isLaw hp x u _).nonneg _) ((hV _).nonneg _))
      ⟨x ω, mem_univ _, mul_pos (lp ω hω) (vp ω hω)⟩
  rw [avg_dv hp z u _ fun ω hω => (op ω hω).ne']
  have h1 := Hc_le_cross hp (f := x) (g := z ⋈ u)
    (fun x₀ v => given p x u v.2 x₀ * V x₀ v.1 / out (given p x u v.2) V v.1)
    (fun x₀ v => div_nonneg (mul_nonneg ((given_isLaw hp x u _).nonneg _) ((hV _).nonneg _))
      ((ol _).nonneg _))
    (fun v t => by
      rw [← sum_div]
      refine div_le_one_of_le₀ ?_ ((ol _).nonneg _)
      exact sum_le_sum_of_subset_of_nonneg (subset_univ t) fun x₀ _ _ =>
        mul_nonneg ((given_isLaw hp x u _).nonneg _) ((hV _).nonneg _))
    (fun ω hω => div_pos (mul_pos (lp ω hω) (vp ω hω)) (op ω hω))
  have h2 : -∑ ω, p ω * Real.logb 2 (given p x u ((z ⋈ u) ω).2 (x ω) * V (x ω) ((z ⋈ u) ω).1 /
      out (given p x u ((z ⋈ u) ω).2) V ((z ⋈ u) ω).1) =
      Hc p x u + Hc p z x + ∑ ω, p ω * Real.logb 2 (out (given p x u (u ω)) V (z ω)) := by
    rw [h.z_given hW hV, Hc_eq hp]
    simp only [← sum_neg_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun ω _ => ?_
    rcases (hp.nonneg ω).eq_or_lt with h0 | h0
    · simp [← h0]
    · simp only [pr_apply]
      rw [Real.logb_div (mul_pos (lp ω h0) (vp ω h0)).ne' (op ω h0).ne',
        Real.logb_mul (lp ω h0).ne' (vp ω h0).ne', given_apply hp x u h0]; ring
  rw [h2] at h1
  unfold MIc
  unfold Hc at *
  have e1 : H p (x ⋈ z ⋈ u) = H p (z ⋈ u ⋈ x) := by hc
  have e2 : H p (x ⋈ u) = H p (u ⋈ x) := by hc
  have e3 : H p (u ⋈ z ⋈ x) = H p (z ⋈ u ⋈ x) := by hc
  rw [e1, e2] at h1
  rw [e3]
  linarith

end letter

end RelayInitialSlope
