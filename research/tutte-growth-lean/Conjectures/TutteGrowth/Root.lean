import Conjectures.TutteGrowth.Hull

/-!
# Removing one edge at the root

The two smaller problems mark the opposite end of the edge and pin the root, respectively.
Their product gives the tree recursion. The exact difference is a multiple of the sum over
edge sets that still connect the two ends after deletion. We use the signed connection
bound before taking absolute values.
-/

namespace TutteGrowth

open Finset

noncomputable def rootDen (w c t : ℝ) : ℝ := 1 + w + c * t

noncomputable def rootMap (w c t : ℝ) : ℝ := (1 + (c + w) * t) / rootDen w c t

noncomputable def rootFloor (w c : ℝ) : ℝ := 1 + w + min c 0

variable {w c : ℝ}

theorem rootFloor_pos (hw : 0 < w) (hc : -1 - w < c) : 0 < rootFloor w c := by
  unfold rootFloor
  rcases le_total c 0 with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

private theorem root_algebra {N R B P A X K : ℝ} (hN : N = X * (P * B))
    (hP : 0 < P) (hA : 0 < A) :
    (N + K * R) / (P * A) - X * (B / A) = K * (R / P) / A := by
  rw [hN]
  field_simp
  ring

variable {V : Type*} [Fintype V] [DecidableEq V] {s : Setoid V} {E : Finset (Sym2 V)}
  {v u : V} {ζ : V → ℝ}

noncomputable def rho (w c : ℝ) (s : Setoid V) (E : Finset (Sym2 V)) (ζ : V → ℝ) (v : V) : ℝ :=
  W₁ w c s E ζ v / W₀ w c s E ζ v

/-- The change to the opposite endpoint after removing an edge at the root. -/
noncomputable def mark (w c : ℝ) (ζ : V → ℝ) (u : V) : V → ℝ :=
  Function.update ζ u ((c + w) / c * ζ u)

theorem rho_pin :
    rho w c s E (Function.update ζ v 0) u = pU w c s E ζ v u / pP w c s E ζ v u := by
  rw [rho, W₁_pin', W₀_pin']

/-- The two-root hypothesis permits an anchor in place of either endpoint. -/
def Covered (c : ℝ) (s : Setoid V) (E : Finset (Sym2 V)) (ζ : V → ℝ) (v u : V) : Prop :=
  ∀ x, join s E v x ∨ join s E u x ∨ ∃ g, join s E g x ∧ Anchor c s E ζ g

theorem rootDen_lower (hw : 0 < w) (hc : -1 - w < c) (hS : Star c s E ζ)
    (hC : Covered c s E ζ v u) :
    rootFloor w c ≤ rootDen w c (rho w c s E (Function.update ζ v 0) u) := by
  have h : Hull w c s E (Function.update ζ v 0) u := by
    refine hull hw hc hS.pin fun x => ?_
    rcases hC x with h | h | ⟨g, h, ha⟩
    · exact .inr ⟨v, h, anchor_pin⟩
    · exact .inl h
    · exact .inr ⟨g, h, ha.pin⟩
  have hlin := h.2 (-c) (-(min c 0)) (neg_nonneg.mpr (min_le_right _ _)) fun F hF => by
    rcases (hS.pin (u := v)) with ⟨hneg, hmono⟩ | ⟨hpos, hmono⟩
    · rw [min_eq_left hneg.le]
      exact mul_le_of_le_one_right (neg_nonneg.mpr hneg.le) (hmono F hF u)
    · rw [min_eq_right hpos.le, neg_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hpos.le) (hmono F hF u)
  unfold rootFloor rootDen rho
  rw [← mul_div_assoc]
  have hdiv : min c 0 ≤ c * W₁ w c s E (Function.update ζ v 0) u /
      W₀ w c s E (Function.update ζ v 0) u := (le_div_iff₀ h.1).2 (by linarith only [hlin])
  exact add_le_add_right hdiv _

theorem W₀_attach (he : s(v, u) ∉ E) (hP : 0 < pP w c s E ζ v u) :
    W₀ w c s (insert s(v, u) E) ζ v =
      pP w c s E ζ v u * rootDen w c (rho w c s E (Function.update ζ v 0) u) := by
  rw [W₀_edge (u := u) (mem_insert_self _ _), erase_insert he, rootDen, rho_pin]
  field_simp

theorem W₁_attach (he : s(v, u) ∉ E) (hc : c ≠ 0) :
    W₁ w c s (insert s(v, u) E) ζ v =
      W₁ w c s E (mark w c ζ u) v + w * (1 - 1 / c) * pR w c s E ζ v u := by
  rw [W₁_edge (u := u) (mem_insert_self _ _), erase_insert he, mark, W₁_mark]
  field_simp
  ring

theorem W₀_mark_factor (hc : c ≠ 0) (hP : 0 < pP w c s E ζ v u) :
    W₀ w c s E (mark w c ζ u) v =
      pP w c s E ζ v u * (1 + (c + w) * rho w c s E (Function.update ζ v 0) u) := by
  rw [mark, W₀_mark, rho_pin]
  field_simp

/-- Exact recursion. The marked sum in the denominator is required to be nonzero. -/
theorem root_step (he : s(v, u) ∉ E) (hw : 0 < w) (hc : -1 - w < c)
    (hS : Star c s E ζ) (hC : Covered c s E ζ v u)
    (hM : W₀ w c s E (mark w c ζ u) v ≠ 0) :
    rho w c s (insert s(v, u) E) ζ v -
        rho w c s E (mark w c ζ u) v * rootMap w c (rho w c s E (Function.update ζ v 0) u) =
      w * (1 - 1 / c) * (pR w c s E ζ v u / pP w c s E ζ v u) /
        rootDen w c (rho w c s E (Function.update ζ v 0) u) := by
  have hc0 : c ≠ 0 := hS.elim (fun h => h.1.ne) (fun h => h.1.ne')
  have hP := pP_pos hw hc hS hC
  have hA := (rootFloor_pos hw hc).trans_le (rootDen_lower hw hc hS hC)
  rw [rho, W₀_attach he hP, W₁_attach he hc0, rootMap]
  refine root_algebra ?_ hP hA
  rw [← W₀_mark_factor hc0 hP, rho, div_mul_cancel₀ _ hM]

/-- A uniform absolute bound on the normalized signed connection sum. -/
theorem abs_pR_div (hw : 0 < w) (hc : -1 - w < c) (hS : Star c s E ζ)
    (hC : Covered c s E ζ v u) {m : ℝ} (hm : 0 ≤ m)
    (hF : ∀ F ⊆ E, join s F v u → |mono ζ (cls (join s F) v)| ≤ m) :
    |pR w c s E ζ v u / pP w c s E ζ v u| ≤ m := by
  have hP := pP_pos hw hc hS hC
  have hp := pR_le hw hc hS hC (t := 1) hm fun F h k => by
    rw [one_mul]
    exact (abs_le.mp (hF F h k)).2
  have hn := pR_le hw hc hS hC (t := -1) hm fun F h k => by
    rw [neg_one_mul]
    exact neg_le.mp (abs_le.mp (hF F h k)).1
  rw [abs_div, abs_of_pos hP, div_le_iff₀ hP, abs_le]
  constructor <;> linarith only [hp, hn]

/-- No count of the connecting edge sets appears in the bound. -/
theorem root_step_error (he : s(v, u) ∉ E) (hw : 0 < w) (hc : -1 - w < c)
    (hS : Star c s E ζ) (hC : Covered c s E ζ v u)
    (hM : W₀ w c s E (mark w c ζ u) v ≠ 0) {m : ℝ} (hm : 0 ≤ m)
    (hF : ∀ F ⊆ E, join s F v u → |mono ζ (cls (join s F) v)| ≤ m) :
    |rho w c s (insert s(v, u) E) ζ v -
        rho w c s E (mark w c ζ u) v * rootMap w c (rho w c s E (Function.update ζ v 0) u)| ≤
      |w * (1 - 1 / c)| * m / rootFloor w c := by
  have h := rootDen_lower hw hc hS hC
  have ha := rootFloor_pos hw hc
  rw [root_step he hw hc hS hC hM, abs_div, abs_of_pos (ha.trans_le h), abs_mul]
  refine div_le_div₀ (mul_nonneg (abs_nonneg _) hm) ?_ ha h
  exact mul_le_mul_of_nonneg_left (abs_pR_div hw hc hS hC hm hF) (abs_nonneg _)

end TutteGrowth
