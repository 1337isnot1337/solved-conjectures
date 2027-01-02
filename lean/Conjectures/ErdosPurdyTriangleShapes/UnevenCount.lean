import Conjectures.ErdosPurdyTriangleShapes.Structure3
import Conjectures.ErdosPurdyTriangleShapes.Independence

/-!
# The isosceles count on two equal circles and a third one

`u` is the cosine of the chord angle on the two equal circles for the base of the triangles.
-/

namespace ErdosPurdyTriangleShapes

open Finset ErdosPurdyIsoscelesTriangles
open scoped Classical RealInnerProductSpace Real

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {o : E} {P : Fin 3 → Submodule ℝ E} {φ : Fin 3 → ℂ →ₗᵢ[ℝ] E} {ρ ρ' : ℝ}

/-- The cosine belonging to the radii. -/
noncomputable def cosOf (ρ ρ' : ℝ) : ℝ := (ρ' ^ 2 - ρ ^ 2) / (ρ ^ 2 + ρ' ^ 2)

lemma cosOf_kappa (hρ : 0 < ρ) : 2 * ρ ^ 2 / (ρ ^ 2 + ρ' ^ 2) = 1 - cosOf ρ ρ' := by
  unfold cosOf
  have : ρ ^ 2 + ρ' ^ 2 ≠ 0 := by positivity
  field_simp; ring

lemma cosOf_bounds (hρ : 0 < ρ) (hρ' : 0 < ρ') : -1 < cosOf ρ ρ' ∧ cosOf ρ ρ' < 1 := by
  unfold cosOf
  have h1 : 0 < ρ ^ 2 := by positivity
  have h2 : 0 < ρ' ^ 2 := by positivity
  constructor
  · rw [lt_div_iff₀ (by positivity)]; linarith
  · rw [div_lt_iff₀ (by positivity)]; linarith

lemma cosOf_ne (hρ : 0 < ρ) (hρ' : 0 < ρ') (h : ρ ≠ ρ') : cosOf ρ ρ' ≠ 0 := by
  unfold cosOf
  have h1 : 0 < ρ ^ 2 := by positivity
  rw [div_ne_zero_iff]
  refine ⟨fun h2 => h ?_, by positivity⟩
  exact (pow_left_inj₀ hρ.le hρ'.le two_ne_zero).1 (by linarith)

lemma two_nsmul_ne {θ : Real.Angle} (h1 : θ.cos ≠ 1) (h2 : θ.cos ≠ -1) : 2 • θ ≠ 0 := by
  intro h
  have h3 := nsmul_cos h
  rw [cos_mul_two] at h3
  have h4 : (θ.cos - 1) * (θ.cos + 1) = 0 := by linear_combination h3 / 2
  rcases mul_eq_zero.1 h4 with h5 | h5
  · exact h1 (by linarith)
  · exact h2 (by linarith)

/-- The raw count, with the contribution `B` of pairs on the third circle left open. -/
lemma uneven_raw (h : Circles P φ ![ρ, ρ, ρ']) {Q : E → E → E → Prop} (hQs : IsSym Q)
    (hQ : IsoClass Q (1 - cosOf ρ ρ')) {α Δ : Real.Angle} (hα : α.cos = cosOf ρ ρ')
    (hΔ : Δ.cos = -(1 + cosOf ρ ρ') / 2) (F : Fin 3 → Finset Real.Angle) (B : ℕ)
    (hB : ∀ j, j ≠ 2 → tri Q (arc (φ 2) o ρ' (F 2)) (arc (φ 2) o ρ' (F 2)) (arc (φ j) o ρ (F j)) =
      B * #(F j)) :
    ordCnt Q (conf φ o ![ρ, ρ, ρ'] F) = 6 * (#(F 0) * #(F 1) * #(F 2)) +
      3 * (pr α (F 0) * #(F 1) + pr qt (F 0) * #(F 2) + pr α (F 1) * #(F 0) +
        pr qt (F 1) * #(F 2) + B * (#(F 0) + #(F 1))) +
      ∑ i, (if 3 • Δ = 0 then 2 * ctr Δ (F i) else 6 * ctr Δ (F i)) := by
  have hρ : 0 < ρ := h.pos 0
  have hρ' : 0 < ρ' := h.pos 2
  obtain ⟨u1, u2⟩ := cosOf_bounds hρ hρ'
  have hκ : 0 < 1 - cosOf ρ ρ' := by linarith
  have hκ' : 1 - cosOf ρ ρ' = 2 * ρ ^ 2 / (ρ ^ 2 + ρ' ^ 2) := (cosOf_kappa hρ).symm
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hρ2' : 0 < ρ' ^ 2 := by positivity
  have h2Δ : 2 • Δ ≠ 0 := two_nsmul_ne (by rw [hΔ]; intro; linarith) (by rw [hΔ]; intro; linarith)
  have hpos := h.pos
  have hd : ∀ i j, i ≠ j → ∀ a b,
      dist (ept (φ i) o (![ρ, ρ, ρ'] i) a) (ept (φ j) o (![ρ, ρ, ρ'] j) b) ^ 2 =
        ![ρ, ρ, ρ'] i ^ 2 + ![ρ, ρ, ρ'] j ^ 2 := by
    intro i j hij a b
    rw [dist_sq_ortho (frame_inner h.frame hij (ept_onCirc (h.mem i) o (hpos i) a).1
      (ept_onCirc (h.mem j) o (hpos j) b).1), (ept_onCirc (h.mem i) o (hpos i) a).2,
      (ept_onCirc (h.mem j) o (hpos j) b).2]
  have hside : (1 - cosOf ρ ρ') * (ρ ^ 2 + ρ' ^ 2) = ρ ^ 2 + ρ ^ 2 := by
    rw [hκ', div_mul_cancel₀ _ (by positivity)]; ring
  have hqt : ∀ i j : Fin 3, i ≠ j → ![ρ, ρ, ρ'] i = ρ → ![ρ, ρ, ρ'] j = ρ' →
      tri Q (arc (φ i) o (![ρ, ρ, ρ'] i) (F i)) (arc (φ i) o (![ρ, ρ, ρ'] i) (F i))
        (arc (φ j) o (![ρ, ρ, ρ'] j) (F j)) = pr qt (F i) * #(F j) := by
    intro i j hij hi hj
    rw [hi, hj]
    refine tri_mixed hρ hρ' Q (F i) (F j) qt fun a b c => ?_
    rw [hQ.mixed hκ (h.frame.ortho i j hij) (h.mem i) (h.mem j) hρ hρ', cos_qt, hside]
    rw [show 1 - (ρ ^ 2 + ρ ^ 2) / (2 * ρ ^ 2) = 0 by field_simp; ring]
  have hal : ∀ i j : Fin 3, i ≠ j → ![ρ, ρ, ρ'] i = ρ → ![ρ, ρ, ρ'] j = ρ →
      tri Q (arc (φ i) o (![ρ, ρ, ρ'] i) (F i)) (arc (φ i) o (![ρ, ρ, ρ'] i) (F i))
        (arc (φ j) o (![ρ, ρ, ρ'] j) (F j)) = pr α (F i) * #(F j) := by
    intro i j hij hi hj
    rw [hi, hj]
    refine tri_mixed hρ hρ Q (F i) (F j) α fun a b c => ?_
    rw [hQ.mixed hκ (h.frame.ortho i j hij) (h.mem i) (h.mem j) hρ hρ, hα]
    rw [show 1 - (1 - cosOf ρ ρ') * (ρ ^ 2 + ρ ^ 2) / (2 * ρ ^ 2) = cosOf ρ ρ' by
      field_simp; ring]
  rw [h.ordCnt_conf hQs F
    (M := fun i j => if i = 2 then B else if j = 2 then pr qt (F i) else pr α (F i))
    (I := fun i => if 3 • Δ = 0 then 2 * ctr Δ (F i) else 6 * ctr Δ (F i))]
  · congr 1
    have e1 : e3 (fun i => #(F i)) = 6 * (#(F 0) * #(F 1) * #(F 2)) := by
      unfold e3
      simp only [Fin.sum_univ_three]
      simp
      ring
    rw [e1]
    congr 2
    simp only [Fin.sum_univ_three]
    simp
    ring
  · intro i j k hij hik hjk a b c
    have hne : ∀ i j : Fin 3, i ≠ j → ∀ a b,
        ept (φ i) o (![ρ, ρ, ρ'] i) a ≠ ept (φ j) o (![ρ, ρ, ρ'] j) b := by
      intro i j hij a b he
      have h1 := hd i j hij a b
      rw [he, dist_self] at h1
      have := hpos i
      have := hpos j
      have : 0 < ![ρ, ρ, ρ'] i ^ 2 + ![ρ, ρ, ρ'] j ^ 2 := by positivity
      rw [← h1] at this; simp at this
    rw [hQ, hd i j hij, hd j k hjk, hd k i hik.symm]
    refine ⟨hne i j hij a b, ?_⟩
    have hc : (i ≠ 2 ∧ j ≠ 2 ∧ k = 2) ∨ (j ≠ 2 ∧ k ≠ 2 ∧ i = 2) ∨ (k ≠ 2 ∧ i ≠ 2 ∧ j = 2) := by
      revert hij hik hjk; revert i j k; decide
    have hv : ∀ i : Fin 3, i ≠ 2 → ![ρ, ρ, ρ'] i = ρ := by intro i; fin_cases i <;> simp
    have hv2 : ![ρ, ρ, ρ'] 2 = ρ' := rfl
    have hside' : (1 - cosOf ρ ρ') * (ρ' ^ 2 + ρ ^ 2) = ρ ^ 2 + ρ ^ 2 := by
      rw [add_comm, hside]
    rcases hc with ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩
    · left; rw [hv i h1, hv j h2, hv2, hside]; exact ⟨add_comm _ _, rfl⟩
    · right; left; rw [hv j h1, hv k h2, hv2, hside]; exact ⟨add_comm _ _, rfl⟩
    · right; right; rw [hv k h1, hv i h2, hv2, hside]; exact ⟨add_comm _ _, rfl⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hal 0 1 (by decide) rfl rfl
    · exact hqt 0 2 (by decide) rfl rfl
    · exact hal 1 0 (by decide) rfl rfl
    · exact absurd rfl hij
    · exact hqt 1 2 (by decide) rfl rfl
    · exact hB 0 (by decide)
    · exact hB 1 (by decide)
    · exact absurd rfl hij
  · intro i
    exact tri_inner hQ hκ (φ i) o (hpos i) (by rw [hΔ]; ring) h2Δ (F i)

/-- Pairs on the third circle have a fixed chord angle. -/
lemma third_pairs (h : Circles P φ ![ρ, ρ, ρ']) {Q : E → E → E → Prop}
    (hQ : IsoClass Q (1 - cosOf ρ ρ')) {β : Real.Angle}
    (hβ : β.cos = 2 * cosOf ρ ρ' / (1 + cosOf ρ ρ')) (F : Fin 3 → Finset Real.Angle) :
    ∀ j, j ≠ 2 → tri Q (arc (φ 2) o ρ' (F 2)) (arc (φ 2) o ρ' (F 2)) (arc (φ j) o ρ (F j)) =
      pr β (F 2) * #(F j) := by
  intro j hj
  have hρ : 0 < ρ := h.pos 0
  have hρ' : 0 < ρ' := h.pos 2
  obtain ⟨u1, u2⟩ := cosOf_bounds hρ hρ'
  refine tri_mixed hρ' hρ Q (F 2) (F j) β fun a b c => ?_
  rw [hQ.mixed (by linarith) (h.frame.ortho 2 j hj.symm) (h.mem 2) (h.mem j) hρ' hρ, hβ]
  have : 1 - (1 - cosOf ρ ρ') * (ρ' ^ 2 + ρ ^ 2) / (2 * ρ' ^ 2) =
      2 * cosOf ρ ρ' / (1 + cosOf ρ ρ') := by
    have h1 : 1 + cosOf ρ ρ' = 2 * ρ' ^ 2 / (ρ ^ 2 + ρ' ^ 2) := by
      unfold cosOf
      have : ρ ^ 2 + ρ' ^ 2 ≠ 0 := by positivity
      field_simp; ring
    rw [h1, ← cosOf_kappa hρ]
    unfold cosOf
    have : ρ ^ 2 + ρ' ^ 2 ≠ 0 := by positivity
    have : ρ' ^ 2 + ρ ^ 2 ≠ 0 := by positivity
    field_simp; ring
  rw [this]

/-- No chord of the third circle works when its radius is too small. -/
lemma third_pairs_zero (h : Circles P φ ![ρ, ρ, ρ']) {Q : E → E → E → Prop}
    (hQ : IsoClass Q (1 - cosOf ρ ρ')) (hu : cosOf ρ ρ' < -1 / 3) (F : Fin 3 → Finset Real.Angle) :
    ∀ j, j ≠ 2 → tri Q (arc (φ 2) o ρ' (F 2)) (arc (φ 2) o ρ' (F 2)) (arc (φ j) o ρ (F j)) =
      0 * #(F j) := by
  intro j hj
  have hρ : 0 < ρ := h.pos 0
  have hρ' : 0 < ρ' := h.pos 2
  obtain ⟨u1, u2⟩ := cosOf_bounds hρ hρ'
  rw [zero_mul]
  refine tri_mixed_zero hρ' hρ Q (F 2) (F j) fun a b c => ?_
  rw [hQ.mixed (by linarith) (h.frame.ortho 2 j hj.symm) (h.mem 2) (h.mem j) hρ' hρ]
  intro hc
  have h1 : -1 ≤ (a - b).cos := by
    rw [← Real.Angle.cos_toReal]; exact Real.neg_one_le_cos _
  rw [hc, ← cosOf_kappa hρ] at h1
  have e : 2 * ρ ^ 2 / (ρ ^ 2 + ρ' ^ 2) * (ρ' ^ 2 + ρ ^ 2) / (2 * ρ' ^ 2) = ρ ^ 2 / ρ' ^ 2 := by
    have : ρ' ^ 2 + ρ ^ 2 ≠ 0 := by positivity
    have : ρ ^ 2 + ρ' ^ 2 ≠ 0 := by positivity
    field_simp; ring
  rw [e] at h1
  have h2 : ρ ^ 2 ≤ 2 * ρ' ^ 2 := by
    rw [← div_le_iff₀ (by positivity)]; linarith
  unfold cosOf at hu
  rw [div_lt_iff₀ (by positivity)] at hu
  linarith

/-- The main terms of the count, with `c` pairs on the third circle. -/
noncomputable def unevenMain (α : Real.Angle) (F : Fin 3 → Finset Real.Angle) (c : ℕ) : ℕ :=
  #(F 0) * #(F 1) * #(F 2) + sh α (F 0) * #(F 1) + sh qt (F 0) * #(F 2) + sh α (F 1) * #(F 0) +
    sh qt (F 1) * #(F 2) + c * (#(F 0) + #(F 1))

lemma uneven_le_aux (F : Fin 3 → Finset Real.Angle) (α Δ : Real.Angle) {N B c : ℕ}
    (hB : B ≤ 2 * c)
    (hN : 6 * N = 6 * (#(F 0) * #(F 1) * #(F 2)) +
      3 * (pr α (F 0) * #(F 1) + pr qt (F 0) * #(F 2) + pr α (F 1) * #(F 0) +
        pr qt (F 1) * #(F 2) + B * (#(F 0) + #(F 1))) +
      ∑ i, (if 3 • Δ = 0 then 2 * ctr Δ (F i) else 6 * ctr Δ (F i))) :
    N ≤ unevenMain α F c + ∑ i, ctr Δ (F i) := by
  have h1 : ∑ i, (if 3 • Δ = 0 then 2 * ctr Δ (F i) else 6 * ctr Δ (F i)) ≤
      6 * ∑ i, ctr Δ (F i) := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => by split_ifs <;> omega
  have a1 := Nat.mul_le_mul_right #(F 1) (pr_le α (F 0))
  have a2 := Nat.mul_le_mul_right #(F 2) (pr_le qt (F 0))
  have a3 := Nat.mul_le_mul_right #(F 0) (pr_le α (F 1))
  have a4 := Nat.mul_le_mul_right #(F 2) (pr_le qt (F 1))
  have a5 := Nat.mul_le_mul_right (#(F 0) + #(F 1)) hB
  rw [mul_assoc] at a1 a2 a3 a4 a5
  unfold unevenMain
  omega

variable {τ : Target}

theorem uneven_le (h : Circles P φ ![ρ, ρ, ρ']) (hQ : IsoClass (τ.Q (E := E)) (1 - cosOf ρ ρ'))
    {α β Δ : Real.Angle} (hα : α.cos = cosOf ρ ρ') (hΔ : Δ.cos = -(1 + cosOf ρ ρ') / 2)
    (hβ : β.cos = 2 * cosOf ρ ρ' / (1 + cosOf ρ ρ')) (F : Fin 3 → Finset Real.Angle) :
    τ.N (conf φ o ![ρ, ρ, ρ'] F) ≤ unevenMain α F (sh β (F 2)) + ∑ i, ctr Δ (F i) := by
  refine uneven_le_aux F α Δ (pr_le β (F 2)) ?_
  rw [← τ.ordCnt_eq_N]
  exact uneven_raw h τ.isSym hQ hα hΔ F _ (third_pairs h hQ hβ F)

theorem uneven_le_zero (h : Circles P φ ![ρ, ρ, ρ'])
    (hQ : IsoClass (τ.Q (E := E)) (1 - cosOf ρ ρ')) {α Δ : Real.Angle} (hα : α.cos = cosOf ρ ρ')
    (hΔ : Δ.cos = -(1 + cosOf ρ ρ') / 2) (hu : cosOf ρ ρ' < -1 / 3)
    (F : Fin 3 → Finset Real.Angle) :
    τ.N (conf φ o ![ρ, ρ, ρ'] F) ≤ unevenMain α F 0 + ∑ i, ctr Δ (F i) := by
  refine uneven_le_aux F α Δ (Nat.zero_le _) ?_
  rw [← τ.ordCnt_eq_N]
  exact uneven_raw h τ.isSym hQ hα hΔ F _ (third_pairs_zero h hQ hu F)

theorem uneven_eq (h : Circles P φ ![ρ, ρ, ρ']) (hQ : IsoClass (τ.Q (E := E)) (1 - cosOf ρ ρ'))
    {α β Δ : Real.Angle} (hα : α.cos = cosOf ρ ρ') (hΔ : Δ.cos = -(1 + cosOf ρ ρ') / 2)
    (hβ : β.cos = 2 * cosOf ρ ρ' / (1 + cosOf ρ ρ')) (h1 : 2 • α ≠ 0) (h2 : 2 • β ≠ 0)
    (h3 : 3 • Δ ≠ 0) (F : Fin 3 → Finset Real.Angle) :
    τ.N (conf φ o ![ρ, ρ, ρ'] F) = unevenMain α F (sh β (F 2)) + ∑ i, ctr Δ (F i) := by
  have h4 := uneven_raw h τ.isSym hQ hα hΔ F _ (third_pairs (o := o) h hQ hβ F)
  simp only [ite_eq_right h3] at h4
  rw [τ.ordCnt_eq_N, pr_eq h1, pr_eq h1, pr_eq h2, pr_eq two_qt_ne, pr_eq two_qt_ne, ← mul_sum] at h4
  unfold unevenMain
  simp only [mul_assoc] at h4 ⊢
  omega

end ErdosPurdyTriangleShapes
