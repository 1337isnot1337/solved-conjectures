import Conjectures.ErdosPurdyTriangleShapes.Construct

/-!
# Upper bounds for every target

For large sets every target stays below the balanced equilateral score, apart from the exceptional
isosceles targets in dimension six.  Equality forces an equilateral target.
-/

namespace ErdosPurdyTriangleShapes

open Finset ErdosPurdyIsoscelesTriangles
open scoped Classical RealInnerProductSpace Real

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {τ : Target} {r : ℕ}

lemma scores_le (hr : 3 ≤ r) {n : ℕ} (hn : max 10000 (100 * r) ≤ n) {u : Fin r → ℕ}
    (hu : ∑ i, u i = n) : rigidScore n u ≤ rigidScore n (balanced r n) ∧
      regularScore n u ≤ regularScore n (balanced r n) := by
  have b0 : Best 0 n (balanced r n) := (best_iff (by norm_num) hr hn).2 ⟨Equiv.refl _, rfl⟩
  have b1 : Best 1 n (balanced r n) := (best_iff (by norm_num) hr hn).2 ⟨Equiv.refl _, rfl⟩
  have h1 := b0.2 u hu
  have h2 := b1.2 u hu
  have e1 := six_rigid hu
  have e2 := six_rigid b0.1
  have e3 := six_regular hu
  have e4 := six_regular b1.1
  constructor <;> omega

lemma balanced_sum (hr : 3 ≤ r) {n : ℕ} (hn : max 10000 (100 * r) ≤ n) :
    ∑ i, balanced r n i = n :=
  ((best_iff (t := 0) (by norm_num) hr hn).2 ⟨Equiv.refl _, rfl⟩).1

lemma rigid_le_regular (n : ℕ) (u : Fin r → ℕ) : rigidScore n u ≤ regularScore n u :=
  Nat.le_add_right _ _

/-- Some set of the same size has the largest count for the target. -/
lemma exists_ext (τ : Target) (S : Finset E) :
    ∃ S' : Finset E, #S' = #S ∧ τ.Ext S' ∧ τ.N S ≤ τ.N S' := by
  have hb : ∀ S' : Finset E, #S' = #S → τ.N S' ≤ #S ^ 3 := by
    intro S' h
    have h1 := τ.ordCnt_eq_N S'
    have h2 : ordCnt (τ.Q (E := E)) S' ≤ #S' ^ 3 := by
      unfold ordCnt
      refine (card_filter_le _ _).trans (le_of_eq ?_)
      rw [card_product, card_product]; ring
    rw [h] at h2; omega
  obtain ⟨M, ⟨⟨S', h1, h2⟩, hM⟩⟩ : ∃ M, (∃ S' : Finset E, #S' = #S ∧ τ.N S' = M) ∧
      ∀ M', (∃ S' : Finset E, #S' = #S ∧ τ.N S' = M') → M' ≤ M := by
    have hne : {M | ∃ S' : Finset E, #S' = #S ∧ τ.N S' = M}.Nonempty := ⟨_, S, rfl, rfl⟩
    have hbd : BddAbove {M | ∃ S' : Finset E, #S' = #S ∧ τ.N S' = M} :=
      ⟨#S ^ 3, by rintro _ ⟨S', h, rfl⟩; exact hb S' h⟩
    exact ⟨_, Nat.sSup_mem hne hbd, fun M' h => le_csSup hbd h⟩
  exact ⟨S', h1, fun S'' h => h2 ▸ hM _ ⟨S'', h.trans h1, rfl⟩, h2 ▸ hM _ ⟨S, rfl, rfl⟩⟩

lemma OnCircles.le {S : Finset E} {ω : ℝ} (h : OnCircles r S ω) (hr : 3 ≤ r)
    (hn : max 10000 (100 * r) ≤ #S) (he : τ.Equi) :
    (τ.L = {1} → τ.a ^ 2 = 2 * ω ^ 2 → τ.N S ≤ rigidScore #S (balanced r #S)) ∧
      (τ.L = Set.Ioi 0 → τ.N S ≤ regularScore #S (balanced r #S)) := by
  obtain ⟨P, φ, o, F, hc, hS, h4⟩ := h
  have hsum : ∑ i, #(F i) = #S := by rw [hS, hc.card_conf]
  refine ⟨fun hL hω => ?_, fun hL => ?_⟩
  · refine le_trans ?_ (scores_le hr hn hsum).1
    have := N_rigid_le (o := o) hc hL he hω F hsum
    rwa [← hS] at this
  · refine le_trans ?_ (scores_le hr hn hsum).2
    have := N_regular_le (o := o) hc hL he F hsum h4
    rwa [← hS] at this

/-- When the third radius is small the count stays below the equilateral score. -/
lemma uneven_small {S : Finset E} {P : Fin 3 → Submodule ℝ E} {φ : Fin 3 → ℂ →ₗᵢ[ℝ] E} {o : E}
    {ρ ρ' : ℝ} {F : Fin 3 → Finset Real.Angle} (h : Uneven τ S P φ o ρ ρ' F)
    (hL : τ.L = Set.Ioi 0) (hn : 10000 ≤ #S) (hu : cosOf ρ ρ' ≤ -1 / 3) :
    τ.N S < regularScore #S (balanced 3 #S) := by
  have hsum : ∑ i, #(F i) = #S := by rw [h.eq, h.circ.card_conf]
  have hsum' : #(F 0) + #(F 1) + #(F 2) = #S := by rw [← hsum, Fin.sum_univ_three]
  have hs : Even3 F := ⟨by omega, fun i => by rw [hsum']; exact ⟨h.low i, h.high i⟩⟩
  have hρ : 0 < ρ := h.circ.pos 0
  have hρ' : 0 < ρ' := h.circ.pos 2
  obtain ⟨u1, u2⟩ := cosOf_bounds hρ hρ'
  have hα := cos_alphaOf u1.le u2.le
  set α := alphaOf (cosOf ρ ρ') with hαdef
  have hΔ := cos_alphaOf (u := -(1 + cosOf ρ ρ') / 2) (by linarith) (by linarith)
  set Δ := alphaOf (-(1 + cosOf ρ ρ') / 2) with hΔdef
  obtain ⟨g, f, hg, hf, hgf, hside⟩ := h.legs
  have hQ := τ.isoClass (E := E) hL hside
  rw [hgf, cosOf_kappa hρ] at hQ
  refine lt_of_lt_of_le ?_ (scores_le le_rfl (by omega) hsum).2
  by_contra hno
  push Not at hno
  have hbound : ∃ c, 2 * c ≤ #(F 2) + 1 ∧ τ.N S ≤ unevenMain α F c + ∑ i, ctr Δ (F i) := by
    rcases hu.lt_or_eq with hu | hu
    · refine ⟨0, by omega, ?_⟩
      rw [h.eq]
      exact uneven_le_zero h.circ hQ hα hΔ hu F
    · refine ⟨(#(F 2) + 1) / 2, by omega, ?_⟩
      have hβ : ((π : ℝ) : Real.Angle).cos = 2 * cosOf ρ ρ' / (1 + cosOf ρ ρ') := by
        rw [Real.Angle.cos_coe_pi, hu]; norm_num
      have h1 : pr ((π : ℝ) : Real.Angle) (F 2) ≤ #(F 2) := by
        unfold pr
        have h2 : -((π : ℝ) : Real.Angle) = (π : ℝ) := Real.Angle.neg_coe_pi
        simp only [h2, or_self]
        rw [card_diff]; exact sh_le _ _
      rw [h.eq]
      refine uneven_le_aux F α Δ (B := pr ((π : ℝ) : Real.Angle) (F 2)) (by omega) ?_
      rw [← τ.ordCnt_eq_N]
      exact uneven_raw h.circ τ.isSym hQ hα hΔ F _ (third_pairs h.circ hQ hβ F)
  obtain ⟨c, hc1, hc2⟩ := hbound
  have hvec : ![#(F 0), #(F 1), #(F 2)] = fun i => #(F i) := by funext i; fin_cases i <;> rfl
  have hhigh : ∀ i, (1000 * ctr Δ (F i) : ℤ) ≤ 334 * (#(F 0) + #(F 1) + #(F 2)) := fun i => by
    have h1 := ctr_le Δ (F i)
    have h2 := (hs.2 i).2
    exact_mod_cast (Nat.mul_le_mul_left 1000 h1).trans h2
  have h2 := (hs.2 2).1
  have h1 := main_linear (α := α) hs (c := c) (by omega) 3 (by norm_num)
    (by linarith [hhigh 0, hhigh 1, hhigh 2]) (by rw [hsum', hvec]; exact hno.trans hc2)
  have b0 := eps_bounds #(F 0)
  have b1 := eps_bounds #(F 1)
  have b2 := eps_bounds #(F 2)
  omega

/-- An isosceles configuration that reaches the equilateral score. -/
lemma uneven_large {S : Finset E} {P : Fin 3 → Submodule ℝ E} {φ : Fin 3 → ℂ →ₗᵢ[ℝ] E} {o : E}
    {ρ ρ' : ℝ} {F : Fin 3 → Finset Real.Angle} (h : Uneven τ S P φ o ρ ρ' F)
    (hL : τ.L = Set.Ioi 0) (hn : 1000000 ≤ #S)
    (hN : regularScore #S (balanced 3 #S) ≤ τ.N S) {k J : ℤ} (hk : (#S : ℤ) = 12 * k + J)
    (hJ : -6 ≤ J ∧ J ≤ 6) :
    J ≠ 0 ∧ -3 ≤ J ∧ J ≤ 3 ∧ ∃ α : Real.Angle, Angs α (betaOf α.cos) (deltaOf α.cos) ∧
      α.cos = cosOf ρ ρ' ∧ α = alphaOf (cosOf ρ ρ') ∧
      (τ.N S ≤ unevenTotal α (betaOf α.cos) (deltaOf α.cos) F) ∧
      ∃ L : ℕ, L = Nat.card (lev qt α) ∧ (L : ℤ) ∣ 4 * k ∧ 4 ∣ L ∧ 8 ≤ L ∧
        (2 * L : ℤ) ≤ 4 * k + 1 ∧
        (unevenTotal α (betaOf α.cos) (deltaOf α.cos) F : ℤ) ≤ base (4 * k) J + tt3 J - 4 * L ∧
        (base (4 * k) J + tt3 J - 4 * L ≤ unevenTotal α (betaOf α.cos) (deltaOf α.cos) F →
          WinData α (betaOf α.cos) (deltaOf α.cos) F L (4 * k) J) := by
  have hsum : ∑ i, #(F i) = #S := by rw [h.eq, h.circ.card_conf]
  have hsum' : #(F 0) + #(F 1) + #(F 2) = #S := by rw [← hsum, Fin.sum_univ_three]
  have hs : Even3 F := ⟨by omega, fun i => by rw [hsum']; exact ⟨h.low i, h.high i⟩⟩
  have hρ : 0 < ρ := h.circ.pos 0
  have hρ' : 0 < ρ' := h.circ.pos 2
  obtain ⟨u1, u2⟩ := cosOf_bounds hρ hρ'
  have hu : -1 / 3 < cosOf ρ ρ' := by
    by_contra hu
    exact absurd hN (not_le.2 (uneven_small h hL (by omega) (not_lt.1 hu)))
  have hα := cos_alphaOf u1.le u2.le
  set α := alphaOf (cosOf ρ ρ') with hαdef
  have ha : Angs α (betaOf α.cos) (deltaOf α.cos) :=
    angs_of (by rw [hα]; exact hu) (by rw [hα]; exact u2) (by rw [hα]; exact cosOf_ne hρ hρ' h.ne)
  obtain ⟨g, f, hg, hf, hgf, hside⟩ := h.legs
  have hQ := τ.isoClass (E := E) hL hside
  rw [hgf, cosOf_kappa hρ] at hQ
  have h1 : τ.N S ≤ unevenTotal α (betaOf α.cos) (deltaOf α.cos) F := by
    conv_lhs => rw [h.eq]
    exact uneven_le h.circ hQ hα (by rw [← hα]; exact ha.delta) (by rw [← hα]; exact ha.beta) F
  obtain ⟨a1, a2, a3, h2⟩ := uneven_bound ha hs hsum' hn hk hJ (hN.trans h1)
  exact ⟨a1, a2, a3, α, ha, hα, rfl, h1, h2⟩

/-- Congruence: every target stays below the rigid score, with equality only if equilateral. -/
theorem congruence_upper (hr : 3 ≤ r) (hE : Module.finrank ℝ E = 2 * r) :
    ∃ N : ℕ, ∀ (τ : Target) (S : Finset E), N ≤ #S → τ.L = {1} →
      τ.N S ≤ rigidScore #S (balanced r #S) ∧
        (τ.N S = rigidScore #S (balanced r #S) → τ.Equi) := by
  have hstr : ∃ N : ℕ, ∀ (τ : Target) (S : Finset E), N ≤ #S → τ.Ext S → High r τ S → τ.L = {1} →
      τ.Equi ∧ ∃ ω, OnCircles r S ω ∧ (τ.L = {1} → τ.a ^ 2 = 2 * ω ^ 2) := by
    rcases hr.eq_or_lt with h | h
    · subst h
      obtain ⟨N, hN⟩ := structure_three (E := E) hE
      refine ⟨N, fun τ S h1 h2 h3 hL => ?_⟩
      rcases hN τ S h1 h2 h3 with h | h
      · exact h
      · exact absurd hL h.2.1
    · obtain ⟨N, hN⟩ := structure_four (E := E) h hE
      exact ⟨N, fun τ S h1 h2 h3 _ => hN τ S h1 h2 h3⟩
  obtain ⟨N, hN⟩ := hstr
  refine ⟨max N (max 10000 (100 * r)), fun τ S hS hL => ?_⟩
  have hS2 := le_of_max_le_right hS
  obtain ⟨S', h1, h2, h3⟩ := exists_ext τ S
  by_cases hh : High r τ S'
  · obtain ⟨he, ω, hc, hω⟩ := hN τ S' (by rw [h1]; exact le_of_max_le_left hS) h2 hh hL
    have := (hc.le hr (by rw [h1]; exact hS2) he).1 hL (hω hL)
    rw [h1] at this
    exact ⟨h3.trans this, fun _ => he⟩
  · unfold High at hh
    push Not at hh
    obtain ⟨u, hu, hlt⟩ := hh
    rw [h1] at hu hlt
    have h4 := (scores_le hr hS2 hu).1
    exact ⟨by omega, fun h5 => by omega⟩

/-- Similarity from dimension eight on. -/
theorem similarity_upper_four (hr : 4 ≤ r) (hE : Module.finrank ℝ E = 2 * r) :
    ∃ N : ℕ, ∀ (τ : Target) (S : Finset E), N ≤ #S → τ.L = Set.Ioi 0 →
      τ.N S ≤ regularScore #S (balanced r #S) ∧
        (τ.N S = regularScore #S (balanced r #S) → τ.Equi) := by
  obtain ⟨N, hN⟩ := structure_four (E := E) hr hE
  refine ⟨max N (max 10000 (100 * r)), fun τ S hS hL => ?_⟩
  have hS2 := le_of_max_le_right hS
  obtain ⟨S', h1, h2, h3⟩ := exists_ext τ S
  have hr3 : 3 ≤ r := by omega
  by_cases hh : High r τ S'
  · obtain ⟨he, ω, hc, -⟩ := hN τ S' (by rw [h1]; exact le_of_max_le_left hS) h2 hh
    have := (hc.le hr3 (by rw [h1]; exact hS2) he).2 hL
    rw [h1] at this
    exact ⟨h3.trans this, fun _ => he⟩
  · unfold High at hh
    push Not at hh
    obtain ⟨u, hu, hlt⟩ := hh
    rw [h1] at hu hlt
    have h4 := (scores_le hr3 hS2 hu).1
    have h5 := rigid_le_regular #S (balanced r #S)
    exact ⟨by omega, fun h5 => by omega⟩

/-- Similarity in dimension six: an equilateral target, a smaller count, or the exception. -/
theorem similarity_upper_three (hE : Module.finrank ℝ E = 6) :
    ∃ N : ℕ, ∀ (τ : Target) (S : Finset E), N ≤ #S → τ.L = Set.Ioi 0 → ∀ k J : ℤ,
      (#S : ℤ) = 12 * k + J → -6 ≤ J → J ≤ 6 →
      (τ.Equi ∧ τ.N S ≤ regularScore #S (balanced 3 #S)) ∨
      (¬ τ.Equi ∧ τ.N S < regularScore #S (balanced 3 #S)) ∨
      (¬ τ.Equi ∧ J ≠ 0 ∧ -3 ≤ J ∧ J ≤ 3 ∧ ∃ L : ℕ, (L : ℤ) ∣ 4 * k ∧ 4 ∣ L ∧ 8 ≤ L ∧
        (2 * L : ℤ) ≤ 4 * k + 1 ∧ (τ.N S : ℤ) ≤ base (4 * k) J + tt3 J - 4 * L) := by
  obtain ⟨N, hN⟩ := structure_three (E := E) hE
  refine ⟨max N 1000000, fun τ S hS hL k J hk hJ1 hJ2 => ?_⟩
  have hS2 := le_of_max_le_right hS
  obtain ⟨S', h1, h2, h3⟩ := exists_ext τ S
  by_cases hh : High 3 τ S'
  · rcases hN τ S' (by rw [h1]; exact le_of_max_le_left hS) h2 hh with
      ⟨he, ω, hc, -⟩ | ⟨he, -, P, φ, o, ρ, ρ', F, hU⟩
    · have := (hc.le le_rfl (by omega) he).2 hL
      rw [h1] at this
      exact Or.inl ⟨he, h3.trans this⟩
    · right
      by_cases hlt : τ.N S < regularScore #S (balanced 3 #S)
      · exact Or.inl ⟨he, hlt⟩
      · obtain ⟨a1, a2, a3, α, -, -, -, b1, L, -, a5, a6, a7, a8, a9, -⟩ :=
          uneven_large hU hL (by omega) (by rw [h1]; exact (not_lt.1 hlt).trans h3)
            (by rw [h1]; exact hk) ⟨hJ1, hJ2⟩
        refine Or.inr ⟨he, a1, a2, a3, L, a5, a6, a7, a8, le_trans ?_ a9⟩
        exact_mod_cast h3.trans b1
  · unfold High at hh
    push Not at hh
    obtain ⟨u, hu, hlt⟩ := hh
    rw [h1] at hu hlt
    have h4 := (scores_le le_rfl (by omega) hu).1
    have h5 := rigid_le_regular #S (balanced 3 #S)
    by_cases he : τ.Equi
    · exact Or.inl ⟨he, by omega⟩
    · exact Or.inr (Or.inl ⟨he, by omega⟩)

end ErdosPurdyTriangleShapes
