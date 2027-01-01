import Conjectures.ErdosPurdyTriangleShapes.Similar

/-!
# Uniqueness of the exceptional point sets

For every exceptional shape the sets reaching the exceptional score are similar to each other, and
sets for different shapes are not similar.
-/

namespace ErdosPurdyTriangleShapes

open Finset ErdosPurdyIsoscelesTriangles
open scoped Classical RealInnerProductSpace Real

set_option linter.unusedSectionVars false

/-! ### The angles -/

section Angles

variable {α β Δ : Real.Angle} (ha : Angs α β Δ) (hl : 0 < addOrderOf α) [Fintype (lev qt α)]
  {F : Fin 3 → Finset Real.Angle} {L : ℕ} {m J : ℤ}
include ha hl

lemma moved_unit (h : WinData α β Δ F L m J) (hL : L = Fintype.card (lev qt α)) {f : ℕ}
    (hm : m = f * L) (hf : 4 ≤ f) {s : ℤ} (hs : -1 ≤ s ∧ s ≤ 1) {i : Fin 3} (hi : i ≠ 2)
    (hc : (#(F i) : ℤ) = m + s) :
    ∃ c, Moved c (cols (lev qt α) Δ (lens _ f s)) (F i) := by
  have e1 := h.quarter i hi
  have e2 := h.chord i hi
  have e3 := h.column i hi
  have e4 := eps_bounds #(F i)
  have h5 := ha.ord5 hl
  have h8 := (ha.lev_card hl).2
  rw [Nat.card_eq_fintype_card] at h8
  have hpart : ∀ x ∈ F i, ∀ y ∈ F i, ¬ FullAt (lev qt α) (F i) x → ¬ FullAt (lev qt α) (F i) y →
      y - x ∈ lev qt α := by
    intro x hx y hy hnx hny
    rcases full_or_partial (a := α) four_qt two_qt_ne (by omega) (F := F i) (by omega) with
      hf | ⟨-, -, p, -, -, hp⟩
    · exact absurd (hf x hx) hnx
    · have := sub_mem (hp y hy hny) (hp x hx hnx)
      rwa [sub_sub_sub_cancel_right] at this
  exact block_form (ha.delta_free hl) hf hs (by rw [hc, hm, hL]) (by omega) hpart
    (by rw [← hL]; exact e3)

/-- Up to exchanging the unit circles the angles are turned or reflected standard angles. -/
lemma moved_win (h : WinData α β Δ F L m J) (hL : L = Fintype.card (lev qt α)) {f : ℕ}
    (hm : m = f * L) (hf : 4 ≤ f) : ∃ e : Equiv.Perm (Fin 3),
      (e = Equiv.refl _ ∨ e = Equiv.swap 0 1) ∧
        ∃ c : Fin 3 → Real.Angle, ∀ i, Moved (c i) (winF α β Δ f J #(F 2) i) (F (e i)) := by
  have hs : -1 ≤ sg J ∧ sg J ≤ 1 := by unfold sg; split_ifs <;> omega
  have h0 : -1 ≤ (0 : ℤ) ∧ (0 : ℤ) ≤ 1 := by norm_num
  obtain ⟨c2, h2⟩ := path_form (ha.beta_free hl) h.path
  have mv := fun {s : ℤ} (hs : -1 ≤ s ∧ s ≤ 1) {i : Fin 3} (hi : i ≠ 2) =>
    moved_unit ha hl h hL hm hf hs hi
  rcases h.sizes with ⟨a0, a1⟩ | ⟨a0, a1⟩
  · obtain ⟨c0, b0⟩ := mv h0 (i := 0) (by decide) (by rw [a0, add_zero])
    obtain ⟨c1, b1⟩ := mv hs (i := 1) (by decide) a1
    refine ⟨Equiv.refl _, Or.inl rfl, ![c0, c1, c2], fun i => ?_⟩
    fin_cases i
    · exact b0
    · exact b1
    · exact Or.inr h2
  · obtain ⟨c0, b0⟩ := mv h0 (i := 1) (by decide) (by rw [a1, add_zero])
    obtain ⟨c1, b1⟩ := mv hs (i := 0) (by decide) a0
    refine ⟨Equiv.swap 0 1, Or.inr rfl, ![c0, c1, c2], fun i => ?_⟩
    fin_cases i
    · exact b0
    · exact b1
    · exact Or.inr h2

end Angles

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma conf_perm {r : ℕ} (φ : Fin r → ℂ →ₗᵢ[ℝ] E) (o : E) (ρ : Fin r → ℝ)
    (F : Fin r → Finset Real.Angle) (e : Equiv.Perm (Fin r)) :
    conf (φ ∘ e) o (ρ ∘ e) (F ∘ e) = conf φ o ρ F := by
  ext x
  unfold conf
  simp only [mem_biUnion, mem_univ, true_and, Function.comp_apply]
  exact ⟨fun ⟨i, h⟩ => ⟨e i, h⟩, fun ⟨i, h⟩ => ⟨e.symm i, by simpa using h⟩⟩

lemma Circles.perm {r : ℕ} {P : Fin r → Submodule ℝ E} {φ : Fin r → ℂ →ₗᵢ[ℝ] E} {ρ : Fin r → ℝ}
    (h : Circles P φ ρ) (e : Equiv.Perm (Fin r)) : Circles (P ∘ e) (φ ∘ e) (ρ ∘ e) where
  frame := ⟨fun _ => h.frame.two _, fun _ _ hij => h.frame.ortho _ _ (e.injective.ne hij)⟩
  mem _ z := h.mem _ z
  pos _ := h.pos _

lemma ratio_of_cosOf {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ') : ρ' = ρ * thirdR (cosOf ρ ρ') := by
  have h1 : (1 + cosOf ρ ρ') / (1 - cosOf ρ ρ') = (ρ' / ρ) ^ 2 := by
    unfold cosOf
    have : ρ ^ 2 + ρ' ^ 2 ≠ 0 := by positivity
    have e1 : 1 + (ρ' ^ 2 - ρ ^ 2) / (ρ ^ 2 + ρ' ^ 2) = 2 * ρ' ^ 2 / (ρ ^ 2 + ρ' ^ 2) := by
      field_simp; ring
    have e2 : 1 - (ρ' ^ 2 - ρ ^ 2) / (ρ ^ 2 + ρ' ^ 2) = 2 * ρ ^ 2 / (ρ ^ 2 + ρ' ^ 2) := by
      field_simp; ring
    rw [e1, e2]; field_simp
  unfold thirdR
  rw [h1, Real.sqrt_sq (by positivity)]; field_simp

/-- A winning configuration is similar to the standard one on any given circles. -/
theorem similar_win (hE : Module.finrank ℝ E = 2 * 3) {P P₀ : Fin 3 → Submodule ℝ E}
    {φ φ₀ : Fin 3 → ℂ →ₗᵢ[ℝ] E} {ρ ρ' u : ℝ} {o : E} {F : Fin 3 → Finset Real.Angle}
    (hc : Circles P φ ![ρ, ρ, ρ']) (hu : cosOf ρ ρ' = u) (h₀ : Circles P₀ φ₀ ![1, 1, thirdR u])
    {α β Δ : Real.Angle} (ha : Angs α β Δ) (hl : 0 < addOrderOf α) [Fintype (lev qt α)]
    {L : ℕ} {m J : ℤ} (h : WinData α β Δ F L m J) (hL : L = Fintype.card (lev qt α)) {f : ℕ}
    (hm : m = f * L) (hf : 4 ≤ f) :
    SimilarSets (conf φ₀ 0 ![1, 1, thirdR u] (winF α β Δ f J #(F 2)))
      (conf φ o ![ρ, ρ, ρ'] F) := by
  obtain ⟨e, he, c, hF⟩ := moved_win ha hl h hL hm hf
  have hρ : 0 < ρ := hc.pos 0
  have hρ' : 0 < ρ' := hc.pos 2
  have hr : ![ρ, ρ, ρ'] ∘ e = ![ρ, ρ, ρ'] := by
    funext i
    rcases he with rfl | rfl
    · rfl
    · fin_cases i <;> rfl
  rw [← conf_perm φ o _ F e]
  refine similar_conf hE h₀ (hc.perm e) hρ (fun i => ?_) hF
  rw [hr]
  have := ratio_of_cosOf hρ hρ'
  rw [hu] at this
  fin_cases i
  · simp
  · simp
  · exact this

/-! ### Other shapes on the same set -/

/-- A second shape has few triangles on the circles of the first one. -/
lemma few_other {τ : Target} {κ : ℝ} (hκ : 0 < κ) (hκ2 : κ < 4)
    (hQ : IsoClass (τ.Q (E := E)) κ) {P : Fin 3 → Submodule ℝ E} {φ : Fin 3 → ℂ →ₗᵢ[ℝ] E}
    {ρ ρ' : ℝ} {o : E} (hc : Circles P φ ![ρ, ρ, ρ']) (hne : ρ ≠ ρ')
    (hκ' : κ ≠ 1 - cosOf ρ ρ') (F : Fin 3 → Finset Real.Angle) {n : ℕ} (hn : ∑ i, #(F i) = n) :
    τ.N (conf φ o ![ρ, ρ, ρ'] F) ≤ 9 * n ^ 2 + 3 * n := by
  have hρ : 0 < ρ := hc.pos 0
  have hρ' : 0 < ρ' := hc.pos 2
  have hle : ∀ i, #(F i) ≤ n := fun i => by
    rw [← hn]; exact single_le_sum (f := fun i => #(F i)) (fun _ _ => Nat.zero_le _) (mem_univ i)
  set w := ![ρ, ρ, ρ'] with hw
  have hd : ∀ i j, i ≠ j → ∀ a b,
      dist (ept (φ i) o (w i) a) (ept (φ j) o (w j) b) ^ 2 = w i ^ 2 + w j ^ 2 := by
    intro i j hij a b
    rw [dist_sq_ortho (frame_inner hc.frame hij (ept_onCirc (hc.mem i) o (hc.pos i) a).1
      (ept_onCirc (hc.mem j) o (hc.pos j) b).1), (ept_onCirc (hc.mem i) o (hc.pos i) a).2,
      (ept_onCirc (hc.mem j) o (hc.pos j) b).2]
  have hρ2 : ρ ^ 2 ≠ ρ' ^ 2 := fun h => hne ((pow_left_inj₀ hρ.le hρ'.le two_ne_zero).1 h)
  have hk1 : κ * (ρ ^ 2 + ρ' ^ 2) ≠ 2 * ρ ^ 2 := fun h => hκ' (by
    rw [← cosOf_kappa hρ, eq_div_iff (by positivity)]; exact h)
  -- no transversal triple
  have htr : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → tri (τ.Q (E := E)) (arc (φ i) o (w i) (F i))
      (arc (φ j) o (w j) (F j)) (arc (φ k) o (w k) (F k)) = 0 := by
    intro i j k hij hik hjk
    unfold arc
    rw [tri_image (ept_injective _ o (hc.pos i)) (ept_injective _ o (hc.pos j))
      (ept_injective _ o (hc.pos k)), card_eq_zero, filter_eq_empty_iff]
    rintro ⟨a, b, c⟩ - hq
    rw [hQ, hd i j hij, hd j k hjk, hd k i hik.symm] at hq
    have hw2 : w = ![ρ, ρ, ρ'] := hw
    clear_value w
    subst hw2
    obtain ⟨-, hq⟩ := hq
    have s1 := sq_nonneg ρ
    have s2 := sq_nonneg ρ'
    revert hq hij hik hjk
    fin_cases i <;> fin_cases j <;> fin_cases k <;> intro hij hik hjk hq <;>
      first
      | exact absurd rfl hij
      | exact absurd rfl hik
      | exact absurd rfl hjk
      | (rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2 <;>
          first
          | exact hρ2 (by linarith)
          | exact hk1 (by linarith))
  have hmix : ∀ i j : Fin 3, i ≠ j → tri (τ.Q (E := E)) (arc (φ i) o (w i) (F i))
      (arc (φ i) o (w i) (F i)) (arc (φ j) o (w j) (F j)) ≤ 2 * #(F i) * #(F j) := by
    intro i j hij
    by_cases hang : ∃ θ : Real.Angle,
        θ.cos = 1 - κ * (w i ^ 2 + w j ^ 2) / (2 * w i ^ 2)
    · obtain ⟨θ, hθ⟩ := hang
      rw [tri_mixed (hc.pos i) (hc.pos j) _ (F i) (F j) θ fun a b c => by
        rw [hQ.mixed hκ (hc.frame.ortho i j hij) (hc.mem i) (hc.mem j) (hc.pos i) (hc.pos j), hθ]]
      refine Nat.mul_le_mul_right _ ((pr_le θ (F i)).trans (Nat.mul_le_mul_left _ (sh_le _ _)))
    · rw [tri_mixed_zero (hc.pos i) (hc.pos j) _ (F i) (F j) fun a b c h => hang ⟨a - b, (
        hQ.mixed hκ (hc.frame.ortho i j hij) (hc.mem i) (hc.mem j) (hc.pos i) (hc.pos j) a b c).1 h⟩]
      exact Nat.zero_le _
  have hin : ∀ i : Fin 3, tri (τ.Q (E := E)) (arc (φ i) o (w i) (F i))
      (arc (φ i) o (w i) (F i)) (arc (φ i) o (w i) (F i)) ≤ 6 * #(F i) := by
    intro i
    have hδ := cos_alphaOf (u := κ / 2 - 1) (by linarith) (by linarith)
    rw [tri_inner hQ hκ (φ i) o (hc.pos i) hδ (two_nsmul_ne (by rw [hδ]; intro h; linarith)
      (by rw [hδ]; intro h; linarith))]
    have := ctr_le (alphaOf (κ / 2 - 1)) (F i)
    split_ifs <;> omega
  have h1 := τ.ordCnt_eq_N (conf φ o w F)
  rw [ordCnt_eq_tri, conf, tri_split τ.isSym _ fun i j hij => hc.disj F hij] at h1
  have a1 : ∑ i, ∑ j, ∑ k, (if i ≠ j ∧ i ≠ k ∧ j ≠ k then tri (τ.Q (E := E))
      (arc (φ i) o (w i) (F i)) (arc (φ j) o (w j) (F j)) (arc (φ k) o (w k) (F k)) else 0) = 0 :=
    sum_eq_zero fun i _ => sum_eq_zero fun j _ => sum_eq_zero fun k _ => by
      split_ifs with h
      · exact htr i j k h.1 h.2.1 h.2.2
      · rfl
  have a2 : ∑ i, ∑ j, (if i ≠ j then tri (τ.Q (E := E)) (arc (φ i) o (w i) (F i))
      (arc (φ i) o (w i) (F i)) (arc (φ j) o (w j) (F j)) else 0) ≤ 2 * n * n := by
    calc _ ≤ ∑ i, ∑ j, 2 * #(F i) * #(F j) := sum_le_sum fun i _ => sum_le_sum fun j _ => by
          split_ifs with h
          · exact hmix i j h
          · exact Nat.zero_le _
      _ = 2 * n * n := by
          simp only [← mul_sum, hn, ← sum_mul]
  have a3 : ∑ i, tri (τ.Q (E := E)) (arc (φ i) o (w i) (F i)) (arc (φ i) o (w i) (F i))
      (arc (φ i) o (w i) (F i)) ≤ 6 * n := by
    rw [← hn, mul_sum]; exact sum_le_sum fun i _ => hin i
  rw [a1] at h1
  change _ = 6 * τ.N (conf φ o w F) at h1
  nlinarith

/-! ### The sets reaching the exceptional score -/

/-- A set reaching the exceptional score is similar to a standard set for its shape. -/
lemma exc_standard : ∃ N : ℕ, ∀ n ≥ N, ∀ (k : ℕ) (J : ℤ), (n : ℤ) = 12 * k + J → Exc k J →
    ∀ τ τ' : Target, τ.L = Set.Ioi 0 → τ'.L = Set.Ioi 0 → ∀ S S' : Finset (Site (2 * 3)),
      #S = n → #S' = n → (τ.N S : ℤ) = excScore k J → (τ'.N S' : ℤ) = excScore k J →
      ∃ u u' : ℝ, u < 1 ∧ u' < 1 ∧ τ.Shape u ∧ τ'.Shape u' ∧ (u = u' → SimilarSets S S') ∧
        (u ≠ u' → τ'.N S ≤ 9 * n ^ 2 + 3 * n) := by
  obtain ⟨N, hN⟩ := exc_structure
  refine ⟨max N 1000, fun n hn k J hk he τ τ' hL hL' S S' hS hS' hv hv' => ?_⟩
  have hn1 := le_of_max_le_left hn
  have hn2 := le_of_max_le_right hn
  obtain ⟨-, P, φ, o, ρ, ρ', F, hU, α, a1, a2, a3, a4, a5⟩ := hN n hn1 k J hk he τ hL S hS hv
  obtain ⟨-, P', φ', o', σ, σ', F', hU', α', b1, b2, b3, b4, b5⟩ :=
    hN n hn1 k J hk he τ' hL' S' hS' hv'
  have hρ : 0 < ρ := hU.circ.pos 0
  have hρ' : 0 < ρ' := hU.circ.pos 2
  have hσ : 0 < σ := hU'.circ.pos 0
  have hσ' : 0 < σ' := hU'.circ.pos 2
  have shp : ∀ {τ : Target} {S P φ o ρ ρ' F}, Uneven (E := Site (2 * 3)) τ S P φ o ρ ρ' F →
      0 < ρ → τ.Shape (cosOf ρ ρ') := fun hU hρ => by
    obtain ⟨g, f, hg, hf, hgf, hs⟩ := hU.legs
    exact ⟨g, f, hg, hf, by rw [hgf, cosOf_kappa hρ], hs⟩
  have c1 := cosOf_bounds hρ hρ'
  have c2 := cosOf_bounds hσ hσ'
  have s1 := shp hU hρ
  have s2 := shp hU' hσ
  refine ⟨cosOf ρ ρ', cosOf σ σ', c1.2, c2.2, s1, s2, fun hu => ?_, fun hu => ?_⟩
  · obtain ⟨p1, p2, f, hf⟩ := he.minFac
    have hf4 : 4 ≤ f := by
      have h1 : k.minFac ≤ f := by
        refine Nat.le_of_mul_le_mul_left ?_ p1.pos
        rwa [← hf]
      by_contra hlt
      have h2 : k.minFac * f ≤ 3 * 3 := Nat.mul_le_mul (by omega) (by omega)
      rw [← hf] at h2
      have := he.2.2.1
      omega
    have haa : α' = α := by rw [a3, b3, hu]
    subst haa
    have hfin : Finite (lev qt α') := Nat.finite_of_card_ne_zero (by
      rw [a4]; have := p1.pos; omega)
    have hl : 0 < addOrderOf α' := by
      have h1 := addOrderOf_pos (⟨α', a_mem qt α'⟩ : lev qt α')
      rwa [AddSubgroup.addOrderOf_mk] at h1
    have := Fintype.ofFinite (lev qt α')
    have hcard : 4 * k.minFac = Fintype.card (lev qt α') := by
      rw [← Nat.card_eq_fintype_card, a4]
    have hm : (4 * k : ℤ) = f * (4 * k.minFac : ℕ) := by
      have : (k : ℤ) = k.minFac * f := by exact_mod_cast hf
      push_cast; linarith
    have size : ∀ {S P φ o ρ ρ'} {τ : Target} {F : Fin 3 → Finset Real.Angle},
        Uneven (E := Site (2 * 3)) τ S P φ o ρ ρ' F → #S = n →
        WinData α' (betaOf α'.cos) (deltaOf α'.cos) F (4 * k.minFac) (4 * k) J →
        (#(F 2) : ℤ) = 4 * k + J - sg J := fun {S P φ o ρ ρ' τ F} hU hS hw => by
      have h1 := hU.circ.card_conf (o := o) F
      rw [← hU.eq, hS, Fin.sum_univ_three] at h1
      have h2 : (n : ℤ) = #(F 0) + #(F 1) + #(F 2) := by exact_mod_cast h1
      rcases hw.sizes with ⟨e0, e1⟩ | ⟨e0, e1⟩ <;> omega
    have hz : #(F 2) = #(F' 2) := by
      have h1 := size hU hS a5
      have h2 := size hU' hS' b5
      omega
    obtain ⟨P₀, φ₀, h₀⟩ := exists_circles (E := Site (2 * 3)) (r := 3) (by simp)
    have h0 := h₀ ![1, 1, thirdR (cosOf ρ ρ')] (by
      have := (cosOf_thirdR c1.1 c1.2).1
      intro i; fin_cases i <;> simp [this])
    have t1 := similar_win (by simp) hU.circ rfl h0 a1 hl (o := o) a5 hcard hm hf4
    have t2 := similar_win (by simp) hU'.circ hu.symm h0 a1 hl (o := o') b5 hcard hm hf4
    rw [hU.eq, hU'.eq]
    rw [← hz] at t2
    exact t1.symm.trans t2
  · obtain ⟨g, f, hg, hf, hgf, hs⟩ := s2
    have hQ := τ'.isoClass (E := Site (2 * 3)) hL' hs
    rw [hgf] at hQ
    have h1 := hU.circ.card_conf (o := o) F
    rw [← hU.eq, hS] at h1
    have := few_other (o := o) (by linarith [c2.2]) (by linarith [c2.1]) hQ hU.circ hU.ne
      (fun h => hu (by linarith)) F h1.symm
    rwa [← hU.eq] at this

lemma exc_large {n k : ℕ} {J : ℤ} (hk : (n : ℤ) = 12 * k + J) (he : Exc k J) (hn : 1000000 ≤ n) :
    ((9 * n ^ 2 + 3 * n : ℕ) : ℤ) < excScore k J := by
  obtain ⟨p1, -, p3⟩ := he.minFac
  obtain ⟨-, j1, j2, j3, -⟩ := he
  have hp : (k.minFac : ℤ) ≤ k := by exact_mod_cast Nat.le_of_dvd (by omega) p3
  have hkb : (80000 : ℤ) ≤ k := by omega
  have ht : 0 ≤ tt3 J := by unfold tt3; split_ifs <;> norm_num
  unfold excScore base
  push_cast
  rw [hk]
  generalize (k : ℤ) = x at *
  have e1 : 80000 * x ^ 2 ≤ x ^ 3 := by nlinarith [mul_nonneg (sub_nonneg.2 hkb) (sq_nonneg x)]
  have e2 : -3 * x ^ 2 ≤ J * x ^ 2 := mul_le_mul_of_nonneg_right j1 (sq_nonneg x)
  have e3 : -3 * x ≤ J * x := mul_le_mul_of_nonneg_right j1 (by omega)
  have e4 : J * x ≤ 3 * x := mul_le_mul_of_nonneg_right j2 (by omega)
  have e5 : J ^ 2 ≤ 9 := by nlinarith
  have e6 : x * 80000 ≤ x ^ 2 := by nlinarith
  linarith

/-- Two sets reaching the exceptional score are similar exactly when their shapes agree. -/
theorem exc_similar_iff : ∃ N : ℕ, ∀ n ≥ N, ∀ (k : ℕ) (J : ℤ), (n : ℤ) = 12 * k + J → Exc k J →
    ∀ τ τ' : Target, τ.L = Set.Ioi 0 → τ'.L = Set.Ioi 0 → ∀ S S' : Finset (Site (2 * 3)),
      #S = n → #S' = n → (τ.N S : ℤ) = excScore k J → (τ'.N S' : ℤ) = excScore k J →
      (SimilarSets S S' ↔ (τ.b / τ.a, τ.c / τ.a) = (τ'.b / τ'.a, τ'.c / τ'.a)) := by
  obtain ⟨N, hN⟩ := exc_standard
  refine ⟨max N 1000000, fun n hn k J hk he τ τ' hL hL' S S' hS hS' hv hv' => ?_⟩
  obtain ⟨u, u', h1, h2, h3, h4, h5, h6⟩ :=
    hN n (le_of_max_le_left hn) k J hk he τ τ' hL hL' S S' hS hS' hv hv'
  constructor
  · intro hsim
    by_cases hu : u = u'
    · rw [h3.ratios, h4.ratios, hu]
    · exfalso
      obtain ⟨g, rfl⟩ := hsim
      rw [N_image hL'] at hv'
      have h7 := h6 hu
      have h8 := exc_large hk he (le_of_max_le_right hn)
      have h9 : (τ'.N S : ℤ) ≤ ((9 * n ^ 2 + 3 * n : ℕ) : ℤ) := Nat.cast_le.2 h7
      omega
  · intro h
    rw [h3.ratios, h4.ratios] at h
    exact h5 (ratios_inj h1 h2 h)

/-- The number of sets reaching the exceptional score, up to similarity. -/
theorem exc_class_count : ∃ N : ℕ, ∀ n ≥ N, ∀ (k : ℕ) (J : ℤ), (n : ℤ) = 12 * k + J → Exc k J →
    {q : Quotient (simSetoid (Site (2 * 3))) | ∃ S : Finset (Site (2 * 3)), #S = n ∧
      q = Quotient.mk _ S ∧ ∃ τ : Target, τ.L = Set.Ioi 0 ∧ (τ.N S : ℤ) = excScore k J}.ncard =
      ⌊angleBound k.minFac⌋₊ - 1 := by
  obtain ⟨N1, h1⟩ := exc_shapes
  obtain ⟨N2, h2⟩ := exc_similar_iff
  refine ⟨max N1 N2, fun n hn k J hk he => ?_⟩
  have h1 := h1 n (le_of_max_le_left hn) k J hk he
  have h2 := h2 n (le_of_max_le_right hn) k J hk he
  have hp := he.minFac.1.pos
  have ex : ∀ i : {i // Adm k.minFac i}, ∃ S : Finset (Site (2 * 3)), #S = n ∧ ∃ τ : Target,
      τ.L = Set.Ioi 0 ∧ (τ.N S : ℤ) = excScore k J ∧ τ.Shape (angP k.minFac i).cos := by
    rintro ⟨i, hA⟩
    have h3 := hA.angs hp
    obtain ⟨τ, hL, hτ⟩ := exists_shape (by linarith [h3.lo]) h3.hi
    have h4 := (h1 τ.a τ.b τ.c).2 ⟨i, hA, (shape_iff hp hA).1 hτ⟩
    obtain ⟨-, -, -, -, S, hS, hv⟩ := h4
    refine ⟨S, hS, τ, hL, ?_, hτ⟩
    rw [← Target.triangleCount_eq, hL]; exact hv
  choose S hS τ hL hv hτ using ex
  have h3 : {q : Quotient (simSetoid (Site (2 * 3))) | ∃ S : Finset (Site (2 * 3)), #S = n ∧
      q = Quotient.mk _ S ∧ ∃ τ : Target, τ.L = Set.Ioi 0 ∧ (τ.N S : ℤ) = excScore k J} =
      Set.range fun i => (Quotient.mk (simSetoid (Site (2 * 3))) (S i)) := by
    ext q
    constructor
    · rintro ⟨T, hT, rfl, σ, hσ, hw⟩
      obtain ⟨i, hA, hI⟩ := (h1 σ.a σ.b σ.c).1
        ((mem_classCounts ioi_pos).2 ⟨σ, hσ, rfl, rfl, rfl, T, hT, hw⟩)
      refine ⟨⟨i, hA⟩, Quotient.sound ?_⟩
      refine (h2 _ _ (hL _) hσ _ _ (hS _) hT (hv _) hw).2 ?_
      rw [(hτ ⟨i, hA⟩).ratios, ((shape_iff hp hA).2 hI).ratios]
    · rintro ⟨i, rfl⟩
      exact ⟨S i, hS i, rfl, τ i, hL i, hv i⟩
  rw [h3, ← adm_card hp, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  refine (Nat.card_congr (Equiv.ofInjective _ fun i j hij => ?_)).symm
  have h4 : SimilarSets (S i) (S j) := Quotient.exact hij
  have h5 := (h2 _ _ (hL _) (hL _) _ _ (hS _) (hS _) (hv _) (hv _)).1 h4
  rw [(hτ i).ratios, (hτ j).ratios] at h5
  exact Subtype.ext (cos_angP_inj hp i.2 j.2
    (ratios_inj (i.2.cos_ne hp).1 (j.2.cos_ne hp).1 h5))

end ErdosPurdyTriangleShapes
