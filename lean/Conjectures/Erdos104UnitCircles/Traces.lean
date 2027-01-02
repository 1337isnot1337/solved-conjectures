import Conjectures.Erdos104UnitCircles.Shared
import Conjectures.Erdos104UnitCircles.TracePoly
import Conjectures.Erdos104UnitCircles.Witness

/-!
# The traces as a family of plane curves
-/

open MvPolynomial ComplexConjugate Finset

namespace Erdos104UnitCircles

/-- The exceptional polynomial as a family of plane curves. -/
lemma exists_slices {Ex : MvPolynomial (Fin 4) ℂ} (h : Ex ≠ 0) {k : ℕ} (hk : Ex.totalDegree ≤ k) :
    ∃ Q₀ : MvPolynomial (Fin 2) ℂ, Q₀ ≠ 0 ∧ Q₀.totalDegree ≤ k ∧ ∀ a b, eval ![a, b] Q₀ ≠ 0 →
      ∃ Q : MvPolynomial (Fin 2) ℂ, Q ≠ 0 ∧ Q.totalDegree ≤ k ∧
        ∀ a' b', eval ![a', b'] Q = eval ![a, b, a', b'] Ex := by
  let ι : Fin 4 → Fin 2 ⊕ Fin 2 := ![Sum.inr 0, Sum.inr 1, Sum.inl 0, Sum.inl 1]
  have hι : Function.Injective ι := by decide
  have hd : (rename ι Ex).totalDegree ≤ k := (totalDegree_rename_le ι Ex).trans hk
  have h1 : sumAlgEquiv ℂ (Fin 2) (Fin 2) (rename ι Ex) ≠ 0 :=
    (map_ne_zero_iff _ (sumAlgEquiv ℂ (Fin 2) (Fin 2)).injective).mpr
      ((map_ne_zero_iff _ (rename_injective ι hι)).mpr h)
  obtain ⟨m, hm⟩ := ne_zero_iff.mp h1
  refine ⟨_, hm, (totalDegree_coeff_sumAlgEquiv _ m).1.trans hd, fun a b hab =>
    ⟨slice₂ ![a, b] (rename ι Ex), fun h0 => hab ?_, (totalDegree_slice₂ _ _).trans hd, fun a' b' => ?_⟩⟩
  · have h2 : (map (eval ![a, b]) (sumAlgEquiv ℂ (Fin 2) (Fin 2) (rename ι Ex))).coeff m = 0 := by
      have h3 : map (eval ![a, b]) (sumAlgEquiv ℂ (Fin 2) (Fin 2) (rename ι Ex)) = 0 := h0
      rw [h3]; rfl
    rwa [coeff_map] at h2
  · have h2 : ((eval ![a', b']).comp (slice₂ ![a, b])).comp (rename ι : _ →ₐ[ℂ] MvPolynomial (Fin 2 ⊕ Fin 2) ℂ).toRingHom
        = eval ![a, b, a', b'] := by
      refine ringHom_ext (fun r => by simp [slice₂_C]) fun i => ?_
      fin_cases i <;> simp [ι, slice₂_X_inl, slice₂_X_inr]
    exact congrArg (fun g : MvPolynomial (Fin 4) ℂ →+* ℂ => g Ex) h2

/-- Trace polynomials of bounded degree and multiplicity. -/
theorem exists_traces (D : ℕ) : ∃ M k : ℕ, ∀ (F G : MvPolynomial (Fin 2) ℂ) (lam mu : ℂ),
    (∃ e, IsCurve (toCurve F) e) → (∃ e, IsCurve (toCurve G) e) → lam ≠ 0 →
    (topForm F).eval (-(lam⁻¹ * mu)) ≠ 0 → (topForm G).eval (-(lam⁻¹ * mu)) ≠ 0 →
    F.totalDegree ≤ D → G.totalDegree ≤ D →
    ∃ (T : MvPolynomial (Fin 6) ℂ) (Ex : MvPolynomial (Fin 4) ℂ), T.totalDegree ≤ k ∧ Ex ≠ 0 ∧
      Ex.totalDegree ≤ k ∧ FewTraces T Ex M ∧
      ∀ r s s' p p' c c' : ℂ, aeval ![r, conj r] F = 0 → aeval ![s, conj s] G = 0 → aeval ![s', conj s'] G = 0 →
        ‖c - r‖ = 1 → ‖c - s‖ = 1 → ‖c - p‖ = 1 → ‖c' - r‖ = 1 → ‖c' - s'‖ = 1 → ‖c' - p'‖ = 1 →
        lam * r + mu * conj r ≠ lam * s + mu * conj s → lam * r + mu * conj r ≠ lam * s' + mu * conj s' →
        eval ![lam * s + mu * conj s, lam * s' + mu * conj s', p, conj p, p', conj p'] T = 0 := by
  obtain ⟨M, hM⟩ := exists_multiplicity (D + 6 * D ^ 2)
  refine ⟨M, M * M + 6 * (6 * D ^ 2) ^ 2, fun F G lam mu hF hG hlam htF htG hdF hdG => ?_⟩
  obtain ⟨H, L, T, hT, hH, hL, hTd, hon, hzero⟩ := exists_tracePoly hF hG hlam htF htG hdF hdG
  obtain ⟨Γ, hΓ, hfew⟩ := hM F G lam mu H L hT (by omega) (by omega) (by omega) (by omega)
  refine ⟨T, ∏ i, Γ i, by omega, Finset.prod_ne_zero_iff.mpr fun i _ => (hΓ i).1, ?_, ?_, ?_⟩
  · refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ M fun i _ => (hΓ i).2).trans ?_)
    rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]; omega
  · intro Pts Z hPts hZ hEx
    obtain ⟨p, hp, v, hv, h⟩ := hfew Pts Z hPts hZ fun p hp i h0 => hEx p hp (by
      rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) h0)
    exact ⟨p, hp, v, hv, fun h0 => h (hon _ _ _ _ _ _ h0)⟩
  · intro r s s' p p' c c' hr hs hs' h1 h2 h3 h1' h2' h3' hne hne'
    have key : ∀ {x y z c : ℂ}, ‖c - x‖ = 1 → ‖c - y‖ = 1 → ‖c - z‖ = 1 →
        phi ![x, y, z] ![conj x, conj y, conj z] = 0 := by
      intro x y z c hx hy hz
      refine phi_eq_zero (z := c) (w := conj c) fun i => ?_
      fin_cases i
      · exact norm_sub_eq_one_iff.mp hx
      · exact norm_sub_eq_one_iff.mp hy
      · exact norm_sub_eq_one_iff.mp hz
    exact hzero r (conj r) s (conj s) s' (conj s') p (conj p) p' (conj p') hr hs hs' (key h1 h2 h3)
      (key h1' h2' h3') hne hne'

lemma eval_ofReal {σ : Type*} (u : σ → ℝ) (Q : MvPolynomial σ ℝ) :
    eval (fun i => (u i : ℂ)) (map Complex.ofRealHom Q) = (eval u Q : ℂ) := by
  have h : (eval fun i => (u i : ℂ)).comp (map Complex.ofRealHom) = Complex.ofRealHom.comp (eval u) :=
    ringHom_ext (fun r => by simp) fun i => by simp
  exact congrArg (fun g : MvPolynomial σ ℝ →+* ℂ => g Q) h

/-- The four real coordinates of two free sites. -/
noncomputable def realSites (x : ℂ × ℂ) : Fin 4 → ℝ := ![x.1.re, x.1.im, x.2.re, x.2.im]

lemma realSites_injective : Function.Injective realSites := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2; have h3 := congrFun h 3
  exact Prod.ext (Complex.ext h0 h1) (Complex.ext h2 h3)

lemma siteVec_realSites (x : ℂ × ℂ) : siteVec (realSites x) = ![x.1, conj x.1, x.2, conj x.2] := by
  have h : ∀ z : ℂ, (z.re : ℂ) - z.im * Complex.I = conj z := fun z => by
    apply Complex.ext <;> simp
  funext i
  fin_cases i
  · exact Complex.re_add_im _
  · exact h _
  · exact Complex.re_add_im _
  · exact h _

/-- The number of incidences between pairs of second sites and traces of pairs of free sites outside
the exceptional set. -/
theorem SharirZahl.traces (h : SharirZahl) (M k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : MvPolynomial (Fin 6) ℂ) (Ex : MvPolynomial (Fin 4) ℂ), T.totalDegree ≤ k →
      FewTraces T Ex M → ∀ (τ : ℂ → ℝ) (S P : Finset ℂ) (n : ℕ), Set.InjOn τ S → #S ≤ n → #P ≤ n →
      ∀ J : Finset ((ℂ × ℂ) × (ℂ × ℂ)), (∀ x ∈ J, x.1.1 ∈ S ∧ x.1.2 ∈ S ∧ x.2.1 ∈ P ∧ x.2.2 ∈ P ∧
        eval ![x.2.1, conj x.2.1, x.2.2, conj x.2.2] Ex ≠ 0 ∧
        eval ![(τ x.1.1 : ℂ), (τ x.1.2 : ℂ), x.2.1, conj x.2.1, x.2.2, conj x.2.2] T = 0) →
      (#J : ℝ) ≤ C * (n : ℝ) ^ (11 / 4 + 2 * ε : ℝ) := by
  classical
  obtain ⟨C, hC0, hC⟩ := h.parameters (E := 2 * k + 2) (by omega) ((2 * k + 2) * (2 * M)) hε
  refine ⟨C + M, by positivity, fun T Ex hT hfew τ S P n hτ hS hP J hJ => ?_⟩
  obtain ⟨q, N, hq, hNd, hNq, hN⟩ := exists_real_trace T (E := 2 * k + 2) (by omega)
  let u : ℂ × ℂ → Fin 2 → ℝ := fun x => ![τ x.1, τ x.2]
  let U : Finset (Fin 2 → ℝ) := (S ×ˢ S).image u
  let Θ : Finset (Fin 4 → ℝ) := {θ ∈ (P ×ˢ P).image realSites | eval (siteVec θ) Ex ≠ 0}
  have hU : #U ≤ n ^ 2 := Finset.card_image_le.trans (by
    rw [Finset.card_product, sq]; exact Nat.mul_le_mul hS hS)
  have hΘ : #Θ ≤ n ^ 2 := (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (by
    rw [Finset.card_product, sq]; exact Nat.mul_le_mul hP hP))
  have hEx : ∀ θ ∈ Θ, eval (siteVec θ) Ex ≠ 0 := fun θ hθ => (Finset.mem_filter.mp hθ).2
  let Θ₁ := {θ ∈ Θ | N θ ≠ 0}
  let Θ₀ := {θ ∈ Θ | N θ = 0}
  have h1 := hC q N hq hNd hNq Θ₁ U n ((Finset.card_filter_le _ _).trans hΘ) hU
    (fun θ hθ => (Finset.mem_filter.mp hθ).2) fun θ hθ =>
      hfew.common hNd hN (fun θ' hθ' => hEx θ' (Finset.mem_filter.mp hθ').1) (Finset.mem_filter.mp hθ).2
  have h0 : #Θ₀ ≤ M := hfew.card_zero_le hN (fun θ hθ => hEx θ (Finset.mem_filter.mp hθ).1)
    fun θ hθ => (Finset.mem_filter.mp hθ).2
  have hJc : #J ≤ #({x ∈ U ×ˢ Θ₁ | eval x.1 (N x.2) = 0} ∪ U ×ˢ Θ₀) := by
    refine Finset.card_le_card_of_injOn (fun x => (u x.1, realSites x.2)) (fun x hx => ?_) fun x hx y hy hxy => ?_
    · obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hJ x hx
      have hu : u x.1 ∈ U := Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨g1, g2⟩)
      have hθ : realSites x.2 ∈ Θ := Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨g3, g4⟩), by rw [siteVec_realSites]; exact g5⟩
      refine Finset.mem_coe.mpr (Finset.mem_union.mpr ?_)
      by_cases hNθ : N (realSites x.2) = 0
      · exact Or.inr (Finset.mem_product.mpr ⟨hu, Finset.mem_filter.mpr ⟨hθ, hNθ⟩⟩)
      · refine Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, Finset.mem_filter.mpr ⟨hθ, hNθ⟩⟩, ?_⟩)
        have h2 : eval (fun i => (u x.1 i : ℂ)) (traceAt T (realSites x.2)) = 0 := by
          rw [eval_traceAt, siteVec_realSites]; exact g6
        have h3 := eval_ofReal (u x.1) (N (realSites x.2))
        rw [hN, map_mul, h2, zero_mul] at h3
        exact_mod_cast h3.symm
    · obtain ⟨g1, g2, -⟩ := hJ x hx
      obtain ⟨g1', g2', -⟩ := hJ y hy
      obtain ⟨e1, e2⟩ := Prod.mk.inj hxy
      exact Prod.ext (Prod.ext (hτ g1 g1' (congrFun e1 0)) (hτ g2 g2' (congrFun e1 1))) (realSites_injective e2)
  have h4 : (#J : ℝ) ≤ #{x ∈ U ×ˢ Θ₁ | eval x.1 (N x.2) = 0} + (n : ℝ) ^ 2 * M := by
    have h5 := hJc.trans (Finset.card_union_le _ _)
    rw [Finset.card_product] at h5
    exact_mod_cast h5.trans (Nat.add_le_add_left (Nat.mul_le_mul hU h0) _)
  have h6 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ (11 / 4 + 2 * ε : ℝ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp; positivity
    · rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
  have h7 := mul_le_mul_of_nonneg_right h6 (Nat.cast_nonneg (α := ℝ) M)
  rw [add_mul]
  linarith

end Erdos104UnitCircles
