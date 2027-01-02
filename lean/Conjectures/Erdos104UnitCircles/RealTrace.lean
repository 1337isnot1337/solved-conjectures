import Conjectures.Erdos104UnitCircles.Incidence
import Conjectures.Erdos104UnitCircles.Nonreal
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Real equations of trace curves
-/

open MvPolynomial ComplexConjugate Finset

namespace Erdos104UnitCircles

section slices

variable {R : Type*} [CommRing R] [IsDomain R]

omit [IsDomain R] in
lemma totalDegree_coeff_sumAlgEquiv {σ τ : Type} (W : MvPolynomial (σ ⊕ τ) R) (m : σ →₀ ℕ) :
    ((sumAlgEquiv R σ τ W).coeff m).totalDegree ≤ W.totalDegree ∧
      ((sumAlgEquiv R σ τ W).coeff m ≠ 0 → m.degree ≤ W.totalDegree) := by
  classical
  have hW : sumAlgEquiv R σ τ W = ∑ d ∈ W.support, monomial (Finsupp.sumFinsuppAddEquivProdFinsupp d).1
      (monomial (Finsupp.sumFinsuppAddEquivProdFinsupp d).2 (W.coeff d)) := by
    conv_lhs => rw [W.as_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [sumAlgEquiv, monomial]
  have hdeg : ∀ d : σ ⊕ τ →₀ ℕ, d.degree = (Finsupp.sumFinsuppAddEquivProdFinsupp d).1.degree
      + (Finsupp.sumFinsuppAddEquivProdFinsupp d).2.degree := by
    intro d
    induction d using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [map_add, Prod.fst_add, Prod.snd_add, hf, hg]; ring
    | single a b => rcases a with a | a <;> simp
  have hle : ∀ d ∈ W.support, d.degree ≤ W.totalDegree := fun d hd => by
    rw [Finsupp.degree_apply]; exact le_totalDegree hd
  rw [hW, coeff_sum]
  constructor
  · refine totalDegree_finsetSum_le fun d hd => ?_
    rw [coeff_monomial]
    split_ifs
    · refine (totalDegree_monomial_le _ _).trans ?_
      have := hdeg d; have := hle d hd
      change Finsupp.degree _ ≤ _
      omega
    · simp
  · intro h
    obtain ⟨d, hd, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [coeff_monomial] at h1
    have h2 : (Finsupp.sumFinsuppAddEquivProdFinsupp d).1 = m := by
      by_contra hne; rw [ite_eq_right hne] at h1; exact h1 rfl
    have := hdeg d; have := hle d hd
    rw [← h2]; omega

/-- The polynomial in the first variables at given values of the last variables. -/
noncomputable def slice₂ {σ τ : Type} (θ : τ → R) : MvPolynomial (σ ⊕ τ) R →+* MvPolynomial σ R :=
  (map (eval θ)).comp (sumAlgEquiv R σ τ : MvPolynomial (σ ⊕ τ) R →+* MvPolynomial σ (MvPolynomial τ R))

omit [IsDomain R] in
lemma totalDegree_slice₂ {σ τ : Type} (θ : τ → R) (W : MvPolynomial (σ ⊕ τ) R) :
    (slice₂ θ W).totalDegree ≤ W.totalDegree := by
  refine Finset.sup_le fun m hm => ?_
  have h1 : (sumAlgEquiv R σ τ W).coeff m ≠ 0 := by
    intro h
    rw [mem_support_iff] at hm
    apply hm
    change (map (eval θ) (sumAlgEquiv R σ τ W)).coeff m = 0
    rw [coeff_map, h, map_zero]
  exact (totalDegree_coeff_sumAlgEquiv W m).2 h1

omit [IsDomain R] in
lemma slice₂_X_inl {σ τ : Type} (θ : τ → R) (i : σ) : slice₂ θ (X (Sum.inl i)) = X i := by
  simp [slice₂]

omit [IsDomain R] in
lemma slice₂_X_inr {σ τ : Type} (θ : τ → R) (i : τ) : slice₂ θ (X (Sum.inr i) : MvPolynomial (σ ⊕ τ) R) = C (θ i) := by
  simp [slice₂]

omit [IsDomain R] in
lemma slice₂_C {σ τ : Type} (θ : τ → R) (r : R) : slice₂ θ (C r : MvPolynomial (σ ⊕ τ) R) = C r := by
  simp [slice₂]

end slices

lemma map_conj_conj {σ : Type*} (Q : MvPolynomial σ ℂ) : map (starRingEnd ℂ) (map (starRingEnd ℂ) Q) = Q := by
  rw [MvPolynomial.map_map]
  have h1 : (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ := RingHom.ext Complex.conj_conj
  rw [h1, map_id]

/-- A polynomial with conjugation invariant coefficients has real coefficients. -/
lemma exists_real {σ : Type*} {W : MvPolynomial σ ℂ} (h : map (starRingEnd ℂ) W = W) :
    ∃ V : MvPolynomial σ ℝ, map Complex.ofRealHom V = W ∧ V.totalDegree ≤ W.totalDegree := by
  classical
  refine ⟨∑ d ∈ W.support, monomial d (W.coeff d).re, ?_, ?_⟩
  · rw [map_sum]
    conv_rhs => rw [W.as_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [map_monomial]
    have h1 : conj (W.coeff d) = W.coeff d := by
      have := congrArg (fun Q : MvPolynomial σ ℂ => Q.coeff d) h
      rwa [coeff_map] at this
    rw [Complex.ofRealHom_eq_coe, Complex.conj_eq_iff_re.mp h1]
  · exact totalDegree_finsetSum_le fun d hd => (totalDegree_monomial_le _ _).trans (le_totalDegree hd)

/-- The values of the free site variables at two real points. -/
noncomputable def siteVec (θ : Fin 4 → ℝ) : Fin 4 → ℂ :=
  ![θ 0 + θ 1 * Complex.I, θ 0 - θ 1 * Complex.I, θ 2 + θ 3 * Complex.I, θ 2 - θ 3 * Complex.I]

/-- The equation of a trace for two given free sites. -/
noncomputable def traceAt (T : MvPolynomial (Fin 6) ℂ) (θ : Fin 4 → ℝ) : MvPolynomial (Fin 2) ℂ :=
  aeval ![X 0, X 1, C (siteVec θ 0), C (siteVec θ 1), C (siteVec θ 2), C (siteVec θ 3)] T

lemma eval_traceAt (T : MvPolynomial (Fin 6) ℂ) (θ : Fin 4 → ℝ) (v : Fin 2 → ℂ) : eval v (traceAt T θ)
    = eval ![v 0, v 1, siteVec θ 0, siteVec θ 1, siteVec θ 2, siteVec θ 3] T := by
  have h : (eval v).comp (aeval ![X 0, X 1, C (siteVec θ 0), C (siteVec θ 1), C (siteVec θ 2),
      C (siteVec θ 3)] : MvPolynomial (Fin 6) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ).toRingHom
      = eval ![v 0, v 1, siteVec θ 0, siteVec θ 1, siteVec θ 2, siteVec θ 3] := by
    refine ringHom_ext (fun r => by simp) fun i => ?_
    fin_cases i <;> simp
  exact congrArg (fun g : MvPolynomial (Fin 6) ℂ →+* ℂ => g T) h

/-- The free sites in terms of their four real coordinates. -/
noncomputable def realVars : Fin 6 → MvPolynomial (Fin 2 ⊕ Fin 4) ℂ :=
  ![X (Sum.inl 0), X (Sum.inl 1), X (Sum.inr 0) + C Complex.I * X (Sum.inr 1),
    X (Sum.inr 0) - C Complex.I * X (Sum.inr 1), X (Sum.inr 2) + C Complex.I * X (Sum.inr 3),
    X (Sum.inr 2) - C Complex.I * X (Sum.inr 3)]

lemma totalDegree_realVars (i : Fin 6) : (realVars i).totalDegree ≤ 1 := by
  have hX : ∀ i, (X i : MvPolynomial (Fin 2 ⊕ Fin 4) ℂ).totalDegree ≤ 1 := fun i => (totalDegree_X i).le
  have hCX : ∀ i, (C Complex.I * X i : MvPolynomial (Fin 2 ⊕ Fin 4) ℂ).totalDegree ≤ 1 := fun i => by
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, totalDegree_X]
  fin_cases i
  · exact hX _
  · exact hX _
  · exact (totalDegree_add _ _).trans (max_le (hX _) (hCX _))
  · exact (totalDegree_sub _ _).trans (max_le (hX _) (hCX _))
  · exact (totalDegree_add _ _).trans (max_le (hX _) (hCX _))
  · exact (totalDegree_sub _ _).trans (max_le (hX _) (hCX _))

lemma slice₂_realVars (T : MvPolynomial (Fin 6) ℂ) (θ : Fin 4 → ℝ) :
    slice₂ (fun i => (θ i : ℂ)) (eval₂Hom C realVars T) = traceAt T θ := by
  have h : (slice₂ (σ := Fin 2) fun i => (θ i : ℂ)).comp (eval₂Hom C realVars)
      = (aeval ![X 0, X 1, C (siteVec θ 0), C (siteVec θ 1), C (siteVec θ 2),
        C (siteVec θ 3)] : MvPolynomial (Fin 6) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ).toRingHom := by
    refine ringHom_ext (fun r => by simp [slice₂_C]) fun i => ?_
    fin_cases i <;> simp [realVars, siteVec, slice₂_C, slice₂_X_inl, slice₂_X_inr, mul_comm]
  exact congrArg (fun g : MvPolynomial (Fin 6) ℂ →+* MvPolynomial (Fin 2) ℂ => g T) h

lemma map_slice₂ {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] (φ : R →+* S) {σ τ : Type}
    (θ : τ → R) (Z : MvPolynomial (σ ⊕ τ) R) :
    map φ (slice₂ θ Z) = slice₂ (fun i => φ (θ i)) (map φ Z) := by
  have h : (map φ).comp (slice₂ θ) = (slice₂ (σ := σ) fun i => φ (θ i)).comp (map φ) := by
    refine ringHom_ext (fun r => by simp [slice₂_C]) fun i => ?_
    rcases i with i | i <;> simp [slice₂_X_inl, slice₂_X_inr]
  exact congrArg (fun g : MvPolynomial (σ ⊕ τ) R →+* MvPolynomial σ S => g Z) h

/-- The real equations of the traces, whose coefficients are polynomials in the free sites. -/
theorem exists_real_trace (T : MvPolynomial (Fin 6) ℂ) {E : ℕ} (hE : 2 * T.totalDegree ≤ E) :
    ∃ (q : Exps E → MvPolynomial (Fin 4) ℝ) (N : (Fin 4 → ℝ) → MvPolynomial (Fin 2) ℝ),
      (∀ m, (q m).totalDegree ≤ E) ∧ (∀ θ, (N θ).totalDegree ≤ E) ∧
      (∀ θ, coeffVec E (N θ) = fun m => eval θ (q m)) ∧
      ∀ θ, map Complex.ofRealHom (N θ) = traceAt T θ * map (starRingEnd ℂ) (traceAt T θ) := by
  obtain ⟨V, hVdef⟩ : ∃ V, V = eval₂Hom C realVars T := ⟨_, rfl⟩
  have hV : V.totalDegree ≤ T.totalDegree := by
    rw [hVdef]; exact totalDegree_subst (ρ := RingHom.id ℂ) totalDegree_realVars T
  have hVc : (map (starRingEnd ℂ) V).totalDegree ≤ T.totalDegree := (Finset.sup_mono (support_map_subset _ _)).trans hV
  have hinv : map (starRingEnd ℂ) (V * map (starRingEnd ℂ) V) = V * map (starRingEnd ℂ) V := by
    rw [map_mul, map_conj_conj, mul_comm]
  obtain ⟨Y, hY, hYd⟩ := exists_real hinv
  have hYE : Y.totalDegree ≤ E := by
    have := totalDegree_mul V (map (starRingEnd ℂ) V); omega
  refine ⟨fun m => (sumAlgEquiv ℝ (Fin 2) (Fin 4) Y).coeff m.1, fun θ => slice₂ θ Y,
    fun m => (totalDegree_coeff_sumAlgEquiv Y m.1).1.trans hYE, fun θ => (totalDegree_slice₂ θ Y).trans hYE,
    fun θ => funext fun m => coeff_map _ _ _, fun θ => ?_⟩
  have e2 := map_slice₂ (starRingEnd ℂ) (fun i => (θ i : ℂ)) V
  simp only [Complex.conj_ofReal] at e2
  have e3 := slice₂_realVars T θ
  rw [← hVdef] at e3
  have e1 := map_slice₂ Complex.ofRealHom θ Y
  rw [hY, map_mul] at e1
  exact e1.trans (by rw [← e3, e2]; rfl)

end Erdos104UnitCircles
