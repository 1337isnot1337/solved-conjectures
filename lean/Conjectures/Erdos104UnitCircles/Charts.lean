import Conjectures.Erdos104UnitCircles.Nonzero

/-!
# Plane curves from polynomials in two variables, and linear charts
-/

open Polynomial

namespace Erdos104UnitCircles

variable {𝕜 : Type*} [Field 𝕜]

/-- A polynomial in the two isotropic coordinates as an iterated polynomial. -/
noncomputable def toCurve : MvPolynomial (Fin 2) 𝕜 →+* 𝕜[X][X] :=
  (MvPolynomial.aeval ![C X, X] : MvPolynomial (Fin 2) 𝕜 →ₐ[𝕜] 𝕜[X][X]).toRingHom

lemma ev_toCurve {L : Type*} [CommRing L] [Algebra 𝕜 L] (p q : L) (G : MvPolynomial (Fin 2) 𝕜) :
    ev (algebraMap 𝕜 L) p q (toCurve G) = MvPolynomial.aeval ![p, q] G := by
  have h : (eval₂RingHom (eval₂RingHom (algebraMap 𝕜 L) p) q).comp
      (toCurve (𝕜 := 𝕜)) = ((MvPolynomial.aeval ![p, q] : MvPolynomial (Fin 2) 𝕜 →ₐ[𝕜] L) : MvPolynomial (Fin 2) 𝕜 →+* L) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [toCurve, Polynomial.algebraMap_apply]
    · fin_cases i <;> simp [toCurve]
  exact congrArg (fun g : MvPolynomial (Fin 2) 𝕜 →+* L => g G) h

/-- The inverse of `toCurve`. -/
noncomputable def ofCurve : 𝕜[X][X] →+* MvPolynomial (Fin 2) 𝕜 :=
  eval₂RingHom (Polynomial.aeval (MvPolynomial.X 0) : 𝕜[X] →ₐ[𝕜] _).toRingHom (MvPolynomial.X 1)

lemma ofCurve_toCurve (G : MvPolynomial (Fin 2) 𝕜) : ofCurve (toCurve G) = G := by
  have h : ofCurve.comp (toCurve (𝕜 := 𝕜)) = RingHom.id _ := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [toCurve, ofCurve, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
    · fin_cases i <;> simp [toCurve, ofCurve]
  exact congrArg (fun g : MvPolynomial (Fin 2) 𝕜 →+* _ => g G) h

lemma toCurve_ofCurve (f : 𝕜[X][X]) : toCurve (ofCurve f) = f := by
  have h : (toCurve (𝕜 := 𝕜)).comp ofCurve = RingHom.id _ := by
    refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext (fun r => ?_) ?_) ?_
    · simp [toCurve, ofCurve, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
    · simp [toCurve, ofCurve]
    · simp [toCurve, ofCurve]
  exact congrArg (fun g : 𝕜[X][X] →+* 𝕜[X][X] => g f) h

/-- `toCurve` as a ring isomorphism. -/
noncomputable def curveEquiv : MvPolynomial (Fin 2) 𝕜 ≃+* 𝕜[X][X] :=
  { (toCurve (𝕜 := 𝕜)) with
    invFun := ofCurve
    left_inv := ofCurve_toCurve
    right_inv := toCurve_ofCurve }

lemma irreducible_toCurve {G : MvPolynomial (Fin 2) 𝕜} (h : Irreducible G) : Irreducible (toCurve G) :=
  (MulEquiv.irreducible_iff (curveEquiv (𝕜 := 𝕜))).mpr h

lemma toCurve_dvd {G H : MvPolynomial (Fin 2) 𝕜} : toCurve G ∣ toCurve H ↔ G ∣ H :=
  map_dvd_iff (curveEquiv (𝕜 := 𝕜))

section weights

/-- The coefficient of `X ^ l` has degree at most `w - l`. -/
def Wt (g : 𝕜[X][X]) (w : ℕ) : Prop := ∀ l, g.coeff l ≠ 0 → (g.coeff l).natDegree + l ≤ w

lemma Wt.mono {g : 𝕜[X][X]} {w w' : ℕ} (h : Wt g w) (hw : w ≤ w') : Wt g w' :=
  fun l hl => (h l hl).trans hw

lemma Wt.natDegree_le {g : 𝕜[X][X]} {w : ℕ} (h : Wt g w) : g.natDegree ≤ w := by
  by_contra hlt
  push Not at hlt
  have := h g.natDegree (by
    rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hlt))
  omega

lemma wt_C_C (r : 𝕜) : Wt (C (C r)) 0 := by
  intro l hl
  rw [coeff_C] at hl ⊢
  split_ifs at hl ⊢ with h
  · simp [h]
  · exact absurd rfl hl

lemma Wt.sum {ι : Type*} {s : Finset ι} {g : ι → 𝕜[X][X]} {w : ℕ} (h : ∀ i ∈ s, Wt (g i) w) :
    Wt (∑ i ∈ s, g i) w := by
  intro l hl
  rw [finsetSum_coeff] at hl ⊢
  by_cases hlw : l ≤ w
  · have : (∑ i ∈ s, (g i).coeff l).natDegree ≤ w - l := by
      refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
      by_cases h0 : (g i).coeff l = 0
      · rw [h0]; simp
      · have := h i hi l h0; omega
    omega
  · refine absurd (Finset.sum_eq_zero fun i hi => ?_) hl
    by_contra h0
    have := h i hi l h0; omega

lemma Wt.mul {f g : 𝕜[X][X]} {v w : ℕ} (hf : Wt f v) (hg : Wt g w) : Wt (f * g) (v + w) := by
  intro l hl
  rw [coeff_mul] at hl ⊢
  have key : ∀ x ∈ Finset.antidiagonal l, f.coeff x.1 * g.coeff x.2 ≠ 0 →
      (f.coeff x.1 * g.coeff x.2).natDegree + l ≤ v + w := by
    intro x hx h0
    have h1 := hf x.1 (left_ne_zero_of_mul h0)
    have h2 := hg x.2 (right_ne_zero_of_mul h0)
    have h3 := natDegree_mul_le (p := f.coeff x.1) (q := g.coeff x.2)
    have h4 := Finset.mem_antidiagonal.mp hx
    omega
  obtain ⟨x, hx, hx0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hl
  have hlw := key x hx hx0
  have : (∑ x ∈ Finset.antidiagonal l, f.coeff x.1 * g.coeff x.2).natDegree ≤ v + w - l := by
    refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    by_cases h0 : f.coeff i.1 * g.coeff i.2 = 0
    · rw [h0]; simp
    · have := key i hi h0; omega
  omega

lemma Wt.pow {f : 𝕜[X][X]} (hf : Wt f 1) (n : ℕ) : Wt (f ^ n) n := by
  induction n with
  | zero => rw [pow_zero, ← C_1, ← C_1]; exact wt_C_C 1
  | succ n ih => rw [pow_succ]; exact ih.mul hf

lemma wt_X : Wt (X : 𝕜[X][X]) 1 := by
  intro l hl
  rw [coeff_X] at hl ⊢
  split_ifs at hl ⊢ with h
  · simp [← h]
  · exact absurd rfl hl

lemma wt_linear (r s : 𝕜) : Wt (C (C r * X) - C (C s) * X : 𝕜[X][X]) 1 := by
  intro l hl
  rw [coeff_sub, coeff_C_mul, coeff_X, coeff_C] at hl ⊢
  rcases l with - | l
  · simpa using (natDegree_C_mul_le r X).trans natDegree_X_le
  · rcases l with - | l
    · simp
    · simp at hl

end weights

/-- The leading form of `G` on the line with slope `ρ`. -/
noncomputable def topForm (G : MvPolynomial (Fin 2) 𝕜) : 𝕜[X] :=
  ∑ m ∈ G.support with m 0 + m 1 = G.totalDegree, C (G.coeff m) * X ^ m 0

lemma degree_fin_two (m : Fin 2 →₀ ℕ) : (m.sum fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

lemma topForm_ne_zero {G : MvPolynomial (Fin 2) 𝕜} (h : G ≠ 0) : topForm G ≠ 0 := by
  obtain ⟨m, hm, hmd⟩ := Finset.exists_mem_eq_sup _ (MvPolynomial.support_nonempty.mpr h)
    (fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e)
  have hmd' : m 0 + m 1 = G.totalDegree := by rw [← degree_fin_two]; exact hmd.symm
  intro h0
  have h1 : (topForm G).coeff (m 0) = G.coeff m := by
    rw [topForm, finsetSum_coeff, Finset.sum_eq_single m]
    · simp
    · intro b hb hbm
      rw [coeff_C_mul, coeff_X_pow, ite_eq_right, mul_zero]
      intro hm0
      have := (Finset.mem_filter.mp hb).2
      apply hbm
      ext i
      fin_cases i
      · exact hm0.symm
      · change b 1 = m 1; omega
    · intro hb
      exact absurd (Finset.mem_filter.mpr ⟨hm, hmd'⟩) hb
  rw [h0, coeff_zero] at h1
  exact MvPolynomial.mem_support_iff.mp hm h1.symm

/-- The equation `G` in the coordinates `lam * a + mu * b` (inner variable) and `b`. -/
noncomputable def chart₀ (lam mu : 𝕜) (G : MvPolynomial (Fin 2) 𝕜) : 𝕜[X][X] :=
  MvPolynomial.aeval ![C (C lam⁻¹ * X) - C (C (lam⁻¹ * mu)) * X, X] G

lemma chart₀_eq (lam mu : 𝕜) (G : MvPolynomial (Fin 2) 𝕜) : chart₀ lam mu G
    = ∑ m ∈ G.support, C (C (G.coeff m)) * ((C (C lam⁻¹ * X) - C (C (lam⁻¹ * mu)) * X) ^ m 0 * X ^ m 1) := by
  rw [chart₀, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.prod_subset (Finset.subset_univ m.support) fun i _ hi => by
    rw [Finsupp.notMem_support_iff.mp hi, pow_zero], Fin.prod_univ_two]
  rfl

lemma wt_term (lam mu : 𝕜) (r : 𝕜) (i j : ℕ) :
    Wt (C (C r) * ((C (C lam⁻¹ * X) - C (C (lam⁻¹ * mu)) * X) ^ i * X ^ j)) (i + j) := by
  have := (wt_C_C r).mul (((wt_linear lam⁻¹ (lam⁻¹ * mu)).pow i).mul (wt_X.pow j))
  rwa [zero_add] at this

lemma wt_chart₀ (lam mu : 𝕜) (G : MvPolynomial (Fin 2) 𝕜) : Wt (chart₀ lam mu G) G.totalDegree := by
  rw [chart₀_eq]
  refine Wt.sum fun m hm => (wt_term lam mu _ _ _).mono ?_
  rw [← degree_fin_two]
  exact MvPolynomial.le_totalDegree hm

lemma coeff_linear_pow (r s : 𝕜) (i : ℕ) :
    ((C (C r * X) - C (C s) * X : 𝕜[X][X]) ^ i).coeff i = C ((-s) ^ i) := by
  have := coeff_pow_of_natDegree_le (p := (C (C r * X) - C (C s) * X : 𝕜[X][X])) (n := 1) (m := i)
    (wt_linear r s).natDegree_le
  rw [mul_one] at this
  rw [this]
  simp

lemma coeff_chart₀ (lam mu : 𝕜) (G : MvPolynomial (Fin 2) 𝕜) :
    (chart₀ lam mu G).coeff G.totalDegree = C ((topForm G).eval (-(lam⁻¹ * mu))) := by
  rw [chart₀_eq, finsetSum_coeff, topForm, eval_finsetSum, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m hm => ?_
  split_ifs with h
  · rw [← h, coeff_C_mul, coeff_mul_X_pow, coeff_linear_pow]
    simp
  · have h1 : m 0 + m 1 ≤ G.totalDegree := by
      rw [← degree_fin_two]; exact MvPolynomial.le_totalDegree hm
    exact coeff_eq_zero_of_natDegree_lt ((wt_term lam mu _ _ _).natDegree_le.trans_lt (by omega))

/-- The chart normalized to be monic. -/
noncomputable def chart (lam mu : 𝕜) (G : MvPolynomial (Fin 2) 𝕜) : 𝕜[X][X] :=
  C (C ((topForm G).eval (-(lam⁻¹ * mu)))⁻¹) * chart₀ lam mu G

lemma monicCurve_chart {lam mu : 𝕜} {G : MvPolynomial (Fin 2) 𝕜}
    (h : (topForm G).eval (-(lam⁻¹ * mu)) ≠ 0) : MonicCurve (chart lam mu G) G.totalDegree := by
  have hw : Wt (chart lam mu G) G.totalDegree := by
    have := (wt_C_C ((topForm G).eval (-(lam⁻¹ * mu)))⁻¹).mul (wt_chart₀ lam mu G)
    rwa [zero_add] at this
  have hc : (chart lam mu G).coeff G.totalDegree = 1 := by
    rw [chart, coeff_C_mul, coeff_chart₀, ← C_mul, inv_mul_cancel₀ h, C_1]
  have hm : (chart lam mu G).Monic := monic_of_natDegree_le_of_coeff_eq_one _ hw.natDegree_le hc
  refine ⟨hm, le_antisymm hw.natDegree_le (le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero)), hw⟩

lemma ev_chart₀ {lam mu : 𝕜} (hlam : lam ≠ 0) (G : MvPolynomial (Fin 2) 𝕜) {L : Type*} [Field L]
    [Algebra 𝕜 L] (p q : L) :
    ev (algebraMap 𝕜 L) (lam • p + mu • q) q (chart₀ lam mu G) = MvPolynomial.aeval ![p, q] G := by
  have hlam' : algebraMap 𝕜 L lam ≠ 0 := by simpa using hlam
  have h : (eval₂RingHom (eval₂RingHom (algebraMap 𝕜 L) (lam • p + mu • q)) q).comp
      ((MvPolynomial.aeval ![C (C lam⁻¹ * X) - C (C (lam⁻¹ * mu)) * X, X] :
        MvPolynomial (Fin 2) 𝕜 →ₐ[𝕜] 𝕜[X][X]) : MvPolynomial (Fin 2) 𝕜 →+* 𝕜[X][X])
      = ((MvPolynomial.aeval ![p, q] : MvPolynomial (Fin 2) 𝕜 →ₐ[𝕜] L) : MvPolynomial (Fin 2) 𝕜 →+* L) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [Polynomial.algebraMap_apply]
    · fin_cases i
      · simp [Algebra.smul_def]
        field_simp
        ring
      · simp
  exact congrArg (fun g : MvPolynomial (Fin 2) 𝕜 →+* L => g G) h

lemma chart_isChart {𝕜 : Type} [Field 𝕜] {lam mu : 𝕜} (hlam : lam ≠ 0) {G : MvPolynomial (Fin 2) 𝕜}
    (h : (topForm G).eval (-(lam⁻¹ * mu)) ≠ 0) : Chart lam mu (toCurve G) (chart lam mu G) := by
  intro L _ _ p q
  rw [ev_toCurve, ← ev_chart₀ hlam G p q]
  simp only [chart, ev, eval₂_mul, eval₂_C, coe_eval₂RingHom]
  rw [mul_eq_zero, or_iff_right]
  simpa using h

end Erdos104UnitCircles
