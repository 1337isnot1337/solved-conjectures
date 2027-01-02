import Conjectures.Erdos104UnitCircles.Germs

/-!
# From a bounded sequence of curves to a curve over a countable field
-/

open Filter

namespace Erdos104UnitCircles

section degree

variable {𝕜 : Type*} [Field 𝕜]

lemma natDegree_swap_toCurve (G : MvPolynomial (Fin 2) 𝕜) :
    (Polynomial.Bivariate.swap (toCurve G)).natDegree = G.degreeOf 0 := by
  let φ : MvPolynomial (Fin 1) 𝕜 →ₐ[𝕜] Polynomial 𝕜 := (MvPolynomial.uniqueAlgEquiv 𝕜 (Fin 1)).toAlgHom
  have hφ : Function.Injective φ := (MvPolynomial.uniqueAlgEquiv 𝕜 (Fin 1)).injective
  let g₂ : MvPolynomial (Fin 2) 𝕜 →ₐ[𝕜] Polynomial (MvPolynomial (Fin 1) 𝕜) :=
    MvPolynomial.finSuccEquiv 𝕜 1
  let sw : Polynomial (Polynomial 𝕜) →ₐ[𝕜] Polynomial (Polynomial 𝕜) := Polynomial.Bivariate.swap (R := 𝕜)
  have h : (sw : Polynomial (Polynomial 𝕜) →+* Polynomial (Polynomial 𝕜)).comp (toCurve (𝕜 := 𝕜))
      = (Polynomial.mapRingHom (φ : MvPolynomial (Fin 1) 𝕜 →+* Polynomial 𝕜)).comp
        (g₂ : MvPolynomial (Fin 2) 𝕜 →+* _) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [sw, toCurve, g₂, φ, MvPolynomial.finSuccEquiv_apply, Polynomial.algebraMap_apply,
        Polynomial.Bivariate.swap_C_C]
    · refine Fin.cases ?_ (fun i => ?_) i
      · simp [sw, toCurve, g₂, MvPolynomial.finSuccEquiv_X_zero, Polynomial.Bivariate.swap_X]
      · fin_cases i
        have e : MvPolynomial.finSuccEquiv 𝕜 1 (MvPolynomial.X 1) = Polynomial.C (MvPolynomial.X 0) :=
          MvPolynomial.finSuccEquiv_X_succ (j := 0)
        simp [sw, toCurve, g₂, φ, e, Polynomial.Bivariate.swap_Y]
  have h1 := congrArg (fun g : MvPolynomial (Fin 2) 𝕜 →+* _ => g G) h
  change Polynomial.Bivariate.swap (toCurve G)
    = (MvPolynomial.finSuccEquiv 𝕜 1 G).map (φ : MvPolynomial (Fin 1) 𝕜 →+* Polynomial 𝕜) at h1
  rw [h1]
  exact (Polynomial.natDegree_map_eq_of_injective hφ _).trans (MvPolynomial.natDegree_finSuccEquiv G)

lemma natDegree_toCurve (G : MvPolynomial (Fin 2) 𝕜) : (toCurve G).natDegree = G.degreeOf 1 := by
  let sw : Polynomial (Polynomial 𝕜) →ₐ[𝕜] Polynomial (Polynomial 𝕜) := Polynomial.Bivariate.swap (R := 𝕜)
  have h : (sw : Polynomial (Polynomial 𝕜) →+* Polynomial (Polynomial 𝕜)).comp ((toCurve (𝕜 := 𝕜)).comp
        ((MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) : _ →ₐ[𝕜] _) :
          MvPolynomial (Fin 2) 𝕜 →+* MvPolynomial (Fin 2) 𝕜)) = toCurve := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [sw, toCurve, Polynomial.algebraMap_apply, Polynomial.Bivariate.swap_C_C]
    · fin_cases i <;> simp [sw, toCurve, Polynomial.Bivariate.swap_X, Polynomial.Bivariate.swap_Y]
  have h1 := congrArg (fun g : MvPolynomial (Fin 2) 𝕜 →+* _ => g G) h
  change Polynomial.Bivariate.swap (toCurve (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) G))
    = toCurve G at h1
  rw [← h1, natDegree_swap_toCurve]
  have := MvPolynomial.degreeOf_rename_of_injective (p := G) (Equiv.swap (0 : Fin 2) 1).injective 1
  rwa [Equiv.swap_apply_right] at this

lemma isCurve_iff {G : MvPolynomial (Fin 2) 𝕜} : (∃ e, IsCurve (toCurve G) e) ↔
    Irreducible G ∧ G.degreeOf 0 = G.degreeOf 1 ∧ 0 < G.degreeOf 1 := by
  constructor
  · rintro ⟨e, h⟩
    refine ⟨(MulEquiv.irreducible_iff (curveEquiv (𝕜 := 𝕜))).mp h.irr, ?_, ?_⟩
    · rw [← natDegree_swap_toCurve, ← natDegree_toCurve, h.degA, h.degB]
    · rw [← natDegree_toCurve, h.degB]; exact h.pos
  · rintro ⟨h1, h2, h3⟩
    exact ⟨G.degreeOf 1, irreducible_toCurve h1, natDegree_toCurve G,
      by rw [natDegree_swap_toCurve, h2], h3⟩

/-- The value of the leading form in terms of the coefficients. -/
lemma eval_topForm (G : MvPolynomial (Fin 2) 𝕜) (s : 𝕜) : (topForm G).eval s
    = ∑ x ∈ Finset.antidiagonal G.totalDegree,
      G.coeff (Finsupp.single 0 x.1 + Finsupp.single 1 x.2) * s ^ x.1 := by
  classical
  have hm : ∀ m : Fin 2 →₀ ℕ, Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) = m := by
    intro m; ext i; fin_cases i <;> simp
  rw [topForm, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  refine Finset.sum_bij_ne_zero (fun m _ _ => (m 0, m 1)) ?_ ?_ ?_ ?_
  · intro m hm _; exact Finset.mem_antidiagonal.mpr (Finset.mem_filter.mp hm).2
  · intro m _ _ m' _ _ h
    rw [← hm m, ← hm m', (Prod.mk.inj h).1, (Prod.mk.inj h).2]
  · intro x hx h0
    refine ⟨Finsupp.single 0 x.1 + Finsupp.single 1 x.2, ?_, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul h0), ?_⟩
      simpa using Finset.mem_antidiagonal.mp hx
    · simpa using h0
    · simp
  · intro m _ _; rw [hm]

end degree

section descent

variable {𝕜 : Type*} [Field 𝕜] [Algebra 𝕜 Hyp]

/-- `F` is the class of the sequence `P`. -/
def Repr {σ : Type*} (F : MvPolynomial σ 𝕜) (P : MvPolynomial σ (ℕ → ℂ)) : Prop :=
  MvPolynomial.map (algebraMap 𝕜 Hyp) F = MvPolynomial.map cls P

variable {σ : Type*} {F : MvPolynomial σ 𝕜} {P : MvPolynomial σ (ℕ → ℂ)}

lemma exists_repr (F : MvPolynomial σ 𝕜) : ∃ P, Repr F P := by
  obtain ⟨P, hP⟩ := MvPolynomial.map_surjective cls cls_surjective
    (MvPolynomial.map (algebraMap 𝕜 Hyp) F)
  exact ⟨P, hP.symm⟩

lemma Repr.support (h : Repr F P) :
    ∀ᶠ j in hyperfilter ℕ, (MvPolynomial.map (nth j) P).support = F.support := by
  filter_upwards [eventually_support P] with j hj
  rw [hj, ← h, MvPolynomial.support_map_of_injective _ (algebraMap 𝕜 Hyp).injective]

lemma Repr.ne_zero_iff (h : Repr F P) : F ≠ 0 ↔ ∀ᶠ j in hyperfilter ℕ, MvPolynomial.map (nth j) P ≠ 0 := by
  rw [← map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap 𝕜 Hyp).injective), h]
  exact ⟨eventually_map_ne_zero, map_cls_ne_zero⟩

lemma Repr.aeval (h : Repr F P) (x : σ → ℕ → ℂ) : MvPolynomial.aeval (fun i => cls (x i)) F
    = cls fun j => MvPolynomial.eval (fun i => x i j) (MvPolynomial.map (nth j) P) := by
  rw [← eval_cls, ← h, MvPolynomial.eval_map]; rfl

lemma Repr.irreducible (h : Repr F P) (hP : ∀ᶠ j in hyperfilter ℕ, Irreducible (MvPolynomial.map (nth j) P)) :
    Irreducible F := by
  have hdeg : ∀ {Q : MvPolynomial σ 𝕜} {R : MvPolynomial σ (ℕ → ℂ)}, Repr Q R →
      ∀ᶠ j in hyperfilter ℕ, IsUnit (MvPolynomial.map (nth j) R) → IsUnit Q := by
    intro Q R hQ
    filter_upwards [hQ.support] with j hj hu
    have h1 := MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hu
    have h2 : Q.totalDegree = 0 := by
      rw [MvPolynomial.totalDegree, ← hj]; exact h1.2
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h2
    rw [h2]
    refine (isUnit_iff_ne_zero.mpr fun h3 => ?_).map MvPolynomial.C
    have h4 : Q = 0 := by rw [h2, h3, map_zero]
    rw [h4, MvPolynomial.support_zero, MvPolynomial.support_eq_empty] at hj
    exact hu.ne_zero hj
  refine ⟨fun hu => ?_, fun {p q} hpq => ?_⟩
  · obtain ⟨j, h1, h2⟩ := (hP.and h.support).exists
    have h3 := MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hu
    have h4 : (MvPolynomial.map (nth j) P).totalDegree = 0 := by
      rw [MvPolynomial.totalDegree, h2]; exact h3.2
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h4
    refine h1.not_isUnit ?_
    rw [h4]
    refine (isUnit_iff_ne_zero.mpr fun h5 => h1.ne_zero ?_).map MvPolynomial.C
    rw [h4, h5, map_zero]
  · obtain ⟨p', hp⟩ := exists_repr p
    obtain ⟨q', hq⟩ := exists_repr q
    have h0 : MvPolynomial.map cls (P - p' * q') = 0 := by
      rw [map_sub, map_mul, ← h, ← hp, ← hq, hpq, map_mul, sub_self]
    obtain ⟨j, ⟨⟨h1, h2⟩, h3⟩, h4⟩ :=
      (((hP.and (eventually_map_eq_zero h0)).and (hdeg hp)).and (hdeg hq)).exists
    rw [map_sub, map_mul, sub_eq_zero] at h2
    exact (h1.isUnit_or_isUnit h2).imp h3 h4

lemma Repr.isCurve {F : MvPolynomial (Fin 2) 𝕜} {P : MvPolynomial (Fin 2) (ℕ → ℂ)} (h : Repr F P)
    (hP : ∀ᶠ j in hyperfilter ℕ, ∃ e, IsCurve (toCurve (MvPolynomial.map (nth j) P)) e) :
    ∃ e, IsCurve (toCurve F) e := by
  rw [isCurve_iff]
  simp only [isCurve_iff] at hP
  obtain ⟨j, h1, h2⟩ := (hP.and h.support).exists
  refine ⟨h.irreducible (hP.mono fun _ h => h.1), ?_⟩
  classical
  have h3 : ∀ i, (MvPolynomial.map (nth j) P).degreeOf i = F.degreeOf i := fun i => by
    rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup, h2]
  rw [← h3, ← h3]; exact h1.2

lemma Repr.topForm_ne_zero {F : MvPolynomial (Fin 2) 𝕜} {P : MvPolynomial (Fin 2) (ℕ → ℂ)} (h : Repr F P)
    {s : 𝕜} {s' : ℕ → ℂ} (hs : algebraMap 𝕜 Hyp s = cls s')
    (hP : ∀ᶠ j in hyperfilter ℕ, (topForm (MvPolynomial.map (nth j) P)).eval (s' j) ≠ 0) :
    (topForm F).eval s ≠ 0 := by
  intro h0
  have h1 : cls (∑ x ∈ Finset.antidiagonal F.totalDegree,
      P.coeff (Finsupp.single 0 x.1 + Finsupp.single 1 x.2) * s' ^ x.1) = 0 := by
    rw [← map_zero (algebraMap 𝕜 Hyp), ← h0, eval_topForm, map_sum, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h2 := congrArg (fun Q : MvPolynomial (Fin 2) Hyp => Q.coeff (Finsupp.single 0 x.1 + Finsupp.single 1 x.2)) h
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map] at h2
    rw [map_mul, map_mul, map_pow, map_pow, h2, hs]
  obtain ⟨j, ⟨h2, h3⟩, h4⟩ := ((hP.and h.support).and (cls_eq_zero_iff.mp h1)).exists
  apply h2
  have h5 : (MvPolynomial.map (nth j) P).totalDegree = F.totalDegree := by
    rw [MvPolynomial.totalDegree, h3]; rfl
  rw [eval_topForm, h5, ← h4, Finset.sum_apply]
  exact Finset.sum_congr rfl fun x _ => by rw [MvPolynomial.coeff_map]; rfl

/-- A polynomial whose coefficients lie in a subfield. -/
lemma exists_descent {𝕂 : IntermediateField ℚ Hyp} {P : MvPolynomial σ (ℕ → ℂ)}
    (h : ∀ m ∈ P.support, cls (P.coeff m) ∈ 𝕂) : ∃ F : MvPolynomial σ 𝕂, Repr F P := by
  classical
  refine ⟨∑ m ∈ P.support.attach, MvPolynomial.monomial m.1 ⟨_, h m.1 m.2⟩, ?_⟩
  rw [Repr, map_sum]
  conv_rhs => rw [P.as_sum, map_sum, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.map_monomial, MvPolynomial.map_monomial]; rfl

end descent

end Erdos104UnitCircles
