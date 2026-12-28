import Conjectures.GorensteinHilbertMinima.Gorenstein
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Gorenstein algebras from functionals

A function `ψ` on the monomials of degree `e` in finitely many variables, not identically zero,
defines a Gorenstein algebra: the quotient of the polynomial ring by the largest ideal on which
the linear extension of `ψ` vanishes. The dimension of its component of degree `d` is the
rank of the matrix `ψ (α + β)` with `α` of degree `d`.
-/

namespace GorensteinHilbertMinima

open Module Submodule MvPolynomial

universe u

variable {k : Type u} [Field k] {σ : Type} [Fintype σ]

/-- The degree of a monomial in the variables `σ`. -/
def mdeg (α : σ → ℕ) : ℕ := ∑ i, α i

/-- The row with index `α` of the matrix `ψ (α + β)`. -/
def row (ψ : (σ → ℕ) → k) (α : σ → ℕ) : (σ → ℕ) → k := fun β ↦ ψ (α + β)

/-- The rank of the rows of degree `d`. -/
noncomputable def hilb (ψ : (σ → ℕ) → k) (d : ℕ) : ℕ :=
  finrank k (span k (row ψ '' {α | mdeg α = d}))

lemma mdeg_eq (α : σ →₀ ℕ) : mdeg (α : σ → ℕ) = α.degree := by
  rw [Finsupp.degree_eq_sum]
  rfl

lemma mdeg_of_mem_support {f : MvPolynomial σ k} {d : ℕ} (hf : f.IsHomogeneous d) {α : σ →₀ ℕ}
    (hα : α ∈ f.support) : mdeg (α : σ → ℕ) = d := by
  rw [mdeg_eq]
  by_contra h
  exact mem_support_iff.1 hα (hf.coeff_eq_zero h)

section Quotient

variable (I : Ideal (MvPolynomial σ k))

/-- The homogeneous components of a quotient of a polynomial ring. -/
noncomputable def comps (l : ℕ) : Submodule k (MvPolynomial σ k ⧸ I) :=
  (homogeneousSubmodule σ k l).map (Ideal.Quotient.mkₐ k I).toLinearMap

variable {I}

omit [Fintype σ] in
lemma isInternal_comps (hI : ∀ f ∈ I, ∀ d, homogeneousComponent d f ∈ I) :
    DirectSum.IsInternal (comps I) := by
  classical
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have h1 : ∀ d, ∃ f ∈ homogeneousSubmodule σ k d, Ideal.Quotient.mk I f = x d := fun d ↦ (x d).2
    choose f hf hfx using h1
    have h2 : ∑ d ∈ x.support, f d ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
      simp only [hfx]
      rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum] at hx
      exact hx
    refine DFinsupp.ext fun d ↦ Subtype.ext ?_
    change (x d : MvPolynomial σ k ⧸ I) = 0
    by_cases hd : d ∈ x.support
    · have h3 := hI _ h2 d
      rw [map_sum, Finset.sum_eq_single d, homogeneousComponent_of_mem (hf d), ite_eq_left rfl] at h3
      · rw [← hfx]
        exact Ideal.Quotient.eq_zero_iff_mem.2 h3
      · intro d' _ hd'
        rw [homogeneousComponent_of_mem (hf d'), ite_eq_right hd'.symm]
      · exact fun h ↦ absurd hd h
    · rw [DFinsupp.notMem_support_iff.1 hd]
      rfl
  · intro a
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨∑ d ∈ Finset.range (f.totalDegree + 1), DirectSum.of (fun l ↦ comps I l) d
      ⟨Ideal.Quotient.mk I (homogeneousComponent d f),
        mem_map_of_mem (f := (Ideal.Quotient.mkₐ k I).toLinearMap) (homogeneousComponent_mem d f)⟩,
      ?_⟩
    rw [map_sum]
    simp only [DirectSum.coeAddMonoidHom_of]
    rw [← map_sum, sum_homogeneousComponent]

/-- The grading of a quotient by a homogeneous ideal. -/
@[implicit_reducible]
noncomputable def gradedQuotient (hI : ∀ f ∈ I, ∀ d, homogeneousComponent d f ∈ I) :
    GradedAlgebra (comps I) :=
  { (isInternal_comps hI).chooseDecomposition with
    one_mem := ⟨1, isHomogeneous_one σ k, map_one (Ideal.Quotient.mkₐ k I)⟩
    mul_mem := by
      rintro l l' _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
      exact ⟨f * g, IsHomogeneous.mul hf hg, map_mul (Ideal.Quotient.mkₐ k I) f g⟩ }

end Quotient

section Functional

variable (ψ : (σ → ℕ) → k)

/-- The linear extension of `ψ` to polynomials. -/
noncomputable def functional : MvPolynomial σ k →ₗ[k] k :=
  (basisMonomials σ k).constr k fun α ↦ ψ α

omit [Fintype σ] in
lemma functional_monomial (α : σ →₀ ℕ) (c : k) : functional ψ (monomial α c) = c * ψ α := by
  have h : functional ψ (monomial α 1) = ψ α := by
    have := (basisMonomials σ k).constr_basis k (fun α ↦ ψ α) α
    rwa [coe_basisMonomials] at this
  rw [← h, ← smul_eq_mul, ← map_smul, smul_monomial, smul_eq_mul, mul_one]

/-- The largest ideal on which the functional vanishes. -/
noncomputable def annih : Ideal (MvPolynomial σ k) where
  carrier := {f | ∀ g, functional ψ (f * g) = 0}
  zero_mem' := fun g ↦ by rw [zero_mul, map_zero]
  add_mem' := fun hf hg h ↦ by rw [add_mul, map_add, hf h, hg h, add_zero]
  smul_mem' := fun c f hf g ↦ by
    rw [smul_eq_mul, mul_comm c, mul_assoc]
    exact hf _

omit [Fintype σ] in
lemma mem_annih {f : MvPolynomial σ k} :
    f ∈ annih ψ ↔ ∀ β, functional ψ (f * monomial β 1) = 0 := by
  refine ⟨fun h β ↦ h _, fun h g ↦ ?_⟩
  induction g using MvPolynomial.induction_on' with
  | monomial β c =>
    have h1 : (monomial β c : MvPolynomial σ k) = c • monomial β 1 := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [h1, mul_smul_comm, map_smul, h, smul_zero]
  | add p q hp hq => rw [mul_add, map_add, hp, hq, add_zero]

/-- The rows of polynomials. -/
noncomputable def rowMap : MvPolynomial σ k →ₗ[k] ((σ → ℕ) → k) :=
  LinearMap.pi fun β ↦ functional ψ ∘ₗ
    LinearMap.mulRight k (monomial (Finsupp.equivFunOnFinite.symm β) 1)

lemma rowMap_apply (f : MvPolynomial σ k) (β : σ → ℕ) : rowMap ψ f β =
    functional ψ (f * monomial (Finsupp.equivFunOnFinite.symm β) 1) := by
  rw [rowMap, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.mulRight_apply]

lemma rowMap_monomial (α : σ →₀ ℕ) (c : k) : rowMap ψ (monomial α c) = c • row ψ α := by
  funext β
  rw [rowMap_apply, monomial_mul_monomial, functional_monomial, mul_one, Pi.smul_apply, smul_eq_mul, row,
    Finsupp.coe_add, Finsupp.coe_equivFunOnFinite_symm]

lemma rowMap_eq_zero {f : MvPolynomial σ k} : rowMap ψ f = 0 ↔ f ∈ annih ψ := by
  rw [mem_annih, funext_iff]
  refine ⟨fun h β ↦ ?_, fun h β ↦ ?_⟩
  · have := h β
    rwa [rowMap_apply, Finsupp.equivFunOnFinite_symm_coe] at this
  · rw [rowMap_apply, h, Pi.zero_apply]

lemma map_rowMap (d : ℕ) :
    (homogeneousSubmodule σ k d).map (rowMap ψ) = span k (row ψ '' {α | mdeg α = d}) := by
  apply le_antisymm
  · rintro _ ⟨f, hf, rfl⟩
    rw [f.as_sum, map_sum]
    refine sum_mem fun α hα ↦ ?_
    rw [rowMap_monomial]
    refine smul_mem _ _ (subset_span ⟨α, ?_, rfl⟩)
    exact mdeg_of_mem_support hf hα
  · rw [span_le]
    rintro _ ⟨α, hα, rfl⟩
    refine ⟨monomial (Finsupp.equivFunOnFinite.symm α) 1, isHomogeneous_monomial 1 ?_, ?_⟩
    · rw [← mdeg_eq]
      exact hα
    · rw [rowMap_monomial, one_smul]
      rfl

lemma finrank_map_eq_of_ker {V V₁ V₂ : Type*} [AddCommGroup V] [Module k V] [AddCommGroup V₁]
    [Module k V₁] [AddCommGroup V₂] [Module k V₂] (U : Submodule k V) (f : V →ₗ[k] V₁)
    (g : V →ₗ[k] V₂) (h : LinearMap.ker f = LinearMap.ker g) :
    finrank k (U.map f) = finrank k (U.map g) := by
  rw [← LinearMap.range_domRestrict, ← LinearMap.range_domRestrict,
    ← (f.domRestrict U).quotKerEquivRange.finrank_eq,
    ← (g.domRestrict U).quotKerEquivRange.finrank_eq, LinearMap.ker_domRestrict,
    LinearMap.ker_domRestrict, h]

lemma finrank_comps (d : ℕ) : finrank k (comps (annih ψ) d) = hilb ψ d := by
  rw [hilb, ← map_rowMap]
  refine finrank_map_eq_of_ker _ _ _ ?_
  ext f
  rw [LinearMap.mem_ker, LinearMap.mem_ker, rowMap_eq_zero]
  exact Ideal.Quotient.eq_zero_iff_mem

variable {ψ} {e : ℕ} (hψ : ∀ α, ψ α ≠ 0 → mdeg α = e)
include hψ

lemma functional_eq_zero {f : MvPolynomial σ k} {d : ℕ} (hf : f.IsHomogeneous d) (hd : d ≠ e) :
    functional ψ f = 0 := by
  rw [f.as_sum, map_sum]
  refine Finset.sum_eq_zero fun α hα ↦ ?_
  rw [functional_monomial]
  have h1 := mdeg_of_mem_support hf hα
  by_cases h : ψ α = 0
  · rw [h, mul_zero]
  · exact absurd (h1.symm.trans (hψ _ h)) hd

lemma homogeneous_annih : ∀ f ∈ annih ψ, ∀ d, homogeneousComponent d f ∈ annih ψ := by
  intro f hf d
  rw [mem_annih] at hf ⊢
  intro β
  have hβ : (monomial β (1 : k)).IsHomogeneous β.degree := isHomogeneous_monomial 1 rfl
  by_cases hd : d + β.degree = e
  · have h1 := hf β
    nth_rw 1 [← sum_homogeneousComponent f] at h1
    rw [Finset.sum_mul, map_sum] at h1
    by_cases h2 : d < f.totalDegree + 1
    · rw [Finset.sum_eq_single d] at h1
      · exact h1
      · intro d' _ hd'
        exact functional_eq_zero hψ ((homogeneousComponent_isHomogeneous d' f).mul hβ) (by omega)
      · exact fun h ↦ absurd (Finset.mem_range.2 h2) h
    · rw [homogeneousComponent_eq_zero _ _ (by omega), zero_mul, map_zero]
  · exact functional_eq_zero hψ ((homogeneousComponent_isHomogeneous d f).mul hβ) hd

lemma mem_annih_of_lt {f : MvPolynomial σ k} {d : ℕ} (hf : f.IsHomogeneous d) (hd : e < d) :
    f ∈ annih ψ := by
  rw [mem_annih]
  intro β
  exact functional_eq_zero hψ (hf.mul (isHomogeneous_monomial 1 rfl)) (by omega)

lemma exists_small (f : MvPolynomial σ k) :
    f - ∑ d ∈ Finset.range (e + 1), homogeneousComponent d f ∈ annih ψ := by
  set N := max (e + 1) (f.totalDegree + 1)
  have h1 : f = ∑ d ∈ Finset.range N, homogeneousComponent d f := by
    nth_rw 1 [← sum_homogeneousComponent f]
    refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun d _ hd ↦ ?_
    rw [Finset.mem_range] at hd
    exact homogeneousComponent_eq_zero _ _ (by omega)
  nth_rw 1 [h1]
  rw [← Finset.sum_range_add_sum_Ico _ (le_max_left (e + 1) (f.totalDegree + 1)),
    add_sub_cancel_left]
  refine sum_mem fun d hd ↦ mem_annih_of_lt hψ (homogeneousComponent_isHomogeneous d f) ?_
  exact (Finset.mem_Ico.1 hd).1

/-- **Gorenstein algebras from functionals.** -/
theorem isStandardGorenstein_annih (hne : ∃ α, ψ α ≠ 0) :
    letI := gradedQuotient (homogeneous_annih hψ)
    IsStandardGorenstein (comps (annih ψ)) e := by
  let := gradedQuotient (homogeneous_annih hψ)
  let q := (Ideal.Quotient.mkₐ k (annih ψ)).toLinearMap
  have hq : ∀ {f}, q f = 0 ↔ f ∈ annih ψ := Ideal.Quotient.eq_zero_iff_mem
  have hqe : ∀ f, q f = q (∑ d ∈ Finset.range (e + 1), homogeneousComponent d f) := by
    intro f
    rw [← sub_eq_zero, ← map_sub, hq]
    exact exists_small hψ f
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Module.Finite.of_surjective (q ∘ₗ (restrictTotalDegree σ k e).subtype) fun a ↦ ?_
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨⟨∑ d ∈ Finset.range (e + 1), homogeneousComponent d f, ?_⟩, (hqe f).symm⟩
    refine sum_mem fun d hd ↦ ?_
    rw [mem_restrictTotalDegree]
    exact (homogeneousComponent_isHomogeneous d f).totalDegree_le.trans
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hd))
  · rw [comps, homogeneousSubmodule_zero]
    exact Submodule.map_one _
  · rw [eq_top_iff]
    intro a _
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    have h1 : f ∈ Algebra.adjoin k (Set.range (X : σ → MvPolynomial σ k)) := by
      rw [adjoin_range_X]
      exact Algebra.mem_top
    have h2 := (Algebra.adjoin k (Set.range (X : σ → MvPolynomial σ k))).mem_map.2
      ⟨f, h1, (rfl : Ideal.Quotient.mkₐ k (annih ψ) f = _)⟩
    rw [AlgHom.map_adjoin] at h2
    refine Algebra.adjoin_mono ?_ h2
    rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
    exact ⟨X s, isHomogeneous_X k s, rfl⟩
  · obtain ⟨α, hα⟩ := hne
    intro h
    have h1 : q (monomial (Finsupp.equivFunOnFinite.symm α) 1) ∈ comps (annih ψ) e :=
      mem_map_of_mem (isHomogeneous_monomial 1 (by rw [← mdeg_eq]; exact hψ α hα))
    rw [h, mem_bot, hq] at h1
    have h2 := h1 1
    rw [mul_one, functional_monomial, one_mul] at h2
    exact hα h2
  · intro l hl
    rw [eq_bot_iff]
    rintro _ ⟨f, hf, rfl⟩
    exact hq.2 (mem_annih_of_lt hψ hf hl)
  · obtain ⟨α, hα⟩ := hne
    set α' := Finsupp.equivFunOnFinite.symm α
    have hm : (monomial α' (1 : k)).IsHomogeneous e :=
      isHomogeneous_monomial 1 (by rw [← mdeg_eq]; exact hψ α hα)
    have hφ : functional ψ (monomial α' 1) = ψ α := by
      rw [functional_monomial, one_mul, Finsupp.coe_equivFunOnFinite_symm]
    have h0 : q (monomial α' 1) ≠ 0 := by
      rw [Ne, hq]
      intro h
      have h1 := h 1
      rw [mul_one, hφ] at h1
      exact hα h1
    have h1 : socle (comps (annih ψ)) = span k {q (monomial α' 1)} := by
      apply le_antisymm
      · intro a ha
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
        refine mem_span_singleton.2 ⟨functional ψ f / ψ α, ?_⟩
        rw [← map_smul]
        change q _ = q f
        rw [eq_comm, ← sub_eq_zero, ← map_sub, hq, mem_annih]
        intro β
        by_cases hβ : β = 0
        · subst hβ
          rw [← C_apply, C_1, mul_one, map_sub, map_smul, hφ, smul_eq_mul, div_mul_cancel₀ _ hα,
            sub_self]
        · obtain ⟨s, hs⟩ := Finsupp.ne_iff.1 hβ
          rw [Finsupp.coe_zero, Pi.zero_apply] at hs
          have h2 : β = Finsupp.single s 1 + (β - Finsupp.single s 1) := by
            rw [add_tsub_cancel_of_le]
            exact Finsupp.single_le_iff.2 (by omega)
          have h3 : (monomial β 1 : MvPolynomial σ k)
              = X s * monomial (β - Finsupp.single s 1) 1 := by
            rw [X, monomial_mul_monomial, ← h2, one_mul]
          have h4 : f * X s ∈ annih ψ := by
            refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
            rw [map_mul]
            exact ha 1 one_pos _ ⟨X s, isHomogeneous_X k s, rfl⟩
          have h5 : (functional ψ f / ψ α) • monomial α' 1 * X s ∈ annih ψ := by
            rw [smul_mul_assoc, smul_eq_C_mul]
            exact Ideal.mul_mem_left _ _ (mem_annih_of_lt hψ (hm.mul (isHomogeneous_X k s))
              (Nat.lt_succ_self e))
          rw [h3, ← mul_assoc, sub_mul]
          exact sub_mem h4 h5 _
      · rw [span_singleton_le_iff_mem]
        rintro l hl _ ⟨g, hg, rfl⟩
        have h2 : monomial α' 1 * g ∈ annih ψ := mem_annih_of_lt hψ (hm.mul hg) (by omega)
        exact (map_mul (Ideal.Quotient.mkₐ k (annih ψ)) _ _).symm.trans (hq.2 h2)
    rw [h1, finrank_span_singleton h0]

end Functional

/-- `h` is the **Hilbert function** of a standard graded Artinian Gorenstein algebra of socle
degree `e` over `k`. -/
def IsGorensteinHilbert (k : Type u) [Field k] (e : ℕ) (h : ℕ → ℕ) : Prop :=
  ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A) (𝒜 : ℕ → Submodule k A)
    (_ : GradedAlgebra 𝒜), IsStandardGorenstein 𝒜 e ∧ ∀ l, h l = finrank k (𝒜 l)

theorem isGorensteinHilbert_hilb {ψ : (σ → ℕ) → k} {e : ℕ} (hψ : ∀ α, ψ α ≠ 0 → mdeg α = e)
    (hne : ∃ α, ψ α ≠ 0) : IsGorensteinHilbert k e (hilb ψ) :=
  ⟨_, _, _, _, gradedQuotient (homogeneous_annih hψ), isStandardGorenstein_annih hψ hne,
    fun l ↦ (finrank_comps ψ l).symm⟩

end GorensteinHilbertMinima
