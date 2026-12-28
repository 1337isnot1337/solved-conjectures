import Conjectures.SubmaximalMinorsGin.Lefschetz
import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Dimension counts

The homogeneous components of an ideal, their dimensions, and the comparison with sets of
monomials.
-/

namespace SubmaximalMinorsGin

open MvPolynomial Finset Module
open scoped MonomialOrder

variable {σ : Type*} {K : Type*} [Field K]

/-- A space of polynomials has at least as many dimensions as leading monomials. -/
theorem card_le_finrank (ord : MonomialOrder σ) {V : Submodule K (MvPolynomial σ K)}
    [FiniteDimensional K V] (A : Finset (σ →₀ ℕ))
    (h : ∀ a ∈ A, ∃ f ∈ V, f ≠ 0 ∧ ord.degree f = a) : #A ≤ finrank K V := by
  classical
  choose! F h1 h2 h3 using h
  have hli : LinearIndependent K fun a : A => (⟨F a, h1 a a.2⟩ : V) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra! hne
    have hs : (univ.filter fun a : A => c a ≠ 0).Nonempty := by
      obtain ⟨a, ha⟩ := hne
      exact ⟨a, mem_filter.mpr ⟨mem_univ a, ha⟩⟩
    obtain ⟨a, ha, hmax⟩ := exists_max_image _ (fun a : A => ord.toSyn a.1) hs
    have hca := (mem_filter.mp ha).2
    have h4 : (∑ b : A, c b • F b).coeff a.1 = 0 := by
      have := congrArg (fun f : V => (f : MvPolynomial σ K).coeff a.1) hc
      simpa using this
    rw [coeff_sum, sum_eq_single a] at h4
    · rw [coeff_smul, smul_eq_mul] at h4
      refine mul_ne_zero hca ?_ h4
      have := ord.coeff_degree_ne_zero_iff.mpr (h2 a a.2)
      rwa [h3 a a.2] at this
    · intro b _ hba
      rw [coeff_smul, smul_eq_mul]
      by_cases hcb : c b = 0
      · rw [hcb, zero_mul]
      · rw [ord.coeff_eq_zero_of_lt, mul_zero]
        rw [h3 b b.2]
        refine lt_of_le_of_ne (hmax b (mem_filter.mpr ⟨mem_univ b, hcb⟩)) fun e => hba ?_
        exact Subtype.ext (ord.toSyn.injective e)
    · exact fun h => absurd (mem_univ a) h
  simpa using hli.fintype_card_le_finrank

/-- The exponent vectors of degree `d`. -/
def mons (σ : Type*) [Fintype σ] [DecidableEq σ] (d : ℕ) : Finset (σ →₀ ℕ) :=
  finsuppAntidiag univ d

theorem mem_mons [Fintype σ] [DecidableEq σ] {d : ℕ} {ν : σ →₀ ℕ} :
    ν ∈ mons σ d ↔ ν.degree = d := by
  rw [mons, mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  simp

/-- The component of degree `d` of an ideal. -/
noncomputable def piece (J : Ideal (MvPolynomial σ K)) (d : ℕ) : Submodule K (MvPolynomial σ K) :=
  J.restrictScalars K ⊓ homogeneousSubmodule σ K d

/-- The span of the monomials with exponents in `S`. -/
noncomputable def monSpan (K : Type*) [Field K] (S : Finset (σ →₀ ℕ)) :
    Submodule K (MvPolynomial σ K) :=
  Submodule.span K ((fun ν => monomial ν (1 : K)) '' S)

instance (S : Finset (σ →₀ ℕ)) : FiniteDimensional K (monSpan K S) :=
  FiniteDimensional.span_of_finite K (S.finite_toSet.image _)

theorem mem_monSpan {S : Finset (σ →₀ ℕ)} {f : MvPolynomial σ K} :
    f ∈ monSpan K S ↔
      ∀ ν ∈ f.support, ν ∈ S := by
  classical
  constructor
  · intro hf
    rw [monSpan] at hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨μ, hμ, rfl⟩ := hx
      intro ν hν
      exact mem_singleton.mp (support_monomial_subset hν) ▸ hμ
    | zero => simp
    | add x y _ _ hx hy =>
      intro ν hν
      rcases mem_union.mp (support_add hν) with h | h
      · exact hx ν h
      · exact hy ν h
    | smul a x _ hx => exact fun ν hν => hx ν (support_smul hν)
  · intro h
    rw [f.as_sum]
    refine Submodule.sum_mem _ fun ν hν => ?_
    have : monomial ν (f.coeff ν) = f.coeff ν • monomial ν (1 : K) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨ν, h ν hν, rfl⟩)

variable [Fintype σ] [DecidableEq σ]

theorem homogeneousSubmodule_eq_span (d : ℕ) : homogeneousSubmodule σ K d =
    monSpan K (mons σ d) := by
  ext f
  rw [mem_monSpan]
  constructor
  · intro hf ν hν
    rw [mem_mons]
    by_contra hc
    exact mem_support_iff.mp hν (IsHomogeneous.coeff_eq_zero hf hc)
  · intro h
    rw [mem_homogeneousSubmodule, f.as_sum]
    exact IsHomogeneous.sum _ _ _ fun ν hν => isHomogeneous_monomial _ (mem_mons.mp (h ν hν))

instance (d : ℕ) : FiniteDimensional K (homogeneousSubmodule σ K d) := by
  rw [homogeneousSubmodule_eq_span]
  infer_instance

instance (J : Ideal (MvPolynomial σ K)) (d : ℕ) : FiniteDimensional K (piece J d) :=
  Submodule.finiteDimensional_of_le (inf_le_right : piece J d ≤ homogeneousSubmodule σ K d)

omit [Fintype σ] [DecidableEq σ] in
theorem finrank_monSpan_le (S : Finset (σ →₀ ℕ)) :
    finrank K (monSpan K S) ≤ #S := by
  classical
  rw [monSpan, ← coe_image]
  exact (finrank_span_finset_le_card _).trans card_image_le

/-- If the monomials in `S` are independent modulo `J`, then the component of degree `d` of `J`
has at most the dimension given by the number of the other monomials. -/
theorem finrank_piece_add_card_le (ord : MonomialOrder σ) {J : Ideal (MvPolynomial σ K)} {d : ℕ}
    {S : Finset (σ →₀ ℕ)} (hS : S ⊆ mons σ d)
    (h : ∀ f ∈ J, (∀ ν ∈ f.support, ν ∈ S) → f = 0) :
    finrank K (piece J d) + #S ≤ #(mons σ d) := by
  classical
  set W := monSpan K S
  have h1 : #S ≤ finrank K W := by
    refine card_le_finrank ord S fun a ha => ⟨monomial a 1, ?_, by simp, ?_⟩
    · exact Submodule.subset_span ⟨a, ha, rfl⟩
    · rw [ord.degree_monomial, ite_eq_right one_ne_zero]
  have h2 : piece J d ⊓ W = ⊥ := by
    rw [eq_bot_iff]
    rintro f ⟨hf, hf'⟩
    exact h f hf.1 (mem_monSpan.mp hf')
  have h3 : piece J d ⊔ W ≤ homogeneousSubmodule σ K d := by
    refine sup_le inf_le_right ?_
    rw [homogeneousSubmodule_eq_span]
    exact Submodule.span_mono (Set.image_mono (coe_subset.mpr hS))
  have h4 := Submodule.finrank_sup_add_finrank_inf_eq (piece J d) W
  rw [h2, finrank_bot, add_zero] at h4
  have h5 := Submodule.finrank_mono h3
  have h6 : finrank K (homogeneousSubmodule σ K d) ≤ #(mons σ d) := by
    rw [homogeneousSubmodule_eq_span]
    exact finrank_monSpan_le _
  omega

/-- The initial ideal is not larger than the ideal. -/
theorem finrank_piece_initialIdeal_le (ord : MonomialOrder σ) {I : Ideal (MvPolynomial σ K)}
    (hI : HomIdeal I) (d : ℕ) :
    finrank K (piece (initialIdeal ord I) d) ≤ finrank K (piece I d) := by
  classical
  set B := (mons σ d).filter fun ν => ν ∉ std ord I
  have h1 : piece (initialIdeal ord I) d ≤ monSpan K B := by
    rintro f ⟨hf, hf'⟩
    rw [mem_monSpan]
    intro ν hν
    refine mem_filter.mpr ⟨mem_mons.mpr ?_, mem_initialIdeal.mp hf ν hν⟩
    by_contra hc
    exact mem_support_iff.mp hν (IsHomogeneous.coeff_eq_zero hf' hc)
  refine (Submodule.finrank_mono h1).trans ((finrank_monSpan_le B).trans ?_)
  refine card_le_finrank ord B fun ν hν => ?_
  obtain ⟨h2, h3⟩ := mem_filter.mp hν
  obtain ⟨f, h4, h5, h6, h7⟩ := exists_homogeneous hI h3
  rw [mem_mons.mp h2] at h5
  exact ⟨f, ⟨h4, h5⟩, by rintro rfl; simp at h7, h6⟩

omit [Fintype σ] [DecidableEq σ] in
theorem finrank_piece_map_le [Fintype σ] [DecidableEq σ] {N : ℕ} {g : Matrix σ (Fin N) K}
    (hg : Function.Surjective (subst g)) {I : Ideal (MvPolynomial σ K)} (hI : HomIdeal I) (d : ℕ) :
    finrank K (piece (I.map (subst g)) d) ≤ finrank K (piece I d) := by
  have h1 : piece (I.map (subst g)) d ≤ (piece I d).map (subst g).toLinearMap := by
    rintro f ⟨hf, hf'⟩
    obtain ⟨h, h1, rfl⟩ := (Ideal.mem_map_iff_of_surjective (subst g) hg).mp hf
    refine ⟨homogeneousComponent d h, ⟨hI h h1 d, homogeneousComponent_isHomogeneous _ _⟩, ?_⟩
    change subst g _ = _
    rw [← homogeneousComponent_subst, homogeneousComponent_eq_self hf']
  exact (Submodule.finrank_mono h1).trans (Submodule.finrank_map_le _ _)

/-- If all monomials of a set `Γ` are leading monomials of `J`, and if no component of `J` is
larger than the number of elements of `Γ`, then there are no other leading monomials. -/
theorem mem_std_iff_of_finrank_le (ord : MonomialOrder σ) {J : Ideal (MvPolynomial σ K)}
    (hJ : HomIdeal J) (Γ : (σ →₀ ℕ) → Prop) [DecidablePred Γ]
    (h : ∀ ν, Γ ν → ν ∉ std ord J)
    (hd : ∀ d, finrank K (piece J d) ≤ #((mons σ d).filter Γ)) (ν : σ →₀ ℕ) :
    ν ∈ std ord J ↔ ¬ Γ ν := by
  refine ⟨fun h1 h2 => h ν h2 h1, fun h1 => ?_⟩
  by_contra hc
  have h2 := card_le_finrank ord (V := piece J ν.degree)
    (insert ν ((mons σ ν.degree).filter Γ)) fun μ hμ => by
      have h3 : μ ∉ std ord J ∧ μ.degree = ν.degree := by
        rcases mem_insert.mp hμ with rfl | h3
        · exact ⟨hc, rfl⟩
        · exact ⟨h μ (mem_filter.mp h3).2, mem_mons.mp (mem_filter.mp h3).1⟩
      obtain ⟨f, h4, h5, h6, h7⟩ := exists_homogeneous hJ h3.1
      rw [h3.2] at h5
      exact ⟨f, ⟨h4, h5⟩, by rintro rfl; simp at h7, h6⟩
  rw [card_insert_of_notMem (fun h3 => h1 (mem_filter.mp h3).2)] at h2
  have := hd ν.degree
  omega

end SubmaximalMinorsGin
