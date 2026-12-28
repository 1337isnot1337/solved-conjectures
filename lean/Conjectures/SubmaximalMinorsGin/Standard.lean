import Conjectures.SubmaximalMinorsGin.Defs
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Tactic.LinearCombination

/-!
# Standard monomials

General facts on initial ideals: homogeneous ideals, standard monomials, and the consequences of the
special position of the last variables in the degree reverse lexicographic order.
-/

namespace SubmaximalMinorsGin

open MvPolynomial Finset
open scoped MonomialOrder

variable {σ : Type*} {K : Type*} [Field K]

/-! ### Homogeneous ideals -/

/-- An ideal that contains the homogeneous components of its elements. -/
def HomIdeal {A : Type*} [CommRing A] (J : Ideal (MvPolynomial σ A)) : Prop :=
  ∀ f ∈ J, ∀ n, homogeneousComponent n f ∈ J

theorem homIdeal_iff {A : Type*} [CommRing A] {J : Ideal (MvPolynomial σ A)} :
    HomIdeal J ↔ letI := MvPolynomial.gradedAlgebra (σ := σ) (R := A)
      J.IsHomogeneous (homogeneousSubmodule σ A) := by
  let := MvPolynomial.gradedAlgebra (σ := σ) (R := A)
  constructor
  · intro h n f hf
    have := h f hf n
    rwa [← decomposition.decompose'_apply] at this
  · intro h f hf n
    exact homogeneousComponent_mem_of_mem h hf n

theorem homIdeal_span {A : Type*} [CommRing A] {S : Set (MvPolynomial σ A)}
    (h : ∀ f ∈ S, ∃ n, f.IsHomogeneous n) : HomIdeal (Ideal.span S) := by
  rw [homIdeal_iff]
  let := MvPolynomial.gradedAlgebra (σ := σ) (R := A)
  exact Ideal.homogeneous_span _ _ h

/-! ### Leading monomials of an ideal -/

/-- The standard monomials of `J`: the exponent vectors that are not the leading exponent of an
element of `J`. -/
def std (ord : MonomialOrder σ) (J : Ideal (MvPolynomial σ K)) : Set (σ →₀ ℕ) :=
  {ν | ¬ ∃ h ∈ J, h ≠ 0 ∧ ord.degree h = ν}

theorem notMem_std {ord : MonomialOrder σ} {J : Ideal (MvPolynomial σ K)} {ν : σ →₀ ℕ} :
    ν ∉ std ord J ↔ ∃ h ∈ J, h ≠ 0 ∧ ord.degree h = ν := not_not

theorem notMem_std_add {ord : MonomialOrder σ} {J : Ideal (MvPolynomial σ K)} {ν : σ →₀ ℕ}
    (h : ν ∉ std ord J) (a : σ →₀ ℕ) : a + ν ∉ std ord J := by
  classical
  obtain ⟨f, hf, h0, rfl⟩ := notMem_std.mp h
  have hm : (monomial a (1 : K)) ≠ 0 := by simp
  refine notMem_std.mpr ⟨monomial a 1 * f, J.mul_mem_left _ hf, mul_ne_zero hm h0, ?_⟩
  rw [ord.degree_mul hm h0, ord.degree_monomial]
  simp

theorem std_mono {ord : MonomialOrder σ} {J : Ideal (MvPolynomial σ K)} {ν μ : σ →₀ ℕ}
    (h : ν ∈ std ord J) (hμ : μ ≤ ν) : μ ∈ std ord J := by
  by_contra hc
  have := notMem_std_add hc (ν - μ)
  rw [tsub_add_cancel_of_le hμ] at this
  exact this h

theorem mem_initialIdeal {ord : MonomialOrder σ} {J : Ideal (MvPolynomial σ K)}
    {f : MvPolynomial σ K} :
    f ∈ initialIdeal ord J ↔ ∀ ν ∈ f.support, ν ∉ std ord J := by
  have h : initialIdeal ord J = Ideal.span ((fun s => monomial s (1 : K)) '' (std ord J)ᶜ) := by
    rw [initialIdeal]
    congr 1
    ext g
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_compl_iff, notMem_std]
    constructor
    · rintro ⟨f, ⟨h1, h2⟩, rfl⟩
      exact ⟨_, ⟨f, h1, h2, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨f, h1, h2, rfl⟩, rfl⟩
      exact ⟨f, ⟨h1, h2⟩, rfl⟩
  rw [h, mem_ideal_span_monomial_image]
  refine forall₂_congr fun ν _ => ⟨?_, fun h => ⟨ν, h, le_rfl⟩⟩
  rintro ⟨μ, hμ, hle⟩ hc
  exact hμ (std_mono hc hle)

theorem homIdeal_initialIdeal (ord : MonomialOrder σ) (J : Ideal (MvPolynomial σ K)) :
    HomIdeal (initialIdeal ord J) := by
  classical
  intro f hf n
  rw [mem_initialIdeal] at hf ⊢
  intro ν hν
  rw [support_homogeneousComponent] at hν
  exact hf ν (mem_filter.mp hν).1

/-- A leading monomial of a homogeneous ideal is the leading monomial of a homogeneous element. -/
theorem exists_homogeneous {ord : MonomialOrder σ} {J : Ideal (MvPolynomial σ K)}
    (hJ : HomIdeal J) {ν : σ →₀ ℕ} (h : ν ∉ std ord J) :
    ∃ f ∈ J, f.IsHomogeneous ν.degree ∧ ord.degree f = ν ∧ f.coeff ν = 1 := by
  obtain ⟨f, hf, h0, rfl⟩ := notMem_std.mp h
  set c := f.coeff (ord.degree f)
  have hc : c ≠ 0 := ord.coeff_degree_ne_zero_iff.mpr h0
  refine ⟨C c⁻¹ * homogeneousComponent (ord.degree f).degree f, J.mul_mem_left _ (hJ f hf _), ?_,
    ?_, ?_⟩
  · exact (homogeneousComponent_isHomogeneous _ f).C_mul _
  · have h1 : (C c⁻¹ * homogeneousComponent (ord.degree f).degree f).coeff
        (ord.degree f) ≠ 0 := by
      rw [coeff_C_mul, coeff_homogeneousComponent, ite_eq_left rfl]
      exact mul_ne_zero (inv_ne_zero hc) hc
    refine ord.toSyn.injective (le_antisymm ?_ (ord.le_degree (mem_support_iff.mpr h1)))
    rw [ord.degree_le_iff]
    intro b hb
    apply ord.le_degree
    rw [mem_support_iff] at hb ⊢
    rw [coeff_C_mul, coeff_homogeneousComponent] at hb
    intro h2
    rw [h2] at hb
    simp at hb
  · rw [coeff_C_mul, coeff_homogeneousComponent, ite_eq_left rfl]
    exact inv_mul_cancel₀ hc

/-- Reduction to a combination of standard monomials of the same degree. -/
theorem exists_std_combination (ord : MonomialOrder σ) {J : Ideal (MvPolynomial σ K)}
    (hJ : HomIdeal J) {d : ℕ} {f : MvPolynomial σ K} (hf : f.IsHomogeneous d) :
    ∃ g : MvPolynomial σ K, g.IsHomogeneous d ∧ (∀ ν ∈ g.support, ν ∈ std ord J) ∧ f - g ∈ J := by
  classical
  have mono : ∀ a : ord.syn, ∀ ν : σ →₀ ℕ, ord.toSyn ν = a → ν.degree = d →
      ∃ g : MvPolynomial σ K, g.IsHomogeneous d ∧ (∀ ν ∈ g.support, ν ∈ std ord J) ∧
        monomial ν 1 - g ∈ J := by
    intro a
    induction a using WellFoundedLT.induction with
    | _ a ih =>
      rintro ν rfl hν
      by_cases hs : ν ∈ std ord J
      · refine ⟨monomial ν 1, isHomogeneous_monomial _ hν, fun μ hμ => ?_, by simp⟩
        rw [support_monomial, ite_eq_right one_ne_zero, mem_singleton] at hμ
        exact hμ ▸ hs
      obtain ⟨h, hh, hhom, hdeg, hc⟩ := exists_homogeneous hJ hs
      rw [hν] at hhom
      have hterm : ∀ μ : σ →₀ ℕ, ∃ g : MvPolynomial σ K, g.IsHomogeneous d ∧
          (∀ ν ∈ g.support, ν ∈ std ord J) ∧ (μ ∈ h.support.erase ν → monomial μ 1 - g ∈ J) := by
        intro μ
        by_cases hμ : μ ∈ h.support.erase ν
        · have h1 := ord.le_degree (mem_of_mem_erase hμ)
          rw [hdeg] at h1
          have h2 : ord.toSyn μ < ord.toSyn ν :=
            lt_of_le_of_ne h1 fun e => ne_of_mem_erase hμ (ord.toSyn.injective e)
          obtain ⟨g, h3, h4, h5⟩ := ih _ h2 μ rfl
            (by_contra fun hc => mem_support_iff.mp (mem_of_mem_erase hμ) (hhom.coeff_eq_zero hc))
          exact ⟨g, h3, h4, fun _ => h5⟩
        · exact ⟨0, isHomogeneous_zero _ _ _, by simp, fun h => absurd h hμ⟩
      choose G h1 h2 h3 using hterm
      refine ⟨-∑ μ ∈ h.support.erase ν, C (h.coeff μ) * G μ, ?_, ?_, ?_⟩
      · exact (IsHomogeneous.sum _ _ _ fun μ _ => (h1 μ).C_mul _).neg
      · intro μ hμ
        rw [support_neg] at hμ
        obtain ⟨i, hi, hi'⟩ := mem_biUnion.mp (support_sum hμ)
        refine h2 i μ ?_
        rw [mem_support_iff, coeff_C_mul] at hi'
        exact mem_support_iff.mpr (right_ne_zero_of_mul hi')
      · have e : monomial ν (1 : K) - -∑ μ ∈ h.support.erase ν, C (h.coeff μ) * G μ =
            h - ∑ μ ∈ h.support.erase ν, C (h.coeff μ) * (monomial μ 1 - G μ) := by
          have hν' : ν ∈ h.support := mem_support_iff.mpr (by rw [hc]; exact one_ne_zero)
          have h4 : monomial ν (1 : K) + ∑ μ ∈ h.support.erase ν, monomial μ (h.coeff μ) = h := by
            conv_rhs => rw [h.as_sum, ← add_sum_erase _ _ hν', hc]
          simp only [mul_sub, sum_sub_distrib, C_mul_monomial, mul_one]
          linear_combination h4
        rw [e]
        exact J.sub_mem hh (J.sum_mem fun μ hμ => J.mul_mem_left _ (h3 μ hμ))
  have hterm : ∀ μ : σ →₀ ℕ, ∃ g : MvPolynomial σ K, g.IsHomogeneous d ∧
      (∀ ν ∈ g.support, ν ∈ std ord J) ∧ (μ ∈ f.support → monomial μ 1 - g ∈ J) := by
    intro μ
    by_cases hμ : μ ∈ f.support
    · obtain ⟨g, h3, h4, h5⟩ := mono _ μ rfl
        (by_contra fun hc => mem_support_iff.mp hμ (hf.coeff_eq_zero hc))
      exact ⟨g, h3, h4, fun _ => h5⟩
    · exact ⟨0, isHomogeneous_zero _ _ _, by simp, fun h => absurd h hμ⟩
  choose G h1 h2 h3 using hterm
  refine ⟨∑ μ ∈ f.support, C (f.coeff μ) * G μ, ?_, ?_, ?_⟩
  · exact IsHomogeneous.sum _ _ _ fun μ _ => (h1 μ).C_mul _
  · intro μ hμ
    obtain ⟨i, hi, hi'⟩ := mem_biUnion.mp (support_sum hμ)
    refine h2 i μ ?_
    rw [mem_support_iff, coeff_C_mul] at hi'
    exact mem_support_iff.mpr (right_ne_zero_of_mul hi')
  · have e : f - ∑ μ ∈ f.support, C (f.coeff μ) * G μ =
        ∑ μ ∈ f.support, C (f.coeff μ) * (monomial μ 1 - G μ) := by
      simp only [mul_sub, sum_sub_distrib, C_mul_monomial, mul_one]
      rw [← f.as_sum]
    rw [e]
    exact J.sum_mem fun μ hμ => J.mul_mem_left _ (h3 μ hμ)

end SubmaximalMinorsGin
