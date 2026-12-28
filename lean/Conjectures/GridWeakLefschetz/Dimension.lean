import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

/-!
# Dimension counts along a restriction map
-/

namespace GridWeakLefschetz

open MvPolynomial Module

universe u

variable {K : Type u} [Field K]

/-- If `φ` maps `S` into `T`, and the kernel of `φ` on `S` lies in `ψ S'`, then
`dim S ≤ dim T + dim S'`. -/
theorem rank_le_add {V V' V'' : Type u} [AddCommGroup V] [Module K V] [AddCommGroup V']
    [Module K V'] [AddCommGroup V''] [Module K V''] {S : Submodule K V} (φ : V →ₗ[K] V')
    {T : Submodule K V'} (ψ : V'' →ₗ[K] V) {S' : Submodule K V''}
    (h1 : ∀ x ∈ S, φ x ∈ T) (h2 : ∀ x ∈ S, φ x = 0 → ∃ y ∈ S', ψ y = x) :
    Module.rank K S ≤ Module.rank K T + Module.rank K S' := by
  rw [← LinearMap.rank_range_add_rank_ker (φ.domRestrict S)]
  refine add_le_add (Submodule.rank_mono ?_) ?_
  · rintro _ ⟨x, rfl⟩
    exact h1 x x.2
  · rw [LinearEquiv.rank_eq (Submodule.equivMapOfInjective S.subtype S.subtype_injective
      (LinearMap.ker (φ.domRestrict S)))]
    refine (Submodule.rank_mono ?_).trans (rank_map_le ψ S')
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, h⟩ := h2 x x.2 hx
    exact ⟨y, hy, h⟩

/-- If `φ` maps `S` onto a space that contains `T`, and an injective map `ψ` maps `S'` into the
kernel of `φ` on `S`, then `dim T + dim S' ≤ dim S`. -/
theorem add_le_rank {V V' V'' : Type u} [AddCommGroup V] [Module K V] [AddCommGroup V']
    [Module K V'] [AddCommGroup V''] [Module K V''] {S : Submodule K V} (φ : V →ₗ[K] V')
    {T : Submodule K V'} (ψ : V'' →ₗ[K] V) (hψ : Function.Injective ψ) {S' : Submodule K V''}
    (h1 : ∀ y ∈ T, ∃ x ∈ S, φ x = y) (h2 : ∀ y ∈ S', ψ y ∈ S ∧ φ (ψ y) = 0) :
    Module.rank K T + Module.rank K S' ≤ Module.rank K S := by
  rw [← LinearMap.rank_range_add_rank_ker (φ.domRestrict S)]
  refine add_le_add (Submodule.rank_mono ?_) ?_
  · intro y hy
    obtain ⟨x, hx, h⟩ := h1 y hy
    exact ⟨⟨x, hx⟩, h⟩
  · rw [LinearEquiv.rank_eq (Submodule.equivMapOfInjective S.subtype S.subtype_injective
      (LinearMap.ker (φ.domRestrict S))), LinearEquiv.rank_eq
      (Submodule.equivMapOfInjective ψ hψ S')]
    refine Submodule.rank_mono ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨⟨ψ y, (h2 y hy).1⟩, (h2 y hy).2, rfl⟩

theorem rank_degreeLT (n : ℕ) : Module.rank K (Polynomial.degreeLT K n) = n := by
  rw [(Polynomial.degreeLTEquiv K n).rank_eq]
  simp

/-- Forms of degree `j` in `n + 1` variables have dimension `(n + j).choose n`. -/
theorem finrank_homogeneousSubmodule (n j : ℕ) :
    finrank K (homogeneousSubmodule (Fin (n + 1)) K j) = (n + j).choose n := by
  classical
  have h : homogeneousSubmodule (Fin (n + 1)) K j =
      Submodule.span K (Set.range fun m : {m : Fin (n + 1) →₀ ℕ // m.degree = j} =>
        (monomial m.1 (1 : K))) := by
    apply le_antisymm
    · intro f hf
      rw [f.as_sum]
      refine Submodule.sum_mem _ fun m hm => ?_
      rw [← mul_one (f.coeff m), ← smul_eq_mul, ← smul_monomial]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨m, ?_⟩, rfl⟩)
      exact (hf.degree_eq_sum_deg_support hm).symm
    · rw [Submodule.span_le]
      rintro _ ⟨m, rfl⟩
      exact isHomogeneous_monomial 1 m.2
  have hli : LinearIndependent K fun m : {m : Fin (n + 1) →₀ ℕ // m.degree = j} =>
      (monomial m.1 (1 : K)) := by
    have := (basisMonomials (Fin (n + 1)) K).linearIndependent.comp
      (fun m : {m : Fin (n + 1) →₀ ℕ // m.degree = j} => m.1) Subtype.val_injective
    simpa [Function.comp_def] using this
  have hc : ∀ m : Fin (n + 1) →₀ ℕ, m.degree = j ↔ m ∈ Finset.univ.finsuppAntidiag j := by
    intro m
    rw [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
    simp
  let e : {m : Fin (n + 1) →₀ ℕ // m.degree = j} ≃
      (Finset.univ.finsuppAntidiag j : Finset (Fin (n + 1) →₀ ℕ)) :=
    Equiv.subtypeEquivRight hc
  have : Fintype {m : Fin (n + 1) →₀ ℕ // m.degree = j} := Fintype.ofEquiv _ e.symm
  rw [h, finrank_span_eq_card hli, Fintype.card_congr e, Fintype.card_coe,
    Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_fin,
    ← Nat.choose_symm (by omega)]
  congr 1 <;> omega

end GridWeakLefschetz
