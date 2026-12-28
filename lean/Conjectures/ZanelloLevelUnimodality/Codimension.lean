import Conjectures.ZanelloLevelInterval.InverseSystem
import Conjectures.ZanelloLevelInterval.ChangeVars
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Algebras of codimension at most three

A level algebra whose piece of degree one has dimension at most three is a quotient of the
polynomial ring in three variables, with the same Hilbert function.
-/

namespace ZanelloLevelUnimodality

open MvPolynomial Module Submodule ZanelloLevelInterval

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type*} [Field K]

theorem pol_one_pow {σ : Type*} (n : ℕ) : Pol σ K 1 ^ n = Pol σ K n :=
  homogeneousSubmodule_one_pow (σ := σ) (R := K) n

section

variable {σ : Type*} {I : Ideal (MvPolynomial σ K)}

theorem gradedPiece_eq_pow (j : ℕ) : gradedPiece I j = gradedPiece I 1 ^ j := by
  have h := pol_one_pow (σ := σ) (K := K) j
  change (Pol σ K j).map _ = (Pol σ K 1).map _ ^ j
  rw [← h]
  exact Submodule.map_pow _ (Ideal.Quotient.mkₐ K I) j

theorem gradedPiece_one : gradedPiece I 1 =
    span K (Set.range fun i => Ideal.Quotient.mk I (X i)) := by
  have h := homogeneousSubmodule_one_eq_span_X (σ := σ) (R := K)
  change (Pol σ K 1).map _ = _
  rw [Pol, h, map_span, ← Set.range_comp]
  rfl

theorem mem_socle_iff {x : MvPolynomial σ K ⧸ I} :
    x ∈ socle I ↔ ∀ a ∈ gradedPiece I 1, a * x = 0 := by
  rw [gradedPiece_one]
  constructor
  · intro h a ha
    have h1 : span K (Set.range fun i => Ideal.Quotient.mk I (X i)) ≤
        LinearMap.ker (LinearMap.mulRight K x) := by
      rw [span_le]
      rintro _ ⟨i, rfl⟩
      exact h i
    exact h1 ha
  · exact fun h i => h _ (subset_span ⟨i, rfl⟩)

end

/-- A level algebra whose piece of degree one has dimension at most three is a quotient of the
polynomial ring in three variables. -/
theorem exists_three_variables {σ : Type*} {I : Ideal (MvPolynomial σ K)} {e : ℕ}
    (hI : IsLevelAlgebra I e) (h3 : hilbertFunction I 1 ≤ 3) :
    ∃ I' : Ideal (MvPolynomial (Fin 3) K), IsLevelAlgebra I' e ∧
      ∀ j, hilbertFunction I' j = hilbertFunction I j := by
  classical
  have := hI.artinian
  -- three linear forms whose classes span the piece of degree one
  obtain ⟨f, hf⟩ : ∃ f : Fin 3 → gradedPiece I 1, span K (Set.range f) = ⊤ := by
    let b := finBasis K (gradedPiece I 1)
    refine ⟨fun a => if h : a.1 < finrank K (gradedPiece I 1) then b ⟨a, h⟩ else 0, ?_⟩
    rw [eq_top_iff, ← b.span_eq, span_le]
    rintro _ ⟨i, rfl⟩
    refine subset_span ⟨⟨i, i.2.trans_le h3⟩, ?_⟩
    simp
  choose l hl hlf using fun a => (f a).2
  let φ : MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial σ K := aeval l
  have hφ : ∀ {j g}, g ∈ Pol (Fin 3) K j → φ g ∈ Pol σ K j :=
    map_mem_pol (φ := φ) fun a => by rw [aeval_X]; exact hl a
  let π : MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial σ K ⧸ I := (Ideal.Quotient.mkₐ K I).comp φ
  have h1 : (Pol (Fin 3) K 1).map π.toLinearMap = gradedPiece I 1 := by
    have h := homogeneousSubmodule_one_eq_span_X (σ := Fin 3) (R := K)
    rw [Pol, h, map_span, ← Set.range_comp, ← map_subtype_top (gradedPiece I 1), ← hf, map_span,
      ← Set.range_comp]
    refine congrArg (fun f : Fin 3 → _ => span K (Set.range f)) (_root_.funext fun a => ?_)
    change Ideal.Quotient.mk I (φ (X a)) = (f a : MvPolynomial σ K ⧸ I)
    rw [aeval_X]
    exact hlf a
  have hπj : ∀ j, (Pol (Fin 3) K j).map π.toLinearMap = gradedPiece I j := fun j => by
    rw [gradedPiece_eq_pow, ← h1, ← pol_one_pow]
    exact Submodule.map_pow _ π j
  have hπ : Function.Surjective π := by
    intro x
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h2 : (Ideal.Quotient.mkₐ K I).range ≤ π.range := by
      rw [← Algebra.map_top, ← adjoin_range_X, AlgHom.map_adjoin, Algebra.adjoin_le_iff]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      have h4 : Ideal.Quotient.mk I (X i) ∈ gradedPiece I 1 :=
        mem_map_of_mem (f := (Ideal.Quotient.mkₐ K I).toLinearMap) (isHomogeneous_X K i)
      rw [← h1] at h4
      obtain ⟨g, -, hg⟩ := h4
      exact ⟨g, hg⟩
    exact h2 ⟨g, rfl⟩
  let I' : Ideal (MvPolynomial (Fin 3) K) := RingHom.ker π
  let ψ : (MvPolynomial (Fin 3) K ⧸ I') ≃ₐ[K] MvPolynomial σ K ⧸ I :=
    Ideal.quotientKerAlgEquivOfSurjective hπ
  have hψ : ∀ g, ψ (Ideal.Quotient.mk I' g) = π g := fun g => rfl
  have hψj : ∀ j, (gradedPiece I' j).map ψ.toLinearMap = gradedPiece I j := fun j => by
    rw [← hπj, gradedPiece, ← map_comp]
    rfl
  have hsoc : ∀ x, x ∈ socle I' ↔ ψ x ∈ socle I := fun x => by
    rw [mem_socle_iff, mem_socle_iff, ← hψj]
    constructor
    · rintro h _ ⟨a, ha, rfl⟩
      change ψ a * ψ x = 0
      rw [← map_mul, h a ha, map_zero]
    · intro h a ha
      refine ψ.injective ?_
      rw [map_mul, map_zero]
      exact h _ (mem_map_of_mem (f := ψ.toLinearMap) ha)
  refine ⟨I', ⟨?_, ?_, ?_, ?_⟩, fun j => ?_⟩
  · intro j g hg
    have h2 : φ g ∈ I := Ideal.Quotient.eq_zero_iff_mem.1 hg
    have h4 := homogeneousComponent_mem_of_mem hI.homogeneous h2 j
    have h5 : homogeneousComponent j (φ g) = φ (homogeneousComponent j g) := by
      conv_lhs => rw [← sum_homogeneousComponent g, map_sum, map_sum]
      have h6 : ∀ m, homogeneousComponent j (φ (homogeneousComponent m g)) =
          if m = j then φ (homogeneousComponent m g) else 0 := fun m => by
        rw [homogeneousComponent_of_mem (hφ (homogeneousComponent_isHomogeneous m g))]
        simp only [eq_comm]
      simp only [h6, Finset.sum_ite_eq', Finset.mem_range]
      split_ifs with h7
      · rfl
      · rw [homogeneousComponent_eq_zero _ _ (by omega), map_zero]
    rw [h5] at h4
    rw [← decomposition.decompose'_apply] at h4
    exact Ideal.Quotient.eq_zero_iff_mem.2 h4
  · exact Module.Finite.equiv ψ.symm.toLinearEquiv
  · intro h
    apply hI.top_ne_bot
    rw [← hψj, h, Submodule.map_bot]
  · ext x
    rw [hsoc, hI.socle_eq, ← hψj]
    constructor
    · rintro ⟨y, hy, hyx⟩
      rwa [← ψ.injective hyx]
    · exact fun hx => mem_map_of_mem (f := ψ.toLinearMap) hx
  · rw [hilbertFunction, hilbertFunction, ← hψj]
    exact (LinearEquiv.finrank_map_eq ψ.toLinearEquiv _).symm

end ZanelloLevelUnimodality
