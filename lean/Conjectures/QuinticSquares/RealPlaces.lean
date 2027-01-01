import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Real coordinates on a totally real field
-/

namespace QuinticSquares

open NumberField NumberField.InfinitePlace Module Matrix

set_option linter.unusedSectionVars false

open scoped Classical

variable {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]

/-- The real embedding at an infinite place. -/
noncomputable def sig (w : InfinitePlace K) : K →+* ℝ :=
  w.embedding_of_isReal (IsTotallyReal.isReal w)

theorem sig_coe (w : InfinitePlace K) (x : K) : ((sig w x : ℝ) : ℂ) = w.embedding x :=
  embedding_of_isReal_apply _ x

theorem abs_sig (w : InfinitePlace K) (x : K) : |sig w x| = w x :=
  norm_embedding_of_isReal _ x

theorem sig_ne_zero (w : InfinitePlace K) {x : K} (hx : x ≠ 0) : sig w x ≠ 0 :=
  (map_ne_zero _).2 hx

/-- The vector of real conjugates. -/
noncomputable def sv (x : K) : InfinitePlace K → ℝ := fun w ↦ sig w x

/-- Infinite places of a totally real field correspond to its complex embeddings. -/
noncomputable def placeEquiv (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] :
    InfinitePlace K ≃ (K →ₐ[ℚ] ℂ) where
  toFun w := RingHom.toRatAlgHom w.embedding
  invFun φ := InfinitePlace.mk φ.toRingHom
  left_inv w := mk_embedding w
  right_inv φ := by
    have h := IsTotallyReal.complexEmbedding_isReal (φ : K →+* ℂ)
    have h2 := embedding_mk_eq_of_isReal h
    exact AlgHom.ext fun x ↦ RingHom.congr_fun h2 x

theorem trace_eq (x : K) : (Algebra.trace ℚ K x : ℝ) = ∑ w : InfinitePlace K, sig w x := by
  have h1 := trace_eq_sum_embeddings ℂ (K := ℚ) (x := x)
  rw [← (placeEquiv K).sum_comp] at h1
  have h2 : ((Algebra.trace ℚ K x : ℝ) : ℂ) = ((∑ w : InfinitePlace K, sig w x : ℝ) : ℂ) := by
    push_cast
    simp_rw [sig_coe]
    rw [eq_ratCast] at h1
    exact h1
  exact_mod_cast h2

theorem norm_eq (x : K) : (Algebra.norm ℚ x : ℝ) = ∏ w : InfinitePlace K, sig w x := by
  have h1 := Algebra.norm_eq_prod_embeddings ℚ ℂ x
  rw [← (placeEquiv K).prod_comp] at h1
  have h2 : ((Algebra.norm ℚ x : ℝ) : ℂ) = ((∏ w : InfinitePlace K, sig w x : ℝ) : ℂ) := by
    push_cast
    simp_rw [sig_coe]
    rw [eq_ratCast] at h1
    exact h1
  exact_mod_cast h2

theorem card_places : Fintype.card (InfinitePlace K) = finrank ℚ K := by
  rw [IsTotallyReal.finrank, card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsTotallyReal.nrComplexPlaces_eq_zero, add_zero]

variable (K)

/-- An integral basis indexed by the infinite places. -/
noncomputable def om : Basis (InfinitePlace K) ℤ (𝓞 K) :=
  (RingOfIntegers.basis K).reindex (Fintype.equivOfCardEq (by
    rw [card_places, ← finrank_eq_card_basis (RingOfIntegers.basis K), RingOfIntegers.rank]))

/-- The matrix of real conjugates of a family of integers. -/
noncomputable def conj (v : InfinitePlace K → 𝓞 K) : Matrix (InfinitePlace K) (InfinitePlace K) ℝ :=
  Matrix.of fun w i ↦ sig w (v i : K)

theorem det_conj_om : (conj K (om K)).det ≠ 0 := by
  have h1 : (conj K (om K))ᵀ * conj K (om K) =
      (Algebra.traceMatrix ℤ (om K)).map (Int.castRingHom ℝ) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.map_apply, Algebra.traceMatrix_apply, Algebra.traceForm_apply]
    have h2 : ((Algebra.trace ℤ (𝓞 K) (om K i * om K j) : ℤ) : ℚ) =
        Algebra.trace ℚ K ((om K i : K) * (om K j : K)) := by
      exact Algebra.coe_trace_int (om K i * om K j)
    have h3 : ((Algebra.trace ℤ (𝓞 K) (om K i * om K j) : ℤ) : ℝ) =
        ((Algebra.trace ℚ K ((om K i : K) * (om K j : K)) : ℚ) : ℝ) := by
      rw [← h2]; push_cast; rfl
    change _ = ((Algebra.trace ℤ (𝓞 K) (om K i * om K j) : ℤ) : ℝ)
    rw [h3, trace_eq]
    exact Finset.sum_congr rfl fun w _ ↦ (map_mul (sig w) _ _).symm
  intro h0
  have h2 := congrArg Matrix.det h1
  rw [Matrix.det_mul, h0, mul_zero, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at h2
  have h3 : (Algebra.traceMatrix ℤ (om K)).det = 0 := (Int.cast_eq_zero (α := ℝ)).1 h2.symm
  have h4 : Algebra.discr ℤ (om K) = discr K := discr_eq_discr K (om K)
  rw [Algebra.discr_def, h3] at h4
  exact discr_ne_zero K h4.symm

theorem det_conj_ideal (I : Ideal (𝓞 K)) (β : Basis (InfinitePlace K) ℤ I) :
    |(conj K fun i ↦ (β i : 𝓞 K)).det| = Ideal.absNorm I * |(conj K (om K)).det| := by
  have h1 : conj K (fun i ↦ (β i : 𝓞 K)) =
      conj K (om K) * ((om K).toMatrix fun i ↦ (β i : 𝓞 K)).map (Int.castRingHom ℝ) := by
    ext w i
    rw [Matrix.mul_apply]
    have h2 := (om K).sum_repr (β i : 𝓞 K)
    simp only [conj, Matrix.of_apply, Matrix.map_apply, Basis.toMatrix_apply]
    conv_lhs => rw [← h2]
    change ((sig w).comp (algebraMap (𝓞 K) K)) _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [zsmul_eq_mul, map_mul, map_intCast, mul_comm]; rfl
  have h2 := Ideal.natAbs_det_basis_change (om K) I β
  rw [h1, Matrix.det_mul, abs_mul, mul_comm, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← h2]
  congr 1
  rw [Basis.det_apply, Nat.cast_natAbs, Int.cast_abs]
  rfl

/-- A basis of a nonzero ideal indexed by the infinite places. -/
theorem exists_basis {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    Nonempty (Basis (InfinitePlace K) ℤ I) :=
  ⟨I.selfBasis (om K) hI⟩

end QuinticSquares
