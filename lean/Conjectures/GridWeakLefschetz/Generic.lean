import Conjectures.GridWeakLefschetz.Defs
import Conjectures.GridWeakLefschetz.Duality
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Determinant

/-!
# Injectivity and surjectivity of the multiplication maps are open conditions
-/

namespace GridWeakLefschetz

open MvPolynomial Module

variable {K : Type*} [Field K] {σ : Type*} [Fintype σ]

/-- The determinant of a linear family of endomorphisms is a polynomial in the parameters. -/
theorem exists_det_polynomial {U : Type*} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    (T : (σ → K) →ₗ[K] (U →ₗ[K] U)) :
    ∃ g : MvPolynomial σ K, ∀ c, eval c g = LinearMap.det (T c) := by
  classical
  let b := Module.finBasis K U
  refine ⟨Matrix.det (Matrix.of fun i j =>
    ∑ k, C (LinearMap.toMatrix b b (T (Pi.single k 1)) i j) * X k), fun c => ?_⟩
  rw [← LinearMap.det_toMatrix b, RingHom.map_det]
  congr 1
  ext i j
  have h : T c = ∑ k, c k • T (Pi.single k 1) := by
    conv_lhs => rw [← Finset.univ_sum_single c]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  rw [h, map_sum, Matrix.sum_apply]
  simp [mul_comm]

theorem injective_of_det_ne_zero {U : Type*} [AddCommGroup U] [Module K U]
    [FiniteDimensional K U] {f : U →ₗ[K] U} (h : LinearMap.det f ≠ 0) : Function.Bijective f :=
  (LinearMap.equivOfDetNeZero f h).bijective

theorem exists_open_injective {V W : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] (M : (σ → K) →ₗ[K] (V →ₗ[K] W)) {c0 : σ → K}
    (h : Function.Injective (M c0)) :
    ∃ g : MvPolynomial σ K, g ≠ 0 ∧ ∀ c, eval c g ≠ 0 → Function.Injective (M c) := by
  obtain ⟨N, hN⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 h)
  obtain ⟨g, hg⟩ := exists_det_polynomial ((LinearMap.llcomp K V W V N).comp M)
  refine ⟨g, ?_, fun c hc => ?_⟩
  · rintro rfl
    have h1 := hg c0
    have h2 : (LinearMap.llcomp K V W V N).comp M c0 = LinearMap.id := hN
    rw [h2, LinearMap.det_id, map_zero] at h1
    exact zero_ne_one h1
  · rw [hg] at hc
    have h1 : Function.Injective (N ∘ M c) := (injective_of_det_ne_zero hc).1
    exact h1.of_comp

theorem exists_open_surjective {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] [FiniteDimensional K W] (M : (σ → K) →ₗ[K] (V →ₗ[K] W)) {c0 : σ → K}
    (h : Function.Surjective (M c0)) :
    ∃ g : MvPolynomial σ K, g ≠ 0 ∧ ∀ c, eval c g ≠ 0 → Function.Surjective (M c) := by
  obtain ⟨N, hN⟩ := LinearMap.exists_rightInverse_of_surjective _ (LinearMap.range_eq_top.2 h)
  obtain ⟨g, hg⟩ := exists_det_polynomial ((LinearMap.lcomp K W N).comp M)
  refine ⟨g, ?_, fun c hc => ?_⟩
  · rintro rfl
    have h1 := hg c0
    have h2 : (LinearMap.lcomp K W N).comp M c0 = LinearMap.id := hN
    rw [h2, LinearMap.det_id, map_zero] at h1
    exact zero_ne_one h1
  · rw [hg] at hc
    have h1 : Function.Surjective (M c ∘ N) := (injective_of_det_ne_zero hc).2
    exact h1.of_comp

/-- The multiplication maps as a linear family. -/
noncomputable def mulFamily (I : Ideal (MvPolynomial σ K)) (j : ℕ) :
    (σ → K) →ₗ[K] (gradedPiece I j →ₗ[K] gradedPiece I (j + 1)) where
  toFun c := mulMap I c j
  map_add' c c' := by
    ext u
    have : lin (c + c') = lin c + lin c' := by
      simp [lin, add_mul, Finset.sum_add_distrib]
    simp [mulMap, this, add_mul]
  map_smul' t c := by
    ext u
    have : lin (t • c) = t • lin c := by
      simp only [lin, Finset.smul_sum, Pi.smul_apply, smul_eq_mul, C_mul, smul_eq_C_mul, mul_assoc]
    simp only [mulMap, this, RingHom.id_apply]
    exact smul_mul_assoc t (Ideal.Quotient.mk I (lin c)) (u : MvPolynomial σ K ⧸ I)

/-- If in each degree below `N` the multiplication by some linear form is injective or surjective,
then so is the multiplication by a general linear form. -/
theorem exists_open_isLefschetz (I : Ideal (MvPolynomial σ K)) (c0 : σ → K) (N : ℕ)
    (h : IsLefschetz I c0) :
    ∃ g : MvPolynomial σ K, g ≠ 0 ∧ ∀ c, eval c g ≠ 0 → ∀ j < N,
      Function.Injective (mulMap I c j) ∨ Function.Surjective (mulMap I c j) := by
  have key : ∀ j, ∃ g : MvPolynomial σ K, g ≠ 0 ∧ ∀ c, eval c g ≠ 0 →
      Function.Injective (mulMap I c j) ∨ Function.Surjective (mulMap I c j) := by
    intro j
    rcases h j with h | h
    · obtain ⟨g, h1, h2⟩ := exists_open_injective (mulFamily I j) h
      exact ⟨g, h1, fun c hc => Or.inl (h2 c hc)⟩
    · obtain ⟨g, h1, h2⟩ := exists_open_surjective (mulFamily I j) h
      exact ⟨g, h1, fun c hc => Or.inr (h2 c hc)⟩
  choose g h1 h2 using key
  refine ⟨∏ j ∈ Finset.range N, g j, Finset.prod_ne_zero_iff.2 fun j _ => h1 j,
    fun c hc j hj => h2 j c ?_⟩
  rw [map_prod] at hc
  exact Finset.prod_ne_zero_iff.1 hc j (Finset.mem_range.2 hj)

omit [Fintype σ] in
theorem exists_eval_ne_zero [CharZero K] {g : MvPolynomial σ K} (h : g ≠ 0) :
    ∃ c, eval c g ≠ 0 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  by_contra hc
  push Not at hc
  exact h (MvPolynomial.funext fun c => by rw [hc, map_zero])

/-- The weak Lefschetz property gives one linear form that works. -/
theorem HasWLP.exists_isLefschetz [CharZero K] {I : Ideal (MvPolynomial σ K)} (h : HasWLP I) :
    ∃ c, IsLefschetz I c := by
  obtain ⟨g, h1, h2⟩ := h
  obtain ⟨c, hc⟩ := exists_eval_ne_zero h1
  exact ⟨c, h2 c hc⟩

/-- If a general linear form fails in some degree below `N`, then every linear form fails. -/
theorem not_isLefschetz_of_general [CharZero K] {I : Ideal (MvPolynomial σ K)}
    {g : MvPolynomial σ K} (hg : g ≠ 0) (N : ℕ)
    (h : ∀ c, eval c g ≠ 0 → ∃ j < N, ¬ Function.Injective (mulMap I c j) ∧
      ¬ Function.Surjective (mulMap I c j)) (c0 : σ → K) : ¬ IsLefschetz I c0 := by
  intro h0
  obtain ⟨g', h1, h2⟩ := exists_open_isLefschetz I c0 N h0
  obtain ⟨c, hc⟩ := exists_eval_ne_zero (mul_ne_zero hg h1)
  rw [map_mul] at hc
  obtain ⟨j, hj, h3, h4⟩ := h c (left_ne_zero_of_mul hc)
  exact (h2 c (right_ne_zero_of_mul hc) j hj).elim h3 h4

end GridWeakLefschetz
