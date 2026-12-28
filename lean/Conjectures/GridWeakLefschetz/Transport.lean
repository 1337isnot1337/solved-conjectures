import Conjectures.GridWeakLefschetz.Duality
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Linear changes of coordinates
-/

namespace GridWeakLefschetz

open MvPolynomial Module

variable {K : Type*} [Field K] [CharZero K] {σ ι : Type*} [Fintype σ] [DecidableEq σ]

/-- The substitution `F ↦ F ∘ S`. -/
noncomputable def subst (S : (σ → K) →ₗ[K] (σ → K)) : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  aeval fun i => lin fun j => S (Pi.single j 1) i

omit [CharZero K] in
theorem sum_mul_single (S : (σ → K) →ₗ[K] (σ → K)) (z : σ → K) (i : σ) :
    ∑ j, S (Pi.single j 1) i * z j = S z i := by
  conv_rhs => rw [← Finset.univ_sum_single z]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : (Pi.single j (z j) : σ → K) = z j • Pi.single j 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [this, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

omit [CharZero K] [DecidableEq σ] in
theorem eval_lin (c z : σ → K) : eval z (lin c) = ∑ i, c i * z i := by
  simp [lin]

omit [CharZero K] in
theorem eval_subst (S : (σ → K) →ₗ[K] (σ → K)) (z : σ → K) (F : MvPolynomial σ K) :
    eval z (subst S F) = eval (S z) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | mul_X f i h => rw [map_mul, map_mul, map_mul, h, subst, aeval_X, eval_lin, eval_X,
      sum_mul_single]

theorem subst_injective {S : (σ → K) →ₗ[K] (σ → K)} (hS : Function.Surjective S) :
    Function.Injective (subst S) := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  intro F G h
  refine MvPolynomial.funext fun z => ?_
  obtain ⟨w, rfl⟩ := hS z
  rw [← eval_subst, ← eval_subst, h]

omit [CharZero K] in
theorem subst_isHomogeneous (S : (σ → K) →ₗ[K] (σ → K)) {F : MvPolynomial σ K} {n : ℕ}
    (h : F.IsHomogeneous n) : (subst S F).IsHomogeneous n := by
  have := h.aeval _ fun i => lin_isHomogeneous fun j => S (Pi.single j 1) i
  rwa [one_mul] at this

omit [CharZero K] [DecidableEq σ] in
theorem der_lin (p c : σ → K) : der p (lin c) = C (∑ i, c i * p i) := by
  rw [lin, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← smul_eq_C_mul, Derivation.map_smul, der_X, smul_eq_C_mul, C_mul]

omit [CharZero K] in
theorem der_subst (S : (σ → K) →ₗ[K] (σ → K)) (p : σ → K) (F : MvPolynomial σ K) :
    der p (subst S F) = subst S (der (S p) F) := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    rw [← algebraMap_eq, AlgHom.commutes, Derivation.map_algebraMap, Derivation.map_algebraMap,
      map_zero]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | mul_X f i h =>
    have h1 : subst S (X i) = lin fun j => S (Pi.single j 1) i := aeval_X _ _
    have h2 : subst S (C (S p i)) = C (S p i) := algHom_C _ _
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, h, der_X, h1, der_lin, sum_mul_single,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, h1, h2]

omit [CharZero K] in
theorem iterate_der_subst (S : (σ → K) →ₗ[K] (σ → K)) (p : σ → K) (F : MvPolynomial σ K) (d : ℕ) :
    (der p)^[d] (subst S F) = subst S ((der (S p))^[d] F) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply', ih, der_subst, Function.iterate_succ_apply']

omit [CharZero K] [DecidableEq σ] in
theorem der_smul (c : K) (p : σ → K) (F : MvPolynomial σ K) : der (c • p) F = c • der p F := by
  rw [der_apply, der_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, C_mul, smul_eq_C_mul, mul_assoc]

omit [CharZero K] [DecidableEq σ] in
theorem iterate_der_smul (c : K) (p : σ → K) (F : MvPolynomial σ K) (d : ℕ) :
    (der (c • p))^[d] F = c ^ d • (der p)^[d] F := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply', ih, der_smul, Derivation.map_smul, smul_smul,
      Function.iterate_succ_apply', pow_succ']

omit [CharZero K] [DecidableEq σ] in
theorem fat_smul (c : ι → K) (hc : ∀ i, c i ≠ 0) (p : ι → σ → K) (d j : ℕ) :
    fat (fun i => c i • p i) d j = fat p d j := by
  ext F
  simp only [mem_fat, iterate_der_smul, smul_eq_zero, pow_eq_zero_iff', hc, ne_eq, false_and,
    false_or]

omit [CharZero K] [DecidableEq σ] in
theorem cone_smul (c : ι → K) (hc : ∀ i, c i ≠ 0) {c' : K} (hc' : c' ≠ 0) (p : ι → σ → K)
    (P : σ → K) (d j : ℕ) : cone (fun i => c i • p i) (c' • P) d j = cone p P d j := by
  ext F
  rw [mem_cone, mem_cone, fat_smul c hc, der_smul, smul_eq_zero, or_iff_right hc']

omit [CharZero K] in
theorem finrank_le_of_injective {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] {φ : V →ₗ[K] W} (hφ : Function.Injective φ) {A : Submodule K V}
    {B : Submodule K W} [FiniteDimensional K B] (h : ∀ v ∈ A, φ v ∈ B) :
    finrank K A ≤ finrank K B :=
  LinearMap.finrank_le_finrank_of_injective (f := φ.restrict h)
    fun _ _ huv => Subtype.ext (hφ (congrArg Subtype.val huv))

theorem finrank_fat_le_of_map {S : (σ → K) →ₗ[K] (σ → K)} (hS : Function.Surjective S)
    (p : ι → σ → K) (d j : ℕ) :
    finrank K (fat (fun i => S (p i)) d j) ≤ finrank K (fat p d j) := by
  refine finrank_le_of_injective (φ := (subst S).toLinearMap) (subst_injective hS) fun F hF => ?_
  rw [mem_fat] at hF ⊢
  refine ⟨subst_isHomogeneous S hF.1, fun i => ?_⟩
  rw [AlgHom.toLinearMap_apply, iterate_der_subst, hF.2 i, map_zero]

theorem finrank_cone_le_of_map {S : (σ → K) →ₗ[K] (σ → K)} (hS : Function.Surjective S)
    (p : ι → σ → K) (P : σ → K) (d j : ℕ) :
    finrank K (cone (fun i => S (p i)) (S P) d j) ≤ finrank K (cone p P d j) := by
  refine finrank_le_of_injective (φ := (subst S).toLinearMap) (subst_injective hS) fun F hF => ?_
  rw [mem_cone, mem_fat] at hF ⊢
  refine ⟨⟨subst_isHomogeneous S hF.1.1, fun i => ?_⟩, ?_⟩
  · rw [AlgHom.toLinearMap_apply, iterate_der_subst, hF.1.2 i, map_zero]
  · rw [AlgHom.toLinearMap_apply, der_subst, hF.2, map_zero]

theorem finrank_fat_map (S : (σ → K) ≃ₗ[K] (σ → K)) (p p' : ι → σ → K) (h : ∀ i, p' i = S (p i))
    (d j : ℕ) : finrank K (fat p' d j) = finrank K (fat p d j) := by
  apply le_antisymm
  · have h1 : p' = fun i => (S : (σ → K) →ₗ[K] (σ → K)) (p i) := funext h
    rw [h1]
    exact finrank_fat_le_of_map S.surjective p d j
  · have h1 : p = fun i => (S.symm : (σ → K) →ₗ[K] (σ → K)) (p' i) :=
      funext fun i => by rw [h i]; exact (S.symm_apply_apply _).symm
    rw [h1]
    exact finrank_fat_le_of_map S.symm.surjective p' d j

theorem finrank_cone_map (S : (σ → K) ≃ₗ[K] (σ → K)) (p p' : ι → σ → K) (h : ∀ i, p' i = S (p i))
    (P P' : σ → K) (hP : P' = S P) (d j : ℕ) :
    finrank K (cone p' P' d j) = finrank K (cone p P d j) := by
  apply le_antisymm
  · have h1 : p' = fun i => (S : (σ → K) →ₗ[K] (σ → K)) (p i) := funext h
    have h2 : P' = (S : (σ → K) →ₗ[K] (σ → K)) P := hP
    rw [h1, h2]
    exact finrank_cone_le_of_map S.surjective p P d j
  · have h1 : p = fun i => (S.symm : (σ → K) →ₗ[K] (σ → K)) (p' i) :=
      funext fun i => by rw [h i]; exact (S.symm_apply_apply _).symm
    have h2 : P = (S.symm : (σ → K) →ₗ[K] (σ → K)) P' := by
      rw [hP]; exact (S.symm_apply_apply _).symm
    rw [h1, h2]
    exact finrank_cone_le_of_map S.symm.surjective p' P' d j

/-- The dimensions do not change under a linear change of coordinates and scaling. -/
theorem finrank_eq_of_normal_form (S : (σ → K) ≃ₗ[K] (σ → K)) (p p' : ι → σ → K) (c : ι → K)
    (hc : ∀ i, c i ≠ 0) (h : ∀ i, p' i = c i • S (p i)) (P P' : σ → K) (c' : K) (hc' : c' ≠ 0)
    (hP : P' = c' • S P) (d j : ℕ) :
    finrank K (fat p' d j) = finrank K (fat p d j) ∧
      finrank K (cone p' P' d j) = finrank K (cone p P d j) := by
  have h1 : p' = fun i => c i • S (p i) := funext h
  constructor
  · rw [h1, fat_smul c hc]
    exact finrank_fat_map S p _ (fun _ => rfl) d j
  · rw [h1, hP, cone_smul c hc hc']
    exact finrank_cone_map S p _ (fun _ => rfl) P _ rfl d j

end GridWeakLefschetz
