import Conjectures.GorensteinHilbertMinima.ExteriorOps
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.BilinearMap

/-!
# The bilinear form on an exterior power

If `T` is self-adjoint for a bijective bilinear form on `V`, the symmetric operators of `T` are
self-adjoint for the induced bijective form on `⋀ ^ p`.
-/

namespace GorensteinHilbertMinima

open Polynomial Submodule Function

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (T : V →ₗ[k] V) (p : ℕ)

local notation "Λ" => ExteriorAlgebra k V

lemma map_top_pow : ((⊤ : Submodule k V).map (ExteriorAlgebra.ι k)) ^ p = ⋀[k]^p V := by
  rw [Submodule.map_top]

/-- The symmetric operators on `⋀ ^ p`. -/
noncomputable def symW (l : ℕ) : ⋀[k]^p V →ₗ[k] ⋀[k]^p V :=
  (symOp T l).restrict fun x hx ↦ by
    rw [← map_top_pow] at hx ⊢
    exact symOp_mem_pow T le_rfl (fun _ _ ↦ mem_top) p l hx

lemma symW_coe (l : ℕ) (x : ⋀[k]^p V) : (symW T p l x : Λ) = symOp T l x := rfl

lemma symW_comm (l m : ℕ) : symW T p l * symW T p m = symW T p m * symW T p l :=
  LinearMap.ext fun x ↦ Subtype.ext (symOp_comm T l m x)

lemma ofFn_monomial_prod {R : Type*} [Semiring R] {n : ℕ} (d : Fin n → ℕ) (a : Fin n → R) :
    (List.ofFn fun i ↦ monomial (d i) (a i)).prod = monomial (∑ i, d i) (List.ofFn a).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, ih, monomial_mul_monomial,
      Fin.sum_univ_succ]

lemma sum_piecewise_one {n : ℕ} (s : Finset (Fin n)) : ∑ i, (if i ∈ s then 1 else 0) = s.card := by
  simp

/-- The operators replace `l` of the factors by their images. -/
lemma symW_ιMulti (l : ℕ) (x : Fin p → V) : symW T p l (exteriorPower.ιMulti k p x) =
    ∑ s ∈ Finset.univ.filter fun s : Finset (Fin p) ↦ s.card = l,
      exteriorPower.ιMulti k p (s.piecewise (T ∘ x) x) := by
  apply Subtype.ext
  have h1 : symHom T (ExteriorAlgebra.ιMulti k p x) =
      ∑ s : Finset (Fin p), monomial s.card (ExteriorAlgebra.ιMulti k p (s.piecewise (T ∘ x) x)) := by
    rw [ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn]
    have h2 := (MultilinearMap.mkPiAlgebraFin k p Λ[X]).map_add_univ
      (fun i ↦ monomial 1 (ExteriorAlgebra.ι k (T (x i))))
      (fun i ↦ monomial 0 (ExteriorAlgebra.ι k (x i)))
    rw [MultilinearMap.mkPiAlgebraFin_apply] at h2
    refine Eq.trans ?_ (h2.trans (Finset.sum_congr rfl fun s _ ↦ ?_))
    · congr 2
      funext i
      rw [comp_apply, symHom_ι, add_comm]
      rfl
    · rw [MultilinearMap.mkPiAlgebraFin_apply, ExteriorAlgebra.ιMulti_apply, ← sum_piecewise_one s,
        ← ofFn_monomial_prod]
      congr 2
      funext i
      by_cases hi : i ∈ s <;> simp [hi]
  rw [symW_coe, exteriorPower.ιMulti_apply_coe, symOp_apply, h1, finsetSum_coeff,
    AddSubmonoidClass.coe_finsetSum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [coeff_monomial]
  rfl

lemma symW_top (x : Fin p → V) :
    symW T p p (exteriorPower.ιMulti k p x) = exteriorPower.ιMulti k p (T ∘ x) := by
  rw [symW_ιMulti, Finset.sum_eq_single Finset.univ, Finset.piecewise_univ]
  · intro s hs h
    rw [Finset.mem_filter] at hs
    exact absurd ((Finset.card_eq_iff_eq_univ s).1 (by rw [hs.2, Fintype.card_fin])) h
  · intro h
    simp at h

lemma symW_top_eq : symW T p p = exteriorPower.map p T :=
  exteriorPower.linearMap_ext (AlternatingMap.ext fun x ↦ by
    rw [LinearMap.compAlternatingMap_apply, LinearMap.compAlternatingMap_apply, symW_top,
      exteriorPower.map_apply_ιMulti])

lemma symW_map {S : V →ₗ[k] V} (h : ∀ x, S (T x) = T (S x)) (l : ℕ) :
    symW T p l * exteriorPower.map p S = exteriorPower.map p S * symW T p l :=
  exteriorPower.linearMap_ext (AlternatingMap.ext fun x ↦ by
    simp only [LinearMap.compAlternatingMap_apply, Module.End.mul_apply,
      exteriorPower.map_apply_ιMulti, symW_ιMulti, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ congrArg _ ?_
    funext i
    by_cases hi : i ∈ s <;> simp [hi, h])

lemma coeff_det (M M' : Fin p → Fin p → k) (l : ℕ) :
    (Matrix.det (Matrix.of fun i j ↦ X * C (M' i j) + C (M i j))).coeff l =
      ∑ s ∈ Finset.univ.filter fun s : Finset (Fin p) ↦ s.card = l,
        Matrix.det (Matrix.of (s.piecewise M' M)) := by
  have h1 : Matrix.det (Matrix.of fun i j ↦ X * C (M' i j) + C (M i j)) =
      ∑ s : Finset (Fin p), X ^ s.card * C (Matrix.det (Matrix.of (s.piecewise M' M))) := by
    refine ((Matrix.detRowAlternating (R := k[X]) (n := Fin p)).toMultilinearMap.map_add_univ
      (fun i j ↦ X * C (M' i j)) (fun i j ↦ C (M i j))).trans (Finset.sum_congr rfl fun s _ ↦ ?_)
    have h2 := Matrix.det_mul_column (fun i ↦ if i ∈ s then (X : k[X]) else 1)
      ((Matrix.of (s.piecewise M' M)).map C)
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
      Finset.filter_mem_eq_inter, Finset.univ_inter] at h2
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det] at h2
    refine Eq.trans ?_ h2
    refine congrArg Matrix.det ?_
    funext i j
    by_cases hi : i ∈ s <;> simp [hi]
  rw [h1, finsetSum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [mul_comm, coeff_C_mul_X_pow]
  simp only [eq_comm]

variable (β : V →ₗ[k] V →ₗ[k] k)

/-- The form on `⋀ ^ p`. -/
noncomputable def formW : ⋀[k]^p V →ₗ[k] ⋀[k]^p V →ₗ[k] k :=
  (exteriorPower.pairingDual k V p).comp (exteriorPower.map p β)

lemma formW_ιMulti (x y : Fin p → V) :
    formW p β (exteriorPower.ιMulti k p x) (exteriorPower.ιMulti k p y) =
      Matrix.det (Matrix.of fun i j ↦ β (x j) (y i)) := by
  rw [formW, LinearMap.comp_apply, exteriorPower.map_apply_ιMulti,
    exteriorPower.pairingDual_ιMulti_ιMulti]
  rfl

lemma formW_bijective [Module.Finite k V] (hβ : Bijective β) : Bijective (formW p β) := by
  refine (exteriorPower.bijective_pairingDual k V p).comp ⟨?_, ?_⟩
  · exact exteriorPower.map_injective (LinearEquiv.ofBijective _ hβ).symm (by ext; simp)
  · exact exteriorPower.map_surjective hβ.surjective

/-- The symmetric operators are self-adjoint. -/
theorem formW_symW (hT : ∀ x y, β (T x) y = β x (T y)) (l : ℕ) (x y : ⋀[k]^p V) :
    formW p β (symW T p l x) y = formW p β x (symW T p l y) := by
  suffices (formW p β).comp (symW T p l) = (formW p β).compl₂ (symW T p l) from
    LinearMap.congr_fun₂ this x y
  refine exteriorPower.linearMap_ext (AlternatingMap.ext fun x ↦ ?_)
  refine exteriorPower.linearMap_ext (AlternatingMap.ext fun y ↦ ?_)
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.compl₂_apply,
    symW_ιMulti, map_sum, LinearMap.sum_apply, formW_ιMulti]
  have h1 := coeff_det p (fun j i ↦ β (x j) (y i)) (fun j i ↦ β (T (x j)) (y i)) l
  have h2 := coeff_det p (fun i j ↦ β (x j) (y i)) (fun i j ↦ β (T (x j)) (y i)) l
  rw [← Matrix.det_transpose] at h1
  refine Eq.trans ?_ ((h1.symm.trans h2).trans ?_)
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Matrix.det_transpose]
    refine congrArg Matrix.det ?_
    funext j i
    by_cases hj : j ∈ s <;> simp [hj]
  · refine Finset.sum_congr rfl fun s _ ↦ congrArg Matrix.det ?_
    funext i j
    by_cases hi : i ∈ s <;> simp [hi, hT]

end GorensteinHilbertMinima
