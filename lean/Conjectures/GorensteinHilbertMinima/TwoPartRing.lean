import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# The ring `k[X] / (X ^ a (X - 1) ^ m)`

The top coefficient gives a bijective bilinear form on this ring. The variable is nilpotent on one
factor and invertible on the other factor, which has dimension `m`.
-/

namespace GorensteinHilbertMinima

open Polynomial Module Submodule

variable (k : Type*) [Field k] (a m : ℕ)

/-- The polynomial `X ^ a (X - 1) ^ m`. -/
noncomputable def twoPart : k[X] := X ^ a * (X - C 1) ^ m

lemma twoPart_monic : (twoPart k a m).Monic := (monic_X_pow a).mul ((monic_X_sub_C 1).pow m)

lemma twoPart_natDegree : (twoPart k a m).natDegree = a + m := by
  rw [twoPart, (monic_X_pow a).natDegree_mul ((monic_X_sub_C 1).pow m), natDegree_X_pow,
    (monic_X_sub_C 1).natDegree_pow, natDegree_X_sub_C, mul_one]

local notation "R" => AdjoinRoot (twoPart k a m)

instance : Module.Finite k R := (twoPart_monic k a m).finite_adjoinRoot

variable {k a m}

lemma exists_rep (x : R) : ∃ f : k[X], AdjoinRoot.mk _ f = x ∧ f.degree < ((a + m : ℕ) : WithBot ℕ) := by
  refine ⟨AdjoinRoot.modByMonicHom (twoPart_monic k a m) x, AdjoinRoot.mk_leftInverse _ x, ?_⟩
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [AdjoinRoot.modByMonicHom_mk]
  refine (degree_modByMonic_lt g (twoPart_monic k a m)).trans_eq ?_
  rw [degree_eq_natDegree (twoPart_monic k a m).ne_zero, twoPart_natDegree]

lemma span_root_pow :
    span k ((fun i ↦ AdjoinRoot.root (twoPart k a m) ^ i) '' Set.Iio (a + m)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨f, rfl, hf⟩ := exists_rep x
  by_cases hf0 : f = 0
  · rw [hf0, map_zero]
    exact zero_mem _
  rw [f.as_sum_range' (a + m) ((natDegree_lt_iff_degree_lt hf0).2 hf), map_sum]
  refine sum_mem fun i hi ↦ ?_
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
    ← AdjoinRoot.algebraMap_eq, ← Algebra.smul_def]
  exact smul_mem _ _ (subset_span ⟨i, Finset.mem_range.1 hi, rfl⟩)

/-- The coefficient of `X ^ (a + m - 1)`. -/
noncomputable def topCoeff : R →ₗ[k] k :=
  (lcoeff k (a + m - 1)).comp (AdjoinRoot.modByMonicHom (twoPart_monic k a m))

lemma topCoeff_nondeg {x : R} (hx : ∀ y, topCoeff (x * y) = 0) : x = 0 := by
  obtain ⟨f, rfl, hf⟩ := exists_rep x
  by_contra h
  have hf0 : f ≠ 0 := by rintro rfl; exact h (map_zero _)
  rw [degree_eq_natDegree hf0, Nat.cast_lt] at hf
  have h1 := hx (AdjoinRoot.mk _ (X ^ (a + m - 1 - f.natDegree)))
  rw [← map_mul, topCoeff, LinearMap.comp_apply, AdjoinRoot.modByMonicHom_mk,
    (modByMonic_eq_self_iff (twoPart_monic k a m)).2, lcoeff_apply,
    show a + m - 1 = f.natDegree + (a + m - 1 - f.natDegree) by omega, Nat.add_sub_cancel_left,
    coeff_mul_X_pow] at h1
  · exact hf0 (leadingCoeff_eq_zero.1 h1)
  · rw [degree_mul, degree_X_pow, degree_eq_natDegree hf0,
      degree_eq_natDegree (twoPart_monic k a m).ne_zero, twoPart_natDegree, ← Nat.cast_add,
      Nat.cast_lt]
    omega

/-- The form `(x, y) ↦ topCoeff (x y)`. -/
noncomputable def topForm : R →ₗ[k] R →ₗ[k] k := (LinearMap.mul k R).compr₂ topCoeff

lemma topForm_apply (x y : R) : topForm x y = topCoeff (x * y) := rfl

lemma topForm_bijective : Function.Bijective (topForm (k := k) (a := a) (m := m)) := by
  have h : Function.Injective (topForm (k := k) (a := a) (m := m)) := by
    rw [injective_iff_map_eq_zero]
    exact fun x hx ↦ topCoeff_nondeg fun y ↦ LinearMap.congr_fun hx y
  exact ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).1 h⟩

/-- The variable is invertible on the image of its power `a`. -/
lemma exists_root_pow_mul : ∃ c : R,
    AdjoinRoot.root (twoPart k a m) ^ a * AdjoinRoot.root (twoPart k a m) ^ a * c =
      AdjoinRoot.root (twoPart k a m) ^ a := by
  have h : IsCoprime ((X : k[X]) ^ a) ((X - C 1) ^ m) := by
    refine IsCoprime.pow ⟨1, -1, ?_⟩
    simp
  obtain ⟨u, v, huv⟩ := h
  refine ⟨AdjoinRoot.mk _ u, ?_⟩
  rw [← AdjoinRoot.mk_X, ← map_pow, ← map_mul, ← map_mul, AdjoinRoot.mk_eq_mk]
  refine ⟨-v, ?_⟩
  rw [twoPart]
  linear_combination (X : k[X]) ^ a * huv

lemma finrank_range_root_pow :
    finrank k (LinearMap.range (LinearMap.mulLeft k (AdjoinRoot.root (twoPart k a m) ^ a))) ≤ m := by
  classical
  have h : LinearMap.range (LinearMap.mulLeft k (AdjoinRoot.root (twoPart k a m) ^ a)) ≤
      span k ((Finset.range m).image fun i ↦ AdjoinRoot.root (twoPart k a m) ^ (a + i) : Finset R) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
    have h1 : AdjoinRoot.root (twoPart k a m) ^ a * AdjoinRoot.mk _ f =
        AdjoinRoot.root (twoPart k a m) ^ a * AdjoinRoot.mk _ (f %ₘ (X - C 1) ^ m) := by
      rw [← AdjoinRoot.mk_X, ← map_pow, ← map_mul, ← map_mul, AdjoinRoot.mk_eq_mk]
      refine ⟨f /ₘ (X - C 1) ^ m, ?_⟩
      rw [twoPart]
      nth_rw 1 [← modByMonic_add_div f ((X - C (1 : k)) ^ m)]
      ring
    rw [LinearMap.mulLeft_apply, h1]
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      rw [pow_zero, modByMonic_one, map_zero, mul_zero]
      exact zero_mem _
    have h2 : (f %ₘ (X - C 1) ^ m).natDegree < m := by
      have := natDegree_modByMonic_lt f ((monic_X_sub_C (1 : k)).pow m) (by
        intro h
        have := congrArg natDegree h
        rw [(monic_X_sub_C 1).natDegree_pow, natDegree_X_sub_C, natDegree_one] at this
        omega)
      rwa [(monic_X_sub_C 1).natDegree_pow, natDegree_X_sub_C, mul_one] at this
    rw [(f %ₘ (X - C 1) ^ m).as_sum_range' m h2, map_sum, Finset.mul_sum]
    refine sum_mem fun i hi ↦ ?_
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
      ← AdjoinRoot.algebraMap_eq, ← Algebra.smul_def, mul_smul_comm, ← pow_add]
    exact smul_mem _ _ (subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi)))
  refine (Submodule.finrank_mono h).trans ((finrank_span_finset_le_card _).trans ?_)
  exact Finset.card_image_le.trans_eq (Finset.card_range m)

end GorensteinHilbertMinima
