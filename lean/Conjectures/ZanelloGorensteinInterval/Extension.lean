import Conjectures.ZanelloGorensteinInterval.Pairing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Adjoining square-zero variables

From a form `P` of degree `D + 1` and finitely many monomials `T_i` of degree `D` one obtains a form
in additional variables `z_i`: its value is that of `P` on polynomials without the new variables, it
is the coefficient of `T_i` on multiples of `z_i`, and it vanishes on multiples of `z_i z_j`. In the
notation of the written proof this is `P + ∑ z_T T`.
-/

namespace ZanelloGorensteinInterval

open MvPolynomial Module Submodule
open ZanelloLevelInterval (Pol Fun Form pull map_mem_pol)
open GorensteinFourSI (kerIdeal mem_kerIdeal)

variable {K : Type*} [Field K] {σ τ : Type*}

/-- Set the new variables to zero. -/
noncomputable def evZero : MvPolynomial (σ ⊕ τ) K →ₐ[K] MvPolynomial σ K :=
  aeval (Sum.elim X fun _ => 0)

theorem evZero_rename (s : MvPolynomial σ K) :
    evZero (τ := τ) (rename (Sum.inl : σ → σ ⊕ τ) s) = s := by
  rw [evZero, aeval_rename]
  exact aeval_X_left_apply s

theorem evZero_X (i : τ) : evZero (K := K) (X (Sum.inr i : σ ⊕ τ)) = 0 := by
  rw [evZero, aeval_X, Sum.elim_inr]

variable [Fintype τ]

/-- The form `P + ∑ z_i T_i`. -/
noncomputable def extForm (P : Fun σ K) (T : τ → σ →₀ ℕ) : Fun (σ ⊕ τ) K :=
  P ∘ₗ evZero.toLinearMap +
    ∑ i, lcoeff K (T i) ∘ₗ evZero.toLinearMap ∘ₗ (pderiv (Sum.inr i : σ ⊕ τ)).toLinearMap

variable {P : Fun σ K} {T : τ → σ →₀ ℕ}

theorem extForm_apply (f : MvPolynomial (σ ⊕ τ) K) : extForm P T f =
    P (evZero f) + ∑ i, (evZero (pderiv (Sum.inr i) f)).coeff (T i) := by
  rw [extForm, LinearMap.add_apply, LinearMap.sum_apply]
  rfl

theorem extForm_rename (s : MvPolynomial σ K) : extForm P T (rename Sum.inl s) = P s := by
  rw [extForm_apply, evZero_rename, Finset.sum_eq_zero, add_zero]
  intro i _
  rw [pderiv_eq_zero_of_notMem_vars, map_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  intro h
  classical
  have h1 := vars_rename (Sum.inl : σ → σ ⊕ τ) s h
  simp at h1

theorem extForm_mul (i : τ) (u : MvPolynomial (σ ⊕ τ) K) :
    extForm P T (X (Sum.inr i) * u) = (evZero u).coeff (T i) := by
  classical
  rw [extForm_apply, map_mul, evZero_X, zero_mul, map_zero, zero_add, Finset.sum_eq_single i]
  · rw [pderiv_mul, pderiv_X_self, one_mul, map_add, map_mul, evZero_X, zero_mul, add_zero]
  · intro j _ hj
    rw [pderiv_mul, pderiv_X_of_ne (fun h => hj (Sum.inr_injective h).symm), zero_mul, zero_add,
      map_mul, evZero_X, zero_mul, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  · exact fun h => absurd (Finset.mem_univ i) h

omit [Fintype τ] in
theorem evZero_mem {n : ℕ} {f : MvPolynomial (σ ⊕ τ) K} (hf : f ∈ Pol (σ ⊕ τ) K n) :
    evZero f ∈ Pol σ K n := by
  refine map_mem_pol (fun i => ?_) hf
  rw [evZero, aeval_X]
  rcases i with i | i
  · exact isHomogeneous_X K i
  · exact zero_mem _

theorem extForm_mem {D : ℕ} (hP : P ∈ Form σ K (D + 1)) (hT : ∀ i, (T i).degree = D) :
    extForm P T ∈ Form (σ ⊕ τ) K (D + 1) := by
  intro n hn f hf
  rw [extForm_apply, hP n hn _ (evZero_mem hf), zero_add]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_contra h
  have h1 : evZero (pderiv (Sum.inr i) f) ∈ Pol σ K (n - 1) := evZero_mem (IsHomogeneous.pderiv hf)
  have h2 : (T i).degree = n - 1 := by
    by_contra h3
    exact h (IsHomogeneous.coeff_eq_zero h1 h3)
  rw [hT] at h2
  obtain rfl : n = 0 := by omega
  have h3 : pderiv (Sum.inr i : σ ⊕ τ) f = 0 := by
    have h4 := (totalDegree_zero_iff_isHomogeneous _).2 hf
    rw [totalDegree_eq_zero_iff_eq_C] at h4
    rw [h4, pderiv_C]
  rw [h3, map_zero, AddMonoidAlgebra.coeff_zero] at h
  exact h rfl

/-- The span of the new variables. -/
noncomputable def newVars (K : Type*) [Field K] (σ τ : Type*) :
    Submodule K (MvPolynomial (σ ⊕ τ) K) := span K (Set.range fun i : τ => X (Sum.inr i))

omit [Fintype τ] in
theorem evZero_newVars {w : MvPolynomial (σ ⊕ τ) K} (hw : w ∈ newVars K σ τ) : evZero w = 0 := by
  have : newVars K σ τ ≤ LinearMap.ker (evZero (K := K) (σ := σ) (τ := τ)).toLinearMap := by
    rw [newVars, span_le]
    rintro _ ⟨i, rfl⟩
    exact evZero_X i
  exact this hw

theorem extForm_newVars {w u : MvPolynomial (σ ⊕ τ) K} (hw : w ∈ newVars K σ τ)
    (h : ∀ i, (evZero u).coeff (T i) = 0) : extForm P T (w * u) = 0 := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨i, rfl⟩ := hw
    rw [extForm_mul, h]
  | zero => rw [zero_mul, map_zero]
  | add x y _ _ hx hy => rw [add_mul, map_add, hx, hy, add_zero]
  | smul a x _ hx => rw [smul_mul_assoc, map_smul, hx, smul_zero]

theorem mem_kerIdeal_mul {s w : MvPolynomial (σ ⊕ τ) K} :
    s * w ∈ kerIdeal (extForm P T) ↔
      ∀ u, extForm P T (w * (s * u)) = 0 := by
  rw [mem_kerIdeal]
  refine forall_congr' fun u => ?_
  rw [mul_comm s w, mul_assoc]

theorem squareZero_extForm : SquareZero (rename (Sum.inl : σ → σ ⊕ τ)) (extForm P T)
    (newVars K σ τ) where
  linear i := by
    rw [rename_X]
    exact isHomogeneous_X K _
  le := by
    rw [newVars, span_le]
    rintro _ ⟨i, rfl⟩
    exact isHomogeneous_X K _
  sq w hw w' hw' := by
    rw [mem_kerIdeal]
    intro u
    rw [mul_assoc]
    refine extForm_newVars hw fun i => ?_
    rw [map_mul, evZero_newVars hw', zero_mul, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  span := by
    rw [Pol, homogeneousSubmodule_one_eq_span_X, span_le]
    rintro _ ⟨i, rfl⟩
    rcases i with i | i
    · refine mem_sup_left ⟨X i, isHomogeneous_X K i, ?_⟩
      exact rename_X _ _
    · exact mem_sup_right (subset_span ⟨i, rfl⟩)

/-- The annihilator of the new variables. -/
theorem mem_coeffAnn {s : MvPolynomial σ K} :
    s ∈ coeffAnn (rename (Sum.inl : σ → σ ⊕ τ)) (extForm P T) (newVars K σ τ) ↔
      ∀ i u, (s * u).coeff (T i) = 0 := by
  constructor
  · intro h i u
    have h1 := mem_kerIdeal_mul.1 (h _ (subset_span ⟨i, rfl⟩))
      (rename Sum.inl u)
    rwa [extForm_mul, map_mul, evZero_rename, evZero_rename] at h1
  · intro h w hw
    rw [mem_kerIdeal_mul]
    intro u
    refine extForm_newVars hw fun i => ?_
    rw [map_mul, evZero_rename, h]

theorem pull_extForm : pull (rename (Sum.inl : σ → σ ⊕ τ)) (extForm P T) = P :=
  LinearMap.ext fun s => extForm_rename s

end ZanelloGorensteinInterval
