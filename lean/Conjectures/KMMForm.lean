import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# Quadratic forms of functions of a self-adjoint operator

A scalar inequality between quadratic forms in two variables that holds at
every point of the spectrum also holds for the operator and two vectors.
-/

namespace KMM

open Complex ContinuousLinearMap Set
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →L[ℂ] H} {f g h : ℝ → ℝ}

section Basic

omit [CompleteSpace H]

/-- The real quadratic form of an operator. -/
noncomputable def form (T : H →L[ℂ] H) (x : H) : ℝ := (⟪T x, x⟫_ℂ).re

/-- The real sesquilinear form of an operator. -/
noncomputable def pair (T : H →L[ℂ] H) (x y : H) : ℝ := (⟪T x, y⟫_ℂ).re

theorem pair_self (T : H →L[ℂ] H) (x : H) : pair T x x = form T x := rfl

theorem form_add (S T : H →L[ℂ] H) (x : H) : form (S+T) x = form S x + form T x := by
  simp [form, inner_add_left]

theorem form_sub (S T : H →L[ℂ] H) (x : H) : form (S-T) x = form S x - form T x := by
  simp [form, inner_sub_left]

theorem form_smul (c : ℝ) (T : H →L[ℂ] H) (x : H) : form (c • T) x = c * form T x := by
  simp [form, inner_smul_left_eq_smul]

theorem form_one (x : H) : form (1 : H →L[ℂ] H) x = ‖x‖^2 := by
  simp [form, ← ofReal_pow]

theorem abs_pair_le (T : H →L[ℂ] H) (x y : H) : |pair T x y| ≤ ‖T x‖ * ‖y‖ :=
  (abs_re_le_norm _).trans (norm_inner_le_norm _ _)

end Basic

theorem sa (f : ℝ → ℝ) (A : H →L[ℂ] H) : IsSelfAdjoint (cfc f A) := cfc_predicate f A

theorem sa_inner {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (x y : H) :
    ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, hT.adjoint_eq]

theorem sa_pair {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (x y : H) : pair T x y = pair T y x := by
  unfold pair
  rw [sa_inner hT, ← inner_conj_symm, conj_re]

theorem cfc_apply_mul (hf : ContinuousOn f (spectrum ℝ A)) (hg : ContinuousOn g (spectrum ℝ A))
    (x : H) : cfc f A (cfc g A x) = cfc (fun s => f s*g s) A x := by
  rw [cfc_mul f g A hf hg]; rfl

/-- Functions that agree on the spectrum act in the same way on a vector. -/
theorem cfc_congr_at (h : ∀ s ∈ spectrum ℝ A, f s = g s) (x : H) : cfc f A x = cfc g A x := by
  rw [cfc_congr h]

theorem form_congr (h : ∀ s ∈ spectrum ℝ A, f s = g s) (x : H) :
    form (cfc f A) x = form (cfc g A) x := by
  rw [cfc_congr h]

theorem cfc_sum_at {ι : Type*} (J : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ J, ContinuousOn (f i) (spectrum ℝ A)) :
    cfc (fun s => ∑ i ∈ J, f i s) A = ∑ i ∈ J, cfc (f i) A := by
  rw [← cfc_sum f A J hf]
  exact cfc_congr fun s _ => (Finset.sum_apply s J f).symm

omit [CompleteSpace H] in
theorem form_sum {ι : Type*} (J : Finset ι) (T : ι → H →L[ℂ] H) (x : H) :
    form (∑ i ∈ J, T i) x = ∑ i ∈ J, form (T i) x := by
  simp only [form, sum_apply, sum_inner, re_sum]

theorem norm_cfc_sq (hf : ContinuousOn f (spectrum ℝ A)) (x : H) :
    ‖cfc f A x‖^2 = form (cfc (fun s => f s^2) A) x := by
  have : ‖cfc f A x‖^2 = (⟪cfc f A x, cfc f A x⟫_ℂ).re := by
    rw [inner_self_eq_norm_sq_to_K]; simp [← ofReal_pow]
  rw [this, ← sa_inner (sa f A), cfc_apply_mul hf hf, form]
  simp only [sq]

theorem form_nonneg (hf : ∀ s ∈ spectrum ℝ A, 0 ≤ f s) (x : H) : 0 ≤ form (cfc f A) x :=
  ((nonneg_iff_isPositive).mp (cfc_nonneg hf)).re_inner_nonneg_left x

theorem form_mono (hf : ContinuousOn f (spectrum ℝ A))
    (hg : ContinuousOn g (spectrum ℝ A)) (hfg : ∀ s ∈ spectrum ℝ A, f s ≤ g s) (x : H) :
    form (cfc f A) x ≤ form (cfc g A) x := by
  have := form_nonneg (A := A) (f := fun s => g s-f s) (fun s hs => sub_nonneg.mpr (hfg s hs)) x
  rw [cfc_sub g f A hg hf, form_sub] at this
  linarith

theorem form_const (hA : IsSelfAdjoint A) (c : ℝ) (x : H) :
    form (cfc (fun _ : ℝ => c) A) x = c*‖x‖^2 := by
  rw [cfc_const c A hA, Algebra.algebraMap_eq_smul_one, form_smul, form_one]

theorem form_cfc_add (hf : ContinuousOn f (spectrum ℝ A)) (hg : ContinuousOn g (spectrum ℝ A))
    (x : H) : form (cfc (fun s => f s+g s) A) x = form (cfc f A) x+form (cfc g A) x := by
  rw [cfc_add A f g hf hg, form_add]

theorem form_cfc_smul (c : ℝ) (hf : ContinuousOn f (spectrum ℝ A)) (x : H) :
    form (cfc (fun s => c*f s) A) x = c*form (cfc f A) x := by
  rw [cfc_const_mul c f A hf, form_smul]

private theorem two_pos (hf : ContinuousOn f (spectrum ℝ A)) (hg : ContinuousOn g (spectrum ℝ A))
    (hh : ContinuousOn h (spectrum ℝ A)) (hp : ∀ s ∈ spectrum ℝ A, 0 < h s)
    (hq : ∀ s ∈ spectrum ℝ A, g s^2 ≤ f s*h s) (x y : H) :
    0 ≤ form (cfc f A) x+2*pair (cfc g A) x y+form (cfc h A) y := by
  let k := fun s => √(h s)
  let m := fun s => g s/k s
  have hk0 : ∀ s ∈ spectrum ℝ A, k s ≠ 0 := fun s hs => (Real.sqrt_pos.mpr (hp s hs)).ne'
  have hk : ContinuousOn k (spectrum ℝ A) := hh.sqrt
  have hm : ContinuousOn m (spectrum ℝ A) := hg.div hk hk0
  have e : ‖cfc m A x+cfc k A y‖^2 =
      ‖cfc m A x‖^2+2*pair (cfc g A) x y+‖cfc k A y‖^2 := by
    rw [@norm_add_sq ℂ]
    have : ⟪cfc m A x, cfc k A y⟫_ℂ = ⟪cfc g A x, y⟫_ℂ := by
      rw [← sa_inner (sa k A), cfc_apply_mul hk hm]
      exact congr(⟪$(cfc_congr fun s hs => mul_div_cancel₀ (g s) (hk0 s hs)) x, y⟫_ℂ)
    rw [this]
    rfl
  have e₁ : ‖cfc k A y‖^2 = form (cfc h A) y := by
    rw [norm_cfc_sq hk]
    exact form_congr (fun s hs => Real.sq_sqrt (hp s hs).le) y
  have e₂ : ‖cfc m A x‖^2 ≤ form (cfc f A) x := by
    rw [norm_cfc_sq hm]
    refine form_mono (f := fun s => m s^2) (hm.pow 2) hf (fun s hs => ?_) x
    have e : m s^2 = g s^2/h s := by simp only [m, k, div_pow, Real.sq_sqrt (hp s hs).le]
    rw [e]
    exact (div_le_iff₀ (hp s hs)).mpr (hq s hs)
  nlinarith [sq_nonneg ‖cfc m A x+cfc k A y‖]

/-- A form in two real variables that is positive at each spectral value is
positive when integrated over the spectrum for two vectors. -/
theorem two_nonneg (hA : IsSelfAdjoint A) (hf : ContinuousOn f (spectrum ℝ A))
    (hg : ContinuousOn g (spectrum ℝ A)) (hh : ContinuousOn h (spectrum ℝ A))
    (hf0 : ∀ s ∈ spectrum ℝ A, 0 ≤ f s) (hh0 : ∀ s ∈ spectrum ℝ A, 0 ≤ h s)
    (hq : ∀ s ∈ spectrum ℝ A, g s^2 ≤ f s*h s) (x y : H) :
    0 ≤ form (cfc f A) x+2*pair (cfc g A) x y+form (cfc h A) y := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let δ := ε/(‖y‖^2+1)
  have hδ : 0 < δ := by positivity
  have := two_pos (h := fun s => h s+δ) hf hg (hh.add continuousOn_const)
    (fun s hs => by linarith [hh0 s hs]) (fun s hs => by nlinarith [hq s hs, hf0 s hs]) x y
  rw [form_cfc_add hh continuousOn_const, form_const hA] at this
  have hb : δ*‖y‖^2 ≤ ε := by
    dsimp only [δ]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ‖y‖]
  linarith

end KMM
