import Conjectures.KMMForm
import Conjectures.KMMWeight

/-!
# The local estimates for one interval of the selected spectrum

The operator is centered at `c`. The opposite part of the spectrum lies at
distance at least `r+1`, and the selected part inside `r` or beyond `r+2`.
Each estimate assumes weak inequalities on a perturbed spectral subspace and
returns strict ones with a margin that does not depend on the subspace.
-/

namespace KMM

open Complex ContinuousLinearMap Set
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A T F : H →L[ℂ] H} {S₀ S₁ : Set ℝ} {D : ℝ} {f g : ℝ → ℝ}

open Classical in
/-- The function equal to `f` on the selected set and to `g` elsewhere. -/
noncomputable def glue (S₁ : Set ℝ) (f g : ℝ → ℝ) : ℝ → ℝ := S₁.piecewise f g

theorem glue_mem {s : ℝ} (hs : s ∈ S₁) : glue S₁ f g s = f s := by
  classical exact piecewise_eq_of_mem _ _ _ hs

theorem glue_not_mem {s : ℝ} (hs : s ∉ S₁) : glue S₁ f g s = g s := by
  classical exact piecewise_eq_of_notMem _ _ _ hs

/-- A bounded self-adjoint operator whose spectrum lies in two closed sets at
distance more than one. -/
structure Split (A : H →L[ℂ] H) (S₀ S₁ : Set ℝ) (D : ℝ) : Prop where
  selfAdjoint : IsSelfAdjoint A
  closed₀ : IsClosed S₀
  closed₁ : IsClosed S₁
  cover : spectrum ℝ A ⊆ S₀ ∪ S₁
  gap : ∀ s ∈ S₀, ∀ t ∈ S₁, D ≤ |s-t|
  one_lt : 1 < D

namespace Split

variable (hS : Split A S₀ S₁ D)
include hS

theorem not_mem {s : ℝ} (hs : s ∈ S₀) : s ∉ S₁ := fun h => by
  have := hS.gap s hs s h
  have := hS.one_lt
  simp at *; linarith

theorem symm : Split A S₁ S₀ D :=
  ⟨hS.selfAdjoint, hS.closed₁, hS.closed₀, by simpa only [union_comm] using hS.cover,
    fun s hs t ht => by simpa only [abs_sub_comm] using hS.gap t ht s hs, hS.one_lt⟩

theorem glue_continuous (hf : Continuous f) (hg : Continuous g) :
    ContinuousOn (glue S₁ f g) (spectrum ℝ A) :=
  (((hg.continuousOn (s := S₀)).congr fun _ hs => glue_not_mem (hS.not_mem hs)).union_of_isClosed
    ((hf.continuousOn (s := S₁)).congr fun _ hs => glue_mem hs) hS.closed₀ hS.closed₁).mono hS.cover

/-- To compare functions on the spectrum, treat its two parts separately. -/
theorem cases {p : ℝ → Prop} (h₀ : ∀ s ∈ S₀, p s) (h₁ : ∀ s ∈ S₁, p s) :
    ∀ s ∈ spectrum ℝ A, p s := fun s hs => (hS.cover hs).elim (h₀ s) (h₁ s)

end Split

/-- The spectral projection for the selected set. -/
noncomputable def part (A : H →L[ℂ] H) (S₁ : Set ℝ) : H →L[ℂ] H :=
  cfc (glue S₁ (fun _ => 1) (fun _ => 0)) A

/-- The complementary spectral projection. -/
noncomputable def copart (A : H →L[ℂ] H) (S₁ : Set ℝ) : H →L[ℂ] H :=
  cfc (glue S₁ (fun _ => 0) (fun _ => 1)) A

/-- The weight on the selected part, with a constant value on the other part. -/
noncomputable def weight (A : H →L[ℂ] H) (S₁ : Set ℝ) (c r a : ℝ) : H →L[ℂ] H :=
  cfc (glue S₁ (fun s => wt r (|s-c|)) (fun _ => a)) A

theorem shift_eq (hA : IsSelfAdjoint A) (c : ℝ) (x : H) :
    cfc (fun s : ℝ => s-c) A x = A x-c • x := by
  rw [cfc_sub (fun s : ℝ => s) (fun _ => c) A, cfc_id' ℝ A hA, cfc_const c A hA,
    Algebra.algebraMap_eq_smul_one]
  rfl

omit [CompleteSpace H] in
theorem norm_sub_sq' (x y : H) : ‖x-y‖^2 = ‖x‖^2-2*(⟪x, y⟫_ℂ).re+‖y‖^2 := by
  simpa using @norm_sub_sq ℂ H _ _ _ x y

/-- The estimate for a perturbation with no restriction on its diagonal blocks. -/
theorem generic_margin (hS : Split A S₀ S₁ D) {c r v : ℝ} (hr : 0 ≤ r)
    (h₀ : ∀ s ∈ S₀, r+1 ≤ |s-c|) (h₁ : ∀ s ∈ S₁, |s-c| ≤ r ∨ r+2 ≤ |s-c|)
    {x : H} (hT : ‖T x‖ ≤ v*‖x‖) (hw : form (weight A S₁ c r 1) (A x-c • x+T x) ≤ 0) :
    (2*r+1)/4*form (weight A S₁ c r 1) x ≤ (v^2-1/4)*‖x‖^2 := by
  set y := A x-c • x+T x
  let k := glue S₁ (fun s => wt r (|s-c|)) (fun _ => (1:ℝ))
  have hk : ContinuousOn k (spectrum ℝ A) := hS.glue_continuous (by fun_prop) (by fun_prop)
  have hl : 0 < 2*r+1 := by linarith
  have key : ∀ s ∈ spectrum ℝ A, -1 ≤ k s ∧
      (1/4+(2*r+1)/4*k s)*(2*r+1+k s) ≤ k s*(s-c)^2 ∧ 1/4+(2*r+1)/4*k s ≤ (s-c)^2 := by
    refine hS.cases (fun s hs => ?_) (fun s hs => ?_)
    · have e : k s = 1 := glue_not_mem (hS.not_mem hs)
      have := h₀ s hs
      have h2 : (r+1)^2 ≤ (s-c)^2 := by rw [← sq_abs (s-c)]; gcongr
      rw [e]
      exact ⟨by norm_num, by nlinarith, by nlinarith⟩
    · have e : k s = wt r (|s-c|) := glue_mem hs
      have hb := wt_ge (a := |s-c|) hr
      have hc := wt_key hr (h₁ s hs)
      rw [e]
      refine ⟨hb, ?_, ?_⟩
      · nlinarith
      · rcases h₁ s hs with hi | ho
        · rw [wt_inside hi]; nlinarith [sq_nonneg (s-c)]
        · have h3 := wt_ge_three hr ho
          have : (1/4+(2*r+1)/4*wt r (|s-c|))*(2*r+1+wt r (|s-c|)) ≤
              (s-c)^2*(2*r+1+wt r (|s-c|)) := by nlinarith [sq_nonneg (s-c)]
          exact le_of_mul_le_mul_right this (by linarith)
  have main := two_nonneg (A := A) (f := fun s => (s-c)^2-(1/4+(2*r+1)/4*k s))
    (g := fun s => (-1)*(s-c)) (h := fun s => 1+(2*r+1)⁻¹*k s) hS.selfAdjoint
    (by fun_prop) (by fun_prop) (by fun_prop)
    (fun s hs => by linarith [(key s hs).2.2])
    (fun s hs => by
      have := (key s hs).1
      have h2 : (2*r+1)⁻¹*(-1) ≤ (2*r+1)⁻¹*k s := by gcongr
      have h3 : (2*r+1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      linarith)
    (fun s hs => by
      have := (key s hs).2.1
      have e : ((s-c)^2-(1/4+(2*r+1)/4*k s))*(1+(2*r+1)⁻¹*k s)-((-1)*(s-c))^2 =
        (k s*(s-c)^2-(1/4+(2*r+1)/4*k s)*(2*r+1+k s))/(2*r+1) := by field_simp; ring
      have : 0 ≤ (k s*(s-c)^2-(1/4+(2*r+1)/4*k s)*(2*r+1+k s))/(2*r+1) :=
        div_nonneg (by linarith) hl.le
      linarith) x y
  have hs1 : ContinuousOn (fun s : ℝ => s-c) (spectrum ℝ A) := by fun_prop
  have e1 : form (cfc (fun s => (s-c)^2-(1/4+(2*r+1)/4*k s)) A) x =
      ‖A x-c • x‖^2-(1/4*‖x‖^2+(2*r+1)/4*form (weight A S₁ c r 1) x) := by
    rw [cfc_sub (fun s => (s-c)^2) (fun s => 1/4+(2*r+1)/4*k s) A, form_sub,
      ← norm_cfc_sq hs1, shift_eq hS.selfAdjoint, form_cfc_add continuousOn_const (by fun_prop),
      form_const hS.selfAdjoint, form_cfc_smul _ hk]
    rfl
  have e2 : pair (cfc (fun s => (-1)*(s-c)) A) x y = -(⟪A x-c • x, y⟫_ℂ).re := by
    rw [cfc_const_mul (-1) (fun s => s-c) A]
    rw [pair, smul_apply, shift_eq hS.selfAdjoint, inner_smul_left_eq_smul]
    simp only [real_smul, re_ofReal_mul, neg_one_mul]
  have e3 : form (cfc (fun s => 1+(2*r+1)⁻¹*k s) A) y =
      ‖y‖^2+(2*r+1)⁻¹*form (weight A S₁ c r 1) y := by
    rw [form_cfc_add continuousOn_const (by fun_prop), form_const hS.selfAdjoint,
      form_cfc_smul _ hk, one_mul]
    rfl
  rw [e1, e2, e3] at main
  have e4 : ‖A x-c • x-y‖ = ‖T x‖ := by
    rw [show A x-c • x-y = -T x by simp [y], norm_neg]
  have e5 := norm_sub_sq' (A x-c • x) y
  have e6 : ‖T x‖^2 ≤ v^2*‖x‖^2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hT 2
  have e7 : (2*r+1)⁻¹*form (weight A S₁ c r 1) y ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hw
  rw [e4] at e5
  linarith

end KMM
