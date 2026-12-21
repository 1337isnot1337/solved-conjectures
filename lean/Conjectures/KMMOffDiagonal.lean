import Conjectures.KMMLocal

/-!
# The local estimate for an off-diagonal perturbation

Two inequalities are carried together. One bounds the component in the
opposite spectral subspace, and the other is the weighted inequality in the
selected subspace. The first margin is quantitative, so no approximate
eigenvectors are needed.
-/

namespace KMM

open Complex ContinuousLinearMap Set
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A T F : H →L[ℂ] H} {S₀ S₁ : Set ℝ} {D : ℝ}

theorem norm_part_sq (hS : Split A S₀ S₁ D) (x : H) : ‖part A S₁ x‖^2 = form (part A S₁) x := by
  rw [part, norm_cfc_sq (hS.glue_continuous (by fun_prop) (by fun_prop))]
  congr 1
  refine cfc_congr (hS.cases (fun s hs => ?_) fun s hs => ?_)
  · simp [glue_not_mem (hS.not_mem hs)]
  · simp [glue_mem hs]

theorem norm_copart_sq (hS : Split A S₀ S₁ D) (x : H) :
    ‖copart A S₁ x‖^2 = form (copart A S₁) x := by
  rw [copart, norm_cfc_sq (hS.glue_continuous (by fun_prop) (by fun_prop))]
  congr 1
  refine cfc_congr (hS.cases (fun s hs => ?_) fun s hs => ?_)
  · simp [glue_not_mem (hS.not_mem hs)]
  · simp [glue_mem hs]

theorem part_add_copart (hS : Split A S₀ S₁ D) (x : H) : part A S₁ x+copart A S₁ x = x := by
  have : part A S₁+copart A S₁ = 1 := by
    rw [part, copart, ← cfc_add A _ _ (hS.glue_continuous (by fun_prop) (by fun_prop))
      (hS.glue_continuous (by fun_prop) (by fun_prop)), ← cfc_const_one ℝ A hS.selfAdjoint]
    refine cfc_congr (hS.cases (fun s hs => ?_) fun s hs => ?_)
    · simp [glue_not_mem (hS.not_mem hs)]
    · simp [glue_mem hs]
  exact congr($this x)

theorem norm_split (hS : Split A S₀ S₁ D) (x : H) :
    ‖copart A S₁ x‖^2+‖part A S₁ x‖^2 = ‖x‖^2 := by
  rw [norm_part_sq hS, norm_copart_sq hS, ← form_add, form]
  rw [show (copart A S₁+part A S₁) x = x by rw [add_comm]; exact part_add_copart hS x]
  simp [← ofReal_pow]

/-- The square of a positive contraction-type form is controlled by the form. -/
theorem norm_sq_le_of_form {N : H →L[ℂ] H} (hN : IsSelfAdjoint N)
    (h₀ : ∀ x, 0 ≤ form N x) (h₁ : ∀ x, form N x ≤ 1/2*‖x‖^2) (x : H) :
    ‖N x‖^2 ≤ 1/2*form N x := by
  have h := h₀ (x-(2:ℝ) • N x)
  have e : form N (x-(2:ℝ) • N x) = form N x-4*‖N x‖^2+4*form N (N x) := by
    have e1 : (⟪N (N x), x⟫_ℂ).re = ‖N x‖^2 := by
      rw [sa_inner hN]; simp [← ofReal_pow]
    have e2 : (⟪N x, N x⟫_ℂ).re = ‖N x‖^2 := by simp [← ofReal_pow]
    unfold form
    simp only [map_sub, map_smul_of_tower, inner_sub_left, inner_sub_right, sub_re,
      inner_smul_left_eq_smul, inner_smul_right_eq_smul, real_smul, re_ofReal_mul, e1, e2]
    ring
  have := h₁ (N x)
  linarith

/-- The computation on the opposite component, for abstract blocks `a`, `b` of
the shifted operator. Here `y` is the image of `x` and `z` the image of `y`. -/
theorem opposite_core {P₀ P₁ a b T F : H →L[ℂ] H} {r v : ℝ} {x y z : H} (hr : 0 ≤ r)
    (hv : v^2 < 3/4)
    (hP : IsSelfAdjoint P₀) (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) (hTa : IsSelfAdjoint T)
    (hF : IsSelfAdjoint F) (hF2 : ∀ x, F (F x) = F x)
    (P0n : ∀ u, ‖P₀ u‖^2 = form P₀ u) (split : ∀ u, ‖P₀ u‖^2+‖P₁ u‖^2 = ‖u‖^2)
    (add : ∀ u, P₁ u+P₀ u = u)
    (P0a : ∀ u, P₀ (a u) = a u) (aP0 : ∀ u, a (P₀ u) = a u) (bP0 : ∀ u, b (P₀ u) = 0)
    (hy : y = a x+b x+T x) (hz : z = a y+b y+T y) (y0 : P₀ y = a x+T (P₁ x))
    (hx : F x = x) (hFz : F z = z)
    (bT : ‖T (P₁ x)‖^2 ≤ v^2*‖P₁ x‖^2)
    (w₁ : ∀ x, F x = x → ‖P₀ x‖^2 ≤ 1/2*‖x‖^2)
    (lower : (r+1)^2*‖P₀ x‖^2 ≤ ‖a x‖^2)
    (cross : 2*(⟪b x, y⟫_ℂ).re ≤ (r+1/2)^2*‖P₁ x‖^2+‖P₁ y‖^2)
    (hzx : ‖z‖ ≤ (r+1/2)^2*‖x‖) :
    (r+3/4-v^2)/4*‖x‖^2 ≤ ((r+1)^2+v^2+(r+1/2)^2+2*(r+1/2)^4/(r+3/4-v^2))*
        (1/2*‖x‖^2-‖P₀ x‖^2) := by
  have nx := split x
  have ny := split y
  let N : H →L[ℂ] H := (1/2:ℝ) • F-F*P₀*F
  have Nsa : IsSelfAdjoint N := by
    have : IsSelfAdjoint (F*P₀*F) := by
      rw [isSelfAdjoint_iff, star_mul, star_mul, hF.star_eq, hP.star_eq, mul_assoc]
    exact ((IsSelfAdjoint.all _).smul hF).sub this
  have Nform (u : H) : form N u = 1/2*‖F u‖^2-‖P₀ (F u)‖^2 := by
    have e1 : form F u = ‖F u‖^2 := by
      rw [form, ← hF2 u, sa_inner hF, hF2]; simp [← ofReal_pow]
    have e2 : form (F*P₀*F) u = ‖P₀ (F u)‖^2 := by
      rw [P0n]
      change (⟪F (P₀ (F u)), u⟫_ℂ).re = _
      rw [sa_inner hF]; rfl
    rw [form_sub, form_smul, e1, e2]
  have Fle (u : H) : ‖F u‖ ≤ ‖u‖ := by
    have h1 : ‖F u‖^2 = (⟪F u, u⟫_ℂ).re := by
      rw [← hF2 u, sa_inner hF, hF2]; simp [← ofReal_pow]
    have h2 := (re_le_norm ⟪F u, u⟫_ℂ).trans (norm_inner_le_norm _ _)
    by_contra h
    push Not at h
    nlinarith [norm_nonneg u, norm_nonneg (F u)]
  have Nn := norm_sq_le_of_form Nsa (fun u => by rw [Nform]; linarith [w₁ (F u) (hF2 u)])
    (fun u => by
      rw [Nform]
      have := pow_le_pow_left₀ (norm_nonneg _) (Fle u) 2
      nlinarith [sq_nonneg ‖P₀ (F u)‖]) x
  rw [Nform, hx] at Nn
  have Nx : N x = (1/2:ℝ) • x-F (P₀ x) := by
    change (1/2:ℝ) • F x-F (P₀ (F x)) = _
    rw [hx]
  -- the exact expansion
  have e1 : ‖a x‖^2 = ‖T (P₁ x)‖^2-‖P₀ y‖^2+2*(⟪a x, y⟫_ℂ).re := by
    have h1 : T (P₁ x) = a x-P₀ y+(2:ℝ) • (P₀ y-a x) := by rw [y0]; module
    have h2 : (⟪a x, P₀ y⟫_ℂ).re = (⟪a x, y⟫_ℂ).re := by rw [← sa_inner hP, P0a]
    have h3 := norm_sub_sq' (a x) (P₀ y)
    have h4 : ‖a x-P₀ y‖ = ‖T (P₁ x)‖ := by
      rw [y0, show a x-(a x+T (P₁ x)) = -T (P₁ x) by abel, norm_neg]
    rw [h4, h2] at h3
    linarith
  have e2 : (⟪a x, y⟫_ℂ).re = (⟪b x, y⟫_ℂ).re+‖P₀ y‖^2-1/2*‖y‖^2-(⟪N x, z⟫_ℂ).re := by
    have h1 : a x = b x+P₀ y+(a (P₀ x)+b (P₀ x)+T (P₀ x))-y := by
      have : T x = T (P₁ x)+T (P₀ x) := by rw [← map_add, add]
      rw [y0, aP0, bP0, hy, this]; abel
    have Csa (u w : H) : ⟪a u+b u+T u, w⟫_ℂ = ⟪u, a w+b w+T w⟫_ℂ := by
      simp only [inner_add_left, inner_add_right, sa_inner ha, sa_inner hb, sa_inner hTa]
    have h2 : (⟪P₀ y, y⟫_ℂ).re = ‖P₀ y‖^2 := (P0n y).symm
    have h3 : ⟪P₀ x, z⟫_ℂ = ⟪F (P₀ x), z⟫_ℂ := by rw [sa_inner hF, hFz]
    have h4 : F (P₀ x) = (1/2:ℝ) • x-N x := by rw [Nx]; abel
    have h5 : ⟪x, z⟫_ℂ = ⟪y, y⟫_ℂ := by rw [hz, ← Csa, ← hy]
    have h6 : (⟪y, y⟫_ℂ).re = ‖y‖^2 := by simp [← ofReal_pow]
    have h7 : (⟪a x, y⟫_ℂ).re = (⟪b x, y⟫_ℂ).re+(⟪P₀ y, y⟫_ℂ).re+
        (⟪a (P₀ x)+b (P₀ x)+T (P₀ x), y⟫_ℂ).re-(⟪y, y⟫_ℂ).re := by
      conv_lhs => rw [h1]
      simp only [inner_sub_left, inner_add_left, sub_re, add_re]
    rw [h7, h2, h6, Csa, ← hz, h3, h4, inner_sub_left, inner_smul_left_eq_smul, h5, sub_re,
      real_smul, re_ofReal_mul, h6]
    ring
  have e4 : -(⟪N x, z⟫_ℂ).re ≤ ‖N x‖*((r+1/2)^2*‖x‖) := by
    have h1 := (neg_le_abs _).trans ((abs_re_le_norm ⟪N x, z⟫_ℂ).trans (norm_inner_le_norm _ _))
    exact h1.trans (by gcongr)
  have hd : 0 < r+3/4-v^2 := by linarith
  set δ := r+3/4-v^2 with hδ
  set p := r+1/2 with hp'
  set n := 1/2*‖x‖^2-‖P₀ x‖^2 with hn'
  have amgm : 2*(‖N x‖*(p^2*‖x‖)) ≤ δ/4*‖x‖^2+2*p^4/δ*n := by
    have h1 : 0 ≤ (δ/2*‖x‖-2*p^2*‖N x‖)^2/δ := by positivity
    have h2 : (δ/2*‖x‖-2*p^2*‖N x‖)^2/δ = δ/4*‖x‖^2-2*(‖N x‖*(p^2*‖x‖))+4*p^4/δ*‖N x‖^2 := by
      field_simp; ring
    have h3 : 4*p^4/δ*‖N x‖^2 ≤ 4*p^4/δ*(1/2*n) := by gcongr
    have h4 : 4*p^4/δ*(1/2*n) = 2*p^4/δ*n := by ring
    linarith
  have hP1 : ‖P₁ x‖^2 = 1/2*‖x‖^2+n := by linarith
  have hP0 : ‖P₀ x‖^2 = 1/2*‖x‖^2-n := by linarith
  have total : (r+1)^2*‖P₀ x‖^2 ≤ (v^2+p^2)*‖P₁ x‖^2+(δ/4*‖x‖^2+2*p^4/δ*n) := by
    linarith
  rw [hP1, hP0] at total
  have hsq : (r+1)^2 = δ+v^2+p^2 := by rw [hδ, hp']; ring
  have : δ/4*‖x‖^2 ≤ ((r+1)^2+v^2+p^2)*n+2*p^4/δ*n := by
    rw [hsq] at total ⊢; linarith
  linarith

/-- The two-sided estimate for an off-diagonal perturbation. -/
theorem off_margin (hS : Split A S₀ S₁ D) {c r v : ℝ} (hr : 0 ≤ r) (_hv0 : 0 ≤ v)
    (hv : v^2 < 3/4)
    (h₀ : ∀ s ∈ S₀, r+1 ≤ |s-c|) (h₁ : ∀ s ∈ S₁, |s-c| ≤ r ∨ r+2 ≤ |s-c|)
    (hT : ∀ x, ‖T x‖ ≤ v*‖x‖) (hTa : IsSelfAdjoint T)
    (ho : ∀ x, copart A S₁ (T x) = T (part A S₁ x))
    (ho' : ∀ x, part A S₁ (T x) = T (copart A S₁ x))
    (hF : IsSelfAdjoint F) (hF2 : ∀ x, F (F x) = F x)
    (hFC : ∀ x, F x = x → F (A x-c • x+T x) = A x-c • x+T x)
    (hn : ∀ x, F x = x → ‖A x-c • x+T x‖ ≤ (r+1/2)*‖x‖)
    (w₁ : ∀ x, F x = x → ‖copart A S₁ x‖^2 ≤ 1/2*‖x‖^2)
    (w₂ : ∀ x, F x = x → form (weight A S₁ c r 0) x ≤ 0) {x : H} (hx : F x = x) :
    (r+3/4-v^2)/4*‖x‖^2 ≤ ((r+1)^2+v^2+(r+1/2)^2+2*(r+1/2)^4/(r+3/4-v^2))*
        (1/2*‖x‖^2-‖copart A S₁ x‖^2) ∧
      (3+2*r)/4*form (weight A S₁ c r 0) x ≤ -((3/4-v^2)/2)*‖x‖^2 := by
  have hA := hS.selfAdjoint
  have hcg {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :=
    hS.glue_continuous hf hg
  set P₀ := copart A S₁ with hP₀
  set P₁ := part A S₁ with hP₁
  set y := A x-c • x+T x with hy
  set z := A y-c • y+T y with hz
  have hFy : F y = y := hFC x hx
  have hFz : F z = z := hFC y hFy
  have wx := w₂ x hx
  have wy := w₂ y hFy
  have nx := norm_split hS x
  have ny := norm_split hS y
  rw [← hP₀, ← hP₁] at nx ny
  have bT (u : H) : ‖T u‖^2 ≤ v^2*‖u‖^2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hT u) 2
  -- the shifted operator restricted to the two parts
  let a := cfc (glue S₁ (fun _ => 0) (fun s => s-c)) A
  let b := cfc (glue S₁ (fun s => s-c) (fun _ => 0)) A
  have hac := hcg (f := fun _ => 0) (g := fun s => s-c) (by fun_prop) (by fun_prop)
  have hbc := hcg (f := fun s => s-c) (g := fun _ => 0) (by fun_prop) (by fun_prop)
  have ab (u : H) : a u+b u = A u-c • u := by
    rw [← shift_eq hA, show a u+b u = (a+b) u from rfl]
    simp only [a, b]
    rw [← cfc_add A _ _ hac hbc]
    congr 1
    refine cfc_congr (hS.cases (fun s hs => ?_) fun s hs => ?_)
    · simp [glue_not_mem (hS.not_mem hs)]
    · simp [glue_mem hs]
  have compose {f g k : ℝ → ℝ} (hf : ContinuousOn f (spectrum ℝ A))
      (hg : ContinuousOn g (spectrum ℝ A)) (h : ∀ s ∈ spectrum ℝ A, f s*g s = k s) (u : H) :
      cfc f A (cfc g A u) = cfc k A u := by
    rw [cfc_apply_mul hf hg]; exact cfc_congr_at h u
  have h01 := hcg (f := fun _ => 0) (g := fun _ => 1) (by fun_prop) (by fun_prop)
  have h10 := hcg (f := fun _ => 1) (g := fun _ => 0) (by fun_prop) (by fun_prop)
  have P0a (u : H) : P₀ (a u) = a u := compose h01 hac (hS.cases
    (fun s hs => by simp [glue_not_mem (hS.not_mem hs)]) fun s hs => by simp [glue_mem hs]) u
  have aP0 (u : H) : a (P₀ u) = a u := compose hac h01 (hS.cases
    (fun s hs => by simp [glue_not_mem (hS.not_mem hs)]) fun s hs => by simp [glue_mem hs]) u
  have P0b (u : H) : P₀ (b u) = 0 := 
    (compose h01 hbc (k := fun _ => 0) (hS.cases
      (fun s hs => by simp [glue_not_mem (hS.not_mem hs)]) fun s hs => by simp [glue_mem hs]) u).trans
      (by rw [cfc_const_zero]; rfl)
  have P1b (u : H) : P₁ (b u) = b u := compose h10 hbc (hS.cases
    (fun s hs => by simp [glue_not_mem (hS.not_mem hs)]) fun s hs => by simp [glue_mem hs]) u
  have P1a (u : H) : P₁ (a u) = 0 := 
    (compose h10 hac (k := fun _ => 0) (hS.cases
      (fun s hs => by simp [glue_not_mem (hS.not_mem hs)]) fun s hs => by simp [glue_mem hs]) u).trans
      (by rw [cfc_const_zero]; rfl)
  have bP0 (u : H) : b (P₀ u) = 0 := 
    (compose hbc h01 (k := fun _ => 0) (hS.cases
      (fun s hs => by simp [glue_not_mem (hS.not_mem hs)]) fun s hs => by simp [glue_mem hs]) u).trans
      (by rw [cfc_const_zero]; rfl)
  have Cy (u : H) : A u-c • u+T u = a u+b u+T u := by rw [ab]
  have hP0a : IsSelfAdjoint P₀ := sa _ _
  have hP1a : IsSelfAdjoint P₁ := sa _ _
  have y0 : P₀ y = a x+T (P₁ x) := by
    rw [hy, Cy, map_add, map_add, P0a, P0b, ho, add_zero]
  have y1 : P₁ y = b x+T (P₀ x) := by
    rw [hy, Cy, map_add, map_add, P1a, P1b, ho', zero_add]
  constructor
  · -- the opposite component
    have lower : (r+1)^2*‖P₀ x‖^2 ≤ ‖a x‖^2 := by
      rw [norm_cfc_sq hac, norm_copart_sq hS, copart, ← form_cfc_smul _ h01]
      refine form_mono (by fun_prop) (by fun_prop) (hS.cases (fun s hs => ?_) fun s hs => ?_) x
      · simp only [glue_not_mem (hS.not_mem hs), mul_one]
        rw [← sq_abs (s-c)]
        exact pow_le_pow_left₀ (by linarith) (h₀ s hs) 2
      · simp [glue_mem hs]
    have hp : 0 < r+1/2 := by linarith
    have absb (u : H) (hu : F u = u) :
        form (cfc (glue S₁ (fun s => |s-c|) (fun _ => 0)) A) u ≤ (r+1/2)*‖P₁ u‖^2 := by
      have hw := hcg (f := fun s => wt r (|s-c|)) (g := fun _ => 0) (by fun_prop) (by fun_prop)
      have h := form_mono (hcg (f := fun s => |s-c|) (g := fun _ => 0) (by fun_prop)
        (by fun_prop)) (g := fun s => (r+1/2)*glue S₁ (fun _ => 1) (fun _ => 0) s+
          1/2*glue S₁ (fun s => wt r (|s-c|)) (fun _ => 0) s) (by fun_prop)
        (hS.cases (fun s hs => by simp [glue_not_mem (hS.not_mem hs)])
          fun s hs => by simp only [glue_mem hs]; linarith [le_wt (a := |s-c|) hr]) u
      rw [form_cfc_add (by fun_prop) (by fun_prop), form_cfc_smul _ h10, form_cfc_smul _ hw] at h
      have h2 := w₂ u hu
      rw [hP₁, norm_part_sq hS]
      unfold weight at h2
      unfold part
      linarith
    have e3 : 2*(⟪b x, y⟫_ℂ).re ≤ (r+1/2)^2*‖P₁ x‖^2+‖P₁ y‖^2 := by
      have ha := hcg (f := fun s => |s-c|) (g := fun _ => 0) (by fun_prop) (by fun_prop)
      have h := two_nonneg hA (f := fun s => (r+1/2)*glue S₁ (fun s => |s-c|) (fun _ => 0) s)
        (g := fun s => (-1)*glue S₁ (fun s => s-c) (fun _ => 0) s)
        (h := fun s => (r+1/2)⁻¹*glue S₁ (fun s => |s-c|) (fun _ => 0) s)
        (by fun_prop) (by fun_prop) (by fun_prop)
        (hS.cases (fun s hs => by simp [glue_not_mem (hS.not_mem hs)])
          fun s hs => by simp only [glue_mem hs]; positivity)
        (hS.cases (fun s hs => by simp [glue_not_mem (hS.not_mem hs)])
          fun s hs => by simp only [glue_mem hs]; positivity)
        (hS.cases (fun s hs => by simp [glue_not_mem (hS.not_mem hs)]) fun s hs => by
          simp only [glue_mem hs]
          rw [show (r+1/2) * |s-c| * ((r+1/2)⁻¹ * |s-c|) = |s-c|^2 by field_simp, sq_abs]
          linarith [sq_nonneg (s-c)]) x y
      rw [form_cfc_smul _ ha, form_cfc_smul _ ha, cfc_const_mul (-1) _ A hbc] at h
      have h2 : pair ((-1:ℝ) • cfc (glue S₁ (fun s => s-c) (fun _ => 0)) A) x y =
          -(⟪b x, y⟫_ℂ).re := by
        rw [pair, smul_apply, inner_smul_left_eq_smul]
        simp only [real_smul, re_ofReal_mul, neg_one_mul, b]
      rw [h2] at h
      have h3 := mul_le_mul_of_nonneg_left (absb x hx) hp.le
      have h4 := mul_le_mul_of_nonneg_left (absb y hFy) (inv_nonneg.mpr hp.le)
      rw [inv_mul_cancel_left₀ hp.ne'] at h4
      nlinarith
    refine opposite_core (b := b) (y := y) (z := z) hr hv hP0a (sa _ _) (sa _ _) hTa hF hF2
      (norm_copart_sq hS) (norm_split hS) (part_add_copart hS) P0a aP0 bP0 (Cy x) (Cy y) y0 hx hFz
      (bT _) w₁ lower e3 ?_
    calc
      ‖z‖ ≤ (r+1/2)*‖y‖ := hn y hFy
      _ ≤ (r+1/2)*((r+1/2)*‖x‖) := by gcongr; exact hn x hx
      _ = _ := by ring
  · -- the weighted estimate
    have hw := hcg (f := fun s => wt r (|s-c|)) (g := fun _ => 0) (by fun_prop) (by fun_prop)
    let k := glue S₁ (fun s => wt r (|s-c|)) (fun _ => (0:ℝ))
    let e := glue S₁ (fun _ => (1:ℝ)) (fun _ => 0)
    let q := glue S₁ (fun s => s-c) (fun _ => 0)
    have hk : ContinuousOn k (spectrum ℝ A) := hw
    have he : ContinuousOn e (spectrum ℝ A) := h10
    have hq : ContinuousOn q (spectrum ℝ A) := hbc
    have hl : 0 < 2*r+1 := by linarith
    have main := two_nonneg (A := A) (f := fun s => q s^2-(3/4*e s+(3+2*r)/4*k s))
      (g := fun s => (-1)*q s) (h := fun s => e s+(2*r+1)⁻¹*k s) hA
      (by fun_prop) (by fun_prop) (by fun_prop)
      (hS.cases (fun s hs => by simp [k, e, q, glue_not_mem (hS.not_mem hs)]) fun s hs => by
        simp only [k, e, q, glue_mem hs]
        rcases h₁ s hs with hi | ho
        · rw [wt_inside hi]; nlinarith [sq_nonneg (s-c)]
        · have h3 := wt_ge_three hr ho
          have h4 := wt_key hr (h₁ s hs)
          have : (3/4+(3+2*r)/4*wt r (|s-c|))*(2*r+1+wt r (|s-c|)) ≤
              (s-c)^2*(2*r+1+wt r (|s-c|)) := by nlinarith [sq_nonneg (s-c)]
          linarith [le_of_mul_le_mul_right this (by linarith)])
      (hS.cases (fun s hs => by simp [k, e, glue_not_mem (hS.not_mem hs)]) fun s hs => by
        simp only [k, e, glue_mem hs]
        have := wt_ge (a := |s-c|) hr
        have h2 : (2*r+1)⁻¹*(-1) ≤ (2*r+1)⁻¹*wt r (|s-c|) := by gcongr
        have h3 : (2*r+1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        linarith)
      (hS.cases (fun s hs => by simp [k, e, q, glue_not_mem (hS.not_mem hs)]) fun s hs => by
        simp only [k, e, q, glue_mem hs]
        have := wt_key hr (h₁ s hs)
        have e : ((s-c)^2-(3/4*1+(3+2*r)/4*wt r (|s-c|)))*(1+(2*r+1)⁻¹*wt r (|s-c|))-
            ((-1)*(s-c))^2 = (wt r (|s-c|)*(s-c)^2-
              (3/4+(3+2*r)/4*wt r (|s-c|))*(2*r+1+wt r (|s-c|)))/(2*r+1) := by
          field_simp; ring
        have : 0 ≤ (wt r (|s-c|)*(s-c)^2-
              (3/4+(3+2*r)/4*wt r (|s-c|))*(2*r+1+wt r (|s-c|)))/(2*r+1) :=
          div_nonneg (by linarith) hl.le
        linarith) x y
    have e1 : form (cfc (fun s => q s^2-(3/4*e s+(3+2*r)/4*k s)) A) x =
        ‖b x‖^2-(3/4*‖P₁ x‖^2+(3+2*r)/4*form (weight A S₁ c r 0) x) := by
      rw [cfc_sub (fun s => q s^2) (fun s => 3/4*e s+(3+2*r)/4*k s) A, form_sub,
        ← norm_cfc_sq hq, form_cfc_add (by fun_prop) (by fun_prop), form_cfc_smul _ he,
        form_cfc_smul _ hk, hP₁, norm_part_sq hS]
      rfl
    have e2 : pair (cfc (fun s => (-1)*q s) A) x y = -(⟪b x, P₁ y⟫_ℂ).re := by
      rw [cfc_const_mul (-1) q A hq, ← sa_inner hP1a, P1b]
      rw [pair, smul_apply, inner_smul_left_eq_smul]
      simp only [real_smul, re_ofReal_mul, neg_one_mul, b, q]
    have e3 : form (cfc (fun s => e s+(2*r+1)⁻¹*k s) A) y =
        ‖P₁ y‖^2+(2*r+1)⁻¹*form (weight A S₁ c r 0) y := by
      rw [form_cfc_add he (by fun_prop), form_cfc_smul _ hk, hP₁, norm_part_sq hS]
      rfl
    rw [e1, e2, e3] at main
    have e4 : ‖b x-P₁ y‖ = ‖T (P₀ x)‖ := by
      rw [y1, show b x-(b x+T (P₀ x)) = -T (P₀ x) by abel, norm_neg]
    have e5 := norm_sub_sq' (b x) (P₁ y)
    have e7 : (2*r+1)⁻¹*form (weight A S₁ c r 0) y ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) wy
    rw [e4] at e5
    have e8 := bT (P₀ x)
    have e9 := w₁ x hx
    have e10 : v^2*‖P₀ x‖^2 ≤ v^2*(1/2*‖x‖^2) := by gcongr
    linarith

end KMM
