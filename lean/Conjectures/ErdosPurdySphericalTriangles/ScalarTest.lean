import Conjectures.ErdosPurdySphericalTriangles.Differential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The scalar test and the example with opposite signs

Sections 4.1 and 4.2. The test (7) is a four by four determinant. It vanishes whenever the
differential of the relative matrix fails to be injective or condition (5) holds, and it is not
zero somewhere in the example of two coincident first sites with opposite signs.
-/

namespace ErdosPurdySphericalTriangles

open Real

/-- The binary quadratic form with coefficients `a, b, c`. -/
def quad (a b c : ℝ) (u : ℝ × ℝ) : ℝ := a * u.1 ^ 2 + b * (u.1 * u.2) + c * u.2 ^ 2

/-- The matrix of (7), from pairs of binary linear forms to binary cubics, for the quadratics with
coefficients `a, b, c` and `a', b', c'`. Row `i` holds the coefficients of the image of the `i`th
basis vector. -/
def testMatrix (a b c a' b' c' : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![a, b, c, 0; 0, a, b, c; a', b', c', 0; 0, a', b', c']

/-- A common nonzero real zero makes the test vanish. -/
theorem test_eq_zero {a b c a' b' c' : ℝ} {u : ℝ × ℝ} (hu : u ≠ 0) (h : quad a b c u = 0)
    (h' : quad a' b' c' u = 0) : (testMatrix a b c a' b' c').det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨![u.1 ^ 3, u.1 ^ 2 * u.2, u.1 * u.2 ^ 2, u.2 ^ 3], ?_, ?_⟩
  · intro h0
    have h1 : u.1 ^ 3 = 0 := congrFun h0 0
    have h2 : u.2 ^ 3 = 0 := congrFun h0 3
    exact hu (Prod.ext (pow_eq_zero_iff (by norm_num) |>.mp h1)
      (pow_eq_zero_iff (by norm_num) |>.mp h2))
  · unfold quad at h h'
    ext i
    fin_cases i <;> simp [testMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · linear_combination u.1 * h
    · linear_combination u.2 * h
    · linear_combination u.1 * h'
    · linear_combination u.2 * h'

/-- If the second quadratic vanishes identically, so does the test. -/
theorem test_zero_right (a b c : ℝ) : (testMatrix a b c 0 0 0).det = 0 := by
  apply Matrix.det_eq_zero_of_row_eq_zero 2
  intro j; fin_cases j <;> rfl

/-- The value of the test when the second quadratic is a multiple of a square. -/
theorem test_square (a b c e : ℝ) : (testMatrix a b c e 0 0).det = e ^ 2 * c ^ 2 := by
  simp [testMatrix, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- The determinant with columns `p, q, r`. -/
def colDet (p q r : Fin 3 → ℝ) : ℝ := (Matrix.of ![p, q, r]).det

theorem colDet_eq (p q r : Fin 3 → ℝ) : colDet p q r = p 0 * (q 1 * r 2 - q 2 * r 1)
    - p 1 * (q 0 * r 2 - q 2 * r 0) + p 2 * (q 0 * r 1 - q 1 * r 0) := by
  rw [colDet, Matrix.det_fin_three]; simp; ring

/-- Condition (5) makes the second quadratic of the test vanish in the direction `u`. Here `P` is
a linear projection of the matrix space, `L₁, L₂` are the partial derivatives and `Q` is the
second derivative in the direction `u, u`. -/
theorem second_quadratic_zero {V : Type*} [AddCommGroup V] [Module ℝ V] (P : V →ₗ[ℝ] Fin 3 → ℝ)
    {L₁ L₂ Q : V} (h : ∃ v : ℝ × ℝ, Q = v.1 • L₁ + v.2 • L₂) : colDet (P L₁) (P L₂) (P Q) = 0 := by
  obtain ⟨v, rfl⟩ := h
  rw [colDet_eq]
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- If the first derivative is not injective, the second quadratic vanishes identically. -/
theorem second_quadratic_zero' {V : Type*} [AddCommGroup V] [Module ℝ V] (P : V →ₗ[ℝ] Fin 3 → ℝ)
    {L₁ L₂ : V} {v : ℝ × ℝ} (hv : v ≠ 0) (h : v.1 • L₁ + v.2 • L₂ = 0) (Q : V) :
    colDet (P L₁) (P L₂) (P Q) = 0 := by
  have h1 : ∀ i, v.1 * P L₁ i + v.2 * P L₂ i = 0 := by
    intro i
    have := congrFun (congrArg P h) i
    simpa using this
  have e1 : v.1 * colDet (P L₁) (P L₂) (P Q) = 0 := by
    rw [colDet_eq]
    linear_combination (P L₂ 1 * P Q 2 - P L₂ 2 * P Q 1) * h1 0
      - (P L₂ 0 * P Q 2 - P L₂ 2 * P Q 0) * h1 1 + (P L₂ 0 * P Q 1 - P L₂ 1 * P Q 0) * h1 2
  have e2 : v.2 * colDet (P L₁) (P L₂) (P Q) = 0 := by
    rw [colDet_eq]
    linear_combination (-(P L₁ 1 * P Q 2 - P L₁ 2 * P Q 1)) * h1 0
      + (P L₁ 0 * P Q 2 - P L₁ 2 * P Q 0) * h1 1 - (P L₁ 0 * P Q 1 - P L₁ 1 * P Q 0) * h1 2
  by_contra hc
  exact hv (Prod.ext ((mul_eq_zero.mp e1).resolve_right hc) ((mul_eq_zero.mp e2).resolve_right hc))

/-! ### The example with opposite signs -/

/-- The plane rotation through `φ`. -/
noncomputable def rot (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![cos φ, -sin φ; sin φ, cos φ]

/-- The positive entry `η = √(w(2-w))`. -/
noncomputable def etaPos (w : ℝ) : ℝ := √(w * (2 - w))

/-- The first invariant coordinate. -/
noncomputable def fOne (μ w : ℝ) : ℝ := 2 * w ^ 2 / μ - 1

/-- The second invariant coordinate. -/
noncomputable def fTwo (μ w : ℝ) : ℝ := -(w * (2 * w ^ 2 - 2 * w - μ)) / (μ * etaPos w)

/-- The radius of the rotating part. -/
noncomputable def rhoOf (μ w : ℝ) : ℝ := w * (2 * w - μ) / (μ * etaPos w)

/-- The relative matrix of the example, `L = N₋⁻¹ N₊` in a fixed frame at the first site. The matrix
`N₋` is the adjugate of `N₊`, and the product is `R_φ (N²/μ) R_{-φ}`. -/
theorem example_matrix {μ w : ℝ} (hμ : μ ≠ 0) (hw : 0 < w * (2 - w)) (φ : ℝ) :
    nMatrix μ w (-etaPos w) * nMatrix μ w (etaPos w) = μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    rot φ * (μ⁻¹ • (nMatrix μ w (etaPos w) * nMatrix μ w (etaPos w))) * rot (-φ) =
      !![fOne μ w + rhoOf μ w * sin (2 * φ), -fTwo μ w - rhoOf μ w * cos (2 * φ);
        fTwo μ w - rhoOf μ w * cos (2 * φ), fOne μ w - rhoOf μ w * sin (2 * φ)] := by
  have h0 : 0 < etaPos w := Real.sqrt_pos.mpr hw
  have h2 : etaPos w ^ 2 = w * (2 - w) := Real.sq_sqrt hw.le
  have hη := h0.ne'
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [nMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp <;> ring
  · set η := etaPos w with hηd
    have hN : μ⁻¹ • (nMatrix μ w η * nMatrix μ w η) =
        !![fOne μ w, -fTwo μ w - rhoOf μ w; fTwo μ w - rhoOf μ w, fOne μ w] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [nMatrix, fOne, fTwo, rhoOf, ← hηd] <;>
        field_simp <;> try rw [h2]
      all_goals ring
    rw [hN]
    have hs := sin_sq_add_cos_sq φ
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rot, Matrix.mul_apply, Fin.sum_univ_two, sin_two_mul, cos_two_mul]
    · linear_combination fOne μ w * hs
    · linear_combination (-fTwo μ w + rhoOf μ w) * hs
    · linear_combination (fTwo μ w + rhoOf μ w) * hs
    · linear_combination fOne μ w * hs

/-- The derivative in `φ` of the example matrix has vanishing invariant coordinates and
determinant `-4ρ²`. -/
theorem example_phi (μ w φ : ℝ) : ∃ D : Matrix (Fin 2) (Fin 2) ℝ,
    (∀ i j, HasDerivAt (fun t => (!![fOne μ w + rhoOf μ w * sin (2 * t),
        -fTwo μ w - rhoOf μ w * cos (2 * t); fTwo μ w - rhoOf μ w * cos (2 * t),
        fOne μ w - rhoOf μ w * sin (2 * t)] : Matrix (Fin 2) (Fin 2) ℝ) i j) (D i j) φ) ∧
      D 0 0 + D 1 1 = 0 ∧ D 1 0 - D 0 1 = 0 ∧ D.det = -4 * rhoOf μ w ^ 2 := by
  have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 φ := by simpa using (hasDerivAt_id φ).const_mul 2
  have hs := (h2.sin).const_mul (rhoOf μ w)
  have hc := (h2.cos).const_mul (rhoOf μ w)
  refine ⟨!![rhoOf μ w * (cos (2 * φ) * 2), -(rhoOf μ w * (-sin (2 * φ) * 2));
    -(rhoOf μ w * (-sin (2 * φ) * 2)), -(rhoOf μ w * (cos (2 * φ) * 2))], ?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j
    · exact hs.const_add _
    · exact hc.const_sub _
    · exact hc.const_sub _
    · exact hs.const_sub _
  · simp
  · simp
  · rw [Matrix.det_fin_two_of]
    linear_combination (-4 * rhoOf μ w ^ 2) * sin_sq_add_cos_sq (2 * φ)

theorem rho_pos {μ w : ℝ} (hμ : 0 < μ) (h1 : μ / 2 < w) (h2 : w < 2) : 0 < rhoOf μ w := by
  have hw : 0 < w := by linarith
  have h : 0 < etaPos w := Real.sqrt_pos.mpr (mul_pos hw (by linarith))
  have h3 : 0 < 2 * w - μ := by linarith
  unfold rhoOf; positivity

theorem fTwo_contDiffAt {μ w : ℝ} (hμ : μ ≠ 0) (hw : 0 < w * (2 - w)) :
    ContDiffAt ℝ 2 (fTwo μ) w := by
  have h : ContDiffAt ℝ 2 etaPos w := by
    refine ContDiffAt.sqrt ?_ hw.ne'
    fun_prop
  refine ContDiffAt.div (by fun_prop) (contDiffAt_const.mul h) ?_
  exact mul_ne_zero hμ (Real.sqrt_pos.mpr hw).ne'

/-- The velocity and acceleration of the invariant curve `(f₁, f₂)` are independent somewhere on
`μ/2 < w < 2`. -/
theorem exists_curved {μ : ℝ} (hμ : 0 < μ) (hμ4 : μ < 4) : ∃ w, μ / 2 < w ∧ w < 2 ∧
    deriv (fOne μ) w * deriv (deriv (fTwo μ)) w - deriv (fTwo μ) w * deriv (deriv (fOne μ)) w
      ≠ 0 := by
  by_contra hc
  push Not at hc
  have d1 : deriv (fOne μ) = fun w => 4 * w / μ := by
    funext w
    have h := (((hasDerivAt_pow 2 w).const_mul 2).div_const μ).sub_const 1
    have e : 2 * (((2 : ℕ) : ℝ) * w ^ (2 - 1)) / μ = 4 * w / μ := by norm_num; ring
    rw [e] at h; exact h.deriv
  have d2 : deriv (deriv (fOne μ)) = fun _ => 4 / μ := by
    rw [d1]; funext w
    have h := ((hasDerivAt_id w).const_mul 4).div_const μ
    simp only [mul_one] at h; exact h.deriv
  set I := Set.Ioo (μ / 2) 2 with hI
  have hIo : IsOpen I := isOpen_Ioo
  have hIp : IsPreconnected I := isPreconnected_Ioo
  have hpos : ∀ w ∈ I, 0 < w * (2 - w) := fun w hw =>
    mul_pos (by linarith [hw.1]) (by linarith [hw.2])
  have hsm : ∀ w ∈ I, ContDiffAt ℝ 2 (fTwo μ) w := fun w hw => fTwo_contDiffAt hμ.ne' (hpos w hw)
  have hdd : ∀ w ∈ I, DifferentiableAt ℝ (deriv (fTwo μ)) w := by
    intro w hw
    have h : ContDiffAt ℝ 1 (fun v => fderiv ℝ (fTwo μ) v 1) w :=
      ((hsm w hw).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    exact h.differentiableAt (by norm_num)
  have hmid : (μ / 2 + 2) / 2 ∈ I := ⟨by linarith, by linarith⟩
  set w0 := (μ / 2 + 2) / 2
  -- the quotient `f₂'/w` is constant
  have hq : ∀ w ∈ I, deriv (fTwo μ) w / w = deriv (fTwo μ) w0 / w0 := by
    intro w hw
    have hne : ∀ v ∈ I, v ≠ 0 := fun v hv => by have := hv.1; intro h; rw [h] at this; linarith
    have hh : ∀ v ∈ I, HasDerivAt (fun v => deriv (fTwo μ) v / v) 0 v := by
      intro v hv
      have h := (hdd v hv).hasDerivAt.div (hasDerivAt_id v) (hne v hv)
      have e := hc v hv.1 hv.2
      rw [d2, d1] at e
      have : deriv (deriv (fTwo μ)) v * v - deriv (fTwo μ) v * 1 = 0 := by
        field_simp at e; linarith
      simp only [id] at h
      rw [this, zero_div] at h
      exact h
    exact hIo.is_const_of_deriv_eq_zero hIp
      (fun v hv => (hh v hv).differentiableAt.differentiableWithinAt)
      (fun v hv => (hh v hv).deriv) hw hmid
  set κ := deriv (fTwo μ) w0 / w0
  -- hence `f₂` is affine in `w²`
  have hg : ∀ w ∈ I, fTwo μ w - κ * w ^ 2 / 2 = fTwo μ w0 - κ * w0 ^ 2 / 2 := by
    intro w hw
    have hh : ∀ v ∈ I, HasDerivAt (fun v => fTwo μ v - κ * v ^ 2 / 2) 0 v := by
      intro v hv
      have hv0 : v ≠ 0 := by have := hv.1; intro h; rw [h] at this; linarith
      have h := ((hsm v hv).differentiableAt (by norm_num)).hasDerivAt.sub
        (((hasDerivAt_pow 2 v).const_mul κ).div_const 2)
      have e : deriv (fTwo μ) v - κ * (((2 : ℕ) : ℝ) * v ^ (2 - 1)) / 2 = 0 := by
        have := hq v hv
        rw [div_eq_iff hv0] at this
        rw [this]; norm_num; ring
      rw [e] at h; exact h
    exact hIo.is_const_of_deriv_eq_zero hIp
      (fun v hv => (hh v hv).differentiableAt.differentiableWithinAt)
      (fun v hv => (hh v hv).deriv) hw hmid
  set A := fTwo μ w0 - κ * w0 ^ 2 / 2
  -- compare the limits at `w = 2`
  have heq : ∀ w ∈ I, (A + κ * w ^ 2 / 2) * (μ * etaPos w) = -(w * (2 * w ^ 2 - 2 * w - μ)) := by
    intro w hw
    have h1 := hg w hw
    have h2 : μ * etaPos w ≠ 0 := mul_ne_zero hμ.ne' (Real.sqrt_pos.mpr (hpos w hw)).ne'
    have h3 : A + κ * w ^ 2 / 2 = fTwo μ w := by linarith
    rw [h3, fTwo, div_mul_cancel₀ _ h2]
  have hcl : (2 : ℝ) ∈ closure I := by
    rw [hI, closure_Ioo (by linarith)]; exact ⟨by linarith, le_rfl⟩
  have hcont1 : Continuous fun w => (A + κ * w ^ 2 / 2) * (μ * etaPos w) := by
    unfold etaPos; fun_prop
  have hcont2 : Continuous fun w => -(w * (2 * w ^ 2 - 2 * w - μ)) := by fun_prop
  have h2 := Set.EqOn.closure (s := I) heq hcont1 hcont2 hcl
  have h3 : etaPos 2 = 0 := by simp [etaPos]
  dsimp only at h2
  rw [h3] at h2
  linarith

/-- The nonvanishing example of Section 4.2. In the coordinates `(w, φ)` let `f'` and `f''` be the
derivatives of the invariant pair. The differential in `φ` has determinant `-4ρ²` and vanishing
invariant coordinates, and its third coordinate `t` is not zero. Then the test (7) is not zero, for
all values `a, b` and `s₁, s₂, s₃, s₄` of the remaining entries. -/
theorem example_test {μ : ℝ} (hμ : 0 < μ) (hμ4 : μ < 4) : ∃ w, μ / 2 < w ∧ w < 2 ∧
    ∀ a b t s₁ s₂ s₃ s₄ : ℝ, t ≠ 0 → ∃ e : ℝ,
      (∀ u : ℝ × ℝ, colDet ![deriv (fOne μ) w, deriv (fTwo μ) w, s₁] ![0, 0, t]
        ![deriv (deriv (fOne μ)) w * u.1 ^ 2, deriv (deriv (fTwo μ)) w * u.1 ^ 2,
          s₂ * u.1 ^ 2 + s₃ * (u.1 * u.2) + s₄ * u.2 ^ 2] = quad e 0 0 u) ∧
      (testMatrix a b (-4 * rhoOf μ w ^ 2) e 0 0).det ≠ 0 := by
  obtain ⟨w, h1, h2, h3⟩ := exists_curved hμ hμ4
  refine ⟨w, h1, h2, fun a b t s₁ s₂ s₃ s₄ ht => ⟨-t * (deriv (fOne μ) w *
    deriv (deriv (fTwo μ)) w - deriv (fTwo μ) w * deriv (deriv (fOne μ)) w), ?_, ?_⟩⟩
  · intro u
    rw [colDet_eq, quad]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · rw [test_square]
    have := (rho_pos hμ h1 h2).ne'
    exact mul_ne_zero (pow_ne_zero 2 (mul_ne_zero (neg_ne_zero.mpr ht) h3))
      (pow_ne_zero 2 (mul_ne_zero (by norm_num) (pow_ne_zero 2 this)))

end ErdosPurdySphericalTriangles
