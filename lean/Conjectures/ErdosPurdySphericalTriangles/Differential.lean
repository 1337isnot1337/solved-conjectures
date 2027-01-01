import Conjectures.ErdosPurdySphericalTriangles.Completion
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The differential of the completion

Formulas (3) and (4) of Section 2. The first is stated for the velocities of curves of labelled
triangles, the second through the derivatives in `θ` and the inverse matrix.
-/

namespace ErdosPurdySphericalTriangles

/-- The derivative of a dot product of two differentiable curves, coordinatewise. -/
theorem hasDerivAt_dot {f g : ℝ → Site} {f' g' : Site} {t : ℝ}
    (hf : ∀ i, HasDerivAt (fun s => f s i) (f' i) t)
    (hg : ∀ i, HasDerivAt (fun s => g s i) (g' i) t) :
    HasDerivAt (fun s => dot (f s) (g s)) (dot f' (g t) + dot (f t) g') t := by
  have h := (((hf 0).mul (hg 0)).add ((hf 1).mul (hg 1))).add ((hf 2).mul (hg 2))
  have e : f' 0 * g t 0 + f t 0 * g' 0 + (f' 1 * g t 1 + f t 1 * g' 1)
      + (f' 2 * g t 2 + f t 2 * g' 2) = dot f' (g t) + dot (f t) g' := by unfold dot; ring
  rw [← e]
  exact h

/-- The velocities of a curve of labelled triangles satisfy the differentiated conditions (1). -/
theorem tri_velocity {k l : ℝ} {x y z : ℝ → Site} {x' y' z' : Site}
    (h : ∀ t, Tri k l (x t) (y t) (z t))
    (hx : ∀ i, HasDerivAt (fun s => x s i) (x' i) 0)
    (hy : ∀ i, HasDerivAt (fun s => y s i) (y' i) 0)
    (hz : ∀ i, HasDerivAt (fun s => z s i) (z' i) 0) :
    dot (x 0) x' = 0 ∧ dot (y 0) y' = 0 ∧ dot (z 0) z' = 0 ∧
    dot x' (z 0) + dot (x 0) z' = k * (dot x' (y 0) + dot (x 0) y') ∧
    dot y' (z 0) + dot (y 0) z' = l * (dot x' (y 0) + dot (x 0) y') := by
  have sph : ∀ (f : ℝ → Site) (f' : Site), (∀ t, OnSphere (f t)) →
      (∀ i, HasDerivAt (fun s => f s i) (f' i) 0) → dot (f 0) f' = 0 := by
    intro f f' hf hd
    have h1 := hasDerivAt_dot hd hd
    have h2 : (fun s => dot (f s) (f s)) = fun _ => 1 := funext hf
    rw [h2] at h1
    have h3 := h1.unique (hasDerivAt_const 0 1)
    rw [dot_comm f' (f 0)] at h3
    linarith
  have hxy := hasDerivAt_dot hx hy
  refine ⟨sph x x' (fun t => (h t).hx) hx, sph y y' (fun t => (h t).hy) hy,
    sph z z' (fun t => (h t).hz) hz, ?_, ?_⟩
  · have h1 := hasDerivAt_dot hx hz
    have h2 : (fun s => dot (x s) (z s)) = fun s => 1 - k * (1 - dot (x s) (y s)) :=
      funext fun t => (h t).xz
    rw [h2] at h1
    have h3 := ((hxy.const_sub 1).const_mul k).const_sub 1
    have := h1.unique h3
    linarith
  · have h1 := hasDerivAt_dot hy hz
    have h2 : (fun s => dot (y s) (z s)) = fun s => 1 - l * (1 - dot (x s) (y s)) :=
      funext fun t => (h t).yz
    rw [h2] at h1
    have h3 := ((hxy.const_sub 1).const_mul l).const_sub 1
    have := h1.unique h3
    linarith

/-- The linear algebra behind (3). Let `U` be the velocity of the output `z` both when `x` moves
with velocity `a` and `y` is fixed, and when `y` moves with velocity `V` and `x` is fixed. Then
`U - kV = λ a`. -/
theorem output_velocity {k l : ℝ} (hk : 0 < k) {x y z a V U : Site}
    (hdet : det3 x y z ≠ 0) (ha : dot x a = 0) (hV : dot y V = 0) (hU : dot z U = 0)
    (e1 : dot a z + dot x U = k * dot a y) (e2 : dot y U = l * dot a y)
    (e3 : dot x U = k * dot x V) (e4 : dot V z + dot y U = l * dot x V) :
    U - k • V = l • a := by
  have hzV : dot z V = -(l / k) * dot a z := by
    have : dot x V = dot a y - dot a z / k := by field_simp; linarith
    rw [dot_comm z V]
    have : dot V z = l * dot x V - l * dot a y := by linarith
    rw [this, ‹dot x V = _›]; ring
  have g1 : dot x (U - k • V) = dot x (l • a) := by
    rw [dot_sub, dot_smul, dot_smul, ha]; linarith
  have g2 : dot y (U - k • V) = dot y (l • a) := by
    rw [dot_sub, dot_smul, dot_smul, hV, dot_comm y a]; linarith
  have g3 : dot z (U - k • V) = dot z (l • a) := by
    rw [dot_sub, dot_smul, dot_smul, hU, hzV, dot_comm z a]; field_simp; ring
  have hG : dot x x * dot y y - dot x y ^ 2 ≠ 0 := by
    intro h0
    have hc : cross x y = 0 := dot_self_eq_zero (by rw [cross_sq, h0])
    exact hdet (by rw [← dot_cross, hc]; simp [dot])
  refine eq_of_dots hG g1 g2 ?_
  have key : ∀ v : Site, det3 x y z * det3 x y v = dot x v * dot (cross y z) (cross x y)
      + dot y v * dot (cross z x) (cross x y) + dot z v * dot (cross x y) (cross x y) := by
    intro v; simp only [dot, det3, cross_0, cross_1, cross_2]; ring
  apply mul_left_cancel₀ hdet
  rw [key, key, g1, g2, g3]

/-- Formula (3). For a strict triangle let the curve `(x(t), y₀, z(t))` move the first site with
velocity `a`, and let `(x₀, y(t), ζ(t))` move the second site with velocity `V`, with the same
output velocity `U`. Then the derivative of `W = z - ky - (1-k)x` along the second curve is `λ a`.
With `q = -W/d` this is `D_y q [V] = -(λ/d) a`, that is, `H_G = -(λ/d) (D_y q)⁻¹`. -/
theorem formula_three {k l : ℝ} (hk : 0 < k) {x y z ζ : ℝ → Site} {a V U : Site}
    (h1 : ∀ t, Tri k l (x t) (y 0) (z t)) (h2 : ∀ t, Tri k l (x 0) (y t) (ζ t))
    (hz : z 0 = ζ 0) (hdet : det3 (x 0) (y 0) (z 0) ≠ 0)
    (hx : ∀ i, HasDerivAt (fun s => x s i) (a i) 0)
    (hy : ∀ i, HasDerivAt (fun s => y s i) (V i) 0)
    (hz1 : ∀ i, HasDerivAt (fun s => z s i) (U i) 0)
    (hz2 : ∀ i, HasDerivAt (fun s => ζ s i) (U i) 0) :
    ∀ i, HasDerivAt (fun s => wvec k (x 0) (y s) (ζ s) i) ((l • a) i) 0 := by
  have z1 : ∀ v : Site, dot v (0 : Site) = 0 := by intro v; simp [dot]
  have z2 : ∀ v : Site, dot (0 : Site) v = 0 := by intro v; simp [dot]
  obtain ⟨p1, -, p2, p3, p4⟩ := tri_velocity (x' := a) (y' := 0) (z' := U) (y := fun _ => y 0)
    h1 hx (fun i => by simpa using hasDerivAt_const (0 : ℝ) (y 0 i)) hz1
  obtain ⟨-, q1, -, q3, q4⟩ := tri_velocity (x' := 0) (y' := V) (z' := U) (x := fun _ => x 0)
    h2 (fun i => by simpa using hasDerivAt_const (0 : ℝ) (x 0 i)) hy hz2
  simp only [z1, z2, zero_add, add_zero] at p3 p4 q3 q4
  rw [← hz] at q4
  have := output_velocity hk hdet p1 q1 p2 p3 p4 q3 q4
  intro i
  rw [← this]
  have h := ((hz2 i).sub ((hy i).const_mul k)).sub (hasDerivAt_const (0 : ℝ) ((1 - k) * x 0 i))
  simp only [sub_zero] at h
  exact h

/-- The function `w = μ/(1 + cos θ)` of the angle `θ` between `x` and `y`. -/
noncomputable def wOf (μ θ : ℝ) : ℝ := μ / (1 + Real.cos θ)

/-- The signed function `η = σ √(w(2 - w))`. In the meridian frame at `x` the tangent-plane
coordinate `-W/d` is `sin θ (-w, η)/μ`. -/
noncomputable def etaOf (σ μ θ : ℝ) : ℝ := σ * √(wOf μ θ * (2 - wOf μ θ))

/-- The derivatives `(r w)' = w` and `(r η)' = -c` with `c = (w² - μ)/η`, where `r = sin θ`.
These give the first column of (4). -/
theorem meridian_derivatives {σ μ θ : ℝ} (hσ : σ ^ 2 = 1) (hθ : 0 < 1 + Real.cos θ)
    (hw : 0 < wOf μ θ * (2 - wOf μ θ)) :
    HasDerivAt (fun t => Real.sin t * wOf μ t) (wOf μ θ) θ ∧
    HasDerivAt (fun t => Real.sin t * etaOf σ μ t)
      (-((wOf μ θ ^ 2 - μ) / etaOf σ μ θ)) θ := by
  have hw' : HasDerivAt (wOf μ) (Real.sin θ * wOf μ θ / (1 + Real.cos θ)) θ := by
    have h := (((Real.hasDerivAt_cos θ).const_add 1).inv hθ.ne').const_mul μ
    have e : μ * (-(-Real.sin θ) / (1 + Real.cos θ) ^ 2) =
        Real.sin θ * wOf μ θ / (1 + Real.cos θ) := by unfold wOf; field_simp
    rw [← e]; exact h
  have hμ : wOf μ θ * (1 + Real.cos θ) = μ := by unfold wOf; field_simp
  have hs : Real.sin θ ^ 2 = (1 - Real.cos θ) * (1 + Real.cos θ) := by
    rw [Real.sin_sq]; ring
  constructor
  · have h := (Real.hasDerivAt_sin θ).mul hw'
    have e : Real.cos θ * wOf μ θ + Real.sin θ * (Real.sin θ * wOf μ θ / (1 + Real.cos θ)) =
        wOf μ θ := by
      have : Real.sin θ * (Real.sin θ * wOf μ θ / (1 + Real.cos θ)) =
          (1 - Real.cos θ) * wOf μ θ := by
        rw [← mul_div_assoc, ← mul_assoc, ← pow_two, hs]; field_simp
      rw [this]; ring
    rw [e] at h; exact h
  · set w := wOf μ θ with hwdef
    set ρ := √(w * (2 - w)) with hρ
    have hρ0 : 0 < ρ := Real.sqrt_pos.mpr hw
    have hρ2 : ρ ^ 2 = w * (2 - w) := Real.sq_sqrt hw.le
    have hσ0 : σ ≠ 0 := by rintro rfl; norm_num at hσ
    have h1 := ((hw'.mul (hw'.const_sub 2)).sqrt hw.ne').const_mul σ
    have h2 := (Real.hasDerivAt_sin θ).mul h1
    have alg : ∀ C S v R m : ℝ, 1 + C ≠ 0 → S ^ 2 = 1 - C ^ 2 → R ≠ 0 → R ^ 2 = v * (2 - v) →
        v * (1 + C) = m → C * (σ * R) + S * (σ * ((S * v / (1 + C) * (2 - v)
          + v * -(S * v / (1 + C))) / (2 * R))) = -((v ^ 2 - m) / (σ * R)) := by
      intro C S v R m hC hS hR hR2 hm
      have e1 : S * (σ * ((S * v / (1 + C) * (2 - v) + v * -(S * v / (1 + C))) / (2 * R))) =
          σ * (1 - C) * v * (1 - v) / R := by
        have : S * (σ * ((S * v / (1 + C) * (2 - v) + v * -(S * v / (1 + C))) / (2 * R))) =
          σ * S ^ 2 * v * (1 - v) / ((1 + C) * R) := by field_simp; ring
        rw [this, hS]; field_simp; ring
      rw [e1, ← hm]
      field_simp
      rw [hσ, hR2]; ring
    exact h2.congr_deriv (alg _ _ _ _ _ hθ.ne' (Real.sin_sq θ) hρ0.ne' hρ2 hμ)

/-- The matrix `H = N_σ(h)` of (4). -/
noncomputable def nMatrix (μ w η : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-w, η; (w ^ 2 - μ) / η, -w]

/-- The matrix stated in (4) for `D_y q` in the two meridian frames. Its first column is given by
`meridian_derivatives`. -/
noncomputable def dqMatrix (μ w η : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  μ⁻¹ • !![-w, -η; -((w ^ 2 - μ) / η), -w]

/-- The two matrices in (4) are inverse to each other and `det H = μ`. -/
theorem formula_four {μ w η : ℝ} (hμ : μ ≠ 0) (hη : η ≠ 0) :
    nMatrix μ w η * dqMatrix μ w η = 1 ∧ dqMatrix μ w η * nMatrix μ w η = 1 ∧
      (nMatrix μ w η).det = μ := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [nMatrix, dqMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [nMatrix, dqMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp <;> ring
  · rw [nMatrix, Matrix.det_fin_two_of]; field_simp; ring

end ErdosPurdySphericalTriangles
