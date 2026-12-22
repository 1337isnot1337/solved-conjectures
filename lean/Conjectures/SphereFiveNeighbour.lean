import Conjectures.SphereFiveQuat
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The two neighbours on a nearby circle, away from the tangent distance

Circles are written with a half-angle. A point of the circle around a nearby centre has two
neighbours on the given circle. They lie at `mid + wid` and `mid - wid`.
-/

open Set Topology Filter
open scoped Quaternion

namespace SphereFive

/-- The unit complex number with angle `x`. -/
noncomputable def R (x : ℝ) : ℂ := ⟨Real.cos x, Real.sin x⟩

theorem R_eq (x : ℝ) : R x = Complex.exp (x*Complex.I) := by
  rw [Complex.exp_mul_I]; apply Complex.ext <;> simp [R, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem R_ne (x : ℝ) : R x ≠ 0 := by rw [R_eq]; exact Complex.exp_ne_zero _

theorem R_add (x y : ℝ) : R (x+y) = R x*R y := by
  rw [R_eq, R_eq, R_eq, ← Complex.exp_add]; congr 1; push_cast; ring

/-- First complex part of the step between two circles. -/
noncomputable def Z₁ (m e y : ℝ) : ℂ :=
  ((1+m^2 : ℝ)-(e*(1-m^2) : ℝ)*Complex.I)*R y+(2*e*m^2 : ℝ)*Complex.I*R (-y)

/-- Second complex part of the step between two circles. -/
noncomputable def Z₂ (m e y : ℝ) : ℂ :=
  (m:ℝ)*((1+m^2 : ℝ)-(e*(1-m^2) : ℝ)*Complex.I)*R y-(2*e*m : ℝ)*Complex.I*R (-y)

theorem forb_R_expand (m e y φ : ℝ) :
    N₂ (star (B m*R φ*B m)*(K (-e)*B m*R y*B m))-m^2*N₁ (star (B m*R φ*B m)*(K (-e)*B m*R y*B m))
      = (1+m^2)*((1-m^2)*Complex.normSq (Z₂ m e y)*(Real.cos φ^2+Real.sin φ^2)
        -2*m*(R (-φ)^2*(Z₁ m e y*Z₂ m e y)).re) := by
  simp [N₁, N₂, B, K, R, Z₁, Z₂, Complex.normSq_apply, sq]
  ring

theorem forb_R (m e y φ : ℝ) : Forb m (B m*R φ*B m) (K (-e)*B m*R y*B m) ↔
    (1-m^2)*Complex.normSq (Z₂ m e y) = 2*m*(R (-φ)^2*(Z₁ m e y*Z₂ m e y)).re := by
  have h := forb_R_expand m e y φ
  rw [Real.cos_sq_add_sin_sq, mul_one] at h
  have p : (1:ℝ)+m^2 ≠ 0 := by positivity
  unfold Forb
  constructor
  · intro H
    rw [H, sub_self, eq_comm] at h
    linarith [(mul_eq_zero.mp h).resolve_left p]
  · intro H
    rw [H, sub_self, mul_zero] at h; linarith

/-- The direction of the point as seen from the given centre, measured from `y`. -/
noncomputable def Y (m e y : ℝ) : ℂ := Z₁ m e y*Z₂ m e y*R (-y)^2

noncomputable def mid (m : ℝ) (p : ℝ × ℝ) : ℝ := p.2+(Complex.log (Y m p.1 p.2)).im/2

/-- The cosine of twice the half-width. -/
noncomputable def cosw (m : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1-m^2)/(2*m)*√(Complex.normSq (Z₂ m p.1 p.2)/Complex.normSq (Z₁ m p.1 p.2))

noncomputable def wid (m : ℝ) (p : ℝ × ℝ) : ℝ := Real.arccos (cosw m p)/2

theorem forb_neighbour {m e y : ℝ} (hm : 0 < m) (h1 : Z₁ m e y ≠ 0) (h2 : Z₂ m e y ≠ 0)
    (hc : |cosw m (e, y)| ≤ 1) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    Forb m (B m*R (mid m (e, y)+σ*wid m (e, y))*B m) (K (-e)*B m*R y*B m) := by
  rw [forb_R]
  have hY : Y m e y ≠ 0 := mul_ne_zero (mul_ne_zero h1 h2) (pow_ne_zero 2 (R_ne _))
  set ψ := (Complex.log (Y m e y)).im
  set w := wid m (e, y)
  have hψ : Y m e y = ‖Y m e y‖*R ψ := by
    rw [R_eq, show ψ = Complex.arg (Y m e y) from Complex.log_im _]
    exact (Complex.norm_mul_exp_arg_mul_I _).symm
  have e1 : R (-(mid m (e, y)+σ*w))^2*(Z₁ m e y*Z₂ m e y) = ‖Y m e y‖*R (-(2*(σ*w))) := by
    have a : R (-(mid m (e, y)+σ*w))^2 = R (-y)^2*(R (-ψ)*R (-(2*(σ*w)))) := by
      simp only [R_eq, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      simp only [mid, ψ]; push_cast; ring
    have b : R ψ*R (-ψ) = 1 := by rw [← R_add, add_neg_cancel]; simp [R]; rfl
    calc _ = Y m e y*(R (-ψ)*R (-(2*(σ*w)))) := by rw [a, Y]; ring
      _ = _ := by
        linear_combination (R (-ψ)*R (-(2*(σ*w))))*hψ+(‖Y m e y‖*R (-(2*(σ*w))))*b
  have n1 : 0 < Complex.normSq (Z₁ m e y) := Complex.normSq_pos.mpr h1
  have n2 : 0 < Complex.normSq (Z₂ m e y) := Complex.normSq_pos.mpr h2
  have e2 : ‖Y m e y‖ = √(Complex.normSq (Z₁ m e y))*√(Complex.normSq (Z₂ m e y)) := by
    have : ‖R (-y)‖ = 1 := by rw [R_eq]; exact Complex.norm_exp_ofReal_mul_I _
    rw [Y, norm_mul, norm_mul, norm_pow, this, Complex.norm_def, Complex.norm_def]; ring
  have e3 : Real.cos (-(2*(σ*w))) = cosw m (e, y) := by
    have : Real.cos (-(2*(σ*w))) = Real.cos (2*w) := by
      rcases hσ with h | h <;> rw [h]
      · rw [Real.cos_neg, one_mul]
      · congr 1; ring
    rw [this, show 2*w = Real.arccos (cosw m (e, y)) by simp only [w, wid]; ring]
    exact Real.cos_arccos (abs_le.mp hc).1 (abs_le.mp hc).2
  rw [e1, Complex.re_ofReal_mul, show (R (-(2*(σ*w)))).re = Real.cos (-(2*(σ*w))) from rfl, e3, e2,
    cosw, Real.sqrt_div n2.le]
  have s1 := Real.sqrt_pos.mpr n1
  field_simp
  rw [Real.sq_sqrt n2.le]

theorem normSq_Z₁ (m e y : ℝ) : Complex.normSq (Z₁ m e y) = (1+m^2)^2
    +8*m^2*(1+m^2)*(Real.sin y*Real.cos y)*e
    +((1-m^2)^2+4*m^4-4*m^2*(1-m^2)*(Real.cos y^2-Real.sin y^2))*e^2 := by
  have h := Real.cos_sq_add_sin_sq y
  simp [Z₁, R, Complex.normSq_apply, sq] at h ⊢
  linear_combination ((1+m^2)^2+((1-m^2)^2+4*m^4)*e^2)*h

theorem normSq_Z₂ (m e y : ℝ) : Complex.normSq (Z₂ m e y) = m^2*(1+m^2)^2
    -8*m^2*(1+m^2)*(Real.sin y*Real.cos y)*e
    +(m^2*(1-m^2)^2+4*m^2+4*m^2*(1-m^2)*(Real.cos y^2-Real.sin y^2))*e^2 := by
  have h := Real.cos_sq_add_sin_sq y
  simp [Z₂, R, Complex.normSq_apply, sq] at h ⊢
  linear_combination (m^2*(1+m^2)^2+(m^2*(1-m^2)^2+4*m^2)*e^2)*h

theorem Z₁_zero (m y : ℝ) : Z₁ m 0 y = (1+m^2 : ℝ)*R y := by simp [Z₁]

theorem Z₂_zero (m y : ℝ) : Z₂ m 0 y = (m*(1+m^2) : ℝ)*R y := by simp [Z₂]

theorem Y_zero (m y : ℝ) : Y m 0 y = (m*(1+m^2)^2 : ℝ) := by
  have b : R y*R (-y) = 1 := by rw [← R_add, add_neg_cancel]; simp [R]; rfl
  rw [Y, Z₁_zero, Z₂_zero]; push_cast
  linear_combination (m*(1+m^2)^2*(R y*R (-y)+1))*b

theorem Z₁_zero_ne (m y : ℝ) : Z₁ m 0 y ≠ 0 := by
  rw [Z₁_zero]
  exact mul_ne_zero (by exact_mod_cast (by positivity : (1:ℝ)+m^2 ≠ 0)) (R_ne y)

theorem Z₂_zero_ne {m : ℝ} (hm : 0 < m) (y : ℝ) : Z₂ m 0 y ≠ 0 := by
  rw [Z₂_zero]
  exact mul_ne_zero (by exact_mod_cast (by positivity : m*(1+m^2) ≠ 0)) (R_ne y)

theorem mid_zero {m : ℝ} (hm : 0 < m) (y : ℝ) : mid m (0, y) = y := by
  rw [mid, Y_zero, ← Complex.ofReal_log (by positivity)]; simp

theorem cosw_zero {m : ℝ} (hm : 0 < m) (y : ℝ) : cosw m (0, y) = (1-m^2)/2 := by
  have : Complex.normSq (Z₂ m 0 y)/Complex.normSq (Z₁ m 0 y) = m^2 := by
    rw [normSq_Z₁, normSq_Z₂]; field_simp; ring
  rw [cosw, this, Real.sqrt_sq hm.le]; field_simp

theorem R_contDiff : ContDiff ℝ 2 R := by
  have : R = fun x : ℝ => Complex.exp (x*Complex.I) := funext R_eq
  rw [this]
  exact Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)

theorem Z₁_contDiff (m : ℝ) : ContDiff ℝ 2 fun p : ℝ × ℝ => Z₁ m p.1 p.2 := by
  have h1 : ContDiff ℝ 2 fun p : ℝ × ℝ => R p.2 := R_contDiff.comp contDiff_snd
  have h2 : ContDiff ℝ 2 fun p : ℝ × ℝ => R (-p.2) := R_contDiff.comp contDiff_snd.neg
  have c (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 2 f) : ContDiff ℝ 2 fun p => ((f p : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp hf
  unfold Z₁
  exact ((contDiff_const.sub ((c _ (by fun_prop)).mul contDiff_const)).mul h1).add
    (((c _ (by fun_prop)).mul contDiff_const).mul h2)

theorem Z₂_contDiff (m : ℝ) : ContDiff ℝ 2 fun p : ℝ × ℝ => Z₂ m p.1 p.2 := by
  have h1 : ContDiff ℝ 2 fun p : ℝ × ℝ => R p.2 := R_contDiff.comp contDiff_snd
  have h2 : ContDiff ℝ 2 fun p : ℝ × ℝ => R (-p.2) := R_contDiff.comp contDiff_snd.neg
  have c (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 2 f) : ContDiff ℝ 2 fun p => ((f p : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp hf
  unfold Z₂
  exact ((contDiff_const.mul (contDiff_const.sub ((c _ (by fun_prop)).mul contDiff_const))).mul
    h1).sub (((c _ (by fun_prop)).mul contDiff_const).mul h2)

theorem mid_contDiffAt {m : ℝ} (hm : 0 < m) (y : ℝ) : ContDiffAt ℝ 2 (mid m) (0, y) := by
  have h2 : ContDiff ℝ 2 fun p : ℝ × ℝ => R (-p.2) := R_contDiff.comp contDiff_snd.neg
  have h3 : ContDiff ℝ 2 fun p : ℝ × ℝ => Y m p.1 p.2 :=
    ((Z₁_contDiff m).mul (Z₂_contDiff m)).mul (h2.pow 2)
  have h4 : ContDiffAt ℝ 2 Complex.log (Y m 0 y) := by
    refine (Complex.contDiffAt_log ?_).restrict_scalars ℝ
    rw [Y_zero, Complex.ofReal_mem_slitPlane]; positivity
  have h5 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => Complex.log (Y m p.1 p.2)) (0, y) :=
    ContDiffAt.comp (g := Complex.log) (f := fun p : ℝ × ℝ => Y m p.1 p.2) ((0:ℝ), y) h4
      h3.contDiffAt
  have h6 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => (Complex.log (Y m p.1 p.2)).im) (0, y) :=
    Complex.imCLM.contDiff.contDiffAt.comp ((0:ℝ), y) h5
  exact contDiffAt_snd.add (h6.div_const 2)

theorem cosw_contDiffAt {m : ℝ} (hm : 0 < m) (y : ℝ) : ContDiffAt ℝ 2 (cosw m) (0, y) := by
  have n (f : ℝ × ℝ → ℂ) (hf : ContDiff ℝ 2 f) : ContDiff ℝ 2 fun p => Complex.normSq (f p) := by
    simp only [Complex.normSq_apply]
    have a : ContDiff ℝ 2 fun p => (f p).re := Complex.reCLM.contDiff.comp hf
    have b : ContDiff ℝ 2 fun p => (f p).im := Complex.imCLM.contDiff.comp hf
    exact (a.mul a).add (b.mul b)
  have p1 := Complex.normSq_pos.mpr (Z₁_zero_ne m y)
  have p2 := Complex.normSq_pos.mpr (Z₂_zero_ne hm y)
  have c1 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => Complex.normSq (Z₁ m p.1 p.2)) (0, y) :=
    (n _ (Z₁_contDiff m)).contDiffAt
  have c2 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => Complex.normSq (Z₂ m p.1 p.2)) (0, y) :=
    (n _ (Z₂_contDiff m)).contDiffAt
  have c3 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ =>
      Complex.normSq (Z₂ m p.1 p.2)/Complex.normSq (Z₁ m p.1 p.2)) (0, y) :=
    ContDiffAt.div c2 c1 p1.ne'
  have c4 := c3.sqrt (div_pos p2 p1).ne'
  exact ContDiffAt.mul contDiffAt_const c4

theorem cosw_deriv {m : ℝ} (hm : 0 < m) (y : ℝ) :
    HasDerivAt (fun e => cosw m (e, y)) (-(2*(1-m^2)*(Real.sin y*Real.cos y))) 0 := by
  have q (a b c : ℝ) : HasDerivAt (fun e : ℝ => a+b*e+c*e^2) b 0 := by
    have h := (((hasDerivAt_id (0:ℝ)).const_mul b).const_add a).add
      (((hasDerivAt_id (0:ℝ)).pow 2).const_mul c)
    refine h.congr_deriv ?_
    simp
  have h1 := q ((1+m^2)^2) (8*m^2*(1+m^2)*(Real.sin y*Real.cos y))
    ((1-m^2)^2+4*m^4-4*m^2*(1-m^2)*(Real.cos y^2-Real.sin y^2))
  have h2 := q (m^2*(1+m^2)^2) (-(8*m^2*(1+m^2)*(Real.sin y*Real.cos y)))
    (m^2*(1-m^2)^2+4*m^2+4*m^2*(1-m^2)*(Real.cos y^2-Real.sin y^2))
  have p1 : (0:ℝ) < (1+m^2)^2 := by positivity
  have h3 := (HasDerivAt.sqrt (HasDerivAt.div h2 h1 (by simpa using p1.ne'))
    (by simpa using ⟨hm.ne', by positivity⟩)).const_mul ((1-m^2)/(2*m))
  refine (h3.congr_of_eventuallyEq (Eventually.of_forall fun e => ?_)).congr_deriv ?_
  · simp only [cosw, normSq_Z₁, normSq_Z₂, Pi.div_apply]
    congr 3; ring
  · have e1 : (m^2*(1+m^2)^2+-(8*m^2*(1+m^2)*(Real.sin y*Real.cos y))*0
        +(m^2*(1-m^2)^2+4*m^2+4*m^2*(1-m^2)*(Real.cos y^2-Real.sin y^2))*0^2)/
        ((1+m^2)^2+8*m^2*(1+m^2)*(Real.sin y*Real.cos y)*0
        +((1-m^2)^2+4*m^4-4*m^2*(1-m^2)*(Real.cos y^2-Real.sin y^2))*0^2) = m^2 := by
      field_simp; ring
    simp only [Pi.div_apply]
    rw [e1, Real.sqrt_sq hm.le]
    field_simp
    ring

end SphereFive
