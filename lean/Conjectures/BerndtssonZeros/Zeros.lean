import Conjectures.BerndtssonZeros.Gauss
import Mathlib.Analysis.Complex.OpenMapping

/-!
# The zeros of the counterexample

The transform at `(z, z v)` has a zero `v` near every zero of `cos (ξⱼ v)`, for `Re z ∈ [Rⱼ, 2Rⱼ]`.
-/

open MeasureTheory Set Filter Topology Metric

namespace BerndtssonZeros

namespace Par

variable (q : Par)

/-- The transform of the functional. -/
noncomputable def G (z w : ℂ) : ℂ := q.L (mn z w)

/-- The position of `z` and `v`. -/
structure Pos (j : ℕ) (z v : ℂ) : Prop where
  re_ge : q.R j ≤ z.re
  re_le : z.re ≤ 2 * q.R j
  im : |z.im| ≤ q.R j
  v_re : |v.re - 1| ≤ q.η
  v_im : |v.im| ≤ 1 / (2 * q.ξ j)

variable {q}

lemma sq_R_ge (j : ℕ) : 9 ≤ q.κ j ^ 2 * q.R j := by
  have := q.big j; have := q.N_nonneg j; have : (0:ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith

lemma Pos.re_pos {j : ℕ} {z v : ℂ} (h : q.Pos j z v) : 0 < z.re := (q.R_pos j).trans_le h.re_ge

lemma Pos.near {j : ℕ} {z v : ℂ} (h : q.Pos j z v) : Near z v := by
  refine ⟨h.re_pos, h.im.trans h.re_ge, ?_⟩
  have hR := q.R_pos j; have hκ := q.κ_pos j
  have hx : 0 < q.ξ j := mul_pos hκ hR
  have h1 : v.im ^ 2 ≤ (1 / (2 * q.ξ j)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h.v_im 2
  have h2 := sq_R_ge (q := q) j
  calc 3 * z.re * v.im ^ 2 ≤ 3 * (2 * q.R j) * (1 / (2 * q.ξ j)) ^ 2 := by
        have := h.re_le; have := h.re_pos; gcongr
    _ = 3 / 2 / (q.κ j ^ 2 * q.R j) := by rw [ξ]; field_simp
    _ ≤ 1 := by rw [div_le_one (by linarith)]; linarith

lemma Pos.zv {j : ℕ} {z v : ℂ} (h : q.Pos j z v) : 0 < (z * v).re := by
  have hx := q.ξ_ge j
  rw [Complex.mul_re]
  have h1 := (abs_le.1 h.v_re).1
  have h2 := q.η_le
  have h3 : |v.im| ≤ 1 / 4 := h.v_im.trans (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have h4 : z.im * v.im ≤ z.re * (1 / 4) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    have := h.im.trans h.re_ge; have := h.re_pos; gcongr
  nlinarith [h.re_pos]

/-- The normalising factor. -/
noncomputable def nrm (q : Par) (j : ℕ) (z v : ℂ) : ℂ :=
  Complex.exp (q.N j + q.d j * z + 4 * z * v - z * v ^ 2 + q.ξ j ^ 2 / (4 * z)) * nf z

lemma term_eq {j : ℕ} {z v : ℂ} (h : q.Pos j z v) (i : ℕ) :
    nrm q j z v * (((Real.exp (-q.N i) : ℝ) : ℂ) * q.T i (mn z (z * v))) =
      Complex.exp (q.ξ j ^ 2 / (4 * z) + q.N j - q.N i + (q.d j - q.d i) * z) *
        (nf z * ∫ θ in (1 - 3 * q.η)..(1 + 3 * q.η), gi (q.ξ i) z v θ) := by
  have e : q.T i (mn z (z * v)) = Complex.exp (-(q.d i * z) + z * v ^ 2 - 4 * z * v) *
      ∫ θ in (1 - 3 * q.η)..(1 + 3 * q.η), gi (q.ξ i) z v θ := by
    rw [T_apply, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    have h1 := q.η_le; have h2 := q.η_pos
    rw [uIcc_of_le (by linarith)] at hθ
    rw [q.crv_mn (by linarith [hθ.2]) h.re_pos h.zv, gi, mul_left_comm (Complex.exp _),
      ← Complex.exp_add]
    congr 2; ring
  rw [e, nrm, Complex.ofReal_exp]
  have e2 : Complex.exp (q.ξ j ^ 2 / (4 * z) + q.N j - q.N i + (q.d j - q.d i) * z) =
      Complex.exp (q.N j + q.d j * z + 4 * z * v - z * v ^ 2 + q.ξ j ^ 2 / (4 * z)) *
        (Complex.exp ((-q.N i : ℝ) : ℂ) * Complex.exp (-(q.d i * z) + z * v ^ 2 - 4 * z * v)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [e2]; ring

lemma re_xi_le {j : ℕ} {z v : ℂ} (h : q.Pos j z v) :
    ((q.ξ j : ℂ) ^ 2 / (4 * z)).re ≤ q.κ j ^ 2 * q.R j / 4 := by
  have hz : z ≠ 0 := fun h' => by have := h.re_pos; simp [h'] at this
  have hp := h.re_pos
  have hR := q.R_pos j
  have e : ((q.ξ j : ℂ) ^ 2 / (4 * z)).re = q.ξ j ^ 2 / 4 * (z.re / Complex.normSq z) := by
    rw [show (q.ξ j : ℂ) ^ 2 / (4 * z) = ((q.ξ j ^ 2 / 4 : ℝ) : ℂ) * z⁻¹ by
      push_cast; field_simp, Complex.re_ofReal_mul, Complex.inv_re]
  have h1 : z.re / Complex.normSq z ≤ 1 / q.R j := by
    rw [div_le_div_iff₀ (Complex.normSq_pos.2 hz) hR, Complex.normSq_apply]
    nlinarith [h.re_ge, mul_self_nonneg z.im]
  rw [e]
  calc _ ≤ q.ξ j ^ 2 / 4 * (1 / q.R j) := by gcongr
    _ = _ := by rw [ξ]; field_simp

lemma exp_small (i : ℕ) : 9 * Real.exp (-(i + 7)) ≤ 1 / 40 * (1 / 2 : ℝ) ^ i := by
  have h := Real.exp_neg_one_lt_d9
  have h0 := Real.exp_pos (-1)
  have e : Real.exp (-((i:ℝ) + 7)) = Real.exp (-1) ^ i * Real.exp (-1) ^ 7 := by
    rw [← pow_add, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h1 : Real.exp (-1) ^ 7 ≤ (0.368 : ℝ) ^ 7 := by gcongr; linarith
  have h2 : Real.exp (-1) ^ i ≤ (1 / 2 : ℝ) ^ i := by gcongr; linarith
  rw [e]
  calc _ ≤ 9 * ((1 / 2 : ℝ) ^ i * (0.368 : ℝ) ^ 7) := by gcongr
    _ ≤ _ := by
        have : (0:ℝ) < (1 / 2) ^ i := by positivity
        nlinarith

/-- **The main estimate.** -/
theorem approx {j : ℕ} {z v : ℂ} (h : q.Pos j z v) :
    ‖nrm q j z v * q.G z (z * v) - Complex.cos (q.ξ j * v)‖ ≤ 1 / 20 := by
  have hs := (q.hasSum_L (mn z (z * v))).mul_left (nrm q j z v)
  simp only [term_eq h] at hs
  have hc := hasSum_ite_eq j (Complex.cos (q.ξ j * v))
  have hg : HasSum (fun i : ℕ => 1 / 40 * (1 / 2 : ℝ) ^ i) (1 / 40 * 2) := hasSum_geometric_two.mul_left _
  have hp := h.re_pos
  have hη := q.η_pos
  have hR := q.R_pos j
  refine ((hs.sub hc).norm_le_of_bounded hg fun i => ?_).trans (by norm_num)
  refine le_trans ?_ (exp_small i)
  have hre : ∀ i, (((q.ξ j : ℂ) ^ 2 / (4 * z) + q.N j - q.N i + (q.d j - q.d i) * z)).re ≤
      q.κ j ^ 2 * q.R j / 4 + q.N j - q.N i + (q.d j - q.d i) * z.re := fun i => by
    have := re_xi_le h
    have e : (((q.d j : ℂ) - q.d i) * z).re = (q.d j - q.d i) * z.re := by
      rw [← Complex.ofReal_sub, Complex.re_ofReal_mul]
    rw [Complex.add_re, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re, e]
    linarith
  have hb := q.big j
  have hN := q.N_nonneg j
  have key : i ≠ j → q.κ j ^ 2 * q.R j / 4 + q.N j - q.N i + (q.d j - q.d i) * z.re ≤ -(i + 7) := by
    intro hij
    rcases lt_or_gt_of_ne hij with h1 | h1
    · have a1 := q.d_lt i j h1
      have a2 := q.N_nonneg i
      have a3 : (i : ℝ) ≤ j := by exact_mod_cast h1.le
      have a4 : q.κ j ^ 2 * q.R j ≤ (q.d i - q.d j) * z.re := by
        have := h.re_ge; have := (sq_nonneg (q.κ j)).trans a1
        gcongr
      linarith
    · have a1 := q.N_gt i j h1
      have a2 := q.d_nonneg i; have a3 := q.d_nonneg j
      have a4 : q.d j * z.re ≤ q.d j * (2 * q.R j) := by have := h.re_le; gcongr
      have a5 : 0 ≤ q.d i * z.re := by positivity
      have a6 : 0 ≤ q.κ j ^ 2 * q.R j := by positivity
      linarith
  by_cases hij : i = j
  swap
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa using hij)), sub_zero, norm_mul, Complex.norm_exp]
    rw [mul_comm]
    refine mul_le_mul (part_bound h.near _ _ _ (by linarith)) (Real.exp_le_exp.2
      ((hre i).trans (key hij))) (Real.exp_pos _).le (by norm_num)
  · subst hij
    have hz : z ≠ 0 := fun h' => by simp [h'] at hp
    have e1 : (q.ξ i : ℂ) ^ 2 / (4 * z) + q.N i - q.N i + (q.d i - q.d i) * z =
        (q.ξ i : ℂ) ^ 2 / (4 * z) := by ring
    have e2 : Complex.cos (q.ξ i * v) = Complex.exp ((q.ξ i : ℂ) ^ 2 / (4 * z)) *
        (nf z * ∫ θ : ℝ, gi (q.ξ i) z v θ) := by
      rw [nf_integral hp, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
    rw [ite_eq_left rfl, e1, e2, ← mul_sub, norm_mul, Complex.norm_exp]
    have a1 := abs_le.1 h.v_re
    have a2 := tail_bound h.near (q.ξ i) (1 - 3 * q.η) (1 + 3 * q.η) q.η hη.le
      (by linarith [a1.1]) (by linarith [a1.2])
    calc _ ≤ Real.exp (q.κ i ^ 2 * q.R i / 4) * (9 * Real.exp (-(z.re * q.η ^ 2))) := by
          gcongr; exact re_xi_le h
      _ = 9 * Real.exp (q.κ i ^ 2 * q.R i / 4 + -(z.re * q.η ^ 2)) := by rw [Real.exp_add]; ring
      _ ≤ _ := by
          have a3 : q.κ i ^ 2 * q.R i ≤ z.re * q.η ^ 2 := by
            have := h.re_ge; have := q.κ_le i; have := (q.κ_pos i).le
            rw [mul_comm]; gcongr
          gcongr; linarith

lemma norm_sin_ge {w : ℂ} (hw : ‖w‖ = 1 / 2) : 1 / 4 ≤ ‖Complex.sin w‖ := by
  have h1 : ‖w * Complex.I‖ = 1 / 2 := by simp [hw]
  have h2 : ‖-w * Complex.I‖ = 1 / 2 := by simp [hw]
  have a1 := Complex.norm_exp_sub_one_sub_id_le (x := w * Complex.I) (by rw [h1]; norm_num)
  have a2 := Complex.norm_exp_sub_one_sub_id_le (x := -w * Complex.I) (by rw [h2]; norm_num)
  rw [h1] at a1; rw [h2] at a2
  have e : w = Complex.sin w - ((Complex.exp (-w * Complex.I) - 1 - -w * Complex.I) -
      (Complex.exp (w * Complex.I) - 1 - w * Complex.I)) * Complex.I / 2 := by
    rw [Complex.sin]; ring_nf; rw [Complex.I_sq]; ring
  have h3 : ‖w‖ ≤ ‖Complex.sin w‖ + (1 / 4 + 1 / 4) / 2 := by
    conv_lhs => rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
    have := norm_sub_le (Complex.exp (-w * Complex.I) - 1 - -w * Complex.I)
      (Complex.exp (w * Complex.I) - 1 - w * Complex.I)
    have a3 : (1 / 2 : ℝ) ^ 2 = 1 / 4 := by norm_num
    rw [a3] at a1 a2
    gcongr; linarith
  linarith

lemma cos_shift {x : ℝ} (hx : Real.cos x = 0) (w : ℂ) :
    Complex.cos (x + w) = -((Real.sin x : ℝ) : ℂ) * Complex.sin w ∧ |Real.sin x| = 1 := by
  refine ⟨?_, ?_⟩
  · rw [Complex.cos_add, ← Complex.ofReal_cos, hx, Complex.ofReal_sin]; simp
  · have := Real.sin_sq_add_cos_sq x
    rw [hx] at this
    rw [← abs_one, ← sq_eq_sq_iff_abs_eq_abs]; linarith

/-- The position of `z`. -/
structure PosZ (q : Par) (j : ℕ) (z : ℂ) : Prop where
  re_ge : q.R j ≤ z.re
  re_le : z.re ≤ 2 * q.R j
  im : |z.im| ≤ q.R j

/-- The radius in which the zeros are found. -/
noncomputable def dl (q : Par) (j : ℕ) : ℝ := 1 / (2 * q.ξ j)

lemma dl_pos (j : ℕ) : 0 < q.dl j := by have := q.ξ_ge j; unfold dl; positivity

lemma dl_le (j : ℕ) : q.dl j ≤ q.η / 2 := by
  have h1 := q.ξ_big j
  have h2 := q.ξ_ge j
  have h3 := q.η_pos
  rw [div_le_iff₀ h3] at h1
  change 1 / (2 * q.ξ j) ≤ _
  rw [div_le_iff₀ (by positivity)]
  have : q.κ j * q.R j = q.ξ j := rfl
  nlinarith [Real.pi_gt_three]

lemma PosZ.pos {j : ℕ} {z : ℂ} (h : q.PosZ j z) {v₀ : ℝ} (h0 : |v₀ - 1| ≤ q.η / 2) {v : ℂ}
    (hv : ‖v - v₀‖ ≤ q.dl j) : q.Pos j z v := by
  refine ⟨h.re_ge, h.re_le, h.im, ?_, ?_⟩
  · have h1 := (Complex.abs_re_le_norm (v - v₀)).trans hv
    rw [Complex.sub_re, Complex.ofReal_re] at h1
    have := dl_le (q := q) j
    have a := abs_le.1 h1; have b := abs_le.1 h0
    rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
  · have h1 := (Complex.abs_im_le_norm (v - v₀)).trans hv
    rwa [Complex.sub_im, Complex.ofReal_im, sub_zero] at h1

lemma ξ_dl (j : ℕ) : q.ξ j * q.dl j = 1 / 2 := by
  have := q.ξ_ge j
  rw [dl]; field_simp

lemma dist_cos {j : ℕ} {v₀ : ℝ} (hc : Real.cos (q.ξ j * v₀) = 0) {v : ℂ}
    (hv : ‖v - v₀‖ = q.dl j) : 1 / 4 ≤ ‖Complex.cos (q.ξ j * v)‖ := by
  have hx := q.ξ_ge j
  obtain ⟨h1, h2⟩ := cos_shift hc (q.ξ j * (v - v₀))
  rw [show (q.ξ j : ℂ) * v = ((q.ξ j * v₀ : ℝ) : ℂ) + q.ξ j * (v - v₀) by push_cast; ring, h1,
    norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, h2, one_mul]
  refine norm_sin_ge ?_
  rw [norm_mul, Complex.norm_real, hv, Real.norm_of_nonneg (by linarith), ξ_dl]

lemma nonzero {j : ℕ} {z : ℂ} (h : q.PosZ j z) {v₀ : ℝ} (h0 : |v₀ - 1| ≤ q.η / 2)
    (hc : Real.cos (q.ξ j * v₀) = 0) {v : ℂ} (hv : ‖v - v₀‖ = q.dl j) :
    1 / 5 ≤ ‖nrm q j z v * q.G z (z * v)‖ := by
  have a := approx (h.pos h0 hv.le)
  have b := dist_cos hc hv
  have := norm_sub_norm_le (Complex.cos (q.ξ j * v)) (nrm q j z v * q.G z (z * v))
  rw [norm_sub_rev] at this
  linarith

lemma nrm_ne {j : ℕ} {z : ℂ} (h : 0 < z.re) (v : ℂ) : nrm q j z v ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) (nf_ne h)

/-- **Zeros near the zeros of the cosine.** -/
theorem exists_zero {j : ℕ} {z : ℂ} (h : q.PosZ j z) {v₀ : ℝ} (h0 : |v₀ - 1| ≤ q.η / 2)
    (hc : Real.cos (q.ξ j * v₀) = 0) :
    ∃ v : ℂ, ‖v - v₀‖ ≤ q.dl j ∧ q.G z (z * v) = 0 := by
  have hzp : 0 < z.re := (q.R_pos j).trans_le h.re_ge
  set f : ℂ → ℂ := fun v => nrm q j z v * q.G z (z * v) with hf
  set U : Set ℂ := {v | 0 < (z * v).re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  have hUc : IsPreconnected U := by
    have : U = (z * ·) ⁻¹' {w | 0 < w.re} := rfl
    rw [this]
    exact ((convex_halfSpace_re_gt 0).is_linear_preimage (f := fun w : ℂ => z * w)
      ⟨fun a b => mul_add _ _ _, fun c a => mul_smul_comm _ _ _⟩).isPreconnected
  have hd : DifferentiableOn ℂ f U := by
    refine DifferentiableOn.mul (Differentiable.differentiableOn ?_)
      (differentiableOn_transform q.L (differentiableOn_const z)
        (by fun_prop) (fun _ _ => hzp) fun v hv => hv)
    unfold nrm; fun_prop
  have hsub : closedBall (v₀ : ℂ) (q.dl j) ⊆ U := fun v hv =>
    (h.pos h0 (by simpa [dist_eq_norm] using hv)).zv
  have hr := dl_pos (q := q) j
  have hv0 : ‖f v₀‖ ≤ 1 / 20 := by
    have := approx (h.pos h0 (v := v₀) (by simpa using hr.le))
    rwa [← Complex.ofReal_mul, ← Complex.ofReal_cos, hc, Complex.ofReal_zero, sub_zero] at this
  have hs : ∀ v ∈ sphere (v₀ : ℂ) (q.dl j), 1 / 8 ≤ ‖f v - f v₀‖ := fun v hv => by
    have a := nonzero h h0 hc (v := v) (by simpa [dist_eq_norm] using hv)
    have := norm_sub_norm_le (f v) (f v₀)
    change 1 / 5 ≤ ‖f v‖ at a
    linarith
  have hfr : ∃ᶠ v in 𝓝 (v₀ : ℂ), f v ≠ f v₀ := by
    rw [Filter.Frequently]
    intro hcon
    have h1 : f =ᶠ[𝓝 (v₀ : ℂ)] fun _ => f v₀ := hcon.mono fun v hv => by simpa using hv
    have h2 := (hd.analyticOnNhd hUo).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hUc
      (hsub (mem_closedBall_self hr.le)) h1
    have hm : (v₀ + q.dl j : ℂ) ∈ sphere (v₀ : ℂ) (q.dl j) := by
      simp [abs_of_pos hr]
    have h3 := h2 (hsub (sphere_subset_closedBall hm))
    have h4 := hs _ hm
    rw [h3] at h4; simp at h4; linarith
  have hdc : DiffContOnCl ℂ f (ball (v₀ : ℂ) (q.dl j)) :=
    (hd.mono hsub).diffContOnCl_ball subset_rfl
  have := hdc.ball_subset_image_closedBall hr hs hfr (by
    rw [mem_ball, dist_eq_norm, zero_sub, norm_neg]; linarith : (0 : ℂ) ∈ _)
  obtain ⟨v, hv, h1⟩ := this
  exact ⟨v, by simpa [dist_eq_norm] using hv, (mul_eq_zero.1 h1).resolve_left (nrm_ne hzp v)⟩

lemma nrm_real (j : ℕ) {s : ℝ} (hs : 0 < s) (t : ℝ) : (nrm q j s t).im = 0 := by
  have e : ((Real.pi : ℂ) / s) ^ (1 / 2 : ℂ) = (((Real.pi / s) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by have := Real.pi_pos; positivity)]; push_cast; rfl
  have : nrm q j s t = ((Real.exp (q.N j + q.d j * s + 4 * s * t - s * t ^ 2 + q.ξ j ^ 2 / (4 * s)) *
      ((Real.pi / s) ^ (1 / 2 : ℝ))⁻¹ : ℝ) : ℂ) := by
    rw [nrm, nf, e]; push_cast; rfl
  rw [this, Complex.ofReal_im]

lemma G_real {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : (q.G s t).im = 0 := by
  refine q.L_real fun p => ?_
  rw [mn_apply (by simpa) (by simpa), ← Complex.ofReal_cpow p.1.2.1, ← Complex.ofReal_cpow p.2.2.1,
    ← Complex.ofReal_mul, Complex.ofReal_im]

/-- Real zeros on the real points. -/
theorem exists_real_zero {j : ℕ} {s : ℝ} (h : q.PosZ j s) {v₀ : ℝ} (h0 : |v₀ - 1| ≤ q.η / 2)
    (hc : Real.cos (q.ξ j * v₀) = 0) :
    ∃ v : ℝ, |v - v₀| ≤ q.dl j ∧ q.G s (s * v) = 0 := by
  have hzp : 0 < s := (q.R_pos j).trans_le h.re_ge
  have hr := dl_pos (q := q) j
  set f : ℂ → ℂ := fun v => nrm q j s v * q.G s (s * v) with hf
  have hP : ∀ t ∈ Icc (v₀ - q.dl j) (v₀ + q.dl j), q.Pos j s t := fun t ht => by
    refine h.pos h0 ?_
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [ht.1, ht.2]
  have hcont : ContinuousOn (fun t : ℝ => (f t).re) (Icc (v₀ - q.dl j) (v₀ + q.dl j)) := by
    refine Complex.continuous_re.comp_continuousOn (ContinuousOn.mul (Continuous.continuousOn ?_) ?_)
    · unfold nrm; fun_prop
    · have := (differentiableOn_transform q.L (s := {v : ℂ | 0 < ((s : ℂ) * v).re})
        (differentiableOn_const (s : ℂ))
        (by fun_prop) (fun _ _ => by simpa using hzp) fun v hv => hv).continuousOn
      exact this.comp Complex.continuous_ofReal.continuousOn fun t ht => (hP t ht).zv
  have hval : ∀ t ∈ Icc (v₀ - q.dl j) (v₀ + q.dl j), |(f t).re - Real.cos (q.ξ j * t)| ≤ 1 / 20 :=
    fun t ht => by
    have := (Complex.abs_re_le_norm _).trans (approx (hP t ht))
    rwa [Complex.sub_re, ← Complex.ofReal_mul (q.ξ j), ← Complex.ofReal_cos, Complex.ofReal_re] at this
  have hs1 : 1 / 4 ≤ Real.sin (1 / 2) := by
    have := Real.sin_gt_sub_cube (x := 1 / 2) (by norm_num)
    linarith
  have hx := ξ_dl (q := q) j
  have e1 : Real.cos (q.ξ j * (v₀ - q.dl j)) = Real.sin (q.ξ j * v₀) * Real.sin (1 / 2) := by
    rw [mul_sub, hx, Real.cos_sub, hc]; ring
  have e2 : Real.cos (q.ξ j * (v₀ + q.dl j)) = -(Real.sin (q.ξ j * v₀) * Real.sin (1 / 2)) := by
    rw [mul_add, hx, Real.cos_add, hc]; ring
  have m1 : v₀ - q.dl j ∈ Icc (v₀ - q.dl j) (v₀ + q.dl j) := ⟨le_rfl, by linarith⟩
  have m2 : v₀ + q.dl j ∈ Icc (v₀ - q.dl j) (v₀ + q.dl j) := ⟨by linarith, le_rfl⟩
  have v1 := abs_le.1 (hval _ m1); have v2 := abs_le.1 (hval _ m2)
  rw [e1] at v1; rw [e2] at v2
  have hz : ∃ t ∈ Icc (v₀ - q.dl j) (v₀ + q.dl j), (f t).re = 0 := by
    rcases abs_eq zero_le_one |>.1 (cos_shift hc 0).2 with h' | h' <;> rw [h'] at v1 v2
    · exact intermediate_value_Icc' (by linarith) hcont ⟨by linarith [v2.2], by linarith [v1.1]⟩
    · exact intermediate_value_Icc (by linarith) hcont ⟨by linarith [v1.2], by linarith [v2.1]⟩
  obtain ⟨t, ht, h1⟩ := hz
  refine ⟨t, by rw [abs_le]; constructor <;> linarith [ht.1, ht.2], ?_⟩
  have ht0 : 0 < s * t := by simpa using (hP t ht).zv
  have i1 := nrm_real (q := q) j hzp t
  have i2 : (q.G s (s * t)).im = 0 := by
    have := G_real (q := q) hzp ht0; rwa [Complex.ofReal_mul] at this
  have h2 : f t = 0 := Complex.ext h1 (by
    change (nrm q j s t * q.G s (s * t)).im = 0
    rw [Complex.mul_im, i1, i2]; simp)
  exact (mul_eq_zero.1 h2).resolve_left (nrm_ne (by simpa) _)

end Par

end BerndtssonZeros
