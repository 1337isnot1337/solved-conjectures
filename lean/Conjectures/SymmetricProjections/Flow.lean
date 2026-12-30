import Conjectures.SymmetricProjections.Calculus

/-!
# Rotations of an equator

For orthonormal vectors `u`, `v` the map `rot u v t` is the rotation by the angle `t` in the plane
of `u` and `v`, and `ut u v t = rot u v t u`. The function `Phi g u v t x` is the value of
`g - ⟪cen g u', ·⟫` with `u' = ut u v t` at the point `rot u v t x`. The lemma `flow_estimate` gives
its first-order expansion in `t`, uniformly in `x`.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace SymmetricProjections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The rotation in the plane of `u` and `v`, as a linear map. -/
noncomputable def rotL (u v : E) (t : ℝ) : E →ₗ[ℝ] E where
  toFun x := x + ((Real.cos t - 1) * ⟪u, x⟫ - Real.sin t * ⟪v, x⟫) • u +
    ((Real.cos t - 1) * ⟪v, x⟫ + Real.sin t * ⟪u, x⟫) • v
  map_add' x y := by simp only [inner_add_right]; module
  map_smul' c x := by simp only [inner_smul_right, RingHom.id_apply]; module

/-- `u` and `v` are orthonormal. -/
structure ON (u v : E) : Prop where
  hu : ‖u‖ = 1
  hv : ‖v‖ = 1
  huv : ⟪u, v⟫ = 0

lemma rotL_norm {u v : E} (h : ON u v) (t : ℝ) (x : E) : ‖rotL u v t x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq]
  simp only [rotL, LinearMap.coe_mk, AddHom.coe_mk, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq u,
    real_inner_self_eq_norm_sq v, h.hu, h.hv, h.huv, real_inner_comm u v, real_inner_comm u x,
    real_inner_comm v x]
  linear_combination (⟪u, x⟫ ^ 2 + ⟪v, x⟫ ^ 2) * Real.sin_sq_add_cos_sq t

open Classical in
/-- The rotation in the plane of the orthonormal vectors `u` and `v`. -/
noncomputable def rot (u v : E) (t : ℝ) : Q E :=
  if h : ON u v then
    ofIso (LinearIsometry.toLinearIsometryEquiv ⟨rotL u v t, rotL_norm h t⟩ rfl) else 1

/-- The image of `u` under the rotation. -/
noncomputable def ut (u v : E) (t : ℝ) : E := Real.cos t • u + Real.sin t • v

section

variable {u v : E} (h : ON u v)
include h

lemma rot_apply (t : ℝ) (x : E) : rot u v t x =
    x + ((Real.cos t - 1) * ⟪u, x⟫ - Real.sin t * ⟪v, x⟫) • u +
    ((Real.cos t - 1) * ⟪v, x⟫ + Real.sin t * ⟪u, x⟫) • v := by
  rw [rot, dite_eq_left h]; rfl

lemma rot_u (t : ℝ) : rot u v t u = ut u v t := by
  rw [rot_apply h, real_inner_self_eq_norm_sq, h.hu, real_inner_comm, h.huv, ut]
  module

lemma rot_v (t : ℝ) : rot u v t v = Real.cos t • v - Real.sin t • u := by
  rw [rot_apply h, real_inner_self_eq_norm_sq, h.hv, h.huv]
  module

lemma rot_orth (t : ℝ) {x : E} (hx : ⟪u, x⟫ = 0) : rot u v t x =
    x - (Real.sin t * ⟪v, x⟫) • u + ((Real.cos t - 1) * ⟪v, x⟫) • v := by
  rw [rot_apply h, hx]
  module

lemma ut_norm (t : ℝ) : ‖ut u v t‖ = 1 := by rw [← rot_u h, Q_norm, h.hu]

lemma rot_zero (x : E) : rot u v 0 x = x := by
  rw [rot_apply h]; simp

omit h in
lemma ut_zero (u v : E) : ut u v 0 = u := by simp [ut]

lemma rot_ut_orth (t : ℝ) {x : E} (hx : ⟪u, x⟫ = 0) : ⟪ut u v t, rot u v t x⟫ = 0 := by
  rw [← rot_u h, Q_inner, hx]

/-- The rotation is Lipschitz in the angle. -/
lemma rot_lip (t s : ℝ) {x : E} (hx : ⟪u, x⟫ = 0) :
    ‖rot u v (t + s) x - rot u v t x‖ ≤ |s| * ‖x‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have e : rot u v (t + s) x - rot u v t x =
      ((Real.cos (t + s) - Real.cos t) * ⟪v, x⟫) • v +
        ((Real.sin t - Real.sin (t + s)) * ⟪v, x⟫) • u := by
    rw [rot_orth h _ hx, rot_orth h _ hx]; module
  have e2 : ‖rot u v (t + s) x - rot u v t x‖ ^ 2 = (2 - 2 * Real.cos s) * ⟪v, x⟫ ^ 2 := by
    rw [e, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
      real_inner_self_eq_norm_sq, h.hu, h.hv, h.huv, real_inner_comm u v]
    rw [Real.cos_add, Real.sin_add]
    linear_combination (⟪v, x⟫ ^ 2 * ((Real.cos s - 1) ^ 2 + Real.sin s ^ 2)) *
      Real.sin_sq_add_cos_sq t + ⟪v, x⟫ ^ 2 * Real.sin_sq_add_cos_sq s
  have h1 := abs_real_inner_le_norm v x
  rw [h.hv, one_mul] at h1
  have h2 : ⟪v, x⟫ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← sq_abs]; gcongr
  have h3 := Real.one_sub_sq_div_two_le_cos (x := s)
  rw [e2, mul_pow, sq_abs]
  exact mul_le_mul (by linarith) h2 (sq_nonneg _) (sq_nonneg _)

omit h in
lemma sin_sub_self_le (s : ℝ) : |Real.sin s - s| ≤ 2 * s ^ 2 := by
  have key : ∀ s : ℝ, 0 ≤ s → |Real.sin s - s| ≤ 2 * s ^ 2 := by
    intro s hs
    rw [abs_le]
    have h1 := Real.sin_le hs
    refine ⟨?_, by nlinarith [sq_nonneg s]⟩
    rcases le_or_gt s 1 with h2 | h2
    · rcases hs.eq_or_lt with rfl | h3
      · simp
      · have := Real.sin_gt_sub_cube h3
        nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.2 h2), sq_nonneg s]
    · nlinarith [Real.neg_one_le_sin s]
  rcases le_total 0 s with hs | hs
  · exact key s hs
  · have := key (-s) (by linarith)
    rwa [Real.sin_neg, neg_sq, ← neg_sub', abs_neg] at this

/-- The second-order expansion of the rotation. -/
lemma rot_expand (t s : ℝ) {x : E} (hx : ⟪u, x⟫ = 0) :
    ‖rot u v (t + s) x - rot u v t x + (s * ⟪v, x⟫) • ut u v t‖ ≤ 5 * s ^ 2 * ‖x‖ := by
  have e : rot u v (t + s) x - rot u v t x + (s * ⟪v, x⟫) • ut u v t =
      ((Real.cos t * (Real.cos s - 1) - Real.sin t * (Real.sin s - s)) * ⟪v, x⟫) • v +
        (-(Real.sin t * (Real.cos s - 1) + Real.cos t * (Real.sin s - s)) * ⟪v, x⟫) • u := by
    rw [rot_orth h _ hx, rot_orth h _ hx, ut, Real.cos_add, Real.sin_add]; module
  have h1 := abs_real_inner_le_norm v x
  rw [h.hv, one_mul] at h1
  have h2 : |Real.cos s - 1| ≤ s ^ 2 / 2 := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith [Real.cos_le_one s])]
    linarith [Real.one_sub_sq_div_two_le_cos (x := s)]
  have h3 := sin_sub_self_le s
  have h4 := Real.abs_cos_le_one t
  have h5 := Real.abs_sin_le_one t
  have b1 : ∀ a b c d : ℝ, |a| ≤ 1 → |b| ≤ 1 → |c| ≤ s ^ 2 / 2 → |d| ≤ 2 * s ^ 2 →
      |a * c + b * d| ≤ 5 / 2 * s ^ 2 := by
    intro a b c d ha hb hc hd
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have := mul_le_mul ha hc (abs_nonneg _) zero_le_one
    have := mul_le_mul hb hd (abs_nonneg _) zero_le_one
    linarith
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, h.hu, h.hv, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_mul, abs_mul, abs_neg]
  have c1 : |Real.cos t * (Real.cos s - 1) - Real.sin t * (Real.sin s - s)| ≤ 5 / 2 * s ^ 2 := by
    have := b1 (Real.cos t) (-Real.sin t) _ _ h4 (by rwa [abs_neg]) h2 h3
    rwa [neg_mul, ← sub_eq_add_neg] at this
  have c2 := b1 (Real.sin t) (Real.cos t) _ _ h5 h4 h2 h3
  have d1 := mul_le_mul c1 h1 (abs_nonneg _) (by positivity)
  have d2 := mul_le_mul c2 h1 (abs_nonneg _) (by positivity)
  linarith

end

variable [MeasurableSpace E] [BorelSpace E]

/-- The function `g - ⟪cen g u, ·⟫`, which is symmetric on the equator `u^⊥`. -/
noncomputable def Gf (g : E → ℝ) (u x : E) : ℝ := g x - ⟪cen g u, x⟫

/-- The function `Gf g u'` for the rotated vector `u' = ut u v t`, transported to `u^⊥`. -/
noncomputable def Phi (g : E → ℝ) (u v : E) (t : ℝ) (x : E) : ℝ :=
  Gf g (ut u v t) (rot u v t x)

/-- The derivative of `Phi` in `t`. -/
noncomputable def Dphi (q : E → E) (u v : E) (t : ℝ) (x : E) : ℝ :=
  -(⟪v, x⟫ * ⟪q (rot u v t x), ut u v t⟫) - ⟪Cop q (ut u v t) (rot u v t v), rot u v t x⟫

namespace Data

variable {g : E → ℝ} {q : E → E} {r : ℝ} (hd : Data g q r)
include hd

omit [MeasurableSpace E] [BorelSpace E] in
lemma g_flow : ∃ K : ℝ, 0 ≤ K ∧ ∀ u v : E, ON u v → ∀ (t s : ℝ) (x : E), ⟪u, x⟫ = 0 →
    |g (rot u v (t + s) x) - g (rot u v t x) + s * (⟪v, x⟫ * ⟪q (rot u v t x), ut u v t⟫)| ≤
      K * s ^ 2 * ‖x‖ := by
  obtain ⟨M, hM0, hM⟩ := hd.q_bdd
  have hr := hd.r0
  refine ⟨r / 2 + 5 * M, by positivity, fun u v h t s x hx => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  have hx' := norm_pos_iff.2 hx0
  set y := rot u v t x with hy
  set z := rot u v (t + s) x
  have hyn : ‖y‖ = ‖x‖ := Q_norm _ _
  have hy0 : y ≠ 0 := by rw [← norm_pos_iff, hyn]; exact hx'
  have h1 := hd.g_expand hy0 z
  have h2 : ‖z - y‖ ≤ |s| * ‖x‖ := rot_lip h t s hx
  have h3 : ‖z - y + (s * ⟪v, x⟫) • ut u v t‖ ≤ 5 * s ^ 2 * ‖x‖ := rot_expand h t s hx
  have e : g z - g y + s * (⟪v, x⟫ * ⟪q y, ut u v t⟫) =
      (g z - g y - ⟪q y, z - y⟫) + ⟪q y, z - y + (s * ⟪v, x⟫) • ut u v t⟫ := by
    rw [inner_add_right, inner_smul_right]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have h4 : r * ‖z - y‖ ^ 2 / (2 * ‖y‖) ≤ r / 2 * s ^ 2 * ‖x‖ := by
    rw [hyn, div_le_iff₀ (by positivity)]
    have : ‖z - y‖ ^ 2 ≤ (|s| * ‖x‖) ^ 2 := by gcongr
    rw [mul_pow, sq_abs] at this
    have := mul_le_mul_of_nonneg_left this hr
    nlinarith
  have h5 : |⟪q y, z - y + (s * ⟪v, x⟫) • ut u v t⟫| ≤ M * (5 * s ^ 2 * ‖x‖) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (hM y) h3 (norm_nonneg _) hM0)
  linarith

lemma Phi_eq {u v : E} (h : ON u v) (t : ℝ) (x : E) : Phi g u v t x =
    g (rot u v t x) - (mc E)⁻¹ * ∫ y, g (rot u v t (P u y)) * ⟪P u y, x⟫ ∂bm E := by
  rw [Phi, Gf, ← rot_u h, cen_map hd.g_continuous]

lemma Dphi_eq {u v : E} (h : ON u v) (t : ℝ) (x : E) : Dphi q u v t x =
    -(⟪v, x⟫ * ⟪q (rot u v t x), ut u v t⟫) + (mc E)⁻¹ *
      ∫ y, ⟪q (rot u v t (P u y)), ut u v t⟫ * (⟪P u y, v⟫ * ⟪P u y, x⟫) ∂bm E := by
  rw [Dphi, ← rot_u h, hd.Cop_map]; ring

/-- The first-order expansion of `Phi`. This is Lemma 2 of the written proof with an explicit
error term. -/
lemma flow_estimate : ∃ K : ℝ, 0 ≤ K ∧ ∀ u v : E, ON u v → ∀ (t s : ℝ) (x : E), ⟪u, x⟫ = 0 →
    |Phi g u v (t + s) x - Phi g u v t x - s * Dphi q u v t x| ≤ K * s ^ 2 * ‖x‖ := by
  obtain ⟨K, hK0, hK⟩ := hd.g_flow
  have hm := mc_pos (E := E)
  set V := (bm E).real univ
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨K + (mc E)⁻¹ * (K * V), by positivity, fun u v h t s x hx => ?_⟩
  have cg := hd.g_continuous
  have cP := continuous_P u
  have cr : ∀ t, Continuous fun y => rot u v t y := fun t => ContinuousLinearMap.continuous _
  have i1 : ∀ t, Integrable (fun y => g (rot u v t (P u y)) * ⟪P u y, x⟫) (bm E) := fun t =>
    bm_integrable (by have := cr t; fun_prop)
  have i2 : Integrable (fun y => ⟪q (rot u v t (P u y)), ut u v t⟫ *
      (⟪P u y, v⟫ * ⟪P u y, x⟫)) (bm E) := by
    have c1 := hd.q_smul_continuous (Ψ := fun z => ⟪(rot u v t)⁻¹ z, v⟫ * ⟪(rot u v t)⁻¹ z, x⟫)
      (by have := (((rot u v t)⁻¹ : Q E) : E →L[ℝ] E).continuous; fun_prop) (by simp) (ut u v t)
    have c2 := c1.comp ((cr t).comp cP)
    refine bm_integrable ?_
    simpa [Function.comp_def] using c2
  rw [hd.Phi_eq h, hd.Phi_eq h, hd.Dphi_eq h]
  set A := ∫ y, g (rot u v (t + s) (P u y)) * ⟪P u y, x⟫ ∂bm E
  set B := ∫ y, g (rot u v t (P u y)) * ⟪P u y, x⟫ ∂bm E
  set C := ∫ y, ⟪q (rot u v t (P u y)), ut u v t⟫ * (⟪P u y, v⟫ * ⟪P u y, x⟫) ∂bm E
  have hI : |A - B + s * C| ≤ K * s ^ 2 * ‖x‖ * V := by
    have e : A - B + s * C = ∫ y, (g (rot u v (t + s) (P u y)) - g (rot u v t (P u y)) +
        s * (⟪v, P u y⟫ * ⟪q (rot u v t (P u y)), ut u v t⟫)) * ⟪P u y, x⟫ ∂bm E := by
      simp only [A, B, C]
      have i3 : Integrable (fun y => g (rot u v (t + s) (P u y)) * ⟪P u y, x⟫ -
          g (rot u v t (P u y)) * ⟪P u y, x⟫) (bm E) := (i1 _).sub (i1 _)
      rw [← integral_sub (i1 _) (i1 _), ← integral_const_mul,
        ← integral_add i3 (i2.const_mul s)]
      refine integral_congr_ae (.of_forall fun y => ?_)
      beta_reduce
      rw [real_inner_comm v]; ring
    rw [e, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le_const ?_
    filter_upwards [bm_ae] with y hy
    have h1 := (P_norm_le h.hu y).trans hy
    have h2 := hK u v h t s (P u y) (inner_P h.hu y)
    have h3 := abs_real_inner_le_norm (P u y) x
    rw [Real.norm_eq_abs, abs_mul]
    have h4 : K * s ^ 2 * ‖P u y‖ ≤ K * s ^ 2 := mul_le_of_le_one_right (by positivity) h1
    have h5 : ‖P u y‖ * ‖x‖ ≤ ‖x‖ := mul_le_of_le_one_left (norm_nonneg _) h1
    exact mul_le_mul (h2.trans h4) (h3.trans h5) (abs_nonneg _) (by positivity)
  have h1 := hK u v h t s x hx
  have e : g (rot u v (t + s) x) - (mc E)⁻¹ * A - (g (rot u v t x) - (mc E)⁻¹ * B) -
      s * (-(⟪v, x⟫ * ⟪q (rot u v t x), ut u v t⟫) + (mc E)⁻¹ * C) =
      (g (rot u v (t + s) x) - g (rot u v t x) + s * (⟪v, x⟫ * ⟪q (rot u v t x), ut u v t⟫)) -
        (mc E)⁻¹ * (A - B + s * C) := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos (inv_pos.2 hm)]
  have := mul_le_mul_of_nonneg_left hI (inv_pos.2 hm).le
  nlinarith

lemma hasDerivAt_Phi {u v : E} (h : ON u v) (t : ℝ) {x : E} (hx : ⟪u, x⟫ = 0) :
    HasDerivAt (fun t => Phi g u v t x) (Dphi q u v t x) t := by
  obtain ⟨K, hK0, hK⟩ := hd.flow_estimate
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun s : ℝ => s ^ 2) ?_
    (Asymptotics.isLittleO_pow_id one_lt_two)
  refine Asymptotics.IsBigO.of_bound (K * ‖x‖) (.of_forall fun s => ?_)
  have := hK u v h t s x hx
  rw [Real.norm_eq_abs, smul_eq_mul, Real.norm_of_nonneg (sq_nonneg s)]
  linarith

/-- The operator `Cop q u` is Lipschitz in the unit vector `u`. -/
lemma Cop_lip : ∃ L : ℝ, 0 ≤ L ∧ ∀ u u' : E, ‖u‖ = 1 → ‖u'‖ = 1 →
    ‖Cop q u - Cop q u'‖ ≤ L * ‖u - u'‖ := by
  obtain ⟨M, hM0, hM⟩ := hd.q_bdd
  have hr := hd.r0
  have hm := mc_pos (E := E)
  set V := (bm E).real univ
  have hV : 0 ≤ V := measureReal_nonneg
  have dn : ∀ z : E, ‖(innerSL ℝ z).smulRight z‖ = ‖z‖ ^ 2 := fun z => by
    rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, sq]
  -- the dyadic operator with a bounded coefficient
  have key : ∀ (z z' u u' : E), ‖z‖ ≤ 1 → ‖z'‖ ≤ 1 → ‖u‖ = 1 → ‖u'‖ = 1 →
      ‖⟪q z, u⟫ • (innerSL ℝ z).smulRight z - ⟪q z', u'⟫ • (innerSL ℝ z').smulRight z'‖ ≤
        (6 * r + 2 * M) * ‖z - z'‖ + M * ‖u - u'‖ := by
    intro z z' u u' hz hz' hu hu'
    have ib : ∀ a b : E, |⟪q a, b⟫| ≤ M * ‖b‖ := fun a b =>
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hM a) (norm_nonneg _))
    rcases eq_or_ne z 0 with rfl | hz0
    · have : (innerSL ℝ (0 : E)).smulRight (0 : E) = 0 := by ext; simp
      rw [this, smul_zero, zero_sub, norm_neg, norm_smul, dn, Real.norm_eq_abs, zero_sub, norm_neg]
      have h1 := ib z' u'
      rw [hu', mul_one] at h1
      have h2 : ‖z'‖ ^ 2 ≤ ‖z'‖ := by nlinarith [norm_nonneg z']
      have := mul_le_mul h1 h2 (sq_nonneg _) hM0
      have : 0 ≤ (6 * r + M) * ‖z'‖ := by positivity
      have : 0 ≤ M * ‖u - u'‖ := by positivity
      linarith
    rcases eq_or_ne z' 0 with rfl | hz0'
    · have : (innerSL ℝ (0 : E)).smulRight (0 : E) = 0 := by ext; simp
      rw [this, smul_zero, sub_zero, norm_smul, dn, Real.norm_eq_abs, sub_zero]
      have h1 := ib z u
      rw [hu, mul_one] at h1
      have h2 : ‖z‖ ^ 2 ≤ ‖z‖ := by nlinarith [norm_nonneg z]
      have := mul_le_mul h1 h2 (sq_nonneg _) hM0
      have : 0 ≤ (6 * r + M) * ‖z‖ := by positivity
      have : 0 ≤ M * ‖u - u'‖ := by positivity
      linarith
    have hzp := norm_pos_iff.2 hz0
    have e : ⟪q z, u⟫ • (innerSL ℝ z).smulRight z - ⟪q z', u'⟫ • (innerSL ℝ z').smulRight z' =
        ⟪q z - q z', u⟫ • (innerSL ℝ z).smulRight z + ⟪q z', u - u'⟫ • (innerSL ℝ z).smulRight z +
        ⟪q z', u'⟫ • ((innerSL ℝ (z - z')).smulRight z + (innerSL ℝ z').smulRight (z - z')) := by
      ext a
      simp only [sub_apply, smul_apply, add_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, inner_sub_left, inner_sub_right, map_sub]
      module
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have b1 : ‖⟪q z - q z', u⟫ • (innerSL ℝ z).smulRight z‖ ≤ 6 * r * ‖z - z'‖ := by
      rw [norm_smul, dn, Real.norm_eq_abs]
      have h1 := abs_real_inner_le_norm (q z - q z') u
      rw [hu, mul_one] at h1
      have h2 := h1.trans (hd.q_lip hz0 hz0')
      have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖z‖)
      have h4 : 6 * r * ‖z - z'‖ / ‖z‖ * ‖z‖ ^ 2 = 6 * r * ‖z - z'‖ * ‖z‖ := by field_simp
      rw [h4] at h3
      exact h3.trans (mul_le_of_le_one_right (by positivity) hz)
    have b2 : ‖⟪q z', u - u'⟫ • (innerSL ℝ z).smulRight z‖ ≤ M * ‖u - u'‖ := by
      rw [norm_smul, dn, Real.norm_eq_abs]
      have := mul_le_mul (ib z' (u - u')) (pow_le_one₀ (n := 2) (norm_nonneg z) hz)
        (sq_nonneg _) (by positivity)
      linarith
    have b3 : ‖⟪q z', u'⟫ • ((innerSL ℝ (z - z')).smulRight z +
        (innerSL ℝ z').smulRight (z - z'))‖ ≤ 2 * M * ‖z - z'‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have h1 := ib z' u'
      rw [hu', mul_one] at h1
      have h2 : ‖(innerSL ℝ (z - z')).smulRight z + (innerSL ℝ z').smulRight (z - z')‖ ≤
          2 * ‖z - z'‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_smulRight_apply,
          innerSL_apply_norm, innerSL_apply_norm]
        have := mul_le_mul_of_nonneg_left hz (norm_nonneg (z - z'))
        have := mul_le_mul_of_nonneg_right hz' (norm_nonneg (z - z'))
        linarith
      have := mul_le_mul h1 h2 (norm_nonneg _) hM0
      linarith
    have := norm_add_le (⟪q z - q z', u⟫ • (innerSL ℝ z).smulRight z)
      (⟪q z', u - u'⟫ • (innerSL ℝ z).smulRight z)
    linarith
  refine ⟨(mc E)⁻¹ * (((6 * r + 2 * M) * 2 + M) * V), by positivity, fun u u' hu hu' => ?_⟩
  rw [Cop, Cop, ← smul_sub, ← integral_sub (hd.Cop_integrable u) (hd.Cop_integrable u'),
    norm_smul, norm_neg, Real.norm_of_nonneg (inv_pos.2 hm).le, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hm).le
  have h1 : ∀ᵐ y ∂bm E, ‖⟪q (P u y), u⟫ • (innerSL ℝ (P u y)).smulRight (P u y) -
      ⟪q (P u' y), u'⟫ • (innerSL ℝ (P u' y)).smulRight (P u' y)‖ ≤
      ((6 * r + 2 * M) * 2 + M) * ‖u - u'‖ := by
    filter_upwards [bm_ae] with y hy
    refine (key _ _ u u' ((P_norm_le hu y).trans hy) ((P_norm_le hu' y).trans hy) hu hu').trans ?_
    have h2 : ‖P u y - P u' y‖ ≤ 2 * ‖u - u'‖ := by
      have e : P u y - P u' y = ⟪u' - u, y⟫ • u + ⟪u', y⟫ • (u' - u) := by
        simp only [P, inner_sub_left]; module
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, hu, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
        norm_sub_rev u u']
      have h3 := abs_real_inner_le_norm (u' - u) y
      have h4 := abs_real_inner_le_norm u' y
      rw [hu', one_mul] at h4
      have h5 := mul_le_mul_of_nonneg_left hy (norm_nonneg (u' - u))
      have h6 := mul_le_mul_of_nonneg_right (h4.trans hy) (norm_nonneg (u' - u))
      linarith
    have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 6 * r + 2 * M)
    linarith
  refine (norm_integral_le_of_norm_le_const h1).trans (le_of_eq ?_)
  ring

end Data

end SymmetricProjections
