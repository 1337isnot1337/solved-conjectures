import Conjectures.SymmetricProjections.Variation
import Conjectures.SymmetricProjections.SimplexFalse
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Order.Filter.Ultrafilter.Defs

/-!
# Smoothed second derivatives at the maximum points

The function `g - ⟪cen g u, ·⟫` is only of class `C^{1,1}`, so it may have no second derivative at a
maximum point. The written proof uses weak second derivatives. Here they are limits of the integrals
`BB`, along an ultrafilter. An integration by parts shows that the limits are symmetric bilinear
forms, and the first-order equation passes to the limit (`Data.exists_forms`).
-/

set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace SymmetricProjections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The weight `⟪s, a⟫ (1 - ‖s‖ ^ 2) ^ 2`. -/
noncomputable def wt (a s : E) : ℝ := ⟪s, a⟫ * (1 - ‖s‖ ^ 2) ^ 2

/-- The derivative of the weight `wt a` in the direction `z`. -/
noncomputable def dw (z a s : E) : ℝ :=
  ⟪z, a⟫ * (1 - ‖s‖ ^ 2) ^ 2 - 4 * (1 - ‖s‖ ^ 2) * ⟪s, z⟫ * ⟪s, a⟫

lemma dw_symm (z a s : E) : dw z a s = dw a z s := by
  rw [dw, dw, real_inner_comm]; ring

lemma wt_continuous (a : E) : Continuous (wt a) := by unfold wt; fun_prop

lemma dw_continuous (z a : E) : Continuous (dw z a) := by unfold dw; fun_prop

lemma wt_le (a : E) {s : E} (hs : ‖s‖ ≤ 1) : |wt a s| ≤ ‖a‖ := by
  have h1 := abs_real_inner_le_norm s a
  have h2 : 0 ≤ (1 - ‖s‖ ^ 2) := by nlinarith [norm_nonneg s]
  have h3 : (1 - ‖s‖ ^ 2) ^ 2 ≤ 1 := pow_le_one₀ h2 (by linarith [sq_nonneg ‖s‖])
  rw [wt, abs_mul, abs_of_nonneg (a := (1 - ‖s‖ ^ 2) ^ 2) (sq_nonneg _)]
  have h4 : |⟪s, a⟫| ≤ ‖a‖ :=
    h1.trans ((mul_le_mul_of_nonneg_right hs (norm_nonneg a)).trans (one_mul _).le)
  exact (mul_le_mul h4 h3 (sq_nonneg _) (norm_nonneg a)).trans (mul_one _).le

lemma hasDerivAt_pos_sq (t : ℝ) : HasDerivAt (fun t : ℝ => (max t 0) ^ 2) (2 * max t 0) t := by
  rcases lt_trichotomy t 0 with h | h | h
  · rw [max_eq_right h.le, mul_zero]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with s hs
    rw [max_eq_right (le_of_lt hs)]; ring
  · subst h
    rw [max_self, mul_zero, hasDerivAt_iff_isLittleO]
    have h1 : (fun s : ℝ => s ^ 2) =o[𝓝 0] fun s => s := by
      simpa using Asymptotics.isLittleO_pow_id (𝕜 := ℝ) one_lt_two
    refine Asymptotics.IsBigO.trans_isLittleO
      (Asymptotics.IsBigO.of_bound 1 (.of_forall fun s => ?_)) (by simpa using h1)
    simp only [max_self, smul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, one_mul, Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rcases le_total s 0 with h | h
    · rw [max_eq_right h, abs_zero]; exact abs_nonneg s
    · rw [max_eq_left h]
  · rw [max_eq_left h.le]
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with s hs
    rw [max_eq_left (le_of_lt hs)]

variable [MeasurableSpace E] [BorelSpace E]

lemma bm_integrableOn {F : Type*} [NormedAddCommGroup F] {f : E → F}
    (hf : ContinuousOn f (Metric.closedBall 0 1)) : Integrable f (bm E) :=
  hf.integrableOn_compact (isCompact_closedBall _ _)

/-- Integration by parts in the unit ball against the weight `wt a`. -/
lemma by_parts {f : E → ℝ} {G : E → E} (hf : Continuous f)
    (hG : ContinuousOn G (Metric.closedBall 0 1))
    (hfG : ∀ s, ‖s‖ ≤ 1 → HasFDerivAt f (innerSL ℝ (G s)) s) (z a : E) :
    ∫ s, f s * dw z a s ∂bm E = -∫ s, ⟪G s, z⟫ * wt a s ∂bm E := by
  set ψ : E → ℝ := fun s => ⟪s, a⟫ * (max (1 - ‖s‖ ^ 2) 0) ^ 2 with hψ
  set ψ' : E → ℝ := fun s => ⟪z, a⟫ * (max (1 - ‖s‖ ^ 2) 0) ^ 2 -
    4 * max (1 - ‖s‖ ^ 2) 0 * ⟪s, z⟫ * ⟪s, a⟫ with hψ'
  have hψc : Continuous ψ := by simp only [hψ]; fun_prop
  have hψ'c : Continuous ψ' := by simp only [hψ']; fun_prop
  have hin : ∀ s ∈ Metric.closedBall (0 : E) 1, max (1 - ‖s‖ ^ 2) 0 = 1 - ‖s‖ ^ 2 := by
    intro s hs
    rw [mem_closedBall_zero_iff] at hs
    exact max_eq_left (by nlinarith [norm_nonneg s])
  have hout : ∀ s ∉ Metric.closedBall (0 : E) 1, max (1 - ‖s‖ ^ 2) 0 = 0 := by
    intro s hs
    rw [mem_closedBall_zero_iff, not_le] at hs
    exact max_eq_right (by nlinarith)
  have hψ0 : ∀ s ∉ Metric.closedBall (0 : E) 1, ψ s = 0 := fun s hs => by
    simp only [hψ]; rw [hout s hs]; ring
  have hψ'0 : ∀ s ∉ Metric.closedBall (0 : E) 1, ψ' s = 0 := fun s hs => by
    simp only [hψ']; rw [hout s hs]; ring
  have hsupp : tsupport ψ ⊆ Metric.closedBall 0 1 := by
    refine closure_minimal (fun s hs => ?_) Metric.isClosed_closedBall
    by_contra h
    exact hs (hψ0 s h)
  have hderiv : ∀ s, HasLineDerivAt ℝ ψ (ψ' s) s z := by
    intro s
    have h1 : HasDerivAt (fun t : ℝ => ⟪s + t • z, a⟫) ⟪z, a⟫ 0 := by
      have e : (fun t : ℝ => ⟪s + t • z, a⟫) = fun t => ⟪s, a⟫ + t * ⟪z, a⟫ := by
        ext t; rw [inner_add_left, inner_smul_left]; rfl
      rw [e]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ⟪z, a⟫).const_add ⟪s, a⟫
    have h2 : HasDerivAt (fun t : ℝ => 1 - ‖s + t • z‖ ^ 2) (-(2 * ⟪s, z⟫)) 0 := by
      have e : (fun t : ℝ => 1 - ‖s + t • z‖ ^ 2) =
          fun t => 1 - (‖s‖ ^ 2 + t * (2 * ⟪s, z⟫) + t ^ 2 * ‖z‖ ^ 2) := by
        ext t
        rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        ring
      rw [e]
      have h3 := ((((hasDerivAt_id (0 : ℝ)).mul_const (2 * ⟪s, z⟫)).const_add (‖s‖ ^ 2)).add
        ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖z‖ ^ 2))).const_sub 1
      refine h3.congr_deriv ?_
      norm_num
    have h3 := HasDerivAt.comp (0 : ℝ) (h₂ := fun t : ℝ => (max t 0) ^ 2)
      (hasDerivAt_pos_sq _) h2
    have h4 := h1.mul h3
    refine h4.congr_deriv ?_
    simp only [Function.comp, zero_smul, add_zero, hψ']
    ring
  have key := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure E)) (B := ContinuousLinearMap.mul ℝ ℝ) (f := f)
    (f' := fun s => ⟪G s, z⟫) (g := ψ) (g' := ψ') (v := z) ?_ ?_ ?_ ?_ fun s _ => hderiv s
  · have r1 : ∫ s, f s * dw z a s ∂bm E = ∫ s, f s * ψ' s := by
      rw [bm, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.closedBall (0 : E) 1)
        (f := fun s => f s * ψ' s) fun s hs => by rw [hψ'0 s hs, mul_zero]]
      refine setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun s hs => ?_
      simp only [hψ', dw]; rw [hin s hs]
    have r2 : ∫ s, ⟪G s, z⟫ * wt a s ∂bm E = ∫ s, ⟪G s, z⟫ * ψ s := by
      rw [bm, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.closedBall (0 : E) 1)
        (f := fun s => ⟪G s, z⟫ * ψ s) fun s hs => by rw [hψ0 s hs, mul_zero]]
      refine setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun s hs => ?_
      simp only [hψ, wt]; rw [hin s hs]
    rw [r1, r2]
    exact key
  · have h1 : IntegrableOn (fun s => ⟪G s, z⟫ * ψ s) (Metric.closedBall 0 1) :=
      ((hG.inner continuousOn_const).mul hψc.continuousOn).integrableOn_compact
        (isCompact_closedBall _ _)
    refine (integrableOn_iff_integrable_of_support_subset fun s hs => ?_).1 h1
    by_contra h
    exact hs (by simp only; rw [hψ0 s h, map_zero])
  · refine (hf.mul hψ'c).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E) 1) fun s hs => ?_
    rw [Pi.mul_apply, hψ'0 s hs, mul_zero]
  · refine (hf.mul hψc).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E) 1) fun s hs => ?_
    rw [Pi.mul_apply, hψ0 s hs, mul_zero]
  · intro s hs
    exact (hfG s (by simpa using hsupp hs)).hasLineDerivAt z

lemma wt_moment (hE : 0 < Module.finrank ℝ E) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ a b : E, ∫ s, ⟪s, a⟫ * wt b s ∂bm E = κ * ⟪a, b⟫ := by
  have : Nontrivial E := Module.finrank_pos_iff.1 hE
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  have hc : ∀ p : E, Continuous fun s : E => ⟪s, p⟫ ^ 2 * (1 - ‖s‖ ^ 2) ^ 2 := fun p => by fun_prop
  set κ := ∫ s : E, ⟪s, e⟫ ^ 2 * (1 - ‖s‖ ^ 2) ^ 2 ∂bm E with hκ
  have hquad : ∀ p : E, ∫ s : E, ⟪s, p⟫ ^ 2 * (1 - ‖s‖ ^ 2) ^ 2 ∂bm E = κ * ‖p‖ ^ 2 := by
    intro p
    obtain ⟨φ, h, -⟩ := exists_Q_map (a := ‖p‖ • e) (b := p) (by simp [norm_smul, he])
    rw [← bm_comp φ fun s => ⟪s, p⟫ ^ 2 * (1 - ‖s‖ ^ 2) ^ 2]
    simp_rw [Q_norm]
    have : ∀ s : E, ⟪φ s, p⟫ = ‖p‖ * ⟪s, e⟫ := fun s => by
      conv_lhs => rw [← h]
      rw [Q_inner, inner_smul_right]
    simp_rw [this, mul_pow, mul_assoc]
    rw [integral_const_mul, hκ]; ring
  refine ⟨κ, ?_, fun a b => ?_⟩
  · refine bm_pos (a := (1 / 2 : ℝ) • e) (hc e) (fun x => by positivity) ?_ ?_
    · rw [norm_smul, he]; norm_num
    · rw [inner_smul_left, real_inner_self_eq_norm_sq, norm_smul, he]; norm_num
  · have h1 := hquad (a + b)
    have e1 : ∀ s : E, ⟪s, a + b⟫ ^ 2 * (1 - ‖s‖ ^ 2) ^ 2 = (⟪s, a⟫ ^ 2 * (1 - ‖s‖ ^ 2) ^ 2 +
        ⟪s, b⟫ ^ 2 * (1 - ‖s‖ ^ 2) ^ 2) + 2 * (⟪s, a⟫ * wt b s) := fun s => by
      rw [inner_add_right, wt]; ring
    simp_rw [e1] at h1
    have hw := wt_continuous b
    rw [integral_add (bm_integrable (by fun_prop)) (bm_integrable (by fun_prop)),
      integral_add (bm_integrable (hc a)) (bm_integrable (hc b)), integral_const_mul, hquad, hquad,
      norm_add_sq_real] at h1
    linarith

lemma wt_map (φ : Q E) (a s : E) : wt (φ a) (φ s) = wt a s := by
  rw [wt, wt, Q_inner, Q_norm]

lemma dw_map (φ : Q E) (z a s : E) : dw (φ z) (φ a) (φ s) = dw z a s := by
  simp only [dw, Q_inner, Q_norm]

lemma wt_integral (a : E) : ∫ s, wt a s ∂bm E = 0 := by
  have h1 := bm_comp (E := E) (-1 : Q E) (wt a)
  have h2 : ∀ s : E, wt a ((-1 : Q E) s) = -wt a s := by
    intro s
    have : (-1 : Q E) s = -s := rfl
    rw [this, wt, wt, inner_neg_left, norm_neg]; ring
  simp_rw [h2] at h1
  rw [integral_neg] at h1
  linarith

/-! ### The smoothed second derivative -/

/-- The function whose second derivative at the maximum points is used. The number `e` is the
maximum value. -/
noncomputable def fs (g : E → ℝ) (u : E) (e : ℝ) (x : E) : ℝ := Gf g u (P u x) - e * ‖P u x‖

/-- The smoothed second derivative at the scale `ε`. -/
noncomputable def BB (g : E → ℝ) (u : E) (e ε : ℝ) (p z a : E) : ℝ :=
  -((ε ^ 2)⁻¹ * ∫ s, fs g u e (p + ε • s) * dw z a s ∂bm E)

/-- The gradient of `fs`. -/
noncomputable def Gs (g : E → ℝ) (q : E → E) (u : E) (e : ℝ) (x : E) : E :=
  P u (q (P u x) - cen g u) - (e * ‖P u x‖⁻¹) • P u x

lemma BB_symm (g : E → ℝ) (u : E) (e ε : ℝ) (p z a : E) :
    BB g u e ε p z a = BB g u e ε p a z := by
  simp only [BB, dw_symm z a]

lemma fs_map {g : E → ℝ} {u : E} (hu : ‖u‖ = 1) (e : ℝ) {φ : Q E} (hφ : φ ∈ Gam g u) (x : E) :
    fs g u e (φ x) = fs g u e x := by
  rw [fs, fs, P_map' hφ.1, Q_norm, hφ.2 _ (inner_P hu x)]

lemma BB_map {g : E → ℝ} {u : E} (hu : ‖u‖ = 1) (e ε : ℝ) {φ : Q E} (hφ : φ ∈ Gam g u)
    (p z a : E) : BB g u e ε (φ p) (φ z) (φ a) = BB g u e ε p z a := by
  rw [BB, BB, ← bm_comp φ]
  simp_rw [dw_map, ← map_smul, ← map_add, fs_map hu e hφ]

namespace Data

variable {g : E → ℝ} {q : E → E} {r : ℝ} (hd : Data g q r)
include hd

lemma fs_continuous (u : E) (e : ℝ) : Continuous (fs g u e) := by
  have h1 := Gf_continuous₂ hd.g_continuous
  have h2 := continuous_P u
  unfold fs
  exact (h1.comp (continuous_const.prodMk h2)).sub (continuous_const.mul h2.norm)

lemma fs_hasFDerivAt {u : E} (hu : ‖u‖ = 1) (e : ℝ) {x : E} (hx : P u x ≠ 0) :
    HasFDerivAt (fs g u e) (innerSL ℝ (Gs g q u e x)) x := by
  have h1 : HasFDerivAt (P u)
      (ContinuousLinearMap.id ℝ E - (innerSL ℝ u).smulRight u) x :=
    (ContinuousLinearMap.id ℝ E - (innerSL ℝ u).smulRight u).hasFDerivAt
  have h2 : HasFDerivAt (fun y : E => ‖y‖) (innerSL ℝ (‖P u x‖⁻¹ • P u x)) (P u x) := by
    have h3 := (hasStrictFDerivAt_norm_sq (P u x)).hasFDerivAt.sqrt
      (pow_ne_zero 2 (norm_ne_zero_iff.2 hx))
    simp_rw [Real.sqrt_sq (norm_nonneg _)] at h3
    refine h3.congr_fderiv (ContinuousLinearMap.ext fun y => ?_)
    simp only [smul_apply, innerSL_apply_apply, inner_smul_left, conj_trivial, smul_eq_mul,
      nsmul_eq_mul]
    field_simp
    simp
  have h3 := ((hd.g_hasFDerivAt hx).sub (innerSL ℝ (cen g u)).hasFDerivAt).sub (h2.const_mul e)
  refine (h3.comp x h1).congr_fderiv (ContinuousLinearMap.ext fun y => ?_)
  have e1 : (ContinuousLinearMap.id ℝ E - (innerSL ℝ u).smulRight u) y = P u y := rfl
  rw [ContinuousLinearMap.comp_apply, e1, innerSL_apply_apply, Gs, inner_sub_left, inner_P_comm,
    inner_smul_left, inner_P_comm u x]
  simp only [sub_apply, smul_apply, innerSL_apply_apply, inner_smul_left, inner_sub_left,
    conj_trivial, smul_eq_mul]
  rw [inner_P_of_orth x (inner_P hu y)]
  ring

/-- The gradient of `fs` is small near a maximum point. -/
lemma Gs_le {u p : E} (hu : ‖u‖ = 1) (hp : MaxPt g u p) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2)
    {s : E} (hs : ‖s‖ ≤ 1) : P u (p + ε • s) ≠ 0 ∧
      ‖Gs g q u (Gf g u p) (p + ε • s)‖ ≤ (6 * r + 2 * |Gf g u p|) * ε := by
  have hr := hd.r0
  set y := P u (p + ε • s) with hy
  set e := Gf g u p
  have hyp : ‖p - y‖ ≤ ε := by
    have : p - y = -(ε • P u s) := by rw [hy, P_add, P_smul, P_of_orth hp.hux]; abel
    rw [this, norm_neg, norm_smul, Real.norm_of_nonneg hε.le]
    exact (mul_le_mul_of_nonneg_left ((P_norm_le hu s).trans hs) hε.le).trans (mul_one ε).le
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, sub_zero, hp.hx] at hyp
    linarith
  have hp0 : p ≠ 0 := by rw [← norm_ne_zero_iff, hp.hx]; exact one_ne_zero
  refine ⟨hy0, ?_⟩
  have hzero : P u (q p - cen g u) = e • p := by
    rw [← sub_eq_zero]
    set d := P u (q p - cen g u) - e • p with hd'
    have hdu : ⟪u, d⟫ = 0 := by
      rw [hd', inner_sub_right, inner_P hu, inner_smul_right, hp.hux]; ring
    refine inner_self_eq_zero (𝕜 := ℝ).1 ?_
    nth_rw 1 [hd']
    rw [inner_sub_left, inner_P_of_orth _ hdu, inner_smul_left, inner_sub_left,
      hd.maxPt_grad hp hdu]
    simp [e]
  have hG : Gs g q u e (p + ε • s) =
      -P u (q p - q y) + e • (‖p‖⁻¹ • p - ‖y‖⁻¹ • y) := by
    have : P u (q y - cen g u) = P u (q p - cen g u) - P u (q p - q y) := by
      simp only [P, inner_sub_right, sub_smul]; abel
    rw [Gs, ← hy, this, hzero, hp.hx, inv_one, one_smul, smul_sub, mul_smul]
    abel
  rw [hG]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, norm_smul, Real.norm_eq_abs]
  have h1 := (P_norm_le hu (q p - q y)).trans (hd.q_lip hp0 hy0)
  have h2 := norm_normalize_sub_le hp0 hy0
  rw [hp.hx, div_one] at h1 h2
  have h3 := mul_le_mul_of_nonneg_left hyp (by linarith : 0 ≤ 6 * r)
  have h4 := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left hyp zero_le_two))
    (abs_nonneg e)
  rw [hp.hx, inv_one] at *
  linarith

lemma Gs_continuousOn {u p : E} (hu : ‖u‖ = 1) (hp : MaxPt g u p) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1 / 2) :
    ContinuousOn (fun s => Gs g q u (Gf g u p) (p + ε • s)) (Metric.closedBall 0 1) := by
  intro s hs
  rw [mem_closedBall_zero_iff] at hs
  have h0 := (hd.Gs_le hu hp hε hε1 hs).1
  have hP : Continuous fun s : E => P u (p + ε • s) := by
    have := continuous_P u; fun_prop
  have h1 : ContinuousAt (fun s => q (P u (p + ε • s))) s :=
    ContinuousAt.comp (f := fun s : E => P u (p + ε • s)) (hd.q_continuousAt h0) hP.continuousAt
  refine ContinuousAt.continuousWithinAt ?_
  unfold Gs
  exact ((continuous_P u).continuousAt.comp (h1.sub continuousAt_const)).sub
    ((continuousAt_const.mul (hP.norm.continuousAt.inv₀ (norm_ne_zero_iff.2 h0))).smul
      hP.continuousAt)

/-- The smoothed second derivative in terms of the gradient. -/
lemma BB_eq {u p : E} (hu : ‖u‖ = 1) (hp : MaxPt g u p) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (z a : E) : BB g u (Gf g u p) ε p z a =
      ε⁻¹ * ∫ s, ⟪Gs g q u (Gf g u p) (p + ε • s), z⟫ * wt a s ∂bm E := by
  have hc : Continuous fun s : E => fs g u (Gf g u p) (p + ε • s) :=
    (hd.fs_continuous u _).comp (by fun_prop)
  have h1 := by_parts (f := fun s => fs g u (Gf g u p) (p + ε • s))
    (G := fun s => ε • Gs g q u (Gf g u p) (p + ε • s)) hc
    ((hd.Gs_continuousOn hu hp hε hε1).const_smul ε) (fun s hs => ?_) z a
  · rw [BB, h1]
    simp_rw [inner_smul_left, conj_trivial, mul_assoc]
    rw [integral_const_mul]
    field_simp
  · have h2 := hd.fs_hasFDerivAt hu (Gf g u p) (hd.Gs_le hu hp hε hε1 hs).1
    have h3 : HasFDerivAt (fun s : E => p + ε • s) (ε • ContinuousLinearMap.id ℝ E) s :=
      ((hasFDerivAt_id s).const_smul ε).const_add p
    refine (h2.comp s h3).congr_fderiv (ContinuousLinearMap.ext fun y => ?_)
    simp

lemma BB_le {u p : E} (hu : ‖u‖ = 1) (hp : MaxPt g u p) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (z a : E) : |BB g u (Gf g u p) ε p z a| ≤
      (6 * r + 2 * |Gf g u p|) * ‖z‖ * ‖a‖ * (bm E).real univ := by
  have hr := hd.r0
  have h1 : ‖∫ s, ⟪Gs g q u (Gf g u p) (p + ε • s), z⟫ * wt a s ∂bm E‖ ≤
      ((6 * r + 2 * |Gf g u p|) * ε * ‖z‖ * ‖a‖) * (bm E).real univ := by
    refine norm_integral_le_of_norm_le_const ?_
    filter_upwards [bm_ae (E := E)] with s hs
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul ?_ (wt_le a hs) (abs_nonneg _) (by positivity)
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hd.Gs_le hu hp hε hε1 hs).2 (norm_nonneg _))
  rw [hd.BB_eq hu hp hε hε1, abs_mul, abs_of_pos (inv_pos.2 hε), inv_mul_le_iff₀ hε,
    ← Real.norm_eq_abs]
  refine h1.trans (le_of_eq (by ring))

lemma BB_add (u : E) (e ε : ℝ) (p z z' a : E) :
    BB g u e ε p (z + z') a = BB g u e ε p z a + BB g u e ε p z' a := by
  have hc : Continuous fun s : E => fs g u e (p + ε • s) :=
    (hd.fs_continuous u _).comp (by fun_prop)
  have e1 : ∀ s, fs g u e (p + ε • s) * dw (z + z') a s =
      fs g u e (p + ε • s) * dw z a s + fs g u e (p + ε • s) * dw z' a s := fun s => by
    simp only [dw, inner_add_left, inner_add_right]; ring
  simp_rw [BB, e1]
  have i1 : ∀ z, Integrable (fun s => fs g u e (p + ε • s) * dw z a s) (bm E) := fun z =>
    bm_integrable (hc.mul (dw_continuous _ _))
  rw [integral_add (i1 z) (i1 z')]
  ring

omit hd in
lemma BB_smul (u : E) (e ε : ℝ) (p : E) (c : ℝ) (z a : E) :
    BB g u e ε p (c • z) a = c * BB g u e ε p z a := by
  have e1 : ∀ s, fs g u e (p + ε • s) * dw (c • z) a s =
      c * (fs g u e (p + ε • s) * dw z a s) := fun s => by
    simp only [dw, inner_smul_left, inner_smul_right, conj_trivial]; ring
  simp_rw [BB, e1]
  rw [integral_const_mul]
  ring

/-- The first-order equation for the smoothed second derivative, up to an error of order `ε`. -/
lemma BB_first_order {u p : E} (hu : ‖u‖ = 1) (hp : MaxPt g u p) {κ : ℝ}
    (hκ : ∀ a b : E, ∫ s, ⟪s, a⟫ * wt b s ∂bm E = κ * ⟪a, b⟫) {v : E} (hv : ⟪u, v⟫ = 0)
    (hpv : ⟪p, v⟫ = 0) {M : E →L[ℝ] E} (hM : Skew M u) {χ : E → ℝ} (hχ : Continuous χ)
    (h : ∀ x, ⟪u, x⟫ = 0 → x ≠ 0 →
      ⟪q x - cen g u, M x⟫ + ⟪⟪q x, u⟫ • x + Cop q u x, v⟫ = χ x) (a : E) :
    ∃ K : ℝ, ∀ ε, 0 < ε → ε ≤ 1 / 2 →
      |BB g u (Gf g u p) ε p (M p) a + κ * ⟪⟪q p, u⟫ • v + Cop q u v, a⟫ -
        ε⁻¹ * ∫ s, χ (P u (p + ε • s)) * wt a s ∂bm E| ≤ K * ε := by
  have hr := hd.r0
  set e := Gf g u p with he
  set K := (((6 * r + 2 * |e|) * ‖M‖ + 6 * r * ‖v‖) * ‖a‖) * (bm E).real univ with hK
  refine ⟨K, fun ε hε hε1 => ?_⟩
  have hp0 : p ≠ 0 := by rw [← norm_ne_zero_iff, hp.hx]; exact one_ne_zero
  have hw := wt_continuous a
  set G := fun s => Gs g q u e (p + ε • s) with hG
  have hGc := hd.Gs_continuousOn hu hp hε hε1
  have hP : Continuous fun s : E => P u (p + ε • s) := by
    have := continuous_P u; fun_prop
  have hχc : Continuous fun s : E => χ (P u (p + ε • s)) := hχ.comp hP
  -- the pointwise identity
  have pt : ∀ s, ‖s‖ ≤ 1 → ε⁻¹ * (⟪G s, M p⟫ * wt a s) + ⟪q p, u⟫ * (⟪s, v⟫ * wt a s) +
      ⟪s, Cop q u v⟫ * wt a s + ε⁻¹ * ⟪Cop q u p, v⟫ * wt a s -
      ε⁻¹ * (χ (P u (p + ε • s)) * wt a s) =
      (⟪q p - q (P u (p + ε • s)), u⟫ * ⟪s, v⟫ - ⟪G s, M s⟫) * wt a s := by
    intro s hs
    have hy0 := (hd.Gs_le hu hp hε hε1 hs).1
    set y := P u (p + ε • s) with hy
    have h1 := h y (inner_P hu _) hy0
    have e1 : M y = M p + ε • M s := by
      rw [hy, P, map_sub, map_smul, hM.zero, smul_zero, sub_zero, map_add, map_smul]
    have e2 : ⟪G s, M y⟫ = ⟪q y - cen g u, M y⟫ := by
      simp only [hG]
      rw [Gs, ← hy, inner_sub_left, inner_P_of_orth _ (hM.orth y), inner_smul_left, hM.self]
      simp
    have e3 : ⟪y, v⟫ = ε * ⟪s, v⟫ := by
      rw [hy, inner_P_of_orth _ hv, inner_add_left, hpv, inner_smul_left]; simp
    have e4 : ⟪Cop q u y, v⟫ = ⟪Cop q u p, v⟫ + ε * ⟪s, Cop q u v⟫ := by
      rw [hy, hd.Cop_symm, inner_P_of_orth _ (hd.Cop_orth hu v), inner_add_left, inner_smul_left,
        hd.Cop_symm]
      simp
    rw [← e2, e1, inner_add_right, inner_smul_right, inner_add_left, inner_smul_left, e3, e4] at h1
    rw [← h1, inner_sub_left]
    simp only [conj_trivial]
    field_simp
    ring
  -- integration
  have i1 : Integrable (fun s => ε⁻¹ * (⟪G s, M p⟫ * wt a s)) (bm E) :=
    bm_integrableOn (continuousOn_const.mul ((hGc.inner continuousOn_const).mul hw.continuousOn))
  have i2 : Integrable (fun s => ⟪q p, u⟫ * (⟪s, v⟫ * wt a s)) (bm E) :=
    bm_integrable (by fun_prop)
  have i3 : Integrable (fun s => ⟪s, Cop q u v⟫ * wt a s) (bm E) := bm_integrable (by fun_prop)
  have i4 : Integrable (fun s => ε⁻¹ * ⟪Cop q u p, v⟫ * wt a s) (bm E) :=
    bm_integrable (by fun_prop)
  have i5 : Integrable (fun s => ε⁻¹ * (χ (P u (p + ε • s)) * wt a s)) (bm E) :=
    bm_integrable (by fun_prop)
  have i12 : Integrable (fun s => ε⁻¹ * (⟪G s, M p⟫ * wt a s) + ⟪q p, u⟫ * (⟪s, v⟫ * wt a s))
    (bm E) := i1.add i2
  have i123 : Integrable (fun s => ε⁻¹ * (⟪G s, M p⟫ * wt a s) + ⟪q p, u⟫ * (⟪s, v⟫ * wt a s) +
    ⟪s, Cop q u v⟫ * wt a s) (bm E) := i12.add i3
  have i1234 : Integrable (fun s => ε⁻¹ * (⟪G s, M p⟫ * wt a s) + ⟪q p, u⟫ * (⟪s, v⟫ * wt a s) +
    ⟪s, Cop q u v⟫ * wt a s + ε⁻¹ * ⟪Cop q u p, v⟫ * wt a s) (bm E) := i123.add i4
  have hsum : BB g u e ε p (M p) a + κ * ⟪⟪q p, u⟫ • v + Cop q u v, a⟫ -
      ε⁻¹ * ∫ s, χ (P u (p + ε • s)) * wt a s ∂bm E =
      ∫ s, (⟪q p - q (P u (p + ε • s)), u⟫ * ⟪s, v⟫ - ⟪G s, M s⟫) * wt a s ∂bm E := by
    have h1 := integral_congr_ae (μ := bm E) (by
      filter_upwards [bm_ae (E := E)] with s hs using pt s hs)
    rw [integral_sub i1234 i5, integral_add i123 i4, integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, wt_integral, hκ, hκ, mul_zero, add_zero] at h1
    rw [← h1, hd.BB_eq hu hp hε hε1, inner_add_left, inner_smul_left]
    simp only [conj_trivial, hG]
    ring
  rw [hsum, ← Real.norm_eq_abs]
  have hbound : ‖∫ s, (⟪q p - q (P u (p + ε • s)), u⟫ * ⟪s, v⟫ - ⟪G s, M s⟫) * wt a s ∂bm E‖ ≤
      (((6 * r + 2 * |e|) * ε * ‖M‖ + 6 * r * ε * ‖v‖) * ‖a‖) * (bm E).real univ := by
    refine norm_integral_le_of_norm_le_const ?_
    filter_upwards [bm_ae (E := E)] with s hs
    obtain ⟨hy0, hGs⟩ := hd.Gs_le hu hp hε hε1 hs
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul ?_ (wt_le a hs) (abs_nonneg _) (by positivity)
    refine (abs_sub _ _).trans ?_
    have j1 : |⟪G s, M s⟫| ≤ (6 * r + 2 * |e|) * ε * ‖M‖ := by
      refine (abs_real_inner_le_norm _ _).trans (mul_le_mul hGs ?_ (norm_nonneg _) (by positivity))
      exact (M.le_opNorm s).trans
        ((mul_le_mul_of_nonneg_left hs (norm_nonneg _)).trans (mul_one _).le)
    have j2 : |⟪q p - q (P u (p + ε • s)), u⟫| ≤ 6 * r * ε := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hu, mul_one]
      refine (hd.q_lip hp0 hy0).trans ?_
      rw [hp.hx, div_one]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      have : p - P u (p + ε • s) = -(ε • P u s) := by
        rw [P_add, P_smul, P_of_orth hp.hux]; abel
      rw [this, norm_neg, norm_smul, Real.norm_of_nonneg hε.le]
      exact (mul_le_mul_of_nonneg_left ((P_norm_le hu s).trans hs) hε.le).trans (mul_one ε).le
    have j3 : |⟪s, v⟫| ≤ ‖v‖ := (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right hs (norm_nonneg _)).trans (one_mul _).le)
    rw [abs_mul]
    have := mul_le_mul j2 j3 (abs_nonneg _) (by positivity)
    linarith
  exact hbound.trans (le_of_eq (by rw [hK]; ring))

end Data

/-! ### The limit -/

/-- The scales `1 / (n + 2)`. -/
noncomputable def eps (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)

lemma eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity

lemma eps_le (n : ℕ) : eps n ≤ 1 / 2 := by
  unfold eps
  exact one_div_le_one_div_of_le two_pos (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])

lemma eps_lim : Tendsto eps (hyperfilter ℕ) (𝓝 0) := by
  have h1 : Tendsto eps atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    refine this.congr fun n => ?_
    simp only [Function.comp, eps]; push_cast; ring
  exact h1.mono_left (by rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite)

/-- A bounded sequence has a limit along the ultrafilter. -/
lemma exists_lim {f : ℕ → ℝ} {K : ℝ} (h : ∀ n, |f n| ≤ K) :
    ∃ l, Tendsto f (hyperfilter ℕ) (𝓝 l) := by
  obtain ⟨l, -, hl⟩ := (isCompact_Icc (a := -K) (b := K)).ultrafilter_le_nhds'
    ((hyperfilter ℕ).map f) (by
      rw [Ultrafilter.mem_map]
      exact univ_mem' fun n => abs_le.1 (h n))
  exact ⟨l, hl⟩

/-- The limit forms at the maximum points. -/
theorem Data.exists_forms {g : E → ℝ} {q : E → E} {r : ℝ} (hd : Data g q r)
    (hE : 0 < Module.finrank ℝ E) {u : E} (hu : ‖u‖ = 1) {ι : Type*} [Fintype ι] {x : ι → E}
    {e : ℝ} (hx : ∀ i, MaxPt g u (x i)) (he : ∀ i, Gf g u (x i) = e) :
    ∃ b : ι → E →ₗ[ℝ] E →ₗ[ℝ] ℝ, Forms (Gam g u) x b ∧ ∃ κ : ℝ, 0 < κ ∧
      ∀ v, ⟪u, v⟫ = 0 → ∀ (M : E →L[ℝ] E) (χ : E → ℝ), Skew M u → Continuous χ →
        (∀ φ ∈ Gam g u, ∀ x, ⟪u, x⟫ = 0 → χ (φ x) = χ x) →
        (∀ x, ⟪u, x⟫ = 0 → x ≠ 0 →
          ⟪q x - cen g u, M x⟫ + ⟪⟪q x, u⟫ • x + Cop q u x, v⟫ = χ x) →
        ∀ i, ⟪x i, v⟫ = 0 → ∀ φ ∈ Gam g u, φ (x i) = x i → ∀ z,
          b i (M (x i)) (φ z) + κ * ⟪⟪q (x i), u⟫ • v + Cop q u v, φ z⟫ =
            b i (M (x i)) z + κ * ⟪⟪q (x i), u⟫ • v + Cop q u v, z⟫ := by
  obtain ⟨κ, hκ0, hκ⟩ := wt_moment (E := E) hE
  have hex : ∀ i z a, ∃ l, Tendsto (fun n => BB g u e (eps n) (x i) z a) (hyperfilter ℕ) (𝓝 l) := by
    intro i z a
    refine exists_lim (K := (6 * r + 2 * |e|) * ‖z‖ * ‖a‖ * (bm E).real univ) fun n => ?_
    rw [← he i]
    exact hd.BB_le hu (hx i) (eps_pos n) (eps_le n) z a
  choose l hl using hex
  have hsymm : ∀ i z a, l i z a = l i a z := fun i z a =>
    tendsto_nhds_unique (hl i z a) (by simp_rw [BB_symm g u e _ _ z a]; exact hl i a z)
  have hadd : ∀ i z z' a, l i (z + z') a = l i z a + l i z' a := fun i z z' a =>
    tendsto_nhds_unique (hl i (z + z') a) (by
      simp_rw [hd.BB_add]; exact (hl i z a).add (hl i z' a))
  have hsmul : ∀ i (c : ℝ) z a, l i (c • z) a = c • l i z a := fun i c z a =>
    tendsto_nhds_unique (hl i (c • z) a) (by
      simp_rw [Data.BB_smul]; exact (hl i z a).const_mul c)
  refine ⟨fun i => LinearMap.mk₂ ℝ (l i) (hadd i) (hsmul i)
    (fun z a a' => by rw [hsymm, hadd, hsymm i a, hsymm i a'])
    (fun c z a => by rw [hsymm, hsmul, hsymm i a]), ⟨fun i z a => hsymm i z a, ?_⟩, κ, hκ0, ?_⟩
  · intro φ hφ i j hij z a
    refine tendsto_nhds_unique (hl j (φ z) (φ a)) ?_
    simp_rw [← hij, BB_map hu e _ hφ]
    exact hl i z a
  · intro v hv M χ hM hχ hχinv h i hiv φ hφ hφi z
    obtain ⟨K₁, h1⟩ := hd.BB_first_order hu (hx i) hκ hv hiv hM hχ h (φ z)
    obtain ⟨K₂, h2⟩ := hd.BB_first_order hu (hx i) hκ hv hiv hM hχ h z
    rw [he i] at h1 h2
    have hR : ∀ ε : ℝ, ∫ s, χ (P u (x i + ε • s)) * wt (φ z) s ∂bm E =
        ∫ s, χ (P u (x i + ε • s)) * wt z s ∂bm E := by
      intro ε
      rw [← bm_comp φ]
      refine integral_congr_ae (.of_forall fun s => ?_)
      simp only
      rw [wt_map]
      nth_rw 1 [← hφi]
      rw [← map_smul, ← map_add, P_map' hφ.1, hχinv φ hφ _ (inner_P hu _)]
    set c₁ := κ * ⟪⟪q (x i), u⟫ • v + Cop q u v, φ z⟫
    set c₂ := κ * ⟪⟪q (x i), u⟫ • v + Cop q u v, z⟫
    have l1 : Tendsto (fun n => (BB g u e (eps n) (x i) (M (x i)) (φ z) + c₁) -
        (BB g u e (eps n) (x i) (M (x i)) z + c₂)) (hyperfilter ℕ)
        (𝓝 ((l i (M (x i)) (φ z) + c₁) - (l i (M (x i)) z + c₂))) :=
      ((hl i _ _).add_const c₁).sub ((hl i _ _).add_const c₂)
    have l2 : Tendsto (fun n => (BB g u e (eps n) (x i) (M (x i)) (φ z) + c₁) -
        (BB g u e (eps n) (x i) (M (x i)) z + c₂)) (hyperfilter ℕ) (𝓝 0) := by
      refine squeeze_zero_norm (a := fun n => (K₁ + K₂) * eps n) (fun n => ?_)
        (by simpa using eps_lim.const_mul (K₁ + K₂))
      have a1 := abs_le.1 (h1 _ (eps_pos n) (eps_le n))
      have a2 := abs_le.1 (h2 _ (eps_pos n) (eps_le n))
      rw [hR] at a1
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
    exact sub_eq_zero.1 (tendsto_nhds_unique l1 l2)

end SymmetricProjections
