import Conjectures.LyonGammaMedian.Defs
import Conjectures.LyonGammaMedian.Xi
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# The integral representation of the gamma median

The substitution `t = x e^{-u}`, the parametrisation by `h`, the integrals `J n x` and the identity
`main_identity`, `∫₀^{ψ(x)} w₀(x,s) ds = K(x)/2`, from which `BergPedersen.lean` derives
`0 < m' < 1`, `m'' > 0` and `m(a) > a - 1/3`.
-/

namespace LyonGammaMedian

open Real Set Filter Topology MeasureTheory intervalIntegral

/-! ### The integral representation -/

/-- `e^{-x (u + e^{-u})}`. -/
noncomputable def E0 (x u : ℝ) : ℝ := exp (-x * (u + exp (-u)))

/-- `φ = log (x / m(x))`. -/
noncomputable def phi (x : ℝ) : ℝ := log (x / med x)

/-- `ψ = x φ`. -/
noncomputable def psi (x : ℝ) : ℝ := x * phi x

lemma med_eq_exp {x : ℝ} (hx : 0 < x) : med x = x * exp (-phi x) := by
  have hm := med_pos hx
  unfold phi
  rw [exp_neg, exp_log (div_pos hx hm)]
  have := hx.ne'; have := hm.ne'; field_simp

lemma subst_deriv (x u : ℝ) :
    HasDerivWithinAt (fun u => x * exp (-u)) (-(x * exp (-u))) univ u := by
  have := ((hasDerivAt_neg u).exp).const_mul x
  refine (this.congr_deriv ?_).hasDerivWithinAt
  ring

lemma subst_integrand {x u : ℝ} (hx : 0 < x) :
    |(-(x * exp (-u)))| • ker x (x * exp (-u)) = x ^ x * E0 x u := by
  have h1 : 0 < x * exp (-u) := mul_pos hx (exp_pos _)
  rw [abs_neg, abs_of_pos h1, smul_eq_mul]
  unfold ker E0
  have h2 : x * exp (-u) * (x * exp (-u)) ^ (x - 1) = (x * exp (-u)) ^ x := by
    rw [mul_comm, ← rpow_add_one h1.ne']; ring_nf
  rw [← mul_assoc, h2, mul_rpow hx.le (exp_pos _).le, ← exp_mul, mul_assoc, ← exp_add]
  ring_nf

lemma subst_injOn {x : ℝ} (hx : 0 < x) (s : Set ℝ) : InjOn (fun u => x * exp (-u)) s := by
  intro a _ b _ h
  have := exp_injective (mul_left_cancel₀ hx.ne' h)
  linarith

lemma subst_image_Ioi {x : ℝ} (hx : 0 < x) :
    (fun u => x * exp (-u)) '' Ioi (phi x) = Ioo 0 (med x) := by
  have hm := med_eq_exp hx
  ext t
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨mul_pos hx (exp_pos _), ?_⟩
    rw [hm]
    exact mul_lt_mul_of_pos_left (exp_lt_exp.2 (neg_lt_neg hu)) hx
  · rintro ⟨h0, h1⟩
    refine ⟨-log (t / x), ?_, ?_⟩
    · have h2 : t / x < exp (-phi x) := by
        rw [div_lt_iff₀ hx]; rw [hm] at h1; linarith
      have := (log_lt_iff_lt_exp (div_pos h0 hx)).2 h2
      exact mem_Ioi.2 (by linarith)
    · simp only [neg_neg]
      rw [exp_log (div_pos h0 hx)]
      have := hx.ne'; field_simp

lemma subst_image_Iio {x : ℝ} (hx : 0 < x) :
    (fun u => x * exp (-u)) '' Iio (phi x) = Ioi (med x) := by
  have hm := med_eq_exp hx
  ext t
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [mem_Ioi, hm]
    exact mul_lt_mul_of_pos_left (exp_lt_exp.2 (neg_lt_neg hu)) hx
  · intro h1
    have h0 : 0 < t := (med_pos hx).trans h1
    refine ⟨-log (t / x), ?_, ?_⟩
    · have h2 : exp (-phi x) < t / x := by
        rw [lt_div_iff₀ hx]; rw [hm] at h1; rw [mem_Ioi] at h1; linarith
      have := (lt_log_iff_exp_lt (div_pos h0 hx)).2 h2
      exact mem_Iio.2 (by linarith)
    · simp only [neg_neg]
      rw [exp_log (div_pos h0 hx)]
      have := hx.ne'; field_simp

lemma E0_integrable_and_split {x : ℝ} (hx : 0 < x) :
    Integrable (E0 x) ∧ ∫ u in Ioi (phi x), E0 x u = ∫ u in Iic (phi x), E0 x u := by
  have hxx : x ^ x ≠ 0 := (rpow_pos_of_pos hx x).ne'
  have part : ∀ s : Set ℝ, MeasurableSet s → (fun u => x * exp (-u)) '' s ⊆ Ioi 0 →
      IntegrableOn (E0 x) s ∧
      ∫ t in (fun u => x * exp (-u)) '' s, ker x t = x ^ x * ∫ u in s, E0 x u := by
    intro s hs hsub
    have hd : ∀ u ∈ s, HasDerivWithinAt (fun u => x * exp (-u)) (-(x * exp (-u))) s u :=
      fun u _ => (subst_deriv x u).mono (subset_univ _)
    have hi := (integrableOn_image_iff_integrableOn_abs_deriv_smul hs hd (subst_injOn hx s)
      (ker x)).1 ((ker_integrableOn hx).mono_set hsub)
    have hv := integral_image_eq_integral_abs_deriv_smul hs hd (subst_injOn hx s) (ker x)
    have e : EqOn (fun u => |(-(x * exp (-u)))| • ker x (x * exp (-u))) (fun u => x ^ x * E0 x u) s :=
      fun u _ => subst_integrand hx
    constructor
    · have : IntegrableOn (fun u => (x ^ x)⁻¹ * (x ^ x * E0 x u)) s :=
        Integrable.const_mul (hi.congr_fun e hs) (x ^ x)⁻¹
      refine this.congr_fun (fun u _ => ?_) hs
      simp only; rw [inv_mul_cancel_left₀ hxx]
    · rw [hv, setIntegral_congr_fun hs e, MeasureTheory.integral_const_mul]
  have h1 := part (Ioi (phi x)) measurableSet_Ioi
    (by rw [subst_image_Ioi hx]; exact Ioo_subset_Ioi_self)
  have h2 := part (Iio (phi x)) measurableSet_Iio
    (by rw [subst_image_Iio hx]; exact Ioi_subset_Ioi (med_pos hx).le)
  have i2 : IntegrableOn (E0 x) (Iic (phi x)) := (integrableOn_Iic_iff_integrableOn_Iio).2 h2.1
  refine ⟨?_, ?_⟩
  · rw [← integrableOn_univ, ← Iic_union_Ioi (a := phi x)]
    exact i2.union h1.1
  · have half : (∫ t in (0:ℝ)..(med x), ker x t) = Gamma x / 2 := (P_eq_half_iff hx).1 (P_med hx)
    have other : ∫ t in Ioi (med x), ker x t = Gamma x / 2 := by
      have := integral_ker_split hx (med_pos hx).le
      linarith
    have a := h1.2
    rw [subst_image_Ioi hx, ← integral_Ioc_eq_integral_Ioo, ← integral_of_le (med_pos hx).le,
      half] at a
    have b := h2.2
    rw [subst_image_Iio hx, other] at b
    rw [integral_Iic_eq_integral_Iio]
    exact mul_left_cancel₀ hxx (a.symm.trans b)

lemma two_integral_phi {x : ℝ} (hx : 0 < x) :
    2 * ∫ u in (0:ℝ)..(phi x), E0 x u = (∫ u in Ioi 0, E0 x u) - ∫ u in Iio 0, E0 x u := by
  obtain ⟨hi, hs⟩ := E0_integrable_and_split hx
  have a : (∫ u in Iic (phi x), E0 x u) - ∫ u in Iic 0, E0 x u = ∫ u in (0:ℝ)..(phi x), E0 x u :=
    integral_Iic_sub_Iic hi.integrableOn hi.integrableOn
  have b : (∫ u in (0:ℝ)..(phi x), E0 x u) + ∫ u in Ioi (phi x), E0 x u
      = ∫ u in Ioi 0, E0 x u :=
    integral_interval_add_Ioi hi.integrableOn hi.integrableOn
  rw [← integral_Iic_eq_integral_Iio]
  linarith

/-! ### The parametrisation by `h` -/

noncomputable def vv (h : ℝ) : ℝ := -log (1 - q h)
noncomputable def uu (h : ℝ) : ℝ := -log (1 + p h)

lemma one_sub_q_pos {h : ℝ} (hh : 0 < h) : 0 < 1 - q h := by have := q_lt_one hh; linarith
lemma one_add_p_pos {h : ℝ} (hh : 0 < h) : 0 < 1 + p h := by have := p_pos hh; linarith

lemma vv_sub_uu {h : ℝ} (hh : 0 < h) : vv h = uu h + 2 * h := by
  have h1 := one_sub_q_pos hh
  have h2 := one_add_p_pos hh
  have e1 := expm1_pos hh
  have : (1 + p h) = exp (2 * h) * (1 - q h) := by
    have : p h = 2 * h - q h := by unfold p q; ring
    rw [this, q_eq]
    have := e1.ne'
    field_simp
    ring
  unfold vv uu
  rw [this, log_mul (exp_pos _).ne' h1.ne', log_exp]
  ring

lemma E0_vv {x h : ℝ} (hh : 0 < h) : E0 x (vv h) = exp (-x * T h) := by
  have h1 := one_sub_q_pos hh
  have e : vv h + exp (-vv h) = T h := by
    have a : exp (-vv h) = 1 - q h := by unfold vv; rw [neg_neg, exp_log h1]
    have b : p h = 2 * h - q h := by unfold p q; ring
    rw [a, vv_sub_uu hh]
    unfold uu T
    linarith
  unfold E0; rw [e]

lemma E0_uu {x h : ℝ} (hh : 0 < h) : E0 x (uu h) = exp (-x * T h) := by
  have h1 := one_add_p_pos hh
  have e : uu h + exp (-uu h) = T h := by
    unfold uu T; rw [neg_neg, exp_log h1]; ring
  unfold E0; rw [e]

lemma hasDerivAt_vv {h : ℝ} (hh : 0 < h) : HasDerivAt vv (p h / h) h := by
  have h1 := one_sub_q_pos hh
  have := (((hasDerivAt_q hh).const_sub 1).log h1.ne').neg
  refine this.congr_deriv ?_
  have := h1.ne'; have := hh.ne'; field_simp

lemma hasDerivAt_uu {h : ℝ} (hh : 0 < h) : HasDerivAt uu (-(q h / h)) h := by
  have h1 := one_add_p_pos hh
  have := (((hasDerivAt_p hh).const_add 1).log h1.ne').neg
  refine this.congr_deriv ?_
  have := h1.ne'; have := hh.ne'; field_simp

lemma vv_pos {h : ℝ} (hh : 0 < h) : 0 < vv h := by
  have h1 := one_sub_q_pos hh
  have := log_neg h1 (by have := q_pos hh; linarith)
  unfold vv; linarith

lemma uu_neg {h : ℝ} (hh : 0 < h) : uu h < 0 := by
  have := log_pos (show 1 < 1 + p h by have := p_pos hh; linarith)
  unfold uu; linarith

lemma vv_injOn : InjOn vv (Ioi 0) := by
  have : StrictMonoOn vv (Ioi 0) :=
    strictMonoOn_of_hasDerivWithinAt_pos (f' := fun h => p h / h) (convex_Ioi 0)
      (fun h hh => (hasDerivAt_vv hh).continuousAt.continuousWithinAt)
      (fun h hh => by
        rw [interior_Ioi] at hh; exact (hasDerivAt_vv hh).hasDerivWithinAt)
      (fun h hh => by
        rw [interior_Ioi] at hh; exact div_pos (p_pos hh) hh)
  exact this.injOn

lemma uu_injOn : InjOn uu (Ioi 0) := by
  have : StrictAntiOn uu (Ioi 0) :=
    strictAntiOn_of_hasDerivWithinAt_neg (f' := fun h => -(q h / h)) (convex_Ioi 0)
      (fun h hh => (hasDerivAt_uu hh).continuousAt.continuousWithinAt)
      (fun h hh => by
        rw [interior_Ioi] at hh; exact (hasDerivAt_uu hh).hasDerivWithinAt)
      (fun h hh => by
        rw [interior_Ioi] at hh; exact neg_neg_of_pos (div_pos (q_pos hh) hh))
  exact this.injOn

lemma vv_image : vv '' Ioi 0 = Ioi 0 := by
  apply Subset.antisymm
  · rintro _ ⟨h, hh, rfl⟩; exact vv_pos hh
  have hq0 : Tendsto q (𝓝[>] 0) (𝓝 0) := by
    have i : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds i ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (q_pos ht).le
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have := c_pos ht
      unfold q; linarith
  have l0 : Tendsto vv (𝓝[>] 0) (𝓝 0) := by
    have := ((hq0.const_sub 1).log (by norm_num)).neg
    rw [sub_zero, log_one, neg_zero] at this
    exact this
  have ltop : Tendsto vv atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (-1) tendsto_T_top)
    filter_upwards [eventually_gt_atTop 0] with h hh
    have h1 := one_sub_q_pos hh
    have a : exp (-vv h) = 1 - q h := by unfold vv; rw [neg_neg, exp_log h1]
    have b : p h = 2 * h - q h := by unfold p q; ring
    have d : T h = vv h + (1 - q h) := by
      rw [vv_sub_uu hh]; unfold uu T; linarith
    have := q_pos hh
    linarith
  exact isPreconnected_Ioi.intermediate_value_Ioi (l₁ := 𝓝[>] 0) (l₂ := atTop)
    (le_principal_iff.2 self_mem_nhdsWithin) (le_principal_iff.2 (Ioi_mem_atTop 0))
    (fun h hh => (hasDerivAt_vv hh).continuousAt.continuousWithinAt) l0 ltop

lemma uu_image : uu '' Ioi 0 = Iio 0 := by
  apply Subset.antisymm
  · rintro _ ⟨h, hh, rfl⟩; exact uu_neg hh
  have l0 : Tendsto uu (𝓝[>] 0) (𝓝 0) := by
    have := ((tendsto_p_zero.const_add 1).log (by norm_num)).neg
    rw [add_zero, log_one, neg_zero] at this
    exact this
  have lbot : Tendsto uu atTop atBot :=
    tendsto_neg_atTop_atBot.comp
      (tendsto_log_atTop.comp (tendsto_atTop_add_const_left atTop 1 tendsto_p_top))
  exact isPreconnected_Ioi.intermediate_value_Iio (l₁ := atTop) (l₂ := 𝓝[>] 0)
    (le_principal_iff.2 (Ioi_mem_atTop 0)) (le_principal_iff.2 self_mem_nhdsWithin)
    (fun h hh => (hasDerivAt_uu hh).continuousAt.continuousWithinAt) lbot l0

/-! ### Integrals against `e^{-x(T-1)}` -/

noncomputable def W (x h : ℝ) : ℝ := exp (-x * (T h - 1))

lemma W_pos (x h : ℝ) : 0 < W x h := exp_pos _

lemma W_le_one {x h : ℝ} (hx : 0 ≤ x) (hh : 0 < h) : W x h ≤ 1 := by
  refine exp_le_one_iff.2 ?_
  have := one_lt_T hh
  nlinarith

lemma T_image : (fun h => T h - 1) '' Ioi 0 = Ioi 0 := by
  apply Subset.antisymm
  · rintro _ ⟨h, hh, rfl⟩; exact sub_pos.2 (one_lt_T hh)
  have l0 : Tendsto (fun h => T h - 1) (𝓝[>] 0) (𝓝 0) := by
    have := tendsto_T_zero.sub_const 1
    rwa [sub_self] at this
  exact isPreconnected_Ioi.intermediate_value_Ioi (l₁ := 𝓝[>] 0) (l₂ := atTop)
    (le_principal_iff.2 self_mem_nhdsWithin) (le_principal_iff.2 (Ioi_mem_atTop 0))
    (fun h hh => ((hasDerivAt_T hh).continuousAt.sub continuousAt_const).continuousWithinAt) l0
    (tendsto_atTop_add_const_right atTop (-1) tendsto_T_top)

lemma T_injOn : InjOn (fun h => T h - 1) (Ioi 0) := by
  have : StrictMonoOn (fun h => T h - 1) (Ioi 0) :=
    strictMonoOn_of_hasDerivWithinAt_pos (f' := T') (convex_Ioi 0)
      (fun h hh => ((hasDerivAt_T hh).continuousAt.sub continuousAt_const).continuousWithinAt)
      (fun h hh => by
        rw [interior_Ioi] at hh; exact ((hasDerivAt_T hh).sub_const 1).hasDerivWithinAt)
      (fun h hh => by
        rw [interior_Ioi] at hh; exact T'_pos hh)
  exact this.injOn

lemma moment {x : ℝ} (hx : 0 < x) (n : ℕ) :
    IntegrableOn (fun h => T' h * ((T h - 1) ^ n * W x h)) (Ioi 0) ∧
    ∫ h in Ioi 0, T' h * ((T h - 1) ^ n * W x h) = n.factorial / x ^ (n + 1) := by
  set g : ℝ → ℝ := fun t => t ^ n * exp (-x * t) with hg
  have hd : ∀ h ∈ Ioi (0:ℝ), HasDerivWithinAt (fun h => T h - 1) (T' h) (Ioi 0) h :=
    fun h hh => ((hasDerivAt_T hh).sub_const 1).hasDerivWithinAt
  have e : EqOn (fun h => |T' h| • g (T h - 1)) (fun h => T' h * ((T h - 1) ^ n * W x h))
      (Ioi 0) := by
    intro h hh
    simp only [hg, W, smul_eq_mul, abs_of_pos (T'_pos hh)]
  have gval : ∫ t in Ioi 0, g t = n.factorial / x ^ (n + 1) := by
    have := integral_rpow_mul_exp_neg_mul_Ioi (a := n + 1) (r := x) (by positivity) hx
    rw [Gamma_nat_eq_factorial] at this
    have e2 : (1 / x) ^ ((n:ℝ) + 1) * n.factorial = n.factorial / x ^ (n + 1) := by
      rw [← Nat.cast_add_one, rpow_natCast, div_pow, one_pow]; ring
    rw [e2] at this
    rw [← this]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    simp [hg, rpow_natCast]
  have gint : IntegrableOn g (Ioi 0) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [gval]
    exact (div_pos (by exact_mod_cast n.factorial_pos) (pow_pos hx _)).ne'
  constructor
  · have := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd T_injOn g).1
      (by rw [T_image]; exact gint)
    exact this.congr_fun e measurableSet_Ioi
  · have := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd T_injOn g
    rw [T_image] at this
    rw [← gval, this]
    exact (setIntegral_congr_fun measurableSet_Ioi e).symm

lemma Xi'_integrable : IntegrableOn Xi' (Ioi 0) ∧ ∫ h in Ioi 0, Xi' h = 1 / 3 := by
  set f : ℝ → ℝ := Function.update Xi 0 (2 / 3) with hf
  have hc : ContinuousWithinAt f (Ici 0) 0 := by
    rw [hf, continuousWithinAt_update_same, Ici_sdiff_left]
    exact tendsto_Xi_zero
  have hd : ∀ h ∈ Ioi (0:ℝ), HasDerivAt f (Xi' h) h := by
    intro h hh
    refine (hasDerivAt_Xi hh).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hh] with t ht
    exact Function.update_of_ne (ne_of_gt ht) _ _
  have ht : Tendsto f atTop (𝓝 1) := by
    refine tendsto_Xi_top.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact (Function.update_of_ne (ne_of_gt ht) _ _).symm
  have hi := integrableOn_Ioi_deriv_of_nonneg hc hd (fun h hh => Xi'_nonneg hh) ht
  refine ⟨hi, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hc hd hi ht, hf, Function.update_self]
  norm_num

lemma Xi'_meas : AEStronglyMeasurable Xi' (volume.restrict (Ioi 0)) :=
  Xi'_integrable.1.aestronglyMeasurable

lemma T_cont : ContinuousOn T (Ioi 0) := fun _ hh => (hasDerivAt_T hh).continuousAt.continuousWithinAt

noncomputable def Jf (n : ℕ) (x h : ℝ) : ℝ := Xi' h * ((T h - 1) ^ n * W x h)

/-- `∫₀^∞ Ξ'(h) (T(h)-1)^n e^{-x(T(h)-1)} dh`. -/
noncomputable def J (n : ℕ) (x : ℝ) : ℝ := ∫ h in Ioi 0, Jf n x h

lemma Jf_nonneg (n : ℕ) (x : ℝ) {h : ℝ} (hh : 0 < h) : 0 ≤ Jf n x h :=
  mul_nonneg (Xi'_nonneg hh) (mul_nonneg (pow_nonneg (by have := one_lt_T hh; linarith) _)
    (W_pos _ _).le)

lemma Jf_le (n : ℕ) (x : ℝ) {h : ℝ} (hh : 0 < h) :
    Jf n x h ≤ 8 / 135 * (T' h * ((T h - 1) ^ n * W x h)) := by
  have : 0 ≤ (T h - 1) ^ n * W x h :=
    mul_nonneg (pow_nonneg (by have := one_lt_T hh; linarith) _) (W_pos _ _).le
  have := mul_le_mul_of_nonneg_right (Xi'_le hh) this
  unfold Jf; linarith

lemma Jf_meas (n : ℕ) (x : ℝ) : AEStronglyMeasurable (Jf n x) (volume.restrict (Ioi 0)) := by
  refine Xi'_meas.mul (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi)
  have a : ContinuousOn (fun h => T h - 1) (Ioi 0) := T_cont.sub continuousOn_const
  exact (a.pow n).mul ((continuousOn_const.mul a).rexp)

lemma J_integrable {x : ℝ} (hx : 0 < x) (n : ℕ) : IntegrableOn (Jf n x) (Ioi 0) := by
  refine Integrable.mono' (((moment hx n).1).const_mul (8 / 135)) (Jf_meas n x) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with h hh
  rw [Real.norm_of_nonneg (Jf_nonneg n x hh)]
  exact Jf_le n x hh

lemma J_nonneg (n : ℕ) (x : ℝ) : 0 ≤ J n x :=
  setIntegral_nonneg measurableSet_Ioi (fun _ hh => Jf_nonneg n x hh)

lemma J_le {x : ℝ} (hx : 0 < x) (n : ℕ) : J n x ≤ 8 / 135 * (n.factorial / x ^ (n + 1)) := by
  rw [← (moment hx n).2, ← MeasureTheory.integral_const_mul]
  exact setIntegral_mono_on (J_integrable hx n) (((moment hx n).1).const_mul _) measurableSet_Ioi
    (fun h hh => Jf_le n x hh)

lemma J0_le {x : ℝ} (hx : 0 < x) : J 0 x ≤ 1 / 3 := by
  rw [← Xi'_integrable.2]
  refine setIntegral_mono_on (J_integrable hx 0) Xi'_integrable.1 measurableSet_Ioi (fun h hh => ?_)
  have := mul_le_mul_of_nonneg_left (W_le_one hx.le hh) (Xi'_nonneg hh)
  simpa [Jf] using this

lemma hasDerivAt_J {x : ℝ} (hx : 0 < x) (n : ℕ) : HasDerivAt (J n) (-J (n + 1) x) x := by
  have hb : Metric.ball x (x / 2) ∈ 𝓝 x := Metric.ball_mem_nhds _ (by linarith)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi 0)) (F := Jf n) (F' := fun y h => -Jf (n + 1) y h)
    (x₀ := x) (bound := fun h => 8 / 135 * (T' h * ((T h - 1) ^ (n + 1) * W (x / 2) h)))
    hb (Eventually.of_forall (Jf_meas n)) (J_integrable hx n) (Jf_meas (n + 1) x).neg
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with h hh
      intro y hy
      rw [norm_neg, Real.norm_of_nonneg (Jf_nonneg _ _ hh)]
      refine (Jf_le _ _ hh).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ?_ ?_) (T'_pos hh).le) (by norm_num))
      · rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
        refine exp_le_exp.2 ?_
        have := one_lt_T hh
        nlinarith
      · exact pow_nonneg (by have := one_lt_T hh; linarith) _)
    (((moment (half_pos hx) (n + 1)).1).const_mul _)
    (by
      filter_upwards with h
      intro y _
      have d : HasDerivAt (fun y => W y h) (W y h * -(T h - 1)) y := by
        have := (((hasDerivAt_neg y).mul_const (T h - 1))).exp
        refine this.congr_deriv ?_
        unfold W; ring
      refine ((d.const_mul _).const_mul _).congr_deriv ?_
      unfold Jf; ring)
  have := key.2
  rwa [MeasureTheory.integral_neg] at this

/-! ### The implicit equation `H(x, ψ) = K(x)` -/

noncomputable def w0 (x s : ℝ) : ℝ := exp (x * (1 - exp (-(s / x))) - s)

noncomputable def qf (a : ℝ) : ℝ := 1 - (1 + a) * exp (-a)

noncomputable def w (x s : ℝ) : ℝ := w0 x s * qf (s / x)

noncomputable def dw (x s : ℝ) : ℝ := w0 x s * (qf (s / x) ^ 2 - s ^ 2 / x ^ 3 * exp (-(s / x)))

noncomputable def K (x : ℝ) : ℝ := 2 / 3 + J 0 x

lemma main_identity {x : ℝ} (hx : 0 < x) :
    2 * ∫ s in (0:ℝ)..(psi x), w0 x s = K x := by
  have hv : ∀ h ∈ Ioi (0:ℝ), HasDerivWithinAt vv (p h / h) (Ioi 0) h :=
    fun h hh => (hasDerivAt_vv hh).hasDerivWithinAt
  have hu : ∀ h ∈ Ioi (0:ℝ), HasDerivWithinAt uu (-(q h / h)) (Ioi 0) h :=
    fun h hh => (hasDerivAt_uu hh).hasDerivWithinAt
  have hE := (E0_integrable_and_split hx).1
  have ev : EqOn (fun h => |p h / h| • E0 x (vv h)) (fun h => p h / h * exp (-x * T h)) (Ioi 0) := by
    intro h hh
    simp only [smul_eq_mul, abs_of_pos (div_pos (p_pos hh) hh), E0_vv hh]
  have eu : EqOn (fun h => |(-(q h / h))| • E0 x (uu h)) (fun h => q h / h * exp (-x * T h))
      (Ioi 0) := by
    intro h hh
    simp only [smul_eq_mul, abs_neg, abs_of_pos (div_pos (q_pos hh) hh), E0_uu hh]
  have iv : IntegrableOn (fun h => p h / h * exp (-x * T h)) (Ioi 0) :=
    ((integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hv vv_injOn
      (E0 x)).1 hE.integrableOn).congr_fun ev measurableSet_Ioi
  have iu : IntegrableOn (fun h => q h / h * exp (-x * T h)) (Ioi 0) :=
    ((integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hu uu_injOn
      (E0 x)).1 hE.integrableOn).congr_fun eu measurableSet_Ioi
  have vint : ∫ u in Ioi 0, E0 x u = ∫ h in Ioi 0, p h / h * exp (-x * T h) := by
    have := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hv vv_injOn (E0 x)
    rw [vv_image] at this
    rw [this]; exact setIntegral_congr_fun measurableSet_Ioi ev
  have uint : ∫ u in Iio 0, E0 x u = ∫ h in Ioi 0, q h / h * exp (-x * T h) := by
    have := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hu uu_injOn (E0 x)
    rw [uu_image] at this
    rw [this]; exact setIntegral_congr_fun measurableSet_Ioi eu
  -- integration by parts
  set V : ℝ → ℝ := fun h => -exp (-x * T h) with hV
  set V' : ℝ → ℝ := fun h => x * T' h * exp (-x * T h) with hV'
  have diffEq : EqOn (fun h => x * (p h / h * exp (-x * T h) - q h / h * exp (-x * T h)))
      (Xi * V') (Ioi 0) := by
    intro h hh
    have hh0 : (h:ℝ) ≠ 0 := ne_of_gt hh
    have := (p_pos hh).ne'
    have := (q_pos hh).ne'
    simp only [hV', Pi.mul_apply, Xi, T']
    field_simp
  have i1 : IntegrableOn (Xi * V') (Ioi 0) := by
    have : IntegrableOn (fun h => x * (p h / h * exp (-x * T h) - q h / h * exp (-x * T h)))
        (Ioi 0) := Integrable.const_mul (Integrable.sub iv iu) x
    exact this.congr_fun diffEq measurableSet_Ioi
  have split : ∀ h, exp (-x * T h) = exp (-x) * W x h := by
    intro h; unfold W; rw [← exp_add]; ring_nf
  have i2 : IntegrableOn (Xi' * V) (Ioi 0) := by
    have : IntegrableOn (fun h => -exp (-x) * Jf 0 x h) (Ioi 0) :=
      Integrable.const_mul (J_integrable hx 0) _
    refine this.congr_fun (fun h _ => ?_) measurableSet_Ioi
    simp only [hV, Pi.mul_apply, Jf, pow_zero, one_mul, split h]; ring
  have hVd : ∀ h ∈ Ioi (0:ℝ), HasDerivAt V (V' h) h := by
    intro h hh
    have := (((hasDerivAt_T hh).const_mul (-x)).exp).neg
    refine this.congr_deriv ?_
    simp only [hV']; ring
  have h0 : Tendsto (Xi * V) (𝓝[>] 0) (𝓝 (2 / 3 * -exp (-x * 1))) :=
    tendsto_Xi_zero.mul ((tendsto_T_zero.const_mul (-x)).rexp).neg
  have htop : Tendsto (Xi * V) atTop (𝓝 (1 * -0)) := by
    refine tendsto_Xi_top.mul (Tendsto.neg ?_)
    exact tendsto_exp_atBot.comp (tendsto_T_top.const_mul_atTop_of_neg (neg_neg_of_pos hx))
  have ibp := integral_Ioi_mul_deriv_eq_deriv_mul (u := Xi) (u' := Xi') (v := V) (v' := V')
    (fun h hh => hasDerivAt_Xi hh) hVd i1 i2 h0 htop
  have lhs : ∫ h in Ioi 0, Xi h * V' h
      = x * ((∫ u in Ioi 0, E0 x u) - ∫ u in Iio 0, E0 x u) := by
    rw [vint, uint, ← MeasureTheory.integral_sub iv iu, ← MeasureTheory.integral_const_mul]
    exact (setIntegral_congr_fun measurableSet_Ioi diffEq).symm
  have rhs : ∫ h in Ioi 0, Xi' h * V h = -exp (-x) * J 0 x := by
    unfold J
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun h _ => ?_)
    simp only [hV, Jf, pow_zero, one_mul, split h]; ring
  rw [lhs, rhs, ← two_integral_phi hx, mul_one] at ibp
  have sub : ∫ s in (0:ℝ)..(psi x), w0 x s = x * exp x * ∫ u in (0:ℝ)..(phi x), E0 x u := by
    have a := intervalIntegral.integral_comp_mul_left (w0 x) (a := 0) (b := phi x) hx.ne'
    rw [mul_zero, smul_eq_mul] at a
    have b : (fun u => w0 x (x * u)) = fun u => exp x * E0 x u := by
      funext u
      unfold w0 E0
      rw [mul_div_cancel_left₀ u hx.ne', ← exp_add]; ring_nf
    rw [b, intervalIntegral.integral_const_mul] at a
    unfold psi
    rw [mul_assoc, a]
    have := hx.ne'; field_simp
  rw [sub]
  unfold K
  have ee : exp x * exp (-x) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  linear_combination exp x * ibp + (2 / 3 + J 0 x) * ee

end LyonGammaMedian
