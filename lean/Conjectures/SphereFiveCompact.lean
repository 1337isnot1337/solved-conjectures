import Conjectures.SphereFiveAngle
import Conjectures.SphereFiveWeak
import Conjectures.SphereFiveThreeB
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Averages over circles of weakly vanishing functions

The average over a circle of the forbidden distance sends bounded invariant functions that
tend weakly to zero to functions that tend to zero in mean square, uniformly in the distance.
-/

open MeasureTheory Set Topology Filter Module
open scoped Quaternion Real

namespace SphereFive

/-- Angles in a half turn. -/
noncomputable def Q : Measure ℝ := volume.restrict (Ioc 0 π)

instance : IsFiniteMeasure Q := by unfold Q; infer_instance

theorem Q_ac : Q ≪ volume := Measure.absolutelyContinuous_of_le Measure.restrict_le_self

theorem Q_int (f : ℝ → ℝ) : ∫ x, f x ∂Q = ∫ x in (0:ℝ)..π, f x :=
  (intervalIntegral.integral_of_le Real.pi_pos.le).symm

theorem Q_real : Q.real univ = π := by
  unfold Q; rw [measureReal_restrict_apply_univ]; simp [Real.pi_pos.le]

theorem Q_shift {f : ℝ → ℝ} (hf : Function.Periodic f π) (a : ℝ) :
    ∫ x, f (x+a) ∂Q = ∫ x, f x ∂Q := by
  rw [Q_int, Q_int, intervalIntegral.integral_comp_add_right, zero_add, add_comm π a,
    hf.intervalIntegral_add_eq a 0, zero_add]

theorem bint {β : Type*} [MeasurableSpace β] {μ : Measure β} [IsFiniteMeasure μ] {F : β → ℝ} {C : ℝ}
    (hF : Measurable F) (h : ∀ x, |F x| ≤ C) : Integrable F μ :=
  Integrable.of_bound hF.aestronglyMeasurable C (Eventually.of_forall h)

theorem bint_le {β : Type*} [MeasurableSpace β] {μ : Measure β} [IsFiniteMeasure μ] {F : β → ℝ}
    {C : ℝ} (h : ∀ x, |F x| ≤ C) : |∫ x, F x ∂μ| ≤ C*μ.real univ := by
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const (Eventually.of_forall h)

/-- A finite measure with the null sets of Lebesgue measure and with unit right symmetry. -/
structure Good (ν : Measure ℍ[ℝ]) : Prop where
  fin : IsFiniteMeasure ν
  ac : ν ≪ volume
  ca : volume ≪ ν
  rot : ∀ a : ℍ[ℝ], ‖a‖ = 1 → MeasurePreserving (fun x => x*a) ν ν

theorem exists_good : ∃ ν : Measure ℍ[ℝ], Good ν := by
  let w : ℍ[ℝ] → ENNReal := fun x => ENNReal.ofReal ((1+‖x‖)^(-(5:ℝ)))
  have wm : Measurable w := by
    refine ENNReal.measurable_ofReal.comp (Measurable.pow_const ?_ _)
    exact (measurable_const.add measurable_norm)
  have wp (x : ℍ[ℝ]) : w x ≠ 0 := by
    have : 0 < (1+‖x‖)^(-(5:ℝ)) := by positivity
    simpa [w] using this
  refine ⟨volume.withDensity w, ?_, withDensity_absolutelyContinuous _ _,
    withDensity_absolutelyContinuous' wm.aemeasurable (Eventually.of_forall wp), fun a ha => ?_⟩
  · have h : Integrable (fun x : ℍ[ℝ] => (1+‖x‖)^(-(5:ℝ))) volume :=
      integrable_one_add_norm (by rw [Quaternion.finrank_eq_four]; norm_num)
    exact isFiniteMeasure_withDensity_ofReal h.2
  · have hm : Measurable fun x : ℍ[ℝ] => x*a := (continuous_mul_const a).measurable
    refine ⟨hm, Measure.ext fun S hS => ?_⟩
    rw [Measure.map_apply hm hS, withDensity_apply _ (hm hS), withDensity_apply _ hS,
      ← (mp_rmul ha).setLIntegral_comp_preimage hS wm]
    refine lintegral_congr fun x => ?_
    simp [w, ha]

theorem Weak.ac {α ι : Type*} [MeasurableSpace α] {μ ν : Measure α} [SigmaFinite μ] [SigmaFinite ν]
    (h : ν ≪ μ) {l : Filter ι} {φ : ι → α → ℝ} {f : α → ℝ} (hw : Weak μ l φ f) : Weak ν l φ f := by
  intro η hη
  have h2 := hw (fun x => (ν.rnDeriv μ x).toReal*η x) ((integrable_rnDeriv_smul_iff h).mpr hη)
  have e (g : α → ℝ) : ∫ x, g x*((ν.rnDeriv μ x).toReal*η x) ∂μ = ∫ x, g x*η x ∂ν := by
    rw [← integral_toReal_rnDeriv_mul h]
    congr 1; ext x; ring
  simpa only [e] using h2

theorem Weak.comp_map {β ι : Type*} [MeasurableSpace β] {P : Measure β} [IsFiniteMeasure P]
    {F : β → ℍ[ℝ]} (hF : Measurable F) (h : P.map F ≪ volume) {l : Filter ι} {c : ι → ℍ[ℝ] → ℝ}
    (hc : ∀ i, Measurable (c i)) (hw : Weak volume l c fun _ => 0) :
    Tendsto (fun i => ∫ x, c i (F x) ∂P) l (𝓝 0) := by
  have h2 := hw.ac h (fun _ => 1) (integrable_const 1)
  simp only [mul_one, integral_zero] at h2
  refine h2.congr fun i => ?_
  exact integral_map hF.aemeasurable (hc i).aestronglyMeasurable

/-- Two steps, in angular coordinates, with a free complex factor. -/
noncomputable def twoStep (h : ℍ[ℝ]) (m : ℝ) (x : (ℝ × ℝ) × ℂ) : ℍ[ℝ] :=
  join h (stepMap m ((Real.tan x.1.1, Real.tan x.1.2), x.2))

/-- Complex factors in the unit disc. -/
noncomputable def D : Measure ℂ := volume.restrict (Metric.ball 0 1)

instance : IsFiniteMeasure D := ⟨by
  unfold D; rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩

theorem D_pos : 0 < D.real univ := by
  unfold D
  rw [measureReal_restrict_apply_univ]
  exact ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne

theorem measurable_tan' : Measurable Real.tan := by
  have : Real.tan = fun x => Real.sin x/Real.cos x := funext Real.tan_eq_sin_div_cos
  rw [this]; exact Real.measurable_sin.div Real.measurable_cos

theorem measurable_twoStep (h : ℍ[ℝ]) (m : ℝ) : Measurable (twoStep h m) := by
  refine ((join h).continuous.comp (continuous_stepMap m)).measurable.comp ?_
  exact ((measurable_tan'.comp (measurable_fst.comp measurable_fst)).prodMk
    (measurable_tan'.comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd

theorem twoStep_ac {h : ℍ[ℝ]} (hh : h ≠ 0) {m : ℝ} (hm : m ≠ 0) :
    ((Q.prod Q).prod D).map (twoStep h m) ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun N hNm hN => ?_
  rw [Measure.map_apply (measurable_twoStep h m) hNm]
  have h1 := null_step hm hh hN
  have hS : MeasurableSet (stepMap m ⁻¹' (join h ⁻¹' N)) :=
    (continuous_stepMap m).measurable ((join h).continuous.measurable hNm)
  rw [Measure.volume_eq_prod, Measure.measure_prod_null hS, Measure.volume_eq_prod] at h1
  have h2 := Measure.ae_ae_of_ae_prod h1
  have h3 := ae_tan (h2.mono fun t ht => ae_tan ht)
  have h4 : MeasurableSet (twoStep h m ⁻¹' N) := measurable_twoStep h m hNm
  rw [Measure.measure_prod_null h4]
  have h5 : MeasurableSet {x : ℝ × ℝ | D (Prod.mk x ⁻¹' (twoStep h m ⁻¹' N)) = 0} :=
    (measurable_measure_prodMk_left h4) (measurableSet_singleton 0)
  refine (Measure.ae_prod_iff_ae_ae h5).mpr ?_
  filter_upwards [Q_ac.ae_le h3] with t ht
  filter_upwards [Q_ac.ae_le ht] with s hs
  exact (Measure.absolutelyContinuous_of_le Measure.restrict_le_self : D ≪ volume) hs

theorem twoStep_eq {c : ℍ[ℝ] → ℝ} (hc : InvF c) (h : ℍ[ℝ]) (m : ℝ) {x : (ℝ × ℝ) × ℂ}
    (h1 : Real.cos x.1.1 ≠ 0) (h2 : Real.cos x.1.2 ≠ 0) (h3 : x.2 ≠ 0) :
    c (twoStep h m x) = c (h*R x.1.1*(B m*R x.1.2*B m)) := by
  rw [twoStep, join_stepMap, hc _ _ h3]
  have e : h*R x.1.1*(B m*R x.1.2*B m) = h*W m (Real.tan x.1.1) (Real.tan x.1.2)*
      ((Real.cos x.1.1*Real.cos x.1.2 : ℝ) : ℂ) := by
    rw [R_eq_K h1, R_eq_K h2, W]
    ext <;> simp [K, B] <;> ring
  rw [e, hc]
  exact_mod_cast mul_ne_zero h1 h2

/-- The two-step average. -/
noncomputable def J2 (c : ℍ[ℝ] → ℝ) (m : ℝ) (h : ℍ[ℝ]) : ℝ :=
  ∫ s, ∫ α, c (h*R α*(B m*R s*B m)) ∂Q ∂Q

theorem J2_bound {c : ℍ[ℝ] → ℝ} (hb : ∀ x, |c x| ≤ 1) (m : ℝ) (h : ℍ[ℝ]) : |J2 c m h| ≤ π*π := by
  have := bint_le (μ := Q) (C := π) (F := fun s => ∫ α, c (h*R α*(B m*R s*B m)) ∂Q) fun s => by
    have := bint_le (μ := Q) (C := 1) (F := fun α => c (h*R α*(B m*R s*B m))) fun _ => hb _
    rwa [Q_real, one_mul] at this
  rwa [Q_real] at this

theorem continuous_two (h : ℍ[ℝ]) (m : ℝ) :
    Continuous fun x : ℝ × ℝ => h*R x.2*(B m*R x.1*B m) :=
  (continuous_const.mul (continuous_R.comp continuous_snd)).mul
    ((continuous_const.mul (continuous_R.comp continuous_fst)).mul continuous_const)

theorem two_int {c : ℍ[ℝ] → ℝ} (hm : Measurable c) (hb : ∀ x, |c x| ≤ 1) (m : ℝ) (h : ℍ[ℝ]) :
    Integrable (Function.uncurry fun s α => c (h*R α*(B m*R s*B m))) (Q.prod Q) :=
  bint (C := 1) (hm.comp (continuous_two h m).measurable) fun _ => hb _

theorem J2_swap {c : ℍ[ℝ] → ℝ} (hm : Measurable c) (hb : ∀ x, |c x| ≤ 1) (m : ℝ) (h : ℍ[ℝ]) :
    ∫ α, ∫ s, c (h*R α*(B m*R s*B m)) ∂Q ∂Q = J2 c m h :=
  (integral_integral_swap (two_int hm hb m h)).symm

theorem J2_fixed {ι : Type*} {l : Filter ι} {c : ι → ℍ[ℝ] → ℝ} (hc : ∀ i, InvF (c i))
    (hm : ∀ i, Measurable (c i)) (hb : ∀ i x, |c i x| ≤ 1) (hw : Weak volume l c fun _ => 0)
    {m : ℝ} (m0 : m ≠ 0) {h : ℍ[ℝ]} (hh : h ≠ 0) : Tendsto (fun i => J2 (c i) m h) l (𝓝 0) := by
  have h1 := hw.comp_map (measurable_twoStep h m) (twoStep_ac hh m0) hm
  have h2 := h1.div_const (D.real univ)
  rw [zero_div] at h2
  refine h2.congr fun i => ?_
  rw [div_eq_iff D_pos.ne']
  have m1 : Measurable fun x : ℝ × ℝ => c i (h*R x.1*(B m*R x.2*B m)) :=
    (hm i).comp ((continuous_two h m).comp continuous_swap).measurable
  have e1 : ∫ x, c i (twoStep h m x) ∂(Q.prod Q).prod D =
      ∫ x : (ℝ × ℝ) × ℂ, c i (h*R x.1.1*(B m*R x.1.2*B m))*1 ∂(Q.prod Q).prod D := by
    refine integral_congr_ae ?_
    have a0 : ∀ᵐ z ∂D, z ≠ 0 := by
      refine (Measure.absolutelyContinuous_of_le Measure.restrict_le_self : D ≪ volume).ae_le ?_
      exact ae_iff.mpr (by simp)
    have a1 : ∀ᵐ x ∂Q, Real.cos x ≠ 0 := Q_ac.ae_le ae_cos
    have b1 : ∀ᵐ x ∂(Q.prod Q).prod D, Real.cos x.1.1 ≠ 0 :=
      Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae a1)
    have b2 : ∀ᵐ x ∂(Q.prod Q).prod D, Real.cos x.1.2 ≠ 0 :=
      Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae a1)
    have b3 : ∀ᵐ x ∂(Q.prod Q).prod D, x.2 ≠ 0 := Measure.quasiMeasurePreserving_snd.ae a0
    filter_upwards [b1, b2, b3] with x x1 x2 x3
    rw [mul_one, twoStep_eq (hc i) h m x1 x2 x3]
  rw [e1, integral_prod_mul (fun x : ℝ × ℝ => c i (h*R x.1*(B m*R x.2*B m))) fun _ => (1:ℝ)]
  congr 1
  · rw [integral_prod _ (bint m1 fun _ => hb i _), J2_swap (hm i) (hb i)]
  · simp

theorem J2_tendsto {ι : Type*} {l : Filter ι} {c : ι → ℍ[ℝ] → ℝ} (hc : ∀ i, InvF (c i))
    (hm : ∀ i, Measurable (c i)) (hb : ∀ i x, |c i x| ≤ 1) (hw : Weak volume l c fun _ => 0)
    {m : ι → ℝ} {m₀ : ℝ} (h0 : 0 < m₀) (hml : Tendsto m l (𝓝 m₀)) {h : ℍ[ℝ]} (hh : h ≠ 0) :
    Tendsto (fun i => J2 (c i) (m i) h) l (𝓝 0) := by
  have h1 := J2_fixed hc hm hb hw h0.ne' hh
  have h2 := ((arc_tendsto (lam_pos h0)).comp
    ((continuous_lam.tendsto m₀).comp hml)).const_mul (2*π)
  rw [mul_zero] at h2
  have h3 := h1.abs.add h2
  rw [abs_zero, add_zero] at h3
  refine squeeze_zero_norm' ?_ h3
  filter_upwards [hml.eventually (lt_mem_nhds h0)] with i hi
  have h4 := two_step_change (hc i) (hm i) (hb i) h h0 hi
  simp only [← Q_int] at h4
  change |J2 (c i) (m i) h-J2 (c i) m₀ h| ≤ _ at h4
  rw [Real.norm_eq_abs]
  have h5 := abs_sub_abs_le_abs_sub (J2 (c i) (m i) h) (J2 (c i) m₀ h)
  simp only [Function.comp_apply]
  linarith

/-- The forbidden step, normalised. -/
noncomputable def un (m : ℝ) : ℍ[ℝ] := ‖B m‖⁻¹ • B m

theorem norm_un (m : ℝ) : ‖un m‖ = 1 := by
  rw [un, norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (B_ne m))

theorem norm_R (x : ℝ) : ‖((R x : ℂ) : ℍ[ℝ])‖ = 1 := by
  have h := N_add (R x : ℍ[ℝ])
  have h2 : ‖((R x : ℂ) : ℍ[ℝ])‖^2 = 1 := by rw [← h]; simp [N₁, N₂, R]
  have h3 := norm_nonneg ((R x : ℂ) : ℍ[ℝ])
  nlinarith

theorem InvF.smul {c : ℍ[ℝ] → ℝ} (hc : InvF c) {r : ℝ} (hr : r ≠ 0) (g : ℍ[ℝ]) :
    c (r • g) = c g := by
  have h := hc g (r : ℂ) (by exact_mod_cast hr)
  rw [← h]; congr 1
  rw [Quaternion.coeComplex_coe, ← Quaternion.coe_commutes, Quaternion.coe_mul_eq_smul]

/-- The average over the circle around a point. -/
noncomputable def T (m : ℝ) (c : ℍ[ℝ] → ℝ) (g : ℍ[ℝ]) : ℝ := ∫ θ, c (g*(R θ*un m)) ∂Q

theorem continuous_un : Continuous un := by
  have h : Continuous B := by
    have : B = fun m : ℝ => (1:ℍ[ℝ])+m • (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) := by
      funext m; ext <;> simp [B]
    rw [this]; exact continuous_const.add (continuous_id.smul continuous_const)
  exact (h.norm.inv₀ fun m => norm_ne_zero_iff.mpr (B_ne m)).smul h

theorem T_cont (m : ℝ) : Continuous fun x : ℍ[ℝ] × ℝ => x.1*(R x.2*un m) :=
  continuous_fst.mul ((continuous_R.comp continuous_snd).mul continuous_const)

theorem T_meas {c : ℍ[ℝ] → ℝ} (hm : Measurable c) (m : ℝ) : Measurable (T m c) := by
  have h2 : StronglyMeasurable (Function.uncurry fun (g : ℍ[ℝ]) (θ : ℝ) => c (g*(R θ*un m))) :=
    (hm.comp (T_cont m).measurable).stronglyMeasurable
  exact (h2.integral_prod_right (ν := Q)).measurable

theorem T_bound {c : ℍ[ℝ] → ℝ} (hb : ∀ x, |c x| ≤ 1) (m : ℝ) (g : ℍ[ℝ]) : |T m c g| ≤ π := by
  have := bint_le (μ := Q) (C := 1) (F := fun θ => c (g*(R θ*un m))) fun _ => hb _
  rwa [Q_real, one_mul] at this

theorem J2_prod {c : ℍ[ℝ] → ℝ} (hm : Measurable c) (hb : ∀ x, |c x| ≤ 1) (m : ℝ) (h : ℍ[ℝ]) :
    J2 c m h = ∫ x : ℝ × ℝ, c (h*R x.2*(B m*R x.1*B m)) ∂Q.prod Q := by
  exact (integral_prod _ (two_int hm hb m h)).symm

theorem J2_meas {c : ℍ[ℝ] → ℝ} (hm : Measurable c) (hb : ∀ x, |c x| ≤ 1) (m : ℝ) :
    Measurable (J2 c m) := by
  rw [funext (J2_prod hm hb m)]
  have h1 : Continuous fun x : ℍ[ℝ] × (ℝ × ℝ) => x.1*R x.2.2*(B m*R x.2.1*B m) :=
    (continuous_fst.mul (continuous_R.comp (continuous_snd.comp continuous_snd))).mul
      ((continuous_const.mul (continuous_R.comp (continuous_fst.comp continuous_snd))).mul
        continuous_const)
  have h2 : StronglyMeasurable (Function.uncurry fun (h : ℍ[ℝ]) (x : ℝ × ℝ) =>
      c (h*R x.2*(B m*R x.1*B m))) := (hm.comp h1.measurable).stronglyMeasurable
  exact (h2.integral_prod_right (ν := Q.prod Q)).measurable

theorem star_un (m : ℝ) : star (un m) = R (π/2)*un m*R (-(π/2)) := by
  unfold un
  ext <;> simp [B, R]

theorem un_star (m : ℝ) : star (un m)*un m = 1 := by rw [star_mul_self, norm_un]; simp

theorem step_shift {c : ℍ[ℝ] → ℝ} (hc : InvF c) (hm : Measurable c)
    {ν : Measure ℍ[ℝ]} (hν : Good ν) (m θ α : ℝ) :
    ∫ g, c (g*(R θ*un m))*T m c g ∂ν = ∫ h, c h*∫ s, c (h*R α*(B m*R s*B m)) ∂Q ∂ν := by
  let w : ℍ[ℝ] := R (α+-(π/2))*star (un m)*R (-θ)
  have hw : ‖w‖ = 1 := by simp only [w, norm_mul, norm_R, norm_star, norm_un, one_mul]
  have h1 := (hν.rot w hw)
  have hF : Measurable fun g => c (g*(R θ*un m))*T m c g :=
    (hm.comp (continuous_mul_const _).measurable).mul (T_meas hm m)
  have h2 := integral_map (μ := ν) (φ := fun x => x*w) h1.measurable.aemeasurable
    (f := fun g => c (g*(R θ*un m))*T m c g) hF.aestronglyMeasurable
  rw [h1.map_eq] at h2
  rw [h2]
  refine integral_congr_ae (Eventually.of_forall fun h => ?_)
  simp only
  have e1 : h*w*(R θ*un m) = h*R (α+-(π/2)) := by
    have : ((R (-θ) : ℂ) : ℍ[ℝ])*(R θ : ℍ[ℝ]) = 1 := by
      rw [← Quaternion.coeComplex_mul, ← R_add, neg_add_cancel]; ext <;> simp [R]
    calc h*w*(R θ*un m) = h*R (α+-(π/2))*(star (un m)*(R (-θ)*R θ)*un m) := by
          simp only [w, mul_assoc]
      _ = _ := by rw [this, mul_one, un_star, mul_one]
  rw [e1, hc _ _ (R_ne _)]
  congr 1
  have hp : Function.Periodic (fun s => c (h*R α*(B m*R s*B m))) π := by
    intro s
    simp only
    rw [R_pi, mul_neg, neg_mul, mul_neg, hc.neg]
  rw [← Q_shift hp (-θ+-(π/2))]
  refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
  simp only
  have r0 : ‖B m‖⁻¹*‖B m‖⁻¹ ≠ 0 := by
    have := inv_ne_zero (norm_ne_zero_iff.mpr (B_ne m)); exact mul_ne_zero this this
  rw [← hc.smul r0 (h*R α*(B m*R (φ+(-θ+-(π/2)))*B m))]
  congr 1
  have e2 : h*w*(R φ*un m) = h*R α*(un m*R (φ+(-θ+-(π/2)))*un m) := by
    have a : ((R (α+-(π/2)) : ℂ) : ℍ[ℝ])*R (π/2) = R α := by
      rw [← Quaternion.coeComplex_mul, ← R_add]; congr 2; ring
    have b : ((R (-(π/2)) : ℂ) : ℍ[ℝ])*(R (-θ)*R φ) = R (φ+(-θ+-(π/2))) := by
      rw [← Quaternion.coeComplex_mul, ← R_add, ← Quaternion.coeComplex_mul, ← R_add]
      congr 2; ring
    calc h*w*(R φ*un m)
        = h*(R (α+-(π/2))*R (π/2))*(un m*(R (-(π/2))*(R (-θ)*R φ))*un m) := by
          simp only [w, star_un, mul_assoc]
      _ = _ := by rw [a, b]
  rw [e2]
  simp only [un, smul_mul_assoc, mul_smul_comm, smul_smul]

/-- The mean square of a circle average is a two-step average. -/
theorem square_average {c : ℍ[ℝ] → ℝ} (hc : InvF c) (hm : Measurable c) (hb : ∀ x, |c x| ≤ 1)
    {ν : Measure ℍ[ℝ]} (hν : Good ν) (m : ℝ) :
    ∫ g, T m c g^2 ∂ν = ∫ h, c h*J2 c m h ∂ν := by
  have := hν.fin
  have p := Real.pi_pos
  have bT := T_bound hb m
  let Z := ∫ g, c (g*(R 0*un m))*T m c g ∂ν
  have hZ (θ : ℝ) : ∫ g, c (g*(R θ*un m))*T m c g ∂ν = Z := by
    rw [step_shift hc hm hν m θ 0, ← step_shift hc hm hν m 0 0]
  have h1 : ∫ g, T m c g^2 ∂ν = π*Z := by
    have e (g : ℍ[ℝ]) : T m c g^2 = ∫ θ, c (g*(R θ*un m))*T m c g ∂Q := by
      rw [integral_mul_const, sq]; rfl
    simp only [e]
    rw [integral_integral_swap]
    · simp only [hZ]
      rw [integral_const, Q_real, smul_eq_mul]
    · refine bint (C := 1*π) ?_ fun x => ?_
      · exact (hm.comp (T_cont m).measurable).mul ((T_meas hm m).comp measurable_fst)
      · simp only [Function.uncurry, abs_mul]
        exact mul_le_mul (hb _) (bT _) (abs_nonneg _) zero_le_one
  have h2 : π*Z = ∫ h, c h*J2 c m h ∂ν := by
    have e : π*Z = ∫ α, ∫ h, c h*∫ s, c (h*R α*(B m*R s*B m)) ∂Q ∂ν ∂Q := by
      simp only [← step_shift hc hm hν m 0]
      rw [integral_const, Q_real, smul_eq_mul]
    have c1 : Continuous fun x : (ℝ × ℍ[ℝ]) × ℝ => x.1.2*R x.1.1*(B m*R x.2*B m) :=
      ((continuous_snd.comp continuous_fst).mul
        (continuous_R.comp (continuous_fst.comp continuous_fst))).mul
        ((continuous_const.mul (continuous_R.comp continuous_snd)).mul continuous_const)
    have m1 : Measurable fun x : ℝ × ℍ[ℝ] => ∫ s, c (x.2*R x.1*(B m*R s*B m)) ∂Q := by
      have h2 : StronglyMeasurable (Function.uncurry fun (x : ℝ × ℍ[ℝ]) (s : ℝ) =>
          c (x.2*R x.1*(B m*R s*B m))) := (hm.comp c1.measurable).stronglyMeasurable
      exact (h2.integral_prod_right (ν := Q)).measurable
    rw [e, integral_integral_swap]
    · refine integral_congr_ae (Eventually.of_forall fun h => ?_)
      simp only
      rw [integral_const_mul, J2_swap hm hb]
    · refine bint (C := 1*π) ((hm.comp measurable_snd).mul m1) fun x => ?_
      simp only [Function.uncurry, abs_mul]
      refine mul_le_mul (hb _) ?_ (abs_nonneg _) zero_le_one
      have := bint_le (μ := Q) (C := 1) (F := fun s => c (x.2*R x.1*(B m*R s*B m))) fun _ => hb _
      rwa [Q_real, one_mul] at this
  rw [h1, h2]

theorem square_tendsto {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {c : ι → ℍ[ℝ] → ℝ}
    (hc : ∀ i, InvF (c i)) (hm : ∀ i, Measurable (c i)) (hb : ∀ i x, |c i x| ≤ 1)
    (hw : Weak volume l c fun _ => 0) {ν : Measure ℍ[ℝ]} (hν : Good ν)
    {m : ι → ℝ} {m₀ : ℝ} (h0 : 0 < m₀) (hml : Tendsto m l (𝓝 m₀)) :
    Tendsto (fun i => ∫ g, T (m i) (c i) g^2 ∂ν) l (𝓝 0) := by
  have := hν.fin
  simp only [fun i => square_average (hc i) (hm i) (hb i) hν (m i)]
  have h := tendsto_integral_filter_of_dominated_convergence (μ := ν) (l := l)
    (F := fun i h => c i h*J2 (c i) (m i) h) (f := fun _ => 0) (fun _ => π*π)
    (Eventually.of_forall fun i => ((hm i).mul (J2_meas (hm i) (hb i) (m i))).aestronglyMeasurable)
    (Eventually.of_forall fun i => Eventually.of_forall fun h => ?_) (integrable_const _) ?_
  · simpa using h
  · rw [Real.norm_eq_abs, abs_mul]
    have := mul_le_mul (hb i h) (J2_bound (hb i) (m i) h) (abs_nonneg _) zero_le_one
    linarith
  · have h1 : ∀ᵐ h ∂ν, h ≠ (0:ℍ[ℝ]) := hν.ac.ae_le (ae_iff.mpr (by simp))
    filter_upwards [h1] with h hh
    have h2 := J2_tendsto hc hm hb hw h0 hml hh
    refine squeeze_zero_norm (fun i => ?_) (by simpa using h2.abs)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hb i h)

end SphereFive
