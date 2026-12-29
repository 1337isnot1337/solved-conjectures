import Conjectures.NormalityBeyondPisot.Normalize
import Conjectures.FPPLimitShape.AhlbergHoffman.Infra.Ergodic.Birkhoff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.ContinuousMap.CompactlySupported

/-!
# Sceneries

The magnifications `μ_{x,u}` of a measure on the line, the scaling flow on probabilities on
`[-1, 1]`, and the elementary properties of its invariant distributions.
-/

open MeasureTheory Filter Topology Set ProbabilityTheory Real
open scoped ENNReal BoundedContinuousFunction NNReal

namespace NormalityBeyondPisot

/-- Probabilities on `[-1, 1]`, with the weak topology. -/
abbrev Scene := ILaw (-1) 1

/-- The point `0` of `[-1, 1]`. -/
def origin : Icc (-1 : ℝ) 1 := ⟨0, by norm_num, by norm_num⟩

/-- The interval `[x - e^{-u}, x + e^{-u}]`. -/
noncomputable def ball (x u : ℝ) : Set ℝ := Icc (x - exp (-u)) (x + exp (-u))

/-- The scenery `μ_{x,u}`: the restriction of `μ` to `[x - e^{-u}, x + e^{-u}]`, normalized and
moved to `[-1, 1]` by `v ↦ e^u (v - x)`. If the interval has mass zero or infinity the value is the
point mass at `0`. -/
noncomputable def scene (μ : Measure ℝ) (x u : ℝ) : Scene :=
  normLaw origin ((μ.restrict (ball x u)).map fun v => exp u * (v - x))

/-- The scaling flow `S_u θ = θ_{0,u}`. -/
noncomputable def zoom (u : ℝ) (θ : Scene) : Scene := scene (onLine θ) 0 u

/-- The measure `μ` generates the distribution `Q`: at `μ`-almost every `x` the averages
`T⁻¹ ∫_0^T δ_{μ_{x,u}} du` converge weakly to `Q`. -/
def Generates (μ : Measure ℝ) (Q : Measure Scene) : Prop :=
  ∀ᵐ x ∂μ, ∀ g : Scene →ᵇ ℝ,
    Tendsto (fun T : ℝ => T⁻¹ * ∫ u in (0 : ℝ)..T, g (scene μ x u)) atTop (𝓝 (∫ θ, g θ ∂Q))

/-- The point mass at `0`. -/
noncomputable def pointScene : Scene := ⟨Measure.dirac origin, inferInstance⟩

lemma measurableSet_ball (x u : ℝ) : MeasurableSet (ball x u) := measurableSet_Icc

lemma mem_ball {x u v : ℝ} : v ∈ ball x u ↔ |exp u * (v - x)| ≤ 1 := by
  have h := exp_pos u
  rw [ball, abs_le, exp_neg, mem_Icc]
  have e1 : (-1 ≤ exp u * (v - x)) ↔ x - (exp u)⁻¹ ≤ v := by
    have : 1 + exp u * (v - x) = exp u * (v - (x - (exp u)⁻¹)) := by field_simp; ring
    constructor
    · intro h'
      have : 0 ≤ exp u * (v - (x - (exp u)⁻¹)) := by rw [← this]; linarith
      have := nonneg_of_mul_nonneg_right this h
      linarith
    · intro h'
      have := mul_nonneg h.le (sub_nonneg.2 h')
      linarith
  have e2 : (exp u * (v - x) ≤ 1) ↔ v ≤ x + (exp u)⁻¹ := by
    rw [mul_comm, ← le_div_iff₀ h, one_div]; constructor <;> intro <;> linarith
  rw [e1, e2]

lemma ball_mono {x u w : ℝ} (hw : 0 ≤ w) : ball x (u + w) ⊆ ball x u := by
  have : exp (-(u + w)) ≤ exp (-u) := exp_le_exp.2 (by linarith)
  exact Icc_subset_Icc (by linarith) (by linarith)

lemma preimage_ball (x u w : ℝ) : (fun v => exp u * (v - x)) ⁻¹' ball 0 w = ball x (u + w) := by
  ext v
  rw [mem_preimage, mem_ball, mem_ball, sub_zero, exp_add]
  ring_nf

lemma onLine_scene {μ : Measure ℝ} {x u : ℝ} (h0 : μ (ball x u) ≠ 0) (h1 : μ (ball x u) ≠ ∞) :
    onLine (scene μ x u) = (μ (ball x u))⁻¹ • (μ.restrict (ball x u)).map fun v => exp u * (v - x) :=
  onLine_normLaw_map (by fun_prop) (measurableSet_ball x u) (fun _ hv => abs_le.1 (mem_ball.1 hv)) h0 h1

lemma onLine_pointScene : onLine pointScene = Measure.dirac 0 := by
  rw [onLine_apply]
  exact Measure.map_dirac' measurable_subtype_coe _

lemma scene_of_null {μ : Measure ℝ} {x u : ℝ} (h0 : μ (ball x u) = 0) : scene μ x u = pointScene := by
  rw [scene, Measure.restrict_eq_zero.2 h0, Measure.map_zero, normLaw_of_not (by simp)]; rfl

/-- Magnifying a scenery. -/
lemma zoom_scene {μ : Measure ℝ} {x u w : ℝ} (hw : 0 ≤ w) (h0 : μ (ball x (u + w)) ≠ 0)
    (h1 : μ (ball x u) ≠ ∞) : zoom w (scene μ x u) = scene μ x (u + w) := by
  have h0' : μ (ball x u) ≠ 0 := fun h => h0 (measure_mono_null (ball_mono hw) h)
  have hm : Measurable fun v : ℝ => exp u * (v - x) := by fun_prop
  have hm' : Measurable fun v : ℝ => exp w * (v - 0) := by fun_prop
  rw [zoom, scene, scene.eq_def μ x (u + w)]
  refine normLaw_eq_of_smul (ENNReal.inv_ne_zero.2 h1) (ENNReal.inv_ne_top.2 h0') ?_
  rw [onLine_scene h0' h1, Measure.restrict_smul, Measure.restrict_map hm (measurableSet_ball _ _),
    preimage_ball, Measure.restrict_restrict (measurableSet_ball _ _), inter_eq_left.2 (ball_mono hw),
    Measure.map_smul _ hm'.aemeasurable, Measure.map_map hm' hm, Measure.restrict_smul]
  have e : (fun v : ℝ => exp w * (v - 0)) ∘ (fun v : ℝ => exp u * (v - x)) = fun v => exp (u + w) * (v - x) := by
    ext v
    simp only [Function.comp_apply, sub_zero, exp_add]; ring
  rw [e]

/-- The mass of a small ball after magnification. -/
lemma scene_ball {μ : Measure ℝ} {x u w : ℝ} (hw : 0 ≤ w) (h0 : μ (ball x u) ≠ 0)
    (h1 : μ (ball x u) ≠ ∞) :
    onLine (scene μ x u) (ball 0 w) = (μ (ball x u))⁻¹ * μ (ball x (u + w)) := by
  have hm : Measurable fun v : ℝ => exp u * (v - x) := by fun_prop
  rw [onLine_scene h0 h1, Measure.smul_apply, Measure.map_apply hm (measurableSet_ball _ _),
    preimage_ball, Measure.restrict_apply (measurableSet_ball _ _), inter_eq_left.2 (ball_mono hw),
    smul_eq_mul]

lemma measurable_scene (μ : Measure ℝ) [SFinite μ] : Measurable fun r : ℝ × ℝ => scene μ r.1 r.2 := by
  refine measurable_normLaw _ (Measure.measurable_of_measurable_coe _ fun s hs => ?_)
  have hS : MeasurableSet {r : (ℝ × ℝ) × ℝ | |exp r.1.2 * (r.2 - r.1.1)| ≤ 1 ∧ exp r.1.2 * (r.2 - r.1.1) ∈ s} :=
by
    have hm : Measurable fun r : (ℝ × ℝ) × ℝ => exp r.1.2 * (r.2 - r.1.1) := by fun_prop
    exact (measurableSet_le (continuous_abs.measurable.comp hm) measurable_const).inter (hm hs)
  have h := measurable_measure_prodMk_left (ν := μ) hS
  have e : ∀ r : ℝ × ℝ, ((μ.restrict (ball r.1 r.2)).map fun v => exp r.2 * (v - r.1)) s
      = μ (Prod.mk r ⁻¹' {r : (ℝ × ℝ) × ℝ | |exp r.1.2 * (r.2 - r.1.1)| ≤ 1 ∧ exp r.1.2 * (r.2 - r.1.1) ∈ s}) := by
    intro r
    have hm : Measurable fun v : ℝ => exp r.2 * (v - r.1) := by fun_prop
    rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs), inter_comm]
    congr 1
    ext v
    exact and_congr mem_ball Iff.rfl
  simp only [e]
  exact h

lemma measurable_zoom (u : ℝ) : Measurable (zoom u) :=
  measurable_cutLaw (A := Scene) origin (θ := id) measurable_id (J := univ ×ˢ ball 0 u)
    (MeasurableSet.univ.prod (measurableSet_ball 0 u)) (ψ := fun r => exp u * (r.2 - 0)) (by fun_prop)
    |> fun h => by
      have e : (fun θ : Scene => cutLaw origin (id θ) {v | (θ, v) ∈ (univ ×ˢ ball 0 u : Set (Scene × ℝ))}
          fun v => exp u * (v - 0)) = zoom u := by
        ext1 θ
        simp only [mem_prod, mem_univ, true_and, ofPred_mem_eq]; rfl
      rwa [e] at h

lemma zoom_pointScene {u : ℝ} : zoom u pointScene = pointScene := by
  have hz : (0 : ℝ) ∈ ball 0 u := mem_ball.2 (by simp)
  have h0 : onLine pointScene (ball 0 u) = 1 := by
    rw [onLine_pointScene, Measure.dirac_apply' _ (measurableSet_ball _ _), indicator_of_mem hz]; rfl
  refine onLine_injective ?_
  rw [zoom, onLine_scene (by rw [h0]; exact one_ne_zero) (by rw [h0]; exact ENNReal.one_ne_top), h0,
    onLine_pointScene, Measure.restrict_eq_self_of_ae_mem (s := ball 0 u) ((ae_dirac_iff (measurableSet_ball _ _)).2 hz),
    Measure.map_dirac' (by fun_prop)]
  simp

section invariant

variable {Q : Measure Scene} [IsProbabilityMeasure Q]

/-- Balls about `0` have positive mass, for one invariant magnification. -/
lemma ae_ball_ne_zero {u : ℝ} (h : MeasurePreserving (zoom u) Q Q) : ∀ᵐ θ ∂Q, onLine θ (ball 0 u) ≠ 0 := by
  set N := {θ : Scene | onLine θ (ball 0 u) = 0} with hN
  have hNm : MeasurableSet N := (Kernel.measurable_coe onLine (measurableSet_ball 0 u)) (measurableSet_singleton 0)
  have hd : Disjoint N {pointScene} := by
    rw [disjoint_singleton_right]
    intro hp
    have hz : (0 : ℝ) ∈ ball 0 u := mem_ball.2 (by simp)
    have h1 : onLine pointScene (ball 0 u) = 0 := hp
    rw [onLine_pointScene, Measure.dirac_apply' _ (measurableSet_ball _ _), indicator_of_mem hz] at h1
    exact one_ne_zero h1
  have h1 : N ∪ {pointScene} ⊆ zoom u ⁻¹' {pointScene} := by
    rintro θ (hθ | rfl)
    · exact scene_of_null hθ
    · exact zoom_pointScene
  have h2 := measure_mono (μ := Q) h1
  rw [h.measure_preimage (measurableSet_singleton _).nullMeasurableSet,
    measure_union hd (measurableSet_singleton _)] at h2
  have h3 : Q N ≤ 0 := by
    refine (ENNReal.add_le_add_iff_right (measure_ne_top Q {pointScene})).1 ?_
    rwa [zero_add]
  exact measure_eq_zero_iff_ae_notMem.1 (le_antisymm h3 zero_le)

/-- A nontrivial ergodic distribution does not charge the point mass. -/
lemma ae_ne_pointScene {w : ℝ} (h : Ergodic (zoom w) Q) (hQ : Q ≠ Measure.dirac pointScene) :
    ∀ᵐ θ ∂Q, θ ≠ pointScene := by
  have h1 : ({pointScene} : Set Scene) ⊆ zoom w ⁻¹' {pointScene} := by
    rintro θ rfl; exact zoom_pointScene
  have hs := measurableSet_singleton pointScene
  have h2 : zoom w ⁻¹' {pointScene} =ᵐ[Q] ({pointScene} : Set Scene) :=
    (ae_eq_of_subset_of_measure_ge h1 (h.measure_preimage hs.nullMeasurableSet).le hs.nullMeasurableSet
      (measure_ne_top _ _)).symm
  rcases h.toPreErgodic.ae_empty_or_univ hs.nullMeasurableSet h2 with h3 | h3
  · exact measure_eq_zero_iff_ae_notMem.1 (ae_eq_empty.1 h3)
  · refine absurd ?_ hQ
    refine Measure.ext fun A hA => ?_
    have h4 : ∀ᵐ θ ∂Q, θ = pointScene := eventuallyEqSet_univ.1 h3
    rw [Measure.dirac_apply' _ hA]
    by_cases hp : pointScene ∈ A
    · rw [indicator_of_mem hp, Pi.one_apply]
      have h5 : A =ᵐ[Q] univ := eventuallyEqSet_univ.2 (h4.mono fun θ hθ => hθ ▸ hp)
      rw [measure_congr h5, measure_univ]
    · rw [indicator_of_notMem hp]
      exact measure_eq_zero_iff_ae_notMem.2 (h4.mono fun θ hθ => hθ ▸ hp)

/-- An invariant distribution of the flow gives no atoms at a fixed nonzero place. -/
lemma ae_no_atom (h : ∀ u, 0 ≤ u → MeasurePreserving (zoom u) Q Q) {ε : ℝ} (hε : |ε| ≤ 1)
    (hε0 : ε ≠ 0) :
    ∀ s, 0 ≤ s → ∀ᵐ θ ∂Q, onLine θ {ε * exp (-s)} = 0 := by
  set A : ℝ → Set Scene := fun s => {θ | onLine θ {ε * exp (-s)} ≠ 0} with hA
  have hAm : MeasurableSet {r : ℝ × Scene | onLine r.2 {ε * exp (-r.1)} ≠ 0} := by
    have hS : MeasurableSet {q : (ℝ × Scene) × ℝ | q.2 = ε * exp (-q.1.1)} :=
      measurableSet_eq_fun (by fun_prop) (by fun_prop)
    have h1 := Kernel.measurable_kernel_prodMk_left (κ := Kernel.comap (onLine : Kernel Scene ℝ)
      (Prod.snd : ℝ × Scene → Scene) measurable_snd) hS
    exact h1 (measurableSet_singleton 0).compl
  have hAs : ∀ s, MeasurableSet (A s) := fun s => (measurable_const.prodMk measurable_id) hAm
  have hshift : ∀ u, 0 ≤ u → ∀ s, 0 ≤ s → Q (A (u + s)) = Q (A s) := by
    intro u hu s hs
    rw [← (h u hu).measure_preimage (hAs s).nullMeasurableSet]
    refine measure_congr (eventuallyEqSet_iff.2 ?_)
    filter_upwards [ae_ball_ne_zero (h u hu)] with θ hθ
    have hm : Measurable fun v : ℝ => exp u * (v - 0) := by fun_prop
    have hpre : (fun v : ℝ => exp u * (v - 0)) ⁻¹' {ε * exp (-s)} = {ε * exp (-(u + s))} := by
      ext v
      have := exp_pos u
      simp only [mem_preimage, mem_singleton_iff, sub_zero, neg_add, exp_add, exp_neg u]
      constructor
      · intro h; field_simp; linarith
      · rintro rfl; field_simp
    simp only [hA, mem_preimage, mem_ofPred_eq]
    rw [zoom, onLine_scene hθ (measure_ne_top _ _), Measure.smul_apply,
      Measure.map_apply hm (measurableSet_singleton _), hpre, smul_eq_mul]
    have hv : ε * exp (-(u + s)) ∈ ball 0 u := by
      rw [mem_ball, sub_zero, neg_add, exp_add, exp_neg u]
      have e : exp u * (ε * ((exp u)⁻¹ * exp (-s))) = ε * exp (-s) := by
        have := exp_pos u
        field_simp
      rw [e, abs_mul, abs_of_pos (exp_pos _)]
      have h1 : exp (-s) ≤ 1 := exp_le_one_iff.2 (by linarith)
      nlinarith [exp_pos (-s), abs_nonneg ε]
    rw [Measure.restrict_apply (measurableSet_singleton _), inter_eq_left.2 (singleton_subset_iff.2 hv)]
    exact ⟨fun h1 => mul_ne_zero (ENNReal.inv_ne_zero.2 (measure_ne_top _ _)) h1,
      fun h1 => right_ne_zero_of_mul h1⟩
  -- the times with an atom are countable for each law
  have hzero : ∀ᵐ r ∂(Q.prod (volume.restrict (Icc (0 : ℝ) 1))), onLine r.1 {ε * exp (-r.2)} = 0 := by
    have hAm' := measurable_swap hAm
    refine (Measure.measure_prod_null hAm').2 (Eventually.of_forall fun θ => ?_)
    refine measure_mono_null (t := {s : ℝ | onLine θ {ε * exp (-s)} ≠ 0}) (fun s hs => hs) ?_
    refine Set.Countable.measure_zero ?_ _
    have hc := Measure.countable_meas_level_set_pos (μ := onLine θ) (g := id) measurable_id
    refine (hc.preimage_of_injOn (f := fun s => ε * exp (-s)) ?_).mono fun s hs => ?_
    · intro s _ s' _ hss
      have := exp_injective (mul_left_cancel₀ hε0 hss)
      linarith
    · change 0 < onLine θ {a | id a = ε * exp (-s)}
      exact pos_iff_ne_zero.2 hs
  have h1 : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) 1)), ∀ᵐ θ ∂Q, onLine θ {ε * exp (-s)} = 0 :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hzero)
  have hne : (volume.restrict (Icc (0 : ℝ) 1)) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Icc]; simp
  have : NeZero (volume.restrict (Icc (0 : ℝ) 1)) := ⟨hne⟩
  obtain ⟨s₀, hs₀, hs₁⟩ := (h1.and (ae_restrict_mem measurableSet_Icc)).exists
  have h2 : Q (A 0) = 0 := by
    rw [← hshift s₀ hs₁.1 0 le_rfl, add_zero]; exact hs₀
  intro s hs
  have h3 := hshift s hs 0 le_rfl
  rw [add_zero, h2] at h3
  exact h3

end invariant

end NormalityBeyondPisot
