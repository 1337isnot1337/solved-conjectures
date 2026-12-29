import Conjectures.NormalityBeyondPisot.GridSampling
import Conjectures.NormalityBeyondPisot.SceneryStep
import Conjectures.NormalityBeyondPisot.Host

/-!
# The scenery theorem

If a locally finite measure generates a nontrivial distribution on which the magnification by `b`
acts ergodically, the greedy orbits in base `b` of `f x` equidistribute for the Parry measure at
almost every `x`, for every `C¹` diffeomorphism `f`.
-/

open MeasureTheory Filter Topology Set ProbabilityTheory Real Asymptotics
open PisotRajchmanNormality BugeaudCantorSelfNormal
open scoped ENNReal BoundedContinuousFunction

namespace NormalityBeyondPisot

open Sampling

/-- The points whose orbit meets a countable set at a given time are countable. -/
lemma countable_iterate_greedy {b : ℝ} (hb : b ≠ 0) (k : ℕ) {A : Set ℝ} (hA : A.Countable) :
    ((greedy b)^[k] ⁻¹' A).Countable := by
  induction k generalizing A with
  | zero => exact hA
  | succ k ih =>
    rw [Function.iterate_succ', preimage_comp]
    refine ih ?_
    refine ((hA.prod (countable_univ (α := ℤ))).image fun p : ℝ × ℤ => (p.1 + p.2) / b).mono fun y hy => ?_
    exact ⟨(greedy b y, ⌊b * y⌋), ⟨hy, mem_univ _⟩, by simp only [greedy]; field_simp; ring⟩

/-- The multiples of `b⁻¹` are countable. -/
lemma countable_breaks {b : ℝ} (hb : b ≠ 0) : {x : ℝ | ∃ n : ℤ, b * x = n}.Countable := by
  refine (countable_range fun n : ℤ => (n : ℝ) / b).mono ?_
  rintro x ⟨n, hn⟩
  exact ⟨n, by simp only; rw [← hn]; field_simp⟩

lemma measurable_updLaw (b : ℝ) : Measurable fun a : Law × ℝ => updLaw b a.1 a.2 := by
  have hJ : MeasurableSet {r : (Law × ℝ) × ℝ | ⌊b * r.2⌋ = ⌊b * r.1.2⌋} :=
    measurableSet_eq_fun (Int.measurable_floor.comp (by fun_prop)) (Int.measurable_floor.comp (by fun_prop))
  exact measurable_cutLaw unitZero measurable_fst hJ ((measurable_greedy b).comp measurable_snd)

/-- The update of the quadruple by the integer part. -/
noncomputable def cellStep (b : ℝ) (q : ℝ × Law × ℝ × ℝ) : ℝ × Law × ℝ × ℝ :=
  (q.1, updLaw b q.2.1 q.2.2.2, greedy b q.2.2.1, greedy b q.2.2.2)

lemma measurable_cellStep (b : ℝ) : Measurable (cellStep b) := by
  have hY : Measurable fun q : ℝ × Law × ℝ × ℝ => q.2.2.2 := by fun_prop
  have hX : Measurable fun q : ℝ × Law × ℝ × ℝ => q.2.2.1 := by fun_prop
  have hL : Measurable fun q : ℝ × Law × ℝ × ℝ => (q.2.1, q.2.2.2) := by fun_prop
  exact measurable_fst.prodMk (((measurable_updLaw b).comp hL).prodMk
    (((measurable_greedy b).comp hX).prodMk ((measurable_greedy b).comp hY)))

lemma unif_one : unif 1 = volume.restrict (Icc (0 : ℝ) 1) := by rw [unif]; simp

namespace SceneData

variable {b α β : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ] {Q : Measure Scene} [IsProbabilityMeasure Q]
  (D : SceneData b α β μ Q)
include D

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure Q] in
/-- The observed quadruple of the random grid. -/
lemma observe_eq (f : ℝ → ℝ) (k : ℕ) (ω : Grid α β) :
    observe b b f (gc b) (gh b) gx (gridCond b μ) k ω
      = (gt ω, gridCond b μ k ω, (greedy b)^[k] (f (gx ω)), (greedy b)^[k] (gy ω)) := by
  have hb := D.one_lt
  rw [observe, coord_grid, phase, natDepth_self hb, logb_self_eq hb, gc,
    Real.logb_rpow (by linarith) hb.ne']
  congr 1
  ring

/-- In the limit the cell of `Y` has positive mass. -/
lemma ae_cell_ne_zero : ∀ᵐ p ∂(pairLimit b Q), ofLaw p.1 {v | ⌊b * v⌋ = ⌊b * p.2⌋} ≠ 0 := by
  have hp := D.prob_pair
  have hfst := (Measure.isProbabilityMeasure_map_iff (μ := pairLimit b Q) measurable_fst.aemeasurable).2 hp
  have hfl : Measurable fun v : ℝ => ⌊b * v⌋ := Int.measurable_floor.comp (by fun_prop)
  have hset : MeasurableSet {p : Law × ℝ | ofLaw p.1 {v | ⌊b * v⌋ = ⌊b * p.2⌋} ≠ 0} := by
    have h1 : MeasurableSet {r : (Law × ℝ) × ℝ | ⌊b * r.2⌋ = ⌊b * r.1.2⌋} :=
      measurableSet_eq_fun (hfl.comp measurable_snd) (hfl.comp (measurable_snd.comp measurable_fst))
    exact (Kernel.measurable_kernel_prodMk_left (κ := Kernel.comap (ofLaw : Kernel Law ℝ)
      (Prod.fst : Law × ℝ → Law) measurable_fst) h1) (measurableSet_singleton 0).compl
  rw [D.pair_disint]
  refine (Measure.ae_compProd_iff hset).2 (Eventually.of_forall fun L => ?_)
  have h2 : ∀ n : ℤ, ∀ᵐ v ∂(ofLaw L), ⌊b * v⌋ = n → ofLaw L {w | ⌊b * w⌋ = n} ≠ 0 := fun n => by
    by_cases h0 : ofLaw L {w | ⌊b * w⌋ = n} = 0
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with v hv hv'
      exact absurd hv' hv
    · exact Eventually.of_forall fun _ _ => h0
  filter_upwards [ae_all_iff.2 h2] with v hv
  exact hv _ rfl

/-- **The marginal of every joint limit is the Parry measure.** -/
theorem limit_marginal {f : ℝ → ℝ} {u : ℝ} (hf' : deriv f u ≠ 0) (hpos : ∀ w, μ (ball u w) ≠ 0) (hu : u ∈ Icc α β)
    (hcell : IsTimeLimit (gridKer D.le) u (cellObs b μ) atTop
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (pairLimit b Q)))
    {l : Filter ℕ} [l.NeBot] [l.IsCountablyGenerated] (hl : l ≤ atTop) {R : Measure (ℝ × Law × ℝ × ℝ)}
    [IsProbabilityMeasure R] (hbox : ∀ᵐ q ∂R, q ∈ obsBox b b)
    (hR : IsTimeLimit (gridKer D.le) u (observe b b f (gc b) (gh b) gx (gridCond b μ)) l R)
    (hac : R.map (shear b (deriv f u)) ≪ (R.map fun q => (shear b (deriv f u) q).1) ⊗ₘ lawKernel)
    (hobs : ∀ k, Measurable (observe b b f (gc b) (gh b) gx (gridCond b μ) k : Grid α β → _)) :
    R.map (fun q => q.2.2.1) = parry b := by
  have hb := D.one_lt
  have hb0 : 0 < b := by linarith
  have hU : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have hp := D.prob_pair
  -- the law of the phase, the conditional law and the remainder
  set pr : ℝ × Law × ℝ × ℝ → ℝ × Law × ℝ := fun q => (q.1, q.2.1, q.2.2.2) with hpr
  have hprc : Continuous pr := by fun_prop
  have hprm := hprc.measurable
  have hlaw : R.map pr = (volume.restrict (Icc (0 : ℝ) 1)).prod (pairLimit b Q) := by
    have hM := (Measure.isProbabilityMeasure_map_iff (μ := R) hprm.aemeasurable).2 inferInstance
    have h1 := hR.map hobs hl hprm (Eventually.of_forall fun q => hprc.continuousAt)
    refine h1.unique (V := fun k ω => pr (observe b b f (gc b) (gh b) gx (gridCond b μ) k ω)) fun g => ?_
    refine ((hcell g).mono_left hl).congr fun N => ?_
    rw [avg, avg]
    simp only [hpr, D.observe_eq, cellObs]
  have htm : R.map (fun q => q.1) = volume.restrict (Icc (0 : ℝ) 1) := by
    have h1 := congrArg (Measure.map Prod.fst) hlaw
    rw [Measure.map_map measurable_fst hprm] at h1
    have h2 := Measure.fst_prod (μ := volume.restrict (Icc (0 : ℝ) 1)) (ν := pairLimit b Q)
    rw [Measure.fst] at h2
    exact h1.trans h2
  have hproj : Measurable fun q : ℝ × Law × ℝ × ℝ => (q.2.1, q.2.2.2) := by fun_prop
  have hpair : R.map (fun q => (q.2.1, q.2.2.2)) = pairLimit b Q := by
    have h1 := congrArg (Measure.map Prod.snd) hlaw
    rw [Measure.map_map measurable_snd hprm] at h1
    have h2 := Measure.snd_prod (μ := volume.restrict (Icc (0 : ℝ) 1)) (ν := pairLimit b Q)
    rw [Measure.snd] at h2
    exact h1.trans h2
  have hF : ∀ p : Law × ℝ → Prop, (∀ᵐ r ∂(pairLimit b Q), p r) → ∀ᵐ q ∂R, p (q.2.1, q.2.2.2) := fun p h => by
    rw [← hpair] at h; exact ae_of_ae_map hproj.aemeasurable h
  obtain ⟨η, hη, hrate⟩ := exists_pair_decay hb D.inv D.erg D.nontrivial
  have hY : ∀ᵐ q ∂R, q.2.2.2 ∈ Ico (0 : ℝ) 1 := hF (fun p => p.2 ∈ Ico (0 : ℝ) 1) (hrate.mono fun q h => h.1)
  have hlam : ∀ᵐ q ∂R, NullSingletonClass (ofLaw q.2.1) :=
    hF (fun p => NullSingletonClass (ofLaw p.1)) (ae_of_ae_map measurable_fst.aemeasurable D.atomless_limit)
  have hcp := hF (fun p => ofLaw p.1 {v | ⌊b * v⌋ = ⌊b * p.2⌋} ≠ 0) D.ae_cell_ne_zero
  obtain ⟨hXat, hYat⟩ := Sampling.atomless_of_ac hb0 hf' hac hlam
  have hXm : Measurable fun q : ℝ × Law × ℝ × ℝ => q.2.2.1 := by fun_prop
  have hYm : Measurable fun q : ℝ × Law × ℝ × ℝ => q.2.2.2 := by fun_prop
  have havoidX : ∀ A : Set ℝ, A.Countable → ∀ᵐ q ∂R, q.2.2.1 ∉ A := fun A hA =>
    ae_of_ae_map hXm.aemeasurable (measure_eq_zero_iff_ae_notMem.1 (hA.measure_zero _))
  have havoidY : ∀ A : Set ℝ, A.Countable → ∀ᵐ q ∂R, q.2.2.2 ∉ A := fun A hA =>
    ae_of_ae_map hYm.aemeasurable (measure_eq_zero_iff_ae_notMem.1 (hA.measure_zero _))
  have hX : ∀ᵐ q ∂R, q.2.2.1 ∈ Ico (0 : ℝ) 1 := by
    filter_upwards [hbox, havoidX {1} (countable_singleton 1)] with q hq h1
    exact ⟨hq.2.2.1.1, lt_of_le_of_ne hq.2.2.1.2 h1⟩
  -- invariance under the update
  have hinv0 : R.map (cellStep b) = R := by
    refine hR.invariant hobs hl (measurable_cellStep b) ?_ fun k _ => ?_
    · filter_upwards [havoidX _ (countable_breaks hb0.ne'), havoidY _ (countable_breaks hb0.ne'), hlam, hcp]
        with q h1 h2 h3 h4
      have h5 : ContinuousAt (fun q : ℝ × Law × ℝ × ℝ => updLaw b q.2.1 q.2.2.2) q :=
        ContinuousAt.comp (g := fun a : Law × ℝ => updLaw b a.1 a.2)
          (f := fun q : ℝ × Law × ℝ × ℝ => (q.2.1, q.2.2.2))
          (continuousAt_updLaw h4 hb0.ne' fun n hn => h2 ⟨n, hn⟩) (by fun_prop)
      have h6 : ContinuousAt (fun q : ℝ × Law × ℝ × ℝ => greedy b q.2.2.1) q :=
        ContinuousAt.comp (g := greedy b) (f := fun q : ℝ × Law × ℝ × ℝ => q.2.2.1)
          (continuousAt_greedy fun n hn => h1 ⟨n, hn⟩) (by fun_prop)
      have h7 : ContinuousAt (fun q : ℝ × Law × ℝ × ℝ => greedy b q.2.2.2) q :=
        ContinuousAt.comp (g := greedy b) (f := fun q : ℝ × Law × ℝ × ℝ => q.2.2.2)
          (continuousAt_greedy fun n hn => h2 ⟨n, hn⟩) (by fun_prop)
      exact continuousAt_fst.prodMk (h5.prodMk (h6.prodMk h7))
    · have hzero : ∀ᵐ ω ∂(gridKer D.le u), (greedy b)^[k] (gy ω) ≠ 0 := by
        have h1 := map_pair_gridKer (h := D.le) u
        have h2 : ∀ᵐ r ∂((gridKer D.le u).map fun ω => (gt ω, gy ω)), (greedy b)^[k] r.2 ≠ 0 := by
          have hU' : IsProbabilityMeasure (volume.restrict (Ico (0 : ℝ) 1)) := ⟨by simp⟩
          rw [h1]
          refine Measure.quasiMeasurePreserving_snd.ae (p := fun y => (greedy b)^[k] y ≠ 0) ?_
          exact measure_eq_zero_iff_ae_notMem.1
            ((countable_iterate_greedy hb0.ne' k (countable_singleton 0)).measure_zero _)
        exact ae_of_ae_map (measurable_gt.prodMk measurable_gy).aemeasurable h2
      filter_upwards [hzero, gx_gridKer (h := D.le) hu] with ω h1 h2
      have h3 : 0 < (greedy b)^[k] (gy ω) := lt_of_le_of_ne
        (iterate_greedy_mem b ⟨(gy_mem ω).1, (gy_mem ω).2.le⟩ k).1 h1.symm
      have h4 := cell_pos (μ := μ) hb k h3 (by rw [h2]; exact hpos)
      rw [D.observe_eq, D.observe_eq, cellStep, gridCond_succ hb k ω h4 (measure_ne_top _ _),
        Function.iterate_succ_apply', Function.iterate_succ_apply']
  have hinv : MeasurePreserving (gridStep b) R R := by
    refine ⟨measurable_gridStep b, (Measure.map_congr ?_).trans hinv0⟩
    filter_upwards [hY, hlam] with q h1 h2
    rw [gridStep, cellStep, digitLaw_eq hb h1]
  -- the resampling hypotheses
  have hRes : Resampling R (fun q => q.1) (fun q => q.2.2.1) (fun q => q.2.2.2) (fun q => q.2.1) ofLaw b
      (deriv f u) 1 (η / (2 * log b)) :=
    { measurable_t := by fun_prop
      measurable_X := hXm
      measurable_Y := hYm
      measurable_lam := by fun_prop
      one_lt := hb
      slope := hf'
      length := one_pos
      exponent := div_pos hη (mul_pos two_pos (log_pos hb))
      uniform := htm.trans unif_one.symm
      mem_X := hX.mono fun q hq => ⟨hq.1, hq.2.le⟩
      mem_Y := hY.mono fun q hq => ⟨hq.1, hq.2.le⟩
      ac := hac
      regular := by
        intro ε hε
        obtain ⟨m₀, hm₀⟩ := exists_decaySet hrate hε
        refine ⟨decaySet b η m₀, measurableSet_decaySet b η m₀, ?_, ?_⟩
        · rw [← hpair, measureReal_def, Measure.map_apply hproj (measurableSet_decaySet b η m₀).compl] at hm₀
          exact hm₀
        · obtain ⟨C, hCb⟩ := decaySet_holder hb hη m₀
          exact ⟨C, Eventually.of_forall fun L => hCb L⟩ }
  have hind : Indep (MeasurableSpace.comap (fun q : ℝ × Law × ℝ × ℝ => q.1) inferInstance)
      (MeasurableSpace.comap (fun q : ℝ × Law × ℝ × ℝ => q.2.1) inferInstance) R := by
    have hL : Measurable fun q : ℝ × Law × ℝ × ℝ => q.2.1 := by fun_prop
    refine (IndepFun_iff_Indep _ _ _).1 ((indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      hL.aemeasurable).2 ?_)
    have h1 := congrArg (Measure.map (Prod.map id Prod.fst)) hlaw
    have h2 : Measurable (Prod.map id Prod.fst : ℝ × Law × ℝ → ℝ × Law) := measurable_id.prodMap measurable_fst
    rw [Measure.map_map h2 hprm, ← Measure.map_prod_map _ _ measurable_id measurable_fst, Measure.map_id] at h1
    have h3 : R.map (fun q => q.2.1) = (pairLimit b Q).map Prod.fst := by
      rw [← hpair, Measure.map_map measurable_fst hproj]; rfl
    rw [h3, htm]
    exact h1
  have hent := (resampling_criterion_cond hRes hind (info_gridStep_isLittleO hb hinv hX hY)).2
  have hXp := (Measure.isProbabilityMeasure_map_iff (μ := R) hXm.aemeasurable).2 inferInstance
  refine eq_parry_of_entropy hb ?_ ?_ ?_
  · exact (ae_map_iff hXm.aemeasurable measurableSet_Ico).2 hX
  · have h1 := congrArg (Measure.map fun q : ℝ × Law × ℝ × ℝ => q.2.2.1) hinv.map_eq
    rw [Measure.map_map hXm hinv.measurable] at h1
    rw [Measure.map_map (measurable_greedy b) hXm]
    exact h1
  · refine hent.congr fun n => ?_
    rw [H_map hXm (measurable_cell n)]

/-- **Equidistribution for a compactly supported probability.** -/
theorem equidistributes {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hf' : ∀ u, deriv f u ≠ 0) :
    ∀ᵐ x ∂μ, Equidistributes (fun k => (greedy b)^[k] (f x)) (parry b) := by
  have hs := D.sampling hf hf'
  have hP := D.prob_grid
  have h1 := hs.branch_lemma
  have h2 := hs.ae_fibre
  rw [D.map_gx] at h1 h2
  have h3 : ∀ᵐ x ∂μ, x ∈ Icc α β := D.mem
  filter_upwards [h1, h2, h3, ae_ball_pos μ, D.ae_limit] with u h1 h2 h3 h4 h5
  refine hs.equidistributes_of_limits h2 fun φ hφ R hR hbox hlim => ?_
  have hne : (map φ atTop).NeBot := inferInstance
  exact D.limit_marginal (hf' u) h4 h3 h5 hφ hbox hlim (h1 _ hne hφ R hR hlim) hs.measurable_observe

end SceneData

/-- Restriction to a neighbourhood and scaling do not change the fine sceneries. -/
lemma scene_eventually_eq (μ : Measure ℝ) {α β x : ℝ} (hx : x ∈ Ioo α β) {t : ℝ≥0∞} (ht0 : t ≠ 0) (ht : t ≠ ∞) :
    ∀ᶠ u in atTop, scene (t • μ.restrict (Icc α β)) x u = scene μ x u := by
  have h1 : 0 < min (x - α) (β - x) := lt_min (by linarith [hx.1]) (by linarith [hx.2])
  filter_upwards [tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds h1)] with u hu
  have hsub : ball x u ⊆ Icc α β := Icc_subset_Icc (by linarith [min_le_left (x - α) (β - x)])
    (by linarith [min_le_right (x - α) (β - x)])
  rw [scene, scene]
  refine normLaw_eq_of_smul ht0 ht ?_
  rw [Measure.restrict_smul, Measure.restrict_restrict (measurableSet_ball _ _), inter_eq_left.2 hsub,
    Measure.map_smul _ (by fun_prop), Measure.restrict_smul]

/-- Generation passes to normalized restrictions to compact intervals. -/
lemma Generates.restrict {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] [NullSingletonClass μ] {Q : Measure Scene}
    (h : Generates μ Q) {α β : ℝ} {t : ℝ≥0∞} (ht0 : t ≠ 0) (ht : t ≠ ∞) :
    Generates (t • μ.restrict (Icc α β)) Q := by
  have hfin : IsFiniteMeasure (μ.restrict (Icc α β)) := ⟨by
    rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  have hfin' : IsFiniteMeasure (t • μ.restrict (Icc α β)) := Measure.smul_finite _ ht
  refine Measure.ae_smul_measure ?_ _
  have h1 : ∀ᵐ x ∂(μ.restrict (Icc α β)), x ∈ Ioo α β := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [ae_restrict_of_ae h, h1] with x hx hxI g
  have hm : ∀ (ν : Measure ℝ) [SFinite ν], Measurable fun u : ℝ => g (scene ν x u) := fun ν _ =>
    g.continuous.measurable.comp ((measurable_scene ν).comp (measurable_const.prodMk measurable_id))
  have hi : ∀ (ν : Measure ℝ) [SFinite ν] (T : ℝ), IntervalIntegrable (fun u => g (scene ν x u)) volume 0 T :=
    fun ν _ T => (intervalIntegrable_const (c := ‖g‖)).mono_fun (hm ν).aestronglyMeasurable
      (Eventually.of_forall fun s => by rw [Real.norm_of_nonneg (norm_nonneg g)]; exact g.norm_coe_le_norm _)
  have h2 := tendsto_time_average (F := fun u => g (scene (t • μ.restrict (Icc α β)) x u) - g (scene μ x u))
    ((hm _).sub (hm _)) (C := 2 * ‖g‖) (c := 0) (fun u => ?_) ?_
  · have h3 := h2.add (hx g)
    rw [zero_add] at h3
    refine h3.congr fun T => ?_
    rw [intervalIntegral.integral_sub (hi _ T) (hi _ T)]; ring
  · refine (abs_sub _ _).trans ?_
    simp only [← Real.norm_eq_abs]
    linarith [g.norm_coe_le_norm (scene (t • μ.restrict (Icc α β)) x u), g.norm_coe_le_norm (scene μ x u)]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [scene_eventually_eq μ hxI ht0 ht] with u hu
    rw [hu, sub_self]

/-- **The scenery theorem.** Let `b > 1`. Let `μ` be a locally finite measure on the line that
generates a probability `Q` on the space of laws on `[-1, 1]`, and suppose that `Q` is invariant
under the scaling flow, is not the point mass at the trivial scenery, and that the magnification
`S_{log b}` acts ergodically on `Q`. For every `C¹` diffeomorphism `f` of the line and `μ`-almost
every `x` the greedy orbit of `f x` in base `b` equidistributes for the Parry measure. -/
theorem scenery_equidistribution {b : ℝ} (hb : 1 < b) {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    {Q : Measure Scene} [IsProbabilityMeasure Q] (hgen : Generates μ Q)
    (hinv : ∀ u, 0 ≤ u → MeasurePreserving (zoom u) Q Q) (herg : Ergodic (zoom (log b)) Q)
    (hQ : Q ≠ Measure.dirac pointScene) {f : ℝ ≃ ℝ} (hf : ContDiff ℝ 1 f) (hf' : ContDiff ℝ 1 f.symm) :
    ∀ᵐ x ∂μ, Equidistributes (fun k => (greedy b)^[k] (f x)) (parry b) := by
  have hat := atomless_of_generates hgen hQ
  have key : ∀ n : ℕ, ∀ᵐ x ∂(μ.restrict (Icc (-(n : ℝ)) n)),
      Equidistributes (fun k => (greedy b)^[k] (f x)) (parry b) := by
    intro n
    by_cases h0 : μ (Icc (-(n : ℝ)) n) = 0
    · rw [Measure.restrict_eq_zero.2 h0]; exact ae_zero.symm ▸ eventually_bot
    have h1 : μ (Icc (-(n : ℝ)) n) ≠ ∞ := isCompact_Icc.measure_lt_top.ne
    have hp : IsProbabilityMeasure ((μ (Icc (-(n : ℝ)) n))⁻¹ • μ.restrict (Icc (-(n : ℝ)) n)) := ⟨by
      rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul, ENNReal.inv_mul_cancel h0 h1]⟩
    have D : SceneData b (-(n : ℝ)) n ((μ (Icc (-(n : ℝ)) n))⁻¹ • μ.restrict (Icc (-(n : ℝ)) n)) Q :=
      { one_lt := hb
        le := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        mem := by
          rw [Measure.smul_apply, Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty,
            smul_zero]
        inv := hinv
        erg := herg
        nontrivial := hQ
        gen := hgen.restrict (ENNReal.inv_ne_zero.2 h1) (ENNReal.inv_ne_top.2 h0) }
    have h2 := D.equidistributes hf (deriv_ne_zero_of_diffeo hf hf')
    exact (Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.2 h1)).1 h2
  have h1 := (ae_restrict_iUnion_iff (μ := μ) (fun n : ℕ => Icc (-(n : ℝ)) n) _).2 key
  have h2 : ⋃ n : ℕ, Icc (-(n : ℝ)) n = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    exact mem_iUnion.2 ⟨n, abs_le.1 hn⟩
  rwa [h2, Measure.restrict_univ] at h1

end NormalityBeyondPisot
