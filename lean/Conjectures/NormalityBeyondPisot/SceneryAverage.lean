import Conjectures.NormalityBeyondPisot.CellLaw
import Conjectures.NormalityBeyondPisot.TimeLimit
import Mathlib.Dynamics.Ergodic.Extreme

/-!
# Averages of sceneries over a random phase

The conditional law on the grid given the point, and the joint limit of the phase and of the
scenery at the depths of the cells. The limit is the product of the uniform law with the generated
distribution.
-/

open MeasureTheory Filter Topology Set ProbabilityTheory Real
open PisotRajchmanNormality
open scoped ENNReal BoundedContinuousFunction

namespace NormalityBeyondPisot

/-- The law of the phase and of the grid coordinate. -/
noncomputable def auxLaw : Measure (Icc (0 : ℝ) 1 × Ico (0 : ℝ) 1) :=
  ((volume : Measure ℝ).comap (↑)).prod ((volume : Measure ℝ).comap (↑))

instance : IsProbabilityMeasure auxLaw := by
  have h2 := isProbabilityMeasure_comap_coe (μ := volume) (s := Icc (0 : ℝ) 1) measurableSet_Icc (by simp)
  have h3 := isProbabilityMeasure_comap_coe (μ := volume) (s := Ico (0 : ℝ) 1) measurableSet_Ico (by simp)
  unfold auxLaw; infer_instance

/-- The conditional law on the grid given the point. -/
noncomputable def gridKer {α β : ℝ} (h : α ≤ β) : Kernel ℝ (Grid α β) :=
  Kernel.deterministic (projIcc α β h) (continuous_projIcc.measurable) ×ₖ Kernel.const ℝ auxLaw

variable {α β b : ℝ} {μ : Measure ℝ} {h : α ≤ β}

instance : IsMarkovKernel (gridKer h) := by unfold gridKer; infer_instance

lemma gridKer_apply (x : ℝ) : gridKer h x = auxLaw.map fun p => (projIcc α β h x, p) := by
  rw [gridKer, Kernel.prod_apply, Kernel.deterministic_apply, Kernel.const_apply, Measure.dirac_prod]

lemma gridKer_ae {x : ℝ} {p : Grid α β → Prop} (hp : ∀ᵐ q ∂auxLaw, p (projIcc α β h x, q)) :
    ∀ᵐ ω ∂(gridKer h x), p ω := by
  rw [gridKer_apply]
  exact (MeasurableEmbedding.ae_map_iff (measurableEmbedding_prodMk_left _)).2 hp

lemma gx_gridKer {x : ℝ} (hx : x ∈ Icc α β) : ∀ᵐ ω ∂(gridKer h x), gx ω = x :=
  gridKer_ae (Eventually.of_forall fun q => by simp [gx, projIcc_of_mem h hx])

lemma map_gt_gridKer (x : ℝ) : (gridKer h x).map gt = volume.restrict (Icc (0 : ℝ) 1) := by
  have h3 := isProbabilityMeasure_comap_coe (μ := volume) (s := Ico (0 : ℝ) 1) measurableSet_Ico (by simp)
  rw [gridKer_apply, Measure.map_map measurable_gt (by fun_prop)]
  have e : (gt ∘ fun p => (projIcc α β h x, p) : Icc (0 : ℝ) 1 × Ico (0 : ℝ) 1 → ℝ)
      = (fun t : Icc (0 : ℝ) 1 => (t : ℝ)) ∘ Prod.fst := rfl
  rw [e, ← Measure.map_map measurable_subtype_coe measurable_fst, auxLaw]
  have h4 := Measure.fst_prod (μ := (volume : Measure ℝ).comap ((↑) : Icc (0 : ℝ) 1 → ℝ))
    (ν := (volume : Measure ℝ).comap ((↑) : Ico (0 : ℝ) 1 → ℝ))
  rw [Measure.fst] at h4
  rw [h4, map_comap_subtype_coe measurableSet_Icc]

lemma integral_gt (x : ℝ) {F : ℝ → ℝ} (hF : Measurable F) :
    ∫ ω, F (gt ω) ∂(gridKer h x) = ∫ t in (0 : ℝ)..1, F t := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc, ← map_gt_gridKer (h := h) x,
    integral_map measurable_gt.aemeasurable hF.aestronglyMeasurable]

/-- Disintegration of the law on the grid. -/
lemma gridKer_disint [IsProbabilityMeasure μ] (hμ : μ (Icc α β)ᶜ = 0) :
    ((gridLaw α β μ).map gx) ⊗ₘ (gridKer h) = (gridLaw α β μ).map fun ω => (gx ω, ω) := by
  have h1 := isProbabilityMeasure_comap_coe (μ := μ) (s := Icc α β) measurableSet_Icc
    ((prob_compl_eq_zero_iff measurableSet_Icc).1 hμ)
  have h2 : (gridLaw α β μ).map gx = (μ.comap ((↑) : Icc α β → ℝ)).map (↑) := by
    have e : (gx : Grid α β → ℝ) = (fun x : Icc α β => (x : ℝ)) ∘ Prod.fst := rfl
    rw [e, ← Measure.map_map measurable_subtype_coe measurable_fst]
    have h4 := Measure.fst_prod (μ := μ.comap ((↑) : Icc α β → ℝ)) (ν := auxLaw)
    rw [Measure.fst] at h4
    exact congrArg _ h4
  have h5 := isProbabilityMeasure_gridLaw (α := α) (β := β) hμ
  have h6 := (Measure.isProbabilityMeasure_map_iff (μ := gridLaw α β μ) measurable_gx.aemeasurable).2 h5
  refine Measure.ext fun S hS => ?_
  have hm : Measurable fun ω : Grid α β => (gx ω, ω) := measurable_gx.prodMk measurable_id
  rw [Measure.compProd_apply hS, h2, lintegral_map (Kernel.measurable_kernel_prodMk_left hS) measurable_subtype_coe,
    Measure.map_apply hm hS]
  change _ = ((μ.comap ((↑) : Icc α β → ℝ)).prod auxLaw) _
  rw [Measure.prod_apply (hm hS)]
  refine lintegral_congr fun x => ?_
  rw [gridKer_apply, projIcc_val, Measure.map_apply (by fun_prop) (measurable_prodMk_left hS)]
  rfl

section average

variable {Q : Measure Scene} [IsProbabilityMeasure Q] {x : ℝ}

/-- The phase and the scenery at the depth of the cell. -/
noncomputable def phaseScene (b : ℝ) (μ : Measure ℝ) (x : ℝ) (k : ℕ) (ω : Grid α β) : ℝ × Scene :=
  (gt ω, scene μ x (cellTime b k (gt ω)))

lemma measurable_phaseScene [SFinite μ] (k : ℕ) : Measurable (phaseScene b μ x k : Grid α β → _) := by
  have h1 : Measurable fun ω : Grid α β => (x, cellTime b k (gt ω)) :=
    measurable_const.prodMk ((measurable_const.sub measurable_gt).mul_const _)
  exact measurable_gt.prodMk ((measurable_scene μ).comp h1)

/-- The average of the second marginal is an average over a time interval. -/
lemma avg_scene [SFinite μ] (hb : 1 < b) (g : Scene →ᵇ ℝ) (N : ℕ) :
    avg (gridKer h) N x (fun k ω => g (phaseScene b μ x k ω).2)
      = (N * log b)⁻¹ * ∫ u in (0 : ℝ)..N * log b, g (scene μ x u) := by
  have hL : 0 < log b := log_pos hb
  have hm : Measurable fun u : ℝ => g (scene μ x u) :=
    g.continuous.measurable.comp ((measurable_scene μ).comp (measurable_const.prodMk measurable_id))
  have hint : ∀ p q : ℝ, IntervalIntegrable (fun s => g (scene μ x (s * log b))) volume p q := fun p q => by
    refine (intervalIntegrable_const (c := ‖g‖)).mono_fun
      (hm.comp (measurable_id.mul_const _)).aestronglyMeasurable (Eventually.of_forall fun s => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg g)]; exact g.norm_coe_le_norm _
  have h1 : ∀ k : ℕ, ∫ ω, g (phaseScene b μ x (k + 1) ω).2 ∂(gridKer h x)
      = ∫ s in (k : ℝ)..((k + 1 : ℕ) : ℝ), g (scene μ x (s * log b)) := by
    intro k
    have h2 := integral_gt (h := h) x (F := fun t => g (scene μ x (cellTime b (k + 1) t)))
      (hm.comp ((measurable_const.sub measurable_id).mul_const _))
    refine h2.trans ?_
    have h3 := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
      (fun s => g (scene μ x (s * log b))) ((k + 1 : ℕ) : ℝ)
    simp only [cellTime]
    rw [h3]
    congr 1 <;> push_cast <;> ring
  rw [avg, Finset.sum_congr rfl fun k _ => h1 k,
    intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ)) fun k _ => hint _ _,
    intervalIntegral.integral_comp_mul_right (fun u => g (scene μ x u)) hL.ne', smul_eq_mul, Nat.cast_zero,
    zero_mul, mul_inv, mul_assoc]

/-- A joint limit of the phase and the scenery is the product law. -/
theorem phaseScene_limit [IsLocallyFiniteMeasure μ] (hb : 1 < b)
    (hinv : ∀ u, 0 ≤ u → MeasurePreserving (zoom u) Q Q) (herg : Ergodic (zoom (log b)) Q)
    (hpos : ∀ u, μ (ball x u) ≠ 0)
    (hgen : ∀ g : Scene →ᵇ ℝ,
      Tendsto (fun T : ℝ => T⁻¹ * ∫ u in (0 : ℝ)..T, g (scene μ x u)) atTop (𝓝 (∫ θ, g θ ∂Q))) :
    IsTimeLimit (gridKer h) x (phaseScene b μ x) atTop ((volume.restrict (Icc (0 : ℝ) 1)).prod Q) := by
  have hL : 0 < log b := log_pos hb
  have hV := fun k => measurable_phaseScene (α := α) (β := β) (b := b) (μ := μ) (x := x) k
  have hlimQ : IsTimeLimit (gridKer h) x (fun k ω => (phaseScene b μ x k ω).2) atTop Q := by
    intro g
    refine ((hgen g).comp (tendsto_natCast_atTop_atTop.atTop_mul_const hL)).congr fun N => ?_
    exact (avg_scene hb g N).symm
  have hU : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have hlimU : IsTimeLimit (gridKer h) x (fun k ω => (phaseScene b μ x k ω).1) atTop
      (volume.restrict (Icc (0 : ℝ) 1)) := by
    intro g
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (N : ℝ) ≠ 0 := by positivity
    have h1 : ∀ k : ℕ, ∫ ω, g (phaseScene b μ x (k + 1) ω).1 ∂(gridKer h x)
        = ∫ t, g t ∂(volume.restrict (Icc (0 : ℝ) 1)) := fun k => by
      rw [← map_gt_gridKer (h := h) x, integral_map measurable_gt.aemeasurable g.continuous.aestronglyMeasurable]
      rfl
    rw [avg, Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      inv_mul_cancel_left₀ hN']
  intro g
  refine tendsto_of_subsequences fun φ hφ => ?_
  obtain ⟨ψ, hψ, M, hM, -, hMl⟩ := exists_timeLimit (κ := gridKer h) (u := x) hV
    (isCompact_Icc.prod isCompact_univ) (K := Icc (0 : ℝ) 1 ×ˢ univ)
    (fun k => Eventually.of_forall fun ω => ⟨ω.2.1.2, mem_univ _⟩) hφ
  refine ⟨ψ, hψ, ?_⟩
  suffices e : M = (volume.restrict (Icc (0 : ℝ) 1)).prod Q by rw [← e]; exact hMl g
  have hle : map (φ ∘ ψ) atTop ≤ atTop := hφ.comp hψ.tendsto_atTop
  have hsnd : M.map Prod.snd = Q :=
    have := (Measure.isProbabilityMeasure_map_iff (μ := M) measurable_snd.aemeasurable).2 inferInstance
    (hMl.map hV hle measurable_snd (Eventually.of_forall fun q => continuous_snd.continuousAt)).unique
      fun g => (hlimQ g).mono_left hle
  have hfst : M.map Prod.fst = volume.restrict (Icc (0 : ℝ) 1) :=
    have := (Measure.isProbabilityMeasure_map_iff (μ := M) measurable_fst.aemeasurable).2 inferInstance
    (hMl.map hV hle measurable_fst (Eventually.of_forall fun q => continuous_fst.continuousAt)).unique
      fun g => (hlimU g).mono_left hle
  -- invariance under the magnification of the scenery
  have hSm : Measurable fun q : ℝ × Scene => (q.1, zoom (log b) q.2) :=
    measurable_fst.prodMk ((measurable_zoom _).comp measurable_snd)
  have hcont : ∀ᵐ q ∂M, ContinuousAt (fun q : ℝ × Scene => (q.1, zoom (log b) q.2)) q := by
    have h1 : ∀ᵐ θ ∂(M.map Prod.snd), ContinuousAt (zoom (log b)) θ := by
      rw [hsnd]; exact ae_continuousAt_zoom hinv hL.le
    filter_upwards [ae_of_ae_map measurable_snd.aemeasurable h1] with q hq
    exact continuousAt_fst.prodMk (hq.comp continuousAt_snd)
  have hinvM := hMl.invariant hV hle hSm hcont fun k _ => Eventually.of_forall fun ω => by
    have hfin : μ (ball x (cellTime b k (gt ω))) ≠ ∞ := isCompact_Icc.measure_lt_top.ne
    have e : cellTime b (k + 1) (gt ω) = cellTime b k (gt ω) + log b := by
      simp only [cellTime]; push_cast; ring
    simp only [phaseScene]
    rw [e, zoom_scene hL.le (hpos _) hfin]
  refine (Measure.prod_eq fun B A hB hA => ?_).symm
  -- the measure `A ↦ M (B × A)` is a multiple of `Q`
  set MB := (M.restrict (Prod.fst ⁻¹' B)).map Prod.snd with hMB
  have hMBa : ∀ A, MeasurableSet A → MB A = M (B ×ˢ A) := fun A hA => by
    rw [hMB, Measure.map_apply measurable_snd hA, Measure.restrict_apply (measurable_snd hA), inter_comm]; rfl
  have hac : MB ≪ Q := by
    rw [hMB, ← hsnd]
    exact Measure.restrict_le_self.absolutelyContinuous.map measurable_snd
  have hMBinv : MeasurePreserving (zoom (log b)) MB MB := by
    refine ⟨measurable_zoom _, Measure.ext fun A hA => ?_⟩
    rw [Measure.map_apply (measurable_zoom _) hA, hMBa _ ((measurable_zoom _) hA), hMBa A hA]
    conv_rhs => rw [← hinvM, Measure.map_apply hSm (hB.prod hA)]
    rfl
  obtain ⟨c, hc⟩ := herg.eq_smul_of_absolutelyContinuous hMBinv hac
  have hcB : c = volume.restrict (Icc (0 : ℝ) 1) B := by
    have h1 := hMBa univ .univ
    rw [hc, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one] at h1
    rw [h1, ← hfst, Measure.map_apply measurable_fst hB]
    congr 1
    ext q; simp
  rw [← hMBa A hA, hc, Measure.smul_apply, hcB, smul_eq_mul]

end average

end NormalityBeyondPisot
