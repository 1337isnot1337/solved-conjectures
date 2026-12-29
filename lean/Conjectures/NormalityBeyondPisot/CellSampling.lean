import Conjectures.NormalityBeyondPisot.CellLimit
import Conjectures.NormalityBeyondPisot.Concentration

/-!
# The branch lemma data for a measure that generates an ergodic distribution

The randomly placed grid satisfies the hypotheses of the branch lemma. In the limit the remainder
has the limiting conditional law as its conditional law.
-/

open MeasureTheory Filter Topology Set ProbabilityTheory Real
open PisotRajchmanNormality BugeaudCantorSelfNormal
open scoped ENNReal BoundedContinuousFunction

namespace NormalityBeyondPisot

/-- Averages depend only on almost sure values. -/
lemma IsTimeLimit.congr {E Ω F : Type*} [MeasurableSpace E] [MeasurableSpace Ω] [TopologicalSpace F]
    [MeasurableSpace F] {κ : Kernel E Ω} {u : E} {V V' : ℕ → Ω → F} {l : Filter ℕ} {Q : Measure F}
    (hV : IsTimeLimit κ u V l Q) (h : ∀ k, V (k + 1) =ᵐ[κ u] V' (k + 1)) : IsTimeLimit κ u V' l Q := by
  intro g
  refine (hV g).congr fun N => ?_
  rw [avg, avg]
  congr 1
  exact Finset.sum_congr rfl fun k _ => integral_congr_ae ((h k).mono fun ω hω => by simp only [hω])

variable {α β b : ℝ} {μ : Measure ℝ}

/-- The information in the phase and the intercept. -/
@[instance_reducible] noncomputable def gridPast (b : ℝ) : MeasurableSpace (Grid α β) :=
  MeasurableSpace.comap (fun ω => (gt ω, gh b ω)) inferInstance

lemma measurable_gridCond [IsFiniteMeasure μ] (k : ℕ) : Measurable (gridCond b μ k : Grid α β → Law) := by
  let _ : MeasurableSpace (List ℕ) := ⊤
  have hW : Measurable fun r : (ℝ × ℝ) × ℝ => digs b k (gridCoord b r) := fun S _ =>
    measurable_gridCoord (measurableSet_digs b k S)
  have hV : Measurable fun r : (ℝ × ℝ) × ℝ => (greedy b)^[k] (gridCoord b r) :=
    ((measurable_greedy b).iterate k).comp measurable_gridCoord
  have h := measurable_fibreLaw (μ := μ) (measurableSet_gridRegion (b := b)) hW hV
  exact (h.mono (measurable_fst.prodMk hW).comap_le le_rfl).comp measurable_gridVars

/-- **The conditional law on the grid.** -/
theorem gridCond_isCondLaw [IsProbabilityMeasure μ] (hμ : μ (Icc α β)ᶜ = 0) (k : ℕ) :
    IsCondLaw (gridLaw α β μ) (past (gridPast b) b (coord (gc b) (gh b) gx) k)
      (fun ω => (greedy b)^[k] (coord (gc b) (gh b) gx ω)) (gridCond b μ k) := by
  let _ : MeasurableSpace (List ℕ) := ⊤
  have hW : Measurable fun r : (ℝ × ℝ) × ℝ => digs b k (gridCoord b r) := fun S _ =>
    measurable_gridCoord (measurableSet_digs b k S)
  have hV : Measurable fun r : (ℝ × ℝ) × ℝ => (greedy b)^[k] (gridCoord b r) :=
    ((measurable_greedy b).iterate k).comp measurable_gridCoord
  have h := isCondLaw_fibreLaw (m := (volume.restrict (Icc (0 : ℝ) 1)).prod volume) (μ := μ)
    (measurableSet_gridRegion (b := b)) hW hV (fun r hr => iterate_greedy_mem b ⟨hr.1, hr.2.le⟩ k)
  have h1 := h.comap (measurable_fst.prodMk hW).comap_le hV (measurePreserving_gridVars (b := b) hμ)
  have e : (MeasurableSpace.comap (fun r : (ℝ × ℝ) × ℝ => (r.1, digs b k (gridCoord b r))) inferInstance).comap
      (gridVars b : Grid α β → _) = past (gridPast b) b (coord (gc b) (gh b) gx) k := by
    rw [MeasurableSpace.comap_comp, past, gridPast, coord_grid]
    have e1 : ((fun r : (ℝ × ℝ) × ℝ => (r.1, digs b k (gridCoord b r))) ∘ (gridVars b : Grid α β → _))
        = fun ω => ((gt ω, gh b ω), digs b k (gy ω)) := by
      ext1 ω; simp only [Function.comp_apply, gridCoord_vars]; rfl
    rw [e1]
    exact MeasurableSpace.comap_prodMk _ _
  rw [e] at h1
  have e2 : (fun ω : Grid α β => (greedy b)^[k] (coord (gc b) (gh b) gx ω))
      = (fun r => (greedy b)^[k] (gridCoord b r)) ∘ gridVars b := by
    ext1 ω; rw [coord_grid, Function.comp_apply, gridCoord_vars]
  rw [e2]
  exact h1

variable {Q : Measure Scene} [IsProbabilityMeasure Q] {h : α ≤ β} {x : ℝ}

/-- Phase, conditional law and remainder. -/
noncomputable def cellObs (b : ℝ) (μ : Measure ℝ) (k : ℕ) (ω : Grid α β) : ℝ × Law × ℝ :=
  (gt ω, gridCond b μ k ω, (greedy b)^[k] (gy ω))

lemma measurable_cellObs [IsFiniteMeasure μ] (k : ℕ) : Measurable (cellObs b μ k : Grid α β → _) :=
  measurable_gt.prodMk ((measurable_gridCond k).prodMk (((measurable_greedy b).iterate k).comp measurable_gy))

/-- **The joint limit of phase, conditional law and remainder.** -/
theorem cellObs_limit [IsFiniteMeasure μ] (hb : 1 < b) (hx : x ∈ Icc α β)
    (hinv : ∀ u, 0 ≤ u → MeasurePreserving (zoom u) Q Q) (herg : Ergodic (zoom (log b)) Q)
    (hpos : ∀ u, μ (ball x u) ≠ 0)
    (hgen : ∀ g : Scene →ᵇ ℝ,
      Tendsto (fun T : ℝ => T⁻¹ * ∫ u in (0 : ℝ)..T, g (scene μ x u)) atTop (𝓝 (∫ θ, g θ ∂Q))) :
    IsTimeLimit (gridKer h) x (cellObs b μ) atTop
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (pairLimit b Q)) := by
  have hJ := isProbabilityMeasure_jointLimit hb
  have hU : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have h1 := fullObs_limit (h := h) hb (phaseScene_limit (h := h) hb hinv herg hpos hgen)
  set Ψ : (ℝ × Scene) × (ℝ × ℝ) → ℝ × Law × ℝ := fun q => (q.1.1, reset q.1.2 q.2.1 q.2.2, q.2.1) with hΨ
  have hassoc := measurePreserving_prodAssoc (volume.restrict (Icc (0 : ℝ) 1)) Q (jointLimit b)
  have hΨe : Ψ = Prod.map id (fun a : Scene × ℝ × ℝ => (reset a.1 a.2.1 a.2.2, a.2.1)) ∘ MeasurableEquiv.prodAssoc := rfl
  have hΨm : Measurable Ψ := by
    rw [hΨe]; exact (measurable_id.prodMap measurable_pairMap).comp MeasurableEquiv.prodAssoc.measurable
  have hcont : ∀ᵐ q ∂(((volume.restrict (Icc (0 : ℝ) 1)).prod Q).prod (jointLimit b)), ContinuousAt Ψ q := by
    have h2 := hassoc.quasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_snd (μ := volume.restrict (Icc (0 : ℝ) 1)).ae (ae_good hb hinv))
    filter_upwards [h2] with q hq
    have h3 := continuousAt_reset hq.2.1 hq.2.2.1 hq.2.2.2
    have h4 : ContinuousAt (fun q : (ℝ × Scene) × (ℝ × ℝ) => (q.1.2, q.2)) q := by fun_prop
    have h5 : ContinuousAt (fun q : (ℝ × Scene) × (ℝ × ℝ) => reset q.1.2 q.2.1 q.2.2) q :=
      ContinuousAt.comp (f := fun q : (ℝ × Scene) × (ℝ × ℝ) => (q.1.2, q.2))
        (g := fun a : Scene × ℝ × ℝ => reset a.1 a.2.1 a.2.2) h3 h4
    exact (by fun_prop : ContinuousAt (fun q : (ℝ × Scene) × (ℝ × ℝ) => q.1.1) q).prodMk
      (h5.prodMk (by fun_prop))
  have h2 := h1.map (fun k => measurable_fullObs k) le_rfl hΨm hcont
  have e : (((volume.restrict (Icc (0 : ℝ) 1)).prod Q).prod (jointLimit b)).map Ψ
      = (volume.restrict (Icc (0 : ℝ) 1)).prod (pairLimit b Q) := by
    rw [hΨe, ← Measure.map_map (measurable_id.prodMap measurable_pairMap) MeasurableEquiv.prodAssoc.measurable,
      hassoc.map_eq, ← Measure.map_prod_map _ _ measurable_id measurable_pairMap, Measure.map_id]
    rfl
  rw [e] at h2
  refine h2.congr fun k => ?_
  filter_upwards [gx_gridKer (h := h) hx] with ω hω
  have h3 := gridCond_eq_reset (μ := μ) hb (k + 1) ω (by rw [hω]; exact hpos _) (measure_ne_top _ _)
  simp only [hΨ, fullObs, phaseScene, cellObs]
  rw [h3, hω]

end NormalityBeyondPisot
