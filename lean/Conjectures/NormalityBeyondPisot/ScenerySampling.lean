import Conjectures.NormalityBeyondPisot.CellSampling
import Mathlib.MeasureTheory.Measure.Support

/-!
# The branch lemma applies to generating measures

For a compactly supported probability that generates a nontrivial distribution on which the
magnification by `b` acts ergodically, the limiting pair is disintegrated by its first coordinate,
the limiting laws are atomless, and the hypotheses of the branch lemma hold.
-/

open MeasureTheory Filter Topology Set ProbabilityTheory Real
open PisotRajchmanNormality BugeaudCantorSelfNormal
open scoped ENNReal BoundedContinuousFunction

namespace NormalityBeyondPisot

/-- A compactly supported probability that generates a nontrivial distribution, invariant under the
flow, on which the magnification by `b` acts ergodically. -/
structure SceneData (b α β : ℝ) (μ : Measure ℝ) (Q : Measure Scene) : Prop where
  one_lt : 1 < b
  le : α ≤ β
  mem : μ (Icc α β)ᶜ = 0
  inv : ∀ u, 0 ≤ u → MeasurePreserving (zoom u) Q Q
  erg : Ergodic (zoom (log b)) Q
  nontrivial : Q ≠ Measure.dirac pointScene
  gen : Generates μ Q

/-- Almost every point is in the support. -/
lemma ae_ball_pos (μ : Measure ℝ) : ∀ᵐ x ∂μ, ∀ u, μ (ball x u) ≠ 0 := by
  filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx u
  have hu := exp_pos (-u)
  exact ((Measure.mem_support_iff_forall x).1 hx _ (Icc_mem_nhds (by linarith) (by linarith))).ne'

namespace SceneData

variable {b α β : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ] {Q : Measure Scene} [IsProbabilityMeasure Q]
  (D : SceneData b α β μ Q)
include D

omit [IsProbabilityMeasure Q] in
lemma prob_grid : IsProbabilityMeasure (gridLaw α β μ) := isProbabilityMeasure_gridLaw D.mem

omit [IsProbabilityMeasure μ] in
lemma prob_pair : IsProbabilityMeasure (pairLimit b Q) := isProbabilityMeasure_pairLimit D.one_lt

/-- The joint limit at almost every point. -/
lemma ae_limit : ∀ᵐ x ∂μ, IsTimeLimit (gridKer D.le) x (cellObs b μ) atTop
    ((volume.restrict (Icc (0 : ℝ) 1)).prod (pairLimit b Q)) := by
  have h1 : ∀ᵐ x ∂μ, x ∈ Icc α β := D.mem
  filter_upwards [h1, ae_ball_pos μ, D.gen] with x hx hp hg
  exact cellObs_limit D.one_lt hx D.inv D.erg hp hg

omit [IsProbabilityMeasure Q] in
lemma map_gx : (gridLaw α β μ).map gx = μ := by
  have h1 := isProbabilityMeasure_comap_coe (μ := μ) (s := Icc α β) measurableSet_Icc
    ((prob_compl_eq_zero_iff measurableSet_Icc).1 D.mem)
  have e : (gx : Grid α β → ℝ) = (fun x : Icc α β => (x : ℝ)) ∘ Prod.fst := rfl
  rw [e, ← Measure.map_map measurable_subtype_coe measurable_fst]
  have h4 := Measure.fst_prod (μ := μ.comap ((↑) : Icc α β → ℝ)) (ν := auxLaw)
  rw [Measure.fst] at h4
  refine (congrArg _ h4).trans ?_
  rw [map_comap_subtype_coe measurableSet_Icc, Measure.restrict_eq_self_of_ae_mem (s := Icc α β) D.mem]

omit [IsProbabilityMeasure Q] in
/-- Integration over the grid through the conditional laws given the point. -/
lemma integral_grid {F : Grid α β → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ ω, |F ω| ≤ C) :
    ∫ x, ∫ ω, F ω ∂(gridKer D.le x) ∂μ = ∫ ω, F ω ∂(gridLaw α β μ) := by
  have hp := D.prob_grid
  have h1 := gridKer_disint (h := D.le) D.mem
  rw [D.map_gx] at h1
  have hF' : Measurable fun q : ℝ × Grid α β => F q.2 := hF.comp measurable_snd
  have h2 := Measure.integral_compProd (μ := μ) (κ := gridKer D.le) (f := fun q => F q.2)
    (Integrable.of_bound hF'.aestronglyMeasurable C (Eventually.of_forall fun q => hC _))
  rw [← h2, h1, integral_map (φ := fun ω : Grid α β => (gx ω, ω))
    (measurable_gx.prodMk measurable_id).aemeasurable hF'.aestronglyMeasurable]

/-- **In the limit `Y` has conditional law `λ`.** -/
theorem pair_disint : pairLimit b Q = ((pairLimit b Q).map Prod.fst) ⊗ₘ ofLaw := by
  have hp := D.prob_pair
  have hpg := D.prob_grid
  have hU : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have hfst := (Measure.isProbabilityMeasure_map_iff (μ := pairLimit b Q) measurable_fst.aemeasurable).2 hp
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  -- the mean over the second variable
  let G : Law →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun L => ∫ v, g (L, v) ∂(ofLaw L))
    (continuous_integral_ofLaw g.continuous continuous_id) ‖g‖ fun L => by
      have := norm_integral_le_of_norm_le_const (μ := ofLaw L) (f := fun v => g (L, v)) (C := ‖g‖)
        (Eventually.of_forall fun r => g.norm_coe_le_norm _)
      simpa using this
  have hG : ∀ L, ∫ v, g (L, v) ∂(ofLaw L) = G L := fun L => rfl
  -- averages of both sides over the points
  have key : ∀ (W : ℝ × Law × ℝ →ᵇ ℝ), Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
      ∫ ω, W (cellObs b μ (k + 1) ω) ∂(gridLaw α β μ)) atTop
      (𝓝 (∫ q, W q ∂((volume.restrict (Icc (0 : ℝ) 1)).prod (pairLimit b Q)))) := by
    intro W
    have hWm : ∀ k, Measurable fun ω : Grid α β => W (cellObs b μ k ω) := fun k =>
      W.continuous.measurable.comp (measurable_cellObs k)
    have hWi : ∀ k, StronglyMeasurable fun x => ∫ ω, W (cellObs b μ k ω) ∂(gridKer D.le x) := fun k =>
      (hWm k).stronglyMeasurable.integral_kernel
    have hWb : ∀ k x, |∫ ω, W (cellObs b μ k ω) ∂(gridKer D.le x)| ≤ ‖W‖ := fun k x => by
      have := norm_integral_le_of_norm_le_const (μ := gridKer D.le x) (f := fun ω => W (cellObs b μ k ω)) (C := ‖W‖)
        (Eventually.of_forall fun r => W.norm_coe_le_norm _)
      simpa using this
    have h1 : Tendsto (fun N : ℕ => ∫ x, avg (gridKer D.le) N x (fun k ω => W (cellObs b μ k ω)) ∂μ) atTop
        (𝓝 (∫ _, (∫ q, W q ∂((volume.restrict (Icc (0 : ℝ) 1)).prod (pairLimit b Q))) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => ‖W‖) (fun N => ?_) (integrable_const _)
        (fun N => Eventually.of_forall fun x => ?_) (D.ae_limit.mono fun x hx => hx W)
      · simp only [avg]
        exact ((Finset.stronglyMeasurable_fun_sum _ fun k _ => hWi (k + 1)).const_mul _).aestronglyMeasurable
      · rw [avg, norm_mul, norm_inv, Real.norm_natCast]
        rcases Nat.eq_zero_or_pos N with rfl | hN0
        · simp
        · have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
          rw [inv_mul_le_iff₀ hN']
          refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ ‖W‖ fun k _ => hWb _ x).trans ?_)
          simp
    rw [integral_const, probReal_univ, one_smul] at h1
    refine h1.congr fun N => ?_
    simp only [avg]
    rw [integral_const_mul, integral_finsetSum _ fun k _ => Integrable.of_bound (hWi (k + 1)).aestronglyMeasurable
      ‖W‖ (Eventually.of_forall (hWb _))]
    congr 1
    exact Finset.sum_congr rfl fun k _ => D.integral_grid (hWm (k + 1)) fun ω => W.norm_coe_le_norm _
  have h1 := key (g.compContinuous ⟨fun q : ℝ × Law × ℝ => q.2, continuous_snd⟩)
  have h2 := key (G.compContinuous ⟨fun q : ℝ × Law × ℝ => q.2.1, by fun_prop⟩)
  have h3 : ∀ k : ℕ, ∫ ω, g (cellObs b μ (k + 1) ω).2 ∂(gridLaw α β μ)
      = ∫ ω, G (cellObs b μ (k + 1) ω).2.1 ∂(gridLaw α β μ) := by
    intro k
    have hc := gridCond_isCondLaw (b := b) D.mem (k + 1)
    have hYm : Measurable fun ω : Grid α β => (greedy b)^[k + 1] (coord (gc b) (gh b) gx ω) := by
      rw [coord_grid]; exact ((measurable_greedy b).iterate _).comp measurable_gy
    have hle : past (gridPast b) b (coord (gc b) (gh b) gx) (k + 1) ≤ (inferInstance : MeasurableSpace (Grid α β)) :=
      past_le (measurable_gt.prodMk measurable_gh).comap_le (by rw [coord_grid]; exact measurable_gy) _
    have h4 := hc.joint hle hYm
    have hlam := measurable_gridCond (α := α) (β := β) (b := b) (μ := μ) (k + 1)
    have hP1 := (Measure.isProbabilityMeasure_map_iff (μ := gridLaw α β μ) hlam.aemeasurable).2 hpg
    have h5 := integral_map (μ := gridLaw α β μ) (hlam.prodMk hYm).aemeasurable g.continuous.aestronglyMeasurable
    rw [h4, Measure.integral_compProd (g.integrable _)] at h5
    simp only [hG] at h5
    rw [integral_map hlam.aemeasurable
      G.continuous.aestronglyMeasurable] at h5
    simp only [coord_grid] at h5
    exact h5.symm
  have h4 := tendsto_nhds_unique h1 (h2.congr fun N => by
    congr 1; exact Finset.sum_congr rfl fun k _ => (h3 k).symm)
  have h5 : ∀ W : Law × ℝ →ᵇ ℝ, ∫ q, W q.2 ∂((volume.restrict (Icc (0 : ℝ) 1)).prod (pairLimit b Q))
      = ∫ q, W q ∂(pairLimit b Q) := fun W => by
    have h6 := integral_map (μ := (volume.restrict (Icc (0 : ℝ) 1)).prod (pairLimit b Q)) (φ := Prod.snd)
      measurable_snd.aemeasurable W.continuous.aestronglyMeasurable
    rw [← h6]
    have := Measure.snd_prod (μ := volume.restrict (Icc (0 : ℝ) 1)) (ν := pairLimit b Q)
    rw [Measure.snd] at this
    rw [this]
  have h6 := h5 (G.compContinuous ⟨Prod.fst, continuous_fst⟩)
  refine (h5 g).symm.trans (h4.trans (h6.trans ?_))
  rw [Measure.integral_compProd (g.integrable _)]
  simp only [hG]
  rw [integral_map measurable_fst.aemeasurable
    G.continuous.aestronglyMeasurable]
  rfl

/-- **The limiting conditional laws are atomless.** -/
theorem atomless_limit : ∀ᵐ L ∂((pairLimit b Q).map Prod.fst), NullSingletonClass (ofLaw L) := by
  have hp := D.prob_pair
  have hfst := (Measure.isProbabilityMeasure_map_iff (μ := pairLimit b Q) measurable_fst.aemeasurable).2 hp
  obtain ⟨η, hη, h1⟩ := exists_pair_decay D.one_lt D.inv D.erg D.nontrivial
  rw [D.pair_disint] at h1
  filter_upwards [Measure.ae_ae_of_ae_compProd h1] with L hL
  exact atomless_of_decay hη hL

end SceneData

end NormalityBeyondPisot
