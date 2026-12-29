import Conjectures.NormalityBeyondPisot.ScenerySampling
import Conjectures.NormalityBeyondPisot.SceneryAtomless

/-!
# The random grid satisfies the hypotheses of the branch lemma
-/

open MeasureTheory Filter Topology Set ProbabilityTheory Real
open PisotRajchmanNormality BugeaudCantorSelfNormal
open scoped ENNReal BoundedContinuousFunction

namespace NormalityBeyondPisot

open Sampling

lemma logb_self_eq {b : ℝ} (hb : 1 < b) : logb b b = 1 := Real.logb_self_eq_one hb

lemma natDepth_self {b : ℝ} (hb : 1 < b) (k : ℕ) : natDepth b b k = k := by
  rw [natDepth, logb_self_eq hb, div_one, Nat.floor_natCast]

lemma depth_self {b : ℝ} (hb : 1 < b) (q k : ℕ) : depth b b q k = k + q := by
  rw [depth, logb_self_eq hb, div_one]; exact_mod_cast Nat.ceil_natCast (R := ℝ) (k + q)

namespace SceneData

variable {b α β : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ] {Q : Measure Scene} [IsProbabilityMeasure Q]
  (D : SceneData b α β μ Q)
include D

omit [IsProbabilityMeasure Q] in
lemma map_gy : (gridLaw α β μ).map gy = volume.restrict (Ico (0 : ℝ) 1) := by
  have h1 := isProbabilityMeasure_comap_coe (μ := μ) (s := Icc α β) measurableSet_Icc
    ((prob_compl_eq_zero_iff measurableSet_Icc).1 D.mem)
  have h2 := isProbabilityMeasure_comap_coe (μ := volume) (s := Icc (0 : ℝ) 1) measurableSet_Icc (by simp)
  have h3 := isProbabilityMeasure_comap_coe (μ := volume) (s := Ico (0 : ℝ) 1) measurableSet_Ico (by simp)
  have e : (gy : Grid α β → ℝ) = (fun x : Ico (0 : ℝ) 1 => (x : ℝ)) ∘ Prod.snd ∘ Prod.snd := rfl
  rw [e, ← Measure.map_map measurable_subtype_coe (measurable_snd.comp measurable_snd),
    ← Measure.map_map measurable_snd measurable_snd]
  have h4 := Measure.snd_prod (μ := μ.comap ((↑) : Icc α β → ℝ)) (ν := auxLaw)
  have h5 := Measure.snd_prod (μ := (volume : Measure ℝ).comap ((↑) : Icc (0 : ℝ) 1 → ℝ))
    (ν := (volume : Measure ℝ).comap ((↑) : Ico (0 : ℝ) 1 → ℝ))
  rw [Measure.snd] at h4 h5
  change ((((μ.comap ((↑) : Icc α β → ℝ)).prod auxLaw).map Prod.snd).map Prod.snd).map _ = _
  rw [h4, auxLaw, h5, map_comap_subtype_coe measurableSet_Ico]

omit [IsProbabilityMeasure μ] in
/-- The averages of the conditional laws along shifted depths. -/
lemma tendsto_shift {x : ℝ} (hx : IsTimeLimit (gridKer D.le) x (cellObs b μ) atTop
    ((volume.restrict (Icc (0 : ℝ) 1)).prod (pairLimit b Q))) (g : Law →ᵇ ℝ) (q : ℕ) :
    Tendsto (fun N => avg (gridKer D.le) N x fun k ω => g (gridCond b μ (k + q) ω)) atTop
      (𝓝 (∫ L, g L ∂((pairLimit b Q).map Prod.fst))) := by
  have hU : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have hp := D.prob_pair
  induction q with
  | zero =>
    have h1 := hx (g.compContinuous ⟨fun q : ℝ × Law × ℝ => q.2.1, by fun_prop⟩)
    have h2 := Measure.snd_prod (μ := volume.restrict (Icc (0 : ℝ) 1)) (ν := pairLimit b Q)
    rw [Measure.snd] at h2
    have h3 : Measurable fun q : ℝ × Law × ℝ => q.2.1 := by fun_prop
    rw [← h2, Measure.map_map measurable_fst measurable_snd,
      integral_map (measurable_fst.comp measurable_snd).aemeasurable g.continuous.aestronglyMeasurable]
    exact h1
  | succ q ih =>
    have h2 := ih.add (tendsto_avg_shift (u := fun k => ∫ ω, g (gridCond b μ (k + 1 + q) ω) ∂(gridKer D.le x))
      (C := ‖g‖) fun k => by
        have := norm_integral_le_of_norm_le_const (μ := gridKer D.le x)
          (f := fun ω => g (gridCond b μ (k + 1 + q) ω)) (Eventually.of_forall fun ω => g.norm_coe_le_norm _)
        simpa using this)
    rw [add_zero] at h2
    refine h2.congr fun N => ?_
    rw [avg, add_sub_cancel, avg]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show k + 1 + 1 + q = k + 1 + (q + 1) by ring]

/-- **The branch lemma applies to the random grid.** -/
theorem sampling {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hf' : ∀ u, deriv f u ≠ 0) :
    Sampling (gridPast b) (gridLaw α β μ) (gridKer D.le) b b f α β gx (gc b) (gh b) (gridCond b μ) where
  one_lt_a := D.one_lt
  one_lt_b := D.one_lt
  contDiff := hf
  deriv_ne := hf'
  measurable_x := measurable_gx
  le := (measurable_gt.prodMk measurable_gh).comap_le
  measurable_c := by
    have h : Measurable fun p : ℝ × ℝ => b ^ (-p.1) := measurable_const.pow (by fun_prop)
    exact h.comp (comap_measurable (fun ω : Grid α β => (gt ω, gh b ω)))
  measurable_h := measurable_snd.comp (comap_measurable (fun ω : Grid α β => (gt ω, gh b ω)))
  mem_x ω := ω.1.2
  mem_c ω := by
    have hb := D.one_lt
    have h1 := ω.2.1.2
    rw [← Real.rpow_neg_one, gc]
    exact ⟨Real.rpow_le_rpow_of_exponent_le hb.le (neg_le_neg h1.2),
      Real.rpow_le_one_of_one_le_of_nonpos hb.le (neg_nonpos.2 h1.1)⟩
  mem_y ω := by rw [coord_grid]; exact gy_mem ω
  atomless_x := by rw [D.map_gx]; exact atomless_of_generates D.gen D.nontrivial
  atomless_y := by rw [coord_grid, D.map_gy]; infer_instance
  disint := gridKer_disint D.mem
  law m := gridCond_isCondLaw D.mem m
  diffuse := by
    have hp := D.prob_pair
    have hfst := (Measure.isProbabilityMeasure_map_iff (μ := pairLimit b Q) measurable_fst.aemeasurable).2 hp
    rw [D.map_gx]
    filter_upwards [D.ae_limit] with x hx ε hε
    refine diffuse_of_dominated (Lam := fun q k ω => gridCond b μ (depth b b q k) ω)
      (by linarith [D.one_lt]) D.one_lt (fun q k => measurable_gridCond _) D.atomless_limit (C := 1)
      (fun q g _ η hη => ?_) hε
    have h1 := (D.tendsto_shift hx g q).eventually (ge_mem_nhds (lt_add_of_pos_right _ hη))
    simp only [depth_self D.one_lt, one_mul]
    exact h1

end SceneData

end NormalityBeyondPisot
