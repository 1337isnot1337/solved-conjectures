import Conjectures.NormalityBeyondPisot.Normalize
import Conjectures.NormalityBeyondPisot.History
import Conjectures.NormalityBeyondPisot.Branches

/-!
# Conditional laws on a randomly placed grid

A formula for a conditional law under a restricted product measure when a parameter and a discrete
observation are given, and its application to a point `x` with law `μ`, a uniform phase `t` and a
uniform grid coordinate `y`, with `c = b ^ (-t)` and `h = y - c x`.
-/

open MeasureTheory Filter Topology Set ProbabilityTheory
open PisotRajchmanNormality BugeaudCantorSelfNormal
open scoped ENNReal

namespace NormalityBeyondPisot

/-- The left end point of the unit interval. -/
def unitZero : Icc (0 : ℝ) 1 := ⟨0, by norm_num, by norm_num⟩

section product

variable {Λ X ι : Type*} [MeasurableSpace Λ] [MeasurableSpace X] [MeasurableSpace ι] [Countable ι]
  [MeasurableSingletonClass ι] {m : Measure Λ} [SFinite m] {μ : Measure X} [IsFiniteMeasure μ]
  {R : Set (Λ × X)} {W : Λ × X → ι} {V : Λ × X → ℝ}

/-- The points of the fibre with the same observation. -/
def sameFibre (R : Set (Λ × X)) (W : Λ × X → ι) (r : Λ × X) : Set X := {x | (r.1, x) ∈ R ∧ W (r.1, x) = W r}

/-- The candidate for the conditional law. -/
noncomputable def fibreLaw (μ : Measure X) (R : Set (Λ × X)) (W : Λ × X → ι) (V : Λ × X → ℝ) (r : Λ × X) : Law :=
  normLaw unitZero ((μ.restrict (sameFibre R W r)).map fun x => V (r.1, x))

variable (hR : MeasurableSet R) (hW : Measurable W) (hV : Measurable V) (hVR : ∀ r ∈ R, V r ∈ Icc (0 : ℝ) 1)

include hR hW hV in
lemma measurable_fibreLaw : Measurable[MeasurableSpace.comap (fun r => (r.1, W r)) inferInstance]
    (fibreLaw μ R W V) := by
  -- the law is a function of the parameter and the observation
  let G : Λ × ι → Law := fun q => normLaw unitZero ((μ.restrict {x | (q.1, x) ∈ R ∧ W (q.1, x) = q.2}).map
    fun x => V (q.1, x))
  have hG : Measurable G := by
    refine measurable_normLaw _ (Measure.measurable_of_measurable_coe _ fun s hs => ?_)
    have hS : MeasurableSet {z : (Λ × ι) × X | ((z.1.1, z.2) ∈ R ∧ W (z.1.1, z.2) = z.1.2) ∧ V (z.1.1, z.2) ∈ s} := by
      have hm : Measurable fun z : (Λ × ι) × X => (z.1.1, z.2) := by fun_prop
      exact ((hm hR).inter (measurableSet_eq_fun (hW.comp hm) (by fun_prop))).inter ((hV.comp hm) hs)
    have h := measurable_measure_prodMk_left (ν := μ) hS
    have e : ∀ q : Λ × ι, ((μ.restrict {x | (q.1, x) ∈ R ∧ W (q.1, x) = q.2}).map fun x => V (q.1, x)) s
        = μ (Prod.mk q ⁻¹' {z : (Λ × ι) × X | ((z.1.1, z.2) ∈ R ∧ W (z.1.1, z.2) = z.1.2) ∧ V (z.1.1, z.2) ∈ s}) := by
      intro q
      have hVq : Measurable fun x => V (q.1, x) := hV.comp (by fun_prop)
      rw [Measure.map_apply hVq hs, Measure.restrict_apply (hVq hs), inter_comm]; rfl
    simp only [e]; exact h
  exact hG.comp (comap_measurable _)

omit [SFinite m] in
include hR hW hV hVR in
/-- **The conditional law given the parameter and the observation.** -/
theorem isCondLaw_fibreLaw : IsCondLaw ((m.prod μ).restrict R)
    (MeasurableSpace.comap (fun r => (r.1, W r)) inferInstance) V (fibreLaw μ R W V) := by
  have hpair : Measurable fun r : Λ × X => (r.1, W r) := measurable_fst.prodMk hW
  have hlm := measurable_fibreLaw (μ := μ) hR hW hV
  refine ⟨hlm, ?_⟩
  rintro _ ⟨B, hB, rfl⟩ D hD
  set A := (fun r : Λ × X => (r.1, W r)) ⁻¹' B with hA
  have hAm : MeasurableSet A := hpair hB
  have hfm : Measurable fun r => ofLaw (fibreLaw μ R W V r) D :=
    (Kernel.measurable_coe ofLaw hD).comp (hlm.mono hpair.comap_le le_rfl)
  rw [Measure.restrict_restrict hAm, ← lintegral_indicator (hAm.inter hR),
    lintegral_prod _ (hfm.indicator (hAm.inter hR)).aemeasurable,
    Measure.restrict_apply (hAm.inter (hV hD)), Measure.prod_apply ((hAm.inter (hV hD)).inter hR)]
  refine lintegral_congr fun l => ?_
  have hl : Measurable fun x : X => (l, x) := by fun_prop
  set S : Set X := {x | (l, x) ∈ A ∩ R} with hS
  have hSm : MeasurableSet S := hl (hAm.inter hR)
  have e1 : ∫⁻ x, (A ∩ R).indicator (fun r => ofLaw (fibreLaw μ R W V r) D) (l, x) ∂μ
      = ∫⁻ x in S, ofLaw (fibreLaw μ R W V (l, x)) D ∂μ := by
    rw [← lintegral_indicator hSm]; rfl
  rw [e1]
  -- decompose along the observation
  set T : ι → Set X := fun w => S ∩ {x | W (l, x) = w} with hT
  have hTm : ∀ w, MeasurableSet (T w) := fun w => hSm.inter ((hW.comp hl) (measurableSet_singleton w))
  have hdisj : Pairwise (Function.onFun Disjoint T) := fun w w' hw =>
    disjoint_left.2 fun x hx hx' => hw (hx.2.symm.trans hx'.2)
  have hSU : S = ⋃ w, T w := by
    ext x; simp [hT]
  have e2 : Prod.mk l ⁻¹' (A ∩ V ⁻¹' D ∩ R) = ⋃ w, T w ∩ {x | V (l, x) ∈ D} := by
    rw [← iUnion_inter, ← hSU]; ext x; simp only [hS, mem_preimage, mem_inter_iff, mem_ofPred_eq]; tauto
  have hVl : Measurable fun x => V (l, x) := hV.comp hl
  have hVD : MeasurableSet {x | V (l, x) ∈ D} := hVl hD
  rw [e2, measure_iUnion (fun w w' hw => (hdisj hw).mono inter_subset_left inter_subset_left)
    fun w => (hTm w).inter hVD, hSU, lintegral_iUnion hTm hdisj]
  refine tsum_congr fun w => ?_
  rcases (T w).eq_empty_or_nonempty with h0 | ⟨x₀, hx₀⟩
  · simp [h0]
  have hTw : ∀ x ∈ T w, sameFibre R W (l, x) = T w := by
    intro x hx
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : W (l, z) = w := h2.trans hx.2
      refine ⟨⟨?_, h1⟩, h3⟩
      have h4 : (l, W (l, x)) ∈ B := hx.1.1
      change (l, W (l, z)) ∈ B
      rwa [h2]
    · rintro ⟨h1, h2⟩
      exact ⟨h1.2, h2.trans hx.2.symm⟩
  have e3 : ∫⁻ x in T w, ofLaw (fibreLaw μ R W V (l, x)) D ∂μ
      = ∫⁻ _ in T w, onLine (normLaw unitZero ((μ.restrict (T w)).map fun x => V (l, x))) D ∂μ := by
    refine setLIntegral_congr_fun (hTm w) fun x hx => ?_
    simp only [fibreLaw, hTw x hx]
  rw [e3, setLIntegral_const]
  by_cases h0 : μ (T w) = 0
  · rw [h0, mul_zero]
    exact measure_mono_null inter_subset_left h0
  · have hmem : ∀ᵐ v ∂((μ.restrict (T w)).map fun x => V (l, x)), v ∈ Icc (0 : ℝ) 1 :=
      (ae_map_iff hVl.aemeasurable measurableSet_Icc).2 ((ae_restrict_iff' (hTm w)).2
        (Eventually.of_forall fun x hx => hVR _ hx.1.2))
    have hmass : ((μ.restrict (T w)).map fun x => V (l, x)) (Icc 0 1) = μ (T w) := by
      rw [← Measure.restrict_apply_univ, Measure.restrict_eq_self_of_ae_mem hmem,
        Measure.map_apply hVl .univ, preimage_univ, Measure.restrict_apply_univ]
    rw [onLine_normLaw (by rw [hmass]; exact h0) (by rw [hmass]; exact measure_ne_top _ _), hmass,
      Measure.restrict_eq_self_of_ae_mem hmem, Measure.smul_apply, Measure.map_apply hVl hD,
      Measure.restrict_apply (hVl hD), smul_eq_mul, mul_right_comm,
      ENNReal.inv_mul_cancel h0 (measure_ne_top _ _), one_mul, inter_comm]
    rfl

end product

section grid

/-- The sample space of points, phases and grid coordinates. -/
abbrev Grid (α β : ℝ) := Icc α β × Icc (0 : ℝ) 1 × Ico (0 : ℝ) 1

/-- The product law of `μ` with uniform phase and uniform grid coordinate. -/
noncomputable def gridLaw (α β : ℝ) (μ : Measure ℝ) : Measure (Grid α β) :=
  (μ.comap (↑)).prod (((volume : Measure ℝ).comap (↑)).prod ((volume : Measure ℝ).comap (↑)))

variable {α β b : ℝ} {μ : Measure ℝ}

/-- The point `x`. -/
def gx (ω : Grid α β) : ℝ := ω.1
/-- The phase `t`. -/
def gt (ω : Grid α β) : ℝ := ω.2.1
/-- The grid coordinate `y`. -/
def gy (ω : Grid α β) : ℝ := ω.2.2
/-- The slope `c = b ^ (-t)`. -/
noncomputable def gc (b : ℝ) (ω : Grid α β) : ℝ := b ^ (-gt ω)
/-- The intercept `h = y - c x`. -/
noncomputable def gh (b : ℝ) (ω : Grid α β) : ℝ := gy ω - gc b ω * gx ω

lemma measurable_gx : Measurable (gx : Grid α β → ℝ) := measurable_subtype_coe.comp measurable_fst
lemma measurable_gt : Measurable (gt : Grid α β → ℝ) :=
  measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)
lemma measurable_gy : Measurable (gy : Grid α β → ℝ) :=
  measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)
lemma measurable_gc : Measurable (gc b : Grid α β → ℝ) := measurable_const.pow measurable_gt.neg
lemma measurable_gh : Measurable (gh b : Grid α β → ℝ) :=
  measurable_gy.sub (measurable_gc.mul measurable_gx)

lemma coord_grid : coord (gc b) (gh b) gx = (gy : Grid α β → ℝ) := by
  ext ω; simp [coord, gh]

/-- The grid coordinate as a function of `((t, h), x)`. -/
noncomputable def gridCoord (b : ℝ) (r : (ℝ × ℝ) × ℝ) : ℝ := b ^ (-r.1.1) * r.2 + r.1.2

lemma measurable_gridCoord : Measurable (gridCoord b) := by
  have : Measurable fun r : (ℝ × ℝ) × ℝ => b ^ (-r.1.1) := measurable_const.pow (by fun_prop)
  exact (this.mul measurable_snd).add (by fun_prop)

/-- The variables `((t, h), x)`. -/
noncomputable def gridVars (b : ℝ) (ω : Grid α β) : (ℝ × ℝ) × ℝ := ((gt ω, gh b ω), gx ω)

lemma measurable_gridVars : Measurable (gridVars b : Grid α β → _) :=
  (measurable_gt.prodMk measurable_gh).prodMk measurable_gx

lemma gridCoord_vars (ω : Grid α β) : gridCoord b (gridVars b ω) = gy ω := by
  simp only [gridCoord, gridVars, gh, gc]; ring

/-- The region of the variables. -/
def gridRegion (b : ℝ) : Set ((ℝ × ℝ) × ℝ) := {r | gridCoord b r ∈ Ico (0 : ℝ) 1}

lemma measurableSet_gridRegion : MeasurableSet (gridRegion b) := measurable_gridCoord measurableSet_Ico

lemma isProbabilityMeasure_comap_coe {s : Set ℝ} (hs : MeasurableSet s) (h : μ s = 1) :
    IsProbabilityMeasure (μ.comap ((↑) : s → ℝ)) := ⟨by
  rw [(MeasurableEmbedding.subtype_coe hs).comap_apply, image_univ, Subtype.range_coe, h]⟩

/-- In the variables `((t, h), x)` the law is a restricted product measure. -/
lemma measurePreserving_gridVars [IsProbabilityMeasure μ] (hμ : μ (Icc α β)ᶜ = 0) :
    MeasurePreserving (gridVars b : Grid α β → _) (gridLaw α β μ)
      ((((volume.restrict (Icc (0 : ℝ) 1)).prod volume).prod μ).restrict (gridRegion b)) := by
  refine ⟨measurable_gridVars, ?_⟩
  set Φ : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ := fun r => ((r.2.1, r.2.2 - b ^ (-r.2.1) * r.1), r.1) with hΦ
  have hΦm : Measurable Φ := by
    have : Measurable fun r : ℝ × ℝ × ℝ => b ^ (-r.2.1) := measurable_const.pow (by fun_prop)
    exact ((by fun_prop : Measurable fun r : ℝ × ℝ × ℝ => r.2.1).prodMk
      ((by fun_prop : Measurable fun r : ℝ × ℝ × ℝ => r.2.2).sub (this.mul measurable_fst))).prodMk measurable_fst
  have hs1 := isProbabilityMeasure_comap_coe (μ := volume) (s := Icc (0 : ℝ) 1) measurableSet_Icc (by simp)
  have hs2 := isProbabilityMeasure_comap_coe (μ := volume) (s := Ico (0 : ℝ) 1) measurableSet_Ico (by simp)
  have h1 : (gridLaw α β μ).map (Prod.map (↑) (Prod.map (↑) (↑)))
      = μ.prod ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Ico (0 : ℝ) 1))) := by
    rw [gridLaw, ← Measure.map_prod_map _ _ measurable_subtype_coe
      (measurable_subtype_coe.prodMap measurable_subtype_coe),
      ← Measure.map_prod_map _ _ measurable_subtype_coe measurable_subtype_coe]
    rw [map_comap_subtype_coe measurableSet_Icc, map_comap_subtype_coe measurableSet_Icc,
      map_comap_subtype_coe measurableSet_Ico, Measure.restrict_eq_self_of_ae_mem (s := Icc α β) hμ]
  have h2 : (gridVars b : Grid α β → _) = Φ ∘ Prod.map (↑) (Prod.map (↑) (↑)) := rfl
  rw [h2, ← Measure.map_map hΦm (measurable_subtype_coe.prodMap
    (measurable_subtype_coe.prodMap measurable_subtype_coe)), h1]
  refine Measure.ext fun S hS => ?_
  rw [Measure.map_apply hΦm hS, Measure.prod_apply (hΦm hS), Measure.restrict_apply hS,
    Measure.prod_apply_symm (hS.inter measurableSet_gridRegion)]
  refine lintegral_congr fun x => ?_
  have hx : Measurable fun q : ℝ × ℝ => (x, q) := by fun_prop
  have hx' : Measurable fun q : ℝ × ℝ => (q, x) := by fun_prop
  rw [Measure.prod_apply (hx (hΦm hS)), Measure.prod_apply (hx' (hS.inter measurableSet_gridRegion))]
  refine lintegral_congr fun t => ?_
  have ht : Measurable fun y : ℝ => (t, y) := by fun_prop
  rw [Measure.restrict_apply (ht (hx (hΦm hS)))]
  have h3 := (measurePreserving_sub_right (volume : Measure ℝ) (b ^ (-t) * x)).measure_preimage
    (ht (hx' (hS.inter (measurableSet_gridRegion (b := b))))).nullMeasurableSet
  rw [← h3]
  congr 1
  ext y
  simp only [hΦ, mem_preimage, mem_inter_iff, gridRegion, mem_ofPred_eq, gridCoord]
  rw [add_sub_cancel]

variable [IsProbabilityMeasure μ] (hμ : μ (Icc α β)ᶜ = 0)

include hμ in
lemma isProbabilityMeasure_gridLaw : IsProbabilityMeasure (gridLaw α β μ) := by
  have h1 := isProbabilityMeasure_comap_coe (μ := μ) (s := Icc α β) measurableSet_Icc
    ((prob_compl_eq_zero_iff measurableSet_Icc).1 hμ)
  have h2 := isProbabilityMeasure_comap_coe (μ := volume) (s := Icc (0 : ℝ) 1) measurableSet_Icc (by simp)
  have h3 := isProbabilityMeasure_comap_coe (μ := volume) (s := Ico (0 : ℝ) 1) measurableSet_Ico (by simp)
  unfold gridLaw
  infer_instance

end grid

end NormalityBeyondPisot
