import Conjectures.BerndtssonZeros.Square2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Integration over rectangles

The operator `(T g)(a, b) = ∫₀ᵃ ∫₀ᵇ g` from `L²([0,1]²)` to the continuous functions. It maps
`xᶻ yʷ` to `xᶻ⁺¹ yʷ⁺¹ / ((z+1)(w+1))`. Corollary 3 for `L²` uses it.
-/

open MeasureTheory Set Filter Topology unitInterval
open scoped ENNReal

namespace BerndtssonZeros

/-- The rectangle `[0, a] × [0, b]`. -/
def rect (c : I × I) : Set (I × I) := Iic c.1 ×ˢ Iic c.2

lemma measurableSet_rect (c : I × I) : MeasurableSet (rect c) := measurableSet_Iic.prod measurableSet_Iic

lemma continuous_rect {g : I × I → ℂ} (hg : Integrable g) :
    Continuous fun c => ∫ x, (rect c).indicator g x := by
  refine continuous_iff_continuousAt.2 fun c => continuousAt_of_dominated (bound := fun x => ‖g x‖)
    (Eventually.of_forall fun c' =>
      (hg.indicator (measurableSet_rect c')).aestronglyMeasurable)
    (Eventually.of_forall fun c' => Eventually.of_forall fun x => norm_indicator_le_norm_self _ _)
    hg.norm ?_
  have n1 : ∀ᵐ x : I × I, x.1 ≠ c.1 := by
    have : MeasurePreserving (Prod.fst : I × I → I) volume volume := measurePreserving_fst
    exact this.quasiMeasurePreserving.ae
      (compl_mem_ae_iff.2 (measure_singleton c.1) : ∀ᵐ x : I, x ≠ c.1)
  have n2 : ∀ᵐ x : I × I, x.2 ≠ c.2 := by
    have : MeasurePreserving (Prod.snd : I × I → I) volume volume := measurePreserving_snd
    exact this.quasiMeasurePreserving.ae
      (compl_mem_ae_iff.2 (measure_singleton c.2) : ∀ᵐ x : I, x ≠ c.2)
  filter_upwards [n1, n2] with x h1 h2
  have loc : ∀ (f : I × I → I) (y : I), Continuous f → y ≠ f c →
      ∀ᶠ c' in 𝓝 c, (y ≤ f c' ↔ y ≤ f c) := fun f y hf hy => by
    rcases lt_or_gt_of_ne hy with h | h
    · filter_upwards [hf.continuousAt.eventually (lt_mem_nhds h)] with c' hc'
      exact ⟨fun _ => h.le, fun _ => hc'.le⟩
    · filter_upwards [hf.continuousAt.eventually (gt_mem_nhds h)] with c' hc'
      exact ⟨fun h' => absurd hc' (not_lt.2 h'), fun h' => absurd h (not_lt.2 h')⟩
  refine ContinuousAt.congr (f := fun _ => (rect c).indicator g x) continuousAt_const ?_
  filter_upwards [loc _ _ continuous_fst h1, loc _ _ continuous_snd h2] with c' a1 a2
  have : x ∈ rect c' ↔ x ∈ rect c := by
    simp only [rect, mem_prod, mem_Iic, a1, a2]
  by_cases hx : x ∈ rect c
  · rw [indicator_of_mem hx, indicator_of_mem (this.2 hx)]
  · rw [indicator_of_notMem hx, indicator_of_notMem fun h => hx (this.1 h)]

lemma integrable_L2 (g : Lp ℂ 2 (volume : Measure (I × I))) : Integrable g :=
  (Lp.memLp g).integrable (by norm_num)

/-- Integration over rectangles. -/
noncomputable def rectL : Lp ℂ 2 (volume : Measure (I × I)) →L[ℂ] C(I × I, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun g => ⟨fun c => ∫ x, (rect c).indicator g x, continuous_rect (integrable_L2 g)⟩
      map_add' := fun g h => by
        ext c
        change ∫ x, (rect c).indicator (g + h : Lp ℂ 2 volume) x =
          (∫ x, (rect c).indicator g x) + ∫ x, (rect c).indicator h x
        rw [← integral_add ((integrable_L2 g).indicator (measurableSet_rect c))
          ((integrable_L2 h).indicator (measurableSet_rect c))]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add g h] with x hx
        by_cases h' : x ∈ rect c
        · rw [indicator_of_mem h', indicator_of_mem h', indicator_of_mem h', hx]; rfl
        · rw [indicator_of_notMem h', indicator_of_notMem h', indicator_of_notMem h', add_zero]
      map_smul' := fun a g => by
        ext c
        change ∫ x, (rect c).indicator (a • g : Lp ℂ 2 volume) x =
          a * ∫ x, (rect c).indicator g x
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul a g] with x hx
        by_cases h' : x ∈ rect c
        · rw [indicator_of_mem h', indicator_of_mem h', hx]; rfl
        · rw [indicator_of_notMem h', indicator_of_notMem h', mul_zero] } 1 fun g => by
    rw [one_mul]
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun c => ?_
    change ‖∫ x, (rect c).indicator g x‖ ≤ ‖g‖
    have h1 : ‖∫ x, (rect c).indicator g x‖ ≤ ∫ x, ‖g x‖ :=
      norm_integral_le_of_norm_le (integrable_L2 g).norm
        (Eventually.of_forall fun x => norm_indicator_le_norm_self _ _)
    refine h1.trans ?_
    rw [integral_norm_eq_lintegral_enorm (integrable_L2 g).aestronglyMeasurable, Lp.norm_def,
      ← eLpNorm_one_eq_lintegral_enorm]
    · exact ENNReal.toReal_mono (Lp.memLp g).eLpNorm_ne_top
        (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)
    · exact Lp.aestronglyMeasurable g

lemma int_pw {z : ℂ} (hz : 0 < z.re) (c : I) :
    ∫ x : I, (Iic c).indicator (fun x : I => ((x : ℝ) : ℂ) ^ z) x = ((c : ℝ) : ℂ) ^ (z + 1) / (z + 1) := by
  have hz1 : z + 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have e1 : ∫ x : I, (Iic c).indicator (fun x : I => ((x : ℝ) : ℂ) ^ z) x =
      ∫ x in (I : Set ℝ), (Iic (c : ℝ)).indicator (fun x : ℝ => (x : ℂ) ^ z) x :=
    unitInterval.measurePreserving_coe.integral_comp unitInterval.measurableEmbedding_coe
      (fun x : ℝ => (Iic (c : ℝ)).indicator (fun x : ℝ => (x : ℂ) ^ z) x)
  rw [e1, setIntegral_indicator measurableSet_Iic]
  have e2 : (I : Set ℝ) ∩ Iic (c : ℝ) = Icc 0 (c : ℝ) := by
    ext x; simp only [mem_inter_iff, mem_Icc, mem_Iic]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans c.2.2⟩, h.2⟩⟩
  rw [e2, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le c.2.1,
    integral_cpow (Or.inl (by linarith)), Complex.ofReal_zero, Complex.zero_cpow hz1, sub_zero]

/-- The image of a monomial. -/
theorem rectL_mn {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) :
    rectL (toL2 (mn z w)) = ((z + 1) * (w + 1))⁻¹ • mn (z + 1) (w + 1) := by
  ext c
  change ∫ x, (rect c).indicator (toL2 (mn z w)) x = ((z + 1) * (w + 1))⁻¹ * mn (z + 1) (w + 1) c
  have e1 : ∫ x, (rect c).indicator (toL2 (mn z w)) x = ∫ x : I × I,
      (Iic c.1).indicator (fun x : I => ((x : ℝ) : ℂ) ^ z) x.1 *
        (Iic c.2).indicator (fun x : I => ((x : ℝ) : ℂ) ^ w) x.2 := by
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume (mn z w)] with x hx
    change (rect c).indicator (ContinuousMap.toLp 2 volume ℂ (mn z w)) x = _
    by_cases h1 : x.1 ∈ Iic c.1 <;> by_cases h2 : x.2 ∈ Iic c.2
    · have h3 : x ∈ rect c := ⟨h1, h2⟩
      rw [indicator_of_mem h3, indicator_of_mem h1, indicator_of_mem h2, hx, mn_apply hz hw]
    · rw [indicator_of_notMem fun h : x ∈ rect c => h2 h.2, indicator_of_notMem h2, mul_zero]
    · rw [indicator_of_notMem fun h : x ∈ rect c => h1 h.1, indicator_of_notMem h1, zero_mul]
    · rw [indicator_of_notMem fun h : x ∈ rect c => h1 h.1, indicator_of_notMem h1, zero_mul]
  rw [e1]
  have e2 := integral_prod_mul (μ := (volume : Measure I)) (ν := (volume : Measure I))
    ((Iic c.1).indicator fun x : I => ((x : ℝ) : ℂ) ^ z)
    ((Iic c.2).indicator fun x : I => ((x : ℝ) : ℂ) ^ w)
  rw [Measure.volume_eq_prod, e2, int_pw hz, int_pw hw,
    mn_apply (by simp; linarith) (by simp; linarith), mul_inv]
  ring

end BerndtssonZeros
