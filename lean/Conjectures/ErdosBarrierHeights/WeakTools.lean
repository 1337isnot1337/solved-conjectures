module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-!
# Weak convergence tools

Transfer of weak limits under small event errors and under perturbations in probability, for
random points of a metric space, and a lower bound of Fatou type: if the probabilities of disjoint
events indexed by a lattice of mesh `1 / a` have a local limit density, then the lower limits of
the probabilities of open sets are at least the integrals of the density.
-/

@[expose] public section

namespace ErdosBarrierHeights

open Filter Set MeasureTheory
open scoped Topology ENNReal

section Transfer

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]

theorem weak_of_event_error {U V : ℕ → ProbabilityMeasure E} {Z : ProbabilityMeasure E}
    (hV : Tendsto V atTop (𝓝 Z))
    (herr : ∀ A : Set E, MeasurableSet A →
      Tendsto (fun X => (U X : Measure E).real A - (V X : Measure E).real A) atTop (𝓝 0)) :
    Tendsto U atTop (𝓝 Z) := by
  apply tendsto_of_forall_isClosed_limsup_le'
  apply limsup_measure_closed_le_of_forall_tendsto_measure
  intro A hA hbd
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hV hbd
  have hv := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h
  have hu : Tendsto (fun X => (U X : Measure E).real A) atTop (𝓝 ((Z : Measure E).real A)) := by
    simpa only [Function.comp_def, ← measureReal_def, sub_add_cancel, zero_add] using
      (herr A hA).add hv
  have he (p : ProbabilityMeasure E) : ENNReal.ofReal ((p : Measure E).real A) =
      (p : Measure E) A := ofReal_measureReal (measure_ne_top _ _)
  simpa only [he] using ENNReal.tendsto_ofReal hu

/-- A perturbation which is small in probability does not change a weak limit. -/
theorem weak_of_perturbation {Ω : ℕ → Type*} [∀ X, MeasurableSpace (Ω X)]
    (P : (X : ℕ) → ProbabilityMeasure (Ω X)) {f g : (X : ℕ) → Ω X → E}
    (hf : ∀ X, Measurable (f X)) (hg : ∀ X, Measurable (g X)) {Z : ProbabilityMeasure E}
    (hfZ : Tendsto (fun X => (P X).map (f X)) atTop (𝓝 Z))
    (herr : ∀ δ : ℝ, 0 < δ → Tendsto
      (fun X => (P X : Measure (Ω X)) {w | δ < dist (f X w) (g X w)}) atTop (𝓝 0)) :
    Tendsto (fun X => (P X).map (g X)) atTop (𝓝 Z) := by
  apply tendsto_of_forall_isClosed_limsup_le'
  intro F hF
  have hthick := tendsto_measure_cthickening_of_isClosed (μ := (Z : Measure E))
    ⟨1, zero_lt_one, measure_ne_top _ _⟩ hF
  apply ge_of_tendsto (hthick.mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[>] (0 : ℝ)) _)
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  let Fδ := Metric.cthickening δ F
  let err (X : ℕ) := (P X : Measure (Ω X)) {w | δ < dist (f X w) (g X w)}
  let good (X : ℕ) := ((P X).map (f X) : Measure E) Fδ
  have hle (X : ℕ) : ((P X).map (g X) : Measure E) F ≤ (good + err) X := by
    change ((P X : Measure (Ω X)).map (g X)) F ≤ ((P X : Measure (Ω X)).map (f X)) Fδ + err X
    rw [Measure.map_apply (hg X) hF.measurableSet,
      Measure.map_apply (hf X) Metric.isClosed_cthickening.measurableSet]
    refine (measure_mono ?_).trans (measure_union_le (f X ⁻¹' Fδ) _)
    intro w hw
    by_cases he : δ < dist (f X w) (g X w)
    · exact Or.inr he
    · exact Or.inl (Metric.mem_cthickening_of_dist_le _ _ _ _ hw (le_of_not_gt he))
  refine (limsup_le_limsup (.of_forall hle)).trans ?_
  rw [ENNReal.limsup_add_of_right_tendsto_zero (herr δ hδ)]
  exact ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hfZ Metric.isClosed_cthickening

/-- Two statistics which agree with probability tending to one have the same weak limit. -/
theorem weak_of_eq {Ω : ℕ → Type*} [∀ X, MeasurableSpace (Ω X)]
    (P : (X : ℕ) → ProbabilityMeasure (Ω X)) {f g : (X : ℕ) → Ω X → E}
    (hf : ∀ X, Measurable (f X)) (hg : ∀ X, Measurable (g X)) {Z : ProbabilityMeasure E}
    (hfZ : Tendsto (fun X => (P X).map (f X)) atTop (𝓝 Z)) {B : (X : ℕ) → Set (Ω X)}
    (hB : ∀ᶠ X in atTop, ∀ w, w ∉ B X → f X w = g X w)
    (hB0 : Tendsto (fun X => (P X : Measure (Ω X)) (B X)) atTop (𝓝 0)) :
    Tendsto (fun X => (P X).map (g X)) atTop (𝓝 Z) := by
  refine weak_of_perturbation P hf hg hfZ fun δ hδ => ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB0
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [hB] with X hX
  refine measure_mono fun w hw => ?_
  by_contra hn
  have : δ < dist (f X w) (g X w) := hw
  rw [hX w hn, dist_self] at this
  linarith

/-- Events that force a weakly convergent statistic into smaller and smaller closed sets have
probability tending to zero. -/
theorem escape_tendsto {Ω : ℕ → Type*} [∀ X, MeasurableSpace (Ω X)]
    (P : (X : ℕ) → ProbabilityMeasure (Ω X)) {f : (X : ℕ) → Ω X → E}
    (hf : ∀ X, Measurable (f X)) {Z : ProbabilityMeasure E}
    (hfZ : Tendsto (fun X => (P X).map (f X)) atTop (𝓝 Z)) {F : ℕ → Set E}
    (hF : ∀ M, IsClosed (F M)) (hanti : Antitone F) (hempty : ⋂ M, F M = ∅)
    {B : (X : ℕ) → Set (Ω X)} (hB : ∀ M, ∀ᶠ X in atTop, ∀ w ∈ B X, f X w ∈ F M) :
    Tendsto (fun X => (P X : Measure (Ω X)) (B X)) atTop (𝓝 0) := by
  have hbound : ∀ M : ℕ, limsup (fun X => (P X : Measure (Ω X)) (B X)) atTop ≤
      (Z : Measure E) (F M) := by
    intro M
    refine le_trans (limsup_le_limsup ?_)
      (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hfZ (hF M))
    filter_upwards [hB M] with X hX
    change _ ≤ ((P X : Measure (Ω X)).map (f X)) _
    rw [Measure.map_apply (hf X) (hF M).measurableSet]
    exact measure_mono hX
  have hlim : Tendsto (fun M => (Z : Measure E) (F M)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := (Z : Measure E))
      (fun M => (hF M).measurableSet.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
    rwa [hempty, measure_empty] at h
  have h0 : limsup (fun X => (P X : Measure (Ω X)) (B X)) atTop ≤ 0 :=
    ge_of_tendsto' hlim hbound
  exact tendsto_of_le_liminf_of_limsup_le zero_le h0

end Transfer

/-- The lattice cell of `(x, v)`: the integers `⌊b + a x⌋` and `⌈a v⌉`. -/
noncomputable def cell (a b : ℝ) (p : ℝ × ℝ) : ℕ × ℕ := (⌊b + a * p.1⌋₊, ⌈a * p.2⌉₊)

/-- The scaled position of a lattice point. -/
noncomputable def scaled (a b : ℝ) (q : ℕ × ℕ) : ℝ × ℝ := (((q.1 : ℝ) - b) / a, (q.2 : ℝ) / a)

theorem measurable_cell (a b : ℝ) : Measurable (cell a b) := by
  unfold cell
  exact (Nat.measurable_floor.comp (by fun_prop)).prodMk (Nat.measurable_ceil.comp (by fun_prop))

theorem scaled_cell_tendsto {ι : Type*} {l : Filter ι} {a b : ι → ℝ} (ha : Tendsto a l atTop)
    (hb : ∀ x : ℝ, Tendsto (fun i => b i + a i * x) l atTop) {p : ℝ × ℝ} (hp : 0 < p.2) :
    Tendsto (fun i => (((cell (a i) (b i) p).1 : ℝ) - b i) / a i) l (𝓝 p.1) ∧
    Tendsto (fun i => ((cell (a i) (b i) p).2 : ℝ) / a i) l (𝓝 p.2) := by
  have hai : Tendsto (fun i => (a i)⁻¹) l (𝓝 0) := ha.inv_tendsto_atTop
  constructor
  · have h1 : Tendsto (fun i => p.1 - (a i)⁻¹) l (𝓝 p.1) := by simpa using hai.const_sub p.1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
    · filter_upwards [ha.eventually_gt_atTop 0] with i h0
      rw [le_div_iff₀ h0, sub_mul, inv_mul_cancel₀ h0.ne']
      have := Nat.lt_floor_add_one (b i + a i * p.1)
      simp only [cell]; linarith
    · filter_upwards [ha.eventually_gt_atTop 0, (hb p.1).eventually_ge_atTop 0] with i h0 h1
      rw [div_le_iff₀ h0]
      have := Nat.floor_le h1
      simp only [cell]; linarith
  · have h1 : Tendsto (fun i => p.2 + (a i)⁻¹) l (𝓝 p.2) := by simpa using hai.const_add p.2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
    · filter_upwards [ha.eventually_gt_atTop 0] with i h0
      rw [le_div_iff₀ h0]
      have := Nat.le_ceil (a i * p.2)
      simp only [cell]; linarith
    · filter_upwards [ha.eventually_gt_atTop 0] with i h0
      rw [div_le_iff₀ h0, add_mul, inv_mul_cancel₀ h0.ne']
      have := Nat.ceil_lt_add_one (show 0 ≤ a i * p.2 by positivity)
      simp only [cell]; linarith

theorem volume_cell_le {a : ℝ} (ha : 0 < a) (b : ℝ) (q : ℕ × ℕ) :
    volume ({p : ℝ × ℝ | 0 < p.2 ∧ 0 ≤ b + a * p.1} ∩ cell a b ⁻¹' {q}) ≤
      ENNReal.ofReal (a⁻¹ ^ 2) := by
  have hsub : {p : ℝ × ℝ | 0 < p.2 ∧ 0 ≤ b + a * p.1} ∩ cell a b ⁻¹' {q} ⊆
      Icc (((q.1 : ℝ) - b) / a) (((q.1 : ℝ) - b) / a + a⁻¹) ×ˢ
        Icc ((q.2 : ℝ) / a - a⁻¹) ((q.2 : ℝ) / a) := by
    rintro ⟨x, v⟩ ⟨⟨hv, hx⟩, hq⟩
    simp only [mem_preimage, mem_singleton_iff] at hq
    simp only at hv hx
    have h1 := Nat.floor_le hx
    have h2 := Nat.lt_floor_add_one (b + a * x)
    have h3 := Nat.le_ceil (a * v)
    have h4 := Nat.ceil_lt_add_one (show 0 ≤ a * v by positivity)
    have e1 : ⌊b + a * x⌋₊ = q.1 := congrArg Prod.fst hq
    have e2 : ⌈a * v⌉₊ = q.2 := congrArg Prod.snd hq
    rw [e1] at h1 h2
    rw [e2] at h3 h4
    simp only [mem_prod, mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [div_le_iff₀ ha]; linarith
    · rw [← one_div, ← add_div, le_div_iff₀ ha]; linarith
    · rw [← one_div, ← sub_div, div_le_iff₀ ha]; linarith
    · rw [le_div_iff₀ ha]; linarith
  refine (measure_mono hsub).trans ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by rw [add_sub_cancel_left]; positivity)]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_eq; ring

/-- Fatou bound for lattice events with a local lower limit. -/
theorem lattice_fatou {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i)) {a b : ι → ℝ}
    (ha : Tendsto a l atTop) (hb : ∀ x : ℝ, Tendsto (fun i => b i + a i * x) l atTop)
    (E : ∀ i, ℕ × ℕ → Set (Ω i)) (hE : ∀ i q, MeasurableSet (E i q))
    (hd : ∀ i, Pairwise fun q q' => Disjoint (E i q) (E i q')) {f : ℝ × ℝ → ℝ≥0∞}
    (hloc : ∀ p : ℝ × ℝ, 0 < p.2 → f p ≤
      liminf (fun i => ENNReal.ofReal (a i ^ 2) * μ i (E i (cell (a i) (b i) p))) l)
    {G : Set (ℝ × ℝ)} (hG : IsOpen G) :
    ∫⁻ p in G ∩ {p | 0 < p.2}, f p ≤
      liminf (fun i => μ i (⋃ q ∈ scaled (a i) (b i) ⁻¹' G, E i q)) l := by
  classical
  set S : ι → Set (ℝ × ℝ) := fun i => {p | 0 < p.2 ∧ 0 ≤ b i + a i * p.1} with hS
  have hSm : ∀ i, MeasurableSet (S i) := fun i =>
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_const
        (show Measurable fun p : ℝ × ℝ => b i + a i * p.1 by fun_prop))
  set w : ι → ℕ × ℕ → ℝ≥0∞ := fun i q =>
    if scaled (a i) (b i) q ∈ G then ENNReal.ofReal (a i ^ 2) * μ i (E i q) else 0 with hw
  set F : ι → ℝ × ℝ → ℝ≥0∞ := fun i => (S i).indicator fun p => w i (cell (a i) (b i) p) with hF
  have hFm : ∀ i, Measurable (F i) := fun i =>
    ((Measurable.of_discrete (f := w i)).comp (measurable_cell _ _)).indicator (hSm i)
  have h1 : ∫⁻ p in G ∩ {p | 0 < p.2}, f p ≤ ∫⁻ p, liminf (fun i => F i p) l := by
    rw [← lintegral_indicator (hG.measurableSet.inter
      (measurableSet_lt measurable_const measurable_snd))]
    refine lintegral_mono fun p => ?_
    by_cases hp : p ∈ G ∩ {p : ℝ × ℝ | 0 < p.2}
    · rw [indicator_of_mem hp]
      have hp2 : 0 < p.2 := hp.2
      refine (hloc p hp2).trans (le_of_eq ?_)
      apply liminf_congr
      obtain ⟨t1, t2⟩ := scaled_cell_tendsto ha hb hp2
      have ht : Tendsto (fun i => scaled (a i) (b i) (cell (a i) (b i) p)) l (𝓝 p) :=
        t1.prodMk_nhds t2
      filter_upwards [ht.eventually (hG.mem_nhds hp.1), (hb p.1).eventually_ge_atTop 0]
        with i h2 h3
      simp only [hF, hw]
      rw [indicator_of_mem (show p ∈ S i from ⟨hp2, h3⟩),
        ite_eq_left (show scaled (a i) (b i) (cell (a i) (b i) p) ∈ G from h2)]
    · rw [indicator_of_notMem hp]; exact zero_le
  refine h1.trans ((lintegral_liminf_le hFm).trans ?_)
  refine liminf_le_liminf ?_
  filter_upwards [ha.eventually_gt_atTop 0] with i h0
  have h2 : ∫⁻ p, F i p = ∑' q, w i q * volume (S i ∩ cell (a i) (b i) ⁻¹' {q}) := by
    simp only [hF]
    rw [lintegral_indicator (hSm i), ← lintegral_map (Measurable.of_discrete (f := w i))
      (measurable_cell (a i) (b i)), lintegral_countable']
    refine tsum_congr fun q => ?_
    rw [Measure.map_apply (measurable_cell _ _) (measurableSet_singleton q),
      Measure.restrict_apply (measurable_cell _ _ (measurableSet_singleton q)), inter_comm]
  rw [h2]
  calc ∑' q, w i q * volume (S i ∩ cell (a i) (b i) ⁻¹' {q})
      ≤ ∑' q, μ i (if scaled (a i) (b i) q ∈ G then E i q else ∅) := by
        refine ENNReal.tsum_le_tsum fun q => ?_
        simp only [hw]
        split_ifs with h
        · calc _ ≤ ENNReal.ofReal (a i ^ 2) * μ i (E i q) * ENNReal.ofReal ((a i)⁻¹ ^ 2) := by
                gcongr; exact volume_cell_le h0 (b i) q
            _ = ENNReal.ofReal (a i ^ 2) * ENNReal.ofReal ((a i)⁻¹ ^ 2) * μ i (E i q) := by ring
            _ = μ i (E i q) := by
                rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow, mul_inv_cancel₀ h0.ne']
                simp
        · simp
    _ = μ i (⋃ q, if scaled (a i) (b i) q ∈ G then E i q else ∅) := by
        rw [measure_iUnion]
        · intro q q' hq
          simp only [Function.onFun]
          split_ifs <;> simp [hd i hq]
        · intro q; split_ifs <;> simp [hE i q]
    _ = _ := by
        congr 1
        ext y
        simp only [mem_iUnion, mem_preimage]
        refine exists_congr fun q => ?_
        split_ifs with h <;> simp [h]

end ErdosBarrierHeights
