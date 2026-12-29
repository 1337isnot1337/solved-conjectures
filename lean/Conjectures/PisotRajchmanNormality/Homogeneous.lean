import Conjectures.PisotRajchmanNormality.SelfSim
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Separated families with a common ratio

The self-similar probability with equal weights of `M` maps `u ↦ ρ u + t j` whose coded points
separate at the first difference of their codes has Hausdorff dimension `log M / log (1 / ρ)`,
and so has its support.
-/

open MeasureTheory Filter Topology Finset
open scoped ENNReal NNReal

namespace PisotRajchmanNormality

/-- The Hausdorff dimension of a law: the infimum of the Hausdorff dimensions of its
full-measure sets. -/
noncomputable def lawDim (μ : Measure ℝ) : ℝ≥0∞ := ⨅ (s : Set ℝ) (_ : μ sᶜ = 0), dimH s

section Existence

variable {m : ℕ} {p r : Fin m → ℝ} (t : Fin m → ℝ)

/-- The law of the coded points is self-similar. -/
theorem isSelfSimilar_map_pt (hp : Weights p) (h0 : ∀ j, r j ≠ 0) (h1 : ∀ j, |r j| < 1) :
    IsSelfSimilar ((codeLaw p).map (pt r t)) p r t := by
  have hP := hp.isProbabilityMeasure
  have hC := hp.isProbabilityMeasure_code
  have hpt := measurable_pt r t
  refine ⟨(Measure.isProbabilityMeasure_map_iff hpt.aemeasurable).2 hC, hp, h0, h1, ?_⟩
  set μ := (codeLaw p).map (pt r t) with hμ
  have hS : ∀ j, Measurable fun u : ℝ => r j * u + t j := fun j => by fun_prop
  ext A hA
  have hB : MeasurableSet (pt r t ⁻¹' A) := hpt hA
  let g : Fin m → ℝ≥0∞ := fun j => μ.map (fun u => r j * u + t j) A
  have e1 : μ A = ∫⁻ ω, g (ω 0) ∂codeLaw p := by
    have e0 : codeLaw p (pt r t ⁻¹' A) = ∫⁻ ω, codeLaw p
        (Prod.mk ω ⁻¹' ((fun z : Code m × Code m => splice z.1 1 z.2) ⁻¹' (pt r t ⁻¹' A)))
          ∂codeLaw p := by
      conv_lhs => rw [← map_splice hp 1]
      rw [Measure.map_apply (measurable_splice 1) hB,
        Measure.prod_apply ((measurable_splice 1) hB)]
    rw [hμ, Measure.map_apply hpt hA, e0]
    refine lintegral_congr fun ω => ?_
    simp only [g]
    rw [Measure.map_apply (hS _) hA, hμ, Measure.map_apply hpt ((hS _) hA)]
    congr 1; ext ω'
    simp only [Set.mem_preimage]
    rw [pt_splice h1 t]
    simp [trans, scale, add_comm]
  have e2 : (codeLaw p).map (fun ω => ω 0) = letterLaw p :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => letterLaw p) 0).map_eq
  rw [e1, ← lintegral_map (measurable_of_finite g) (measurable_pi_apply 0), e2, letterLaw,
    lintegral_finsetSum_measure, Measure.finsetSum_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [lintegral_smul_measure, lintegral_dirac, Measure.smul_apply]

end Existence

/-- A separated family of `M` maps `u ↦ ρ u + t j`. -/
structure Separated (M : ℕ) (ρ δ : ℝ) (t : Fin M → ℝ) : Prop where
  two_le : 2 ≤ M
  ratio_pos : 0 < ρ
  gap_pos : 0 < δ
  gap_lt : δ < 1
  gap : ∀ i j, i ≠ j → ρ ≤ |t i - t j|
  mem : ∀ j, t j ∈ Set.Icc 0 ((1 - ρ) * (1 - δ))

section

variable {M : ℕ} {ρ δ : ℝ} {t : Fin M → ℝ} (h : Separated M ρ δ t)
include h

lemma Separated.ratio_lt : ρ < 1 := by
  have h1 := h.gap ⟨0, by have := h.two_le; omega⟩ ⟨1, by have := h.two_le; omega⟩ (by simp)
  have h2 := h.mem ⟨0, by have := h.two_le; omega⟩
  have h3 := h.mem ⟨1, by have := h.two_le; omega⟩
  have h4 := h.gap_pos
  have h5 := h.gap_lt
  have h6 := h.ratio_pos
  have h7 : |t ⟨0, _⟩ - t ⟨1, _⟩| ≤ (1 - ρ) * (1 - δ) :=
    abs_sub_le_iff.2 ⟨by linarith [h2.2, h3.1], by linarith [h3.2, h2.1]⟩
  by_contra hc
  rw [not_lt] at hc
  nlinarith [mul_nonneg (sub_nonneg.2 hc) (sub_nonneg.2 h5.le)]

lemma Separated.contracting : Contracting fun _ : Fin M => ρ := fun _ => by
  rw [abs_of_pos h.ratio_pos]; exact h.ratio_lt

omit h in
lemma scale_const (ω : Code M) (n : ℕ) : scale (fun _ => ρ) ω n = ρ ^ n := by simp [scale]

lemma Separated.pt_mem (ω : Code M) : pt (fun _ => ρ) t ω ∈ Set.Icc 0 (1 - δ) := by
  obtain ⟨c, D, -, -, -, -, hs, -⟩ := exists_code_bounds h.contracting t
  have hs := hs ω
  have hρ0 := h.ratio_pos
  have hρ1 := h.ratio_lt
  simp only [scale_const] at hs
  unfold pt
  simp only [scale_const]
  constructor
  · exact tsum_nonneg fun i => mul_nonneg (by positivity) (h.mem _).1
  · have h1 := hasSum_geometric_of_lt_one hρ0.le hρ1
    have h2 := h1.mul_right ((1 - ρ) * (1 - δ))
    rw [← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul] at h2
    rw [← h2.tsum_eq]
    exact hs.tsum_le_tsum (fun i => mul_le_mul_of_nonneg_left (h.mem _).2 (by positivity))
      h2.summable

lemma Separated.pt_split (ω : Code M) (n : ℕ) :
    pt (fun _ => ρ) t ω
      = trans (fun _ => ρ) t ω n + ρ ^ n * pt (fun _ => ρ) t fun i => ω (n + i) := by
  rw [pt_eq h.contracting t ω n, scale_const]

/-- Coded points separate at the first difference of the codes. -/
lemma Separated.prefix_of_close {ω ω' : Code M} {n : ℕ}
    (hd : |pt (fun _ => ρ) t ω - pt (fun _ => ρ) t ω'| < δ * ρ ^ n) : ∀ i < n, ω i = ω' i := by
  classical
  have hρ0 := h.ratio_pos
  by_contra hc
  push Not at hc
  have hex : ∃ i, ω i ≠ ω' i := by obtain ⟨i, -, hi⟩ := hc; exact ⟨i, hi⟩
  set k := Nat.find hex with hk
  have hkn : k + 1 ≤ n := by
    obtain ⟨i, hi, hi'⟩ := hc
    exact lt_of_le_of_lt (Nat.find_min' hex hi') hi
  have hne : ω k ≠ ω' k := Nat.find_spec hex
  have heq : ∀ i < k, ω i = ω' i := fun i hi => not_not.1 (Nat.find_min hex hi)
  let z := pt (fun _ => ρ) t fun i => ω (k + 1 + i)
  let z' := pt (fun _ => ρ) t fun i => ω' (k + 1 + i)
  have hz := h.pt_mem fun i => ω (k + 1 + i)
  have hz' := h.pt_mem fun i => ω' (k + 1 + i)
  have e : pt (fun _ => ρ) t ω - pt (fun _ => ρ) t ω'
      = ρ ^ k * ((t (ω k) - t (ω' k)) + ρ * (z - z')) := by
    rw [h.pt_split ω (k + 1), h.pt_split ω' (k + 1)]
    unfold trans
    simp only [sum_range_succ, scale_const]
    rw [sum_congr rfl fun i hi => by rw [heq i (mem_range.1 hi)]]
    simp only [z, z']; ring
  have h1 : ρ * δ ≤ |(t (ω k) - t (ω' k)) + ρ * (z - z')| := by
    have h2 := h.gap _ _ hne
    have h3 : |ρ * (z - z')| ≤ ρ * (1 - δ) := by
      rw [abs_mul, abs_of_pos hρ0]
      refine mul_le_mul_of_nonneg_left ?_ hρ0.le
      exact abs_sub_le_iff.2 ⟨by linarith [hz.2, hz'.1], by linarith [hz'.2, hz.1]⟩
    have h4 := abs_sub_abs_le_abs_sub (t (ω k) - t (ω' k)) (-(ρ * (z - z')))
    rw [abs_neg, sub_neg_eq_add] at h4
    linarith
  have h2 : δ * ρ ^ n ≤ δ * ρ ^ (k + 1) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0.le h.ratio_lt.le hkn) h.gap_pos.le
  rw [e, abs_mul, abs_of_pos (by positivity : 0 < ρ ^ k)] at hd
  have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ρ ^ k)
  rw [pow_succ] at h2
  linarith

omit h in
lemma codeLaw_cylinder {p : Fin M → ℝ} (hp : Weights p) (ω : Code M) (n : ℕ) :
    codeLaw p {ω' | ∀ i < n, ω' i = ω i} = ∏ i ∈ range n, ENNReal.ofReal (p (ω i)) := by
  have := hp.isProbabilityMeasure
  have h1 : {ω' : Code M | ∀ i < n, ω' i = ω i}
      = Set.pi (Finset.range n : Set ℕ) fun i => {ω i} := by
    ext ω'; simp [Set.mem_pi]
  rw [h1, codeLaw, Measure.infinitePi_pi _ fun i _ => measurableSet_singleton _]
  refine prod_congr rfl fun i _ => ?_
  rw [letterLaw, Measure.finsetSum_apply, sum_eq_single (ω i)]
  · simp
  · intro j _ hj; simp [hj]
  · intro hj; exact absurd (Finset.mem_univ _) hj

lemma Separated.weights : Weights fun _ : Fin M => (M : ℝ)⁻¹ := by
  have : (0 : ℝ) < M := by exact_mod_cast (by have := h.two_le; omega : 0 < M)
  exact ⟨fun _ => by positivity, by simp [this.ne']⟩

/-- The self-similar probability with equal weights. -/
noncomputable def homLaw (M : ℕ) (ρ : ℝ) (t : Fin M → ℝ) : Measure ℝ :=
  (codeLaw fun _ : Fin M => (M : ℝ)⁻¹).map (pt (fun _ => ρ) t)

theorem Separated.isSelfSimilar :
    IsSelfSimilar (homLaw M ρ t) (fun _ => (M : ℝ)⁻¹) (fun _ => ρ) t :=
  isSelfSimilar_map_pt t h.weights (fun _ => h.ratio_pos.ne') h.contracting

/-- A set of small diameter has small mass. -/
lemma Separated.mass_le {s : Set ℝ} {n : ℕ}
    (hs : Metric.ediam s < ENNReal.ofReal (δ * ρ ^ n)) :
    homLaw M ρ t s ≤ ENNReal.ofReal (((M : ℝ)⁻¹) ^ n) := by
  have hm := measurable_pt (fun _ : Fin M => ρ) t
  have hc : MeasurableSet (closure s) := isClosed_closure.measurableSet
  refine (measure_mono subset_closure).trans ?_
  rw [← Metric.ediam_closure] at hs
  rw [homLaw, Measure.map_apply hm hc]
  rcases (pt (fun _ => ρ) t ⁻¹' closure s).eq_empty_or_nonempty with hA | ⟨ω, hω⟩
  · rw [hA, measure_empty]; exact bot_le
  · refine (measure_mono (t := {ω' | ∀ i < n, ω' i = ω i}) fun ω' hω' => ?_).trans ?_
    · refine h.prefix_of_close ?_
      have h2 : edist (pt (fun _ => ρ) t ω') (pt (fun _ => ρ) t ω) ≤ Metric.ediam (closure s) :=
        Metric.edist_le_ediam_of_mem hω' hω
      have h1 := h2.trans_lt hs
      rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg, Real.dist_eq] at h1
      exact h1
    · rw [codeLaw_cylinder h.weights, prod_const, card_range,
        ENNReal.ofReal_pow (by positivity)]

lemma tendsto_weight : Tendsto (fun n : ℕ => ENNReal.ofReal (((M : ℝ)⁻¹) ^ n)) atTop (𝓝 0) := by
  have h1 : (1 : ℝ) < M := by exact_mod_cast (by have := h.two_le; omega : 1 < M)
  have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ (M : ℝ)⁻¹)
    (inv_lt_one_of_one_lt₀ h1)
  simpa using ENNReal.tendsto_ofReal h2

/-- The law has no atoms. -/
theorem Separated.nullSingletonClass : NullSingletonClass (homLaw M ρ t) := by
  refine ⟨fun x => le_antisymm ?_ bot_le⟩
  refine ge_of_tendsto' (tendsto_weight h) fun n => h.mass_le ?_
  rw [Metric.ediam_singleton]
  exact ENNReal.ofReal_pos.2 (mul_pos h.gap_pos (pow_pos h.ratio_pos n))

/-- The similarity dimension `log M / log (1 / ρ)`. -/
noncomputable def simDim (M : ℕ) (ρ : ℝ) : ℝ := Real.log M / Real.log ρ⁻¹

lemma Separated.simDim_pos : 0 < simDim M ρ := by
  have h1 : (1 : ℝ) < M := by exact_mod_cast (by have := h.two_le; omega : 1 < M)
  exact div_pos (Real.log_pos h1) (Real.log_pos ((one_lt_inv₀ h.ratio_pos).2 h.ratio_lt))

lemma Separated.ratio_rpow : ρ ^ simDim M ρ = (M : ℝ)⁻¹ := by
  have h0 : (0 : ℝ) < M := by exact_mod_cast (by have := h.two_le; omega : 0 < M)
  have h1 := Real.log_pos ((one_lt_inv₀ h.ratio_pos).2 h.ratio_lt)
  have h3 : (M : ℝ)⁻¹ = Real.exp (-Real.log M) := by rw [Real.exp_neg, Real.exp_log h0]
  rw [Real.rpow_def_of_pos h.ratio_pos, h3]
  congr 1
  have h2 : Real.log ρ = -Real.log ρ⁻¹ := by rw [Real.log_inv, neg_neg]
  rw [simDim, h2, neg_mul, mul_div_cancel₀ _ h1.ne']

/-- **The mass distribution bound.** -/
lemma Separated.mass_le_rpow : ∃ C : ℝ, 0 < C ∧ ∀ s : Set ℝ,
    Metric.ediam s ≤ ENNReal.ofReal (δ / 2) →
      homLaw M ρ t s ≤ ENNReal.ofReal C * Metric.ediam s ^ simDim M ρ := by
  have hD := h.simDim_pos
  have hρ := h.ratio_pos
  have hδ := h.gap_pos
  refine ⟨(2 / (δ * ρ)) ^ simDim M ρ, by positivity, fun s hs => ?_⟩
  have hfin : Metric.ediam s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hs
  set η := (Metric.ediam s).toReal with hη
  have hη0 : 0 ≤ η := ENNReal.toReal_nonneg
  have he : Metric.ediam s = ENNReal.ofReal η := (ENNReal.ofReal_toReal hfin).symm
  have hs' : η ≤ δ / 2 := by
    rw [he, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hs; exact hs
  rcases hη0.eq_or_lt with h0 | h0
  · refine le_trans (ge_of_tendsto' (tendsto_weight h) fun n => h.mass_le ?_) bot_le
    rw [he, ← h0, ENNReal.ofReal_zero]
    exact ENNReal.ofReal_pos.2 (by positivity)
  · obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one (x := 2 * η / δ) (y := ρ)
      (by positivity) (by rw [div_le_one hδ]; linarith) hρ h.ratio_lt
    rw [div_le_iff₀ hδ] at hn2
    rw [lt_div_iff₀ hδ, pow_succ] at hn1
    have hpow : 0 < ρ ^ n := by positivity
    refine (h.mass_le (n := n) ?_).trans ?_
    · rw [he, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      nlinarith [mul_pos hδ hpow]
    · rw [he, ENNReal.ofReal_rpow_of_pos h0, ← ENNReal.ofReal_mul (by positivity),
        ← Real.mul_rpow (by positivity) h0.le, ← h.ratio_rpow, ← Real.rpow_natCast,
        ← Real.rpow_mul hρ.le, mul_comm (simDim M ρ), Real.rpow_mul hρ.le, Real.rpow_natCast]
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hpow.le ?_ hD.le)
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith

/-- Every set of positive mass has at least the similarity dimension. -/
theorem Separated.le_dimH {s : Set ℝ} (hs : homLaw M ρ t s ≠ 0) :
    ENNReal.ofReal (simDim M ρ) ≤ dimH s := by
  obtain ⟨C, hC, hmass⟩ := h.mass_le_rpow
  have hD := h.simDim_pos
  have hC0 : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.2 hC).ne'
  have h1 : (ENNReal.ofReal C)⁻¹ • homLaw M ρ t ≤ Measure.hausdorffMeasure (simDim M ρ) := by
    refine Measure.le_hausdorffMeasure _ _ (ENNReal.ofReal (δ / 2))
      (ENNReal.ofReal_pos.2 (by have := h.gap_pos; positivity)) fun u hu => ?_
    rw [Measure.smul_apply, smul_eq_mul]
    calc _ ≤ (ENNReal.ofReal C)⁻¹ * (ENNReal.ofReal C * Metric.ediam u ^ simDim M ρ) := by
          gcongr; exact hmass u hu
      _ = _ := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hC0 ENNReal.ofReal_ne_top, one_mul]
  refine le_dimH_of_hausdorffMeasure_ne_zero (d := (simDim M ρ).toNNReal) ?_
  rw [Real.coe_toNNReal _ hD.le]
  intro h0
  have h2 := h1 s
  rw [h0, Measure.smul_apply, smul_eq_mul, nonpos_iff_eq_zero, mul_eq_zero] at h2
  exact h2.elim (fun h3 => ENNReal.ofReal_ne_top (ENNReal.inv_eq_zero.1 h3)) hs

/-- The set of coded points has at most the similarity dimension. -/
theorem Separated.dimH_range_le :
    dimH (Set.range (pt (fun _ : Fin M => ρ) t)) ≤ ENNReal.ofReal (simDim M ρ) := by
  have hD := h.simDim_pos
  have hρ := h.ratio_pos
  have hM : 0 < M := by have := h.two_le; omega
  let T : ∀ n : ℕ, (Fin n → Fin M) → Set ℝ := fun n w =>
    pt (fun _ => ρ) t '' {ω | ∀ i : Fin n, ω i = w i}
  have hdiam : ∀ n w, Metric.ediam (T n w) ≤ ENNReal.ofReal (ρ ^ n) := by
    intro n w
    refine Metric.ediam_le ?_
    rintro _ ⟨ω, hω, rfl⟩ _ ⟨ω', hω', rfl⟩
    rw [edist_dist, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : trans (fun _ => ρ) t ω n = trans (fun _ => ρ) t ω' n :=
      trans_congr _ _ fun i hi => (hω ⟨i, hi⟩).trans (hω' ⟨i, hi⟩).symm
    rw [h.pt_split ω n, h.pt_split ω' n, h1, add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
      abs_of_pos (by positivity)]
    refine mul_le_of_le_one_right (by positivity) ?_
    have h2 := h.pt_mem fun i => ω (n + i)
    have h3 := h.pt_mem fun i => ω' (n + i)
    have h4 := h.gap_pos
    exact abs_sub_le_iff.2 ⟨by linarith [h2.2, h3.1], by linarith [h3.2, h2.1]⟩
  have h0 : Tendsto (fun n : ℕ => ENNReal.ofReal (ρ ^ n)) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le h.ratio_lt)
    simpa using this
  have h1 := Measure.hausdorffMeasure_le_liminf_sum (simDim M ρ)
    (Set.range (pt (fun _ : Fin M => ρ) t)) (l := atTop) (fun n : ℕ => ENNReal.ofReal (ρ ^ n))
    h0 T
    (Eventually.of_forall hdiam) (Eventually.of_forall fun n => by
      rintro _ ⟨ω, rfl⟩
      exact Set.mem_iUnion.2 ⟨fun i => ω i, ω, fun _ => rfl, rfl⟩)
  have h2 : ∀ n, ∑ w, Metric.ediam (T n w) ^ simDim M ρ ≤ 1 := by
    intro n
    calc _ ≤ ∑ _w : Fin n → Fin M, ENNReal.ofReal (((M : ℝ)⁻¹) ^ n) := by
          refine sum_le_sum fun w _ => ?_
          refine (ENNReal.rpow_le_rpow (hdiam n w) hD.le).trans (le_of_eq ?_)
          rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← h.ratio_rpow, ← Real.rpow_natCast,
            ← Real.rpow_natCast, ← Real.rpow_mul hρ.le, ← Real.rpow_mul hρ.le, mul_comm]
      _ = 1 := by
          rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
            nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          have : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
          rw [Nat.cast_pow, ← mul_pow, mul_inv_cancel₀ this, one_pow, ENNReal.ofReal_one]
  have h3 := h1.trans ((liminf_le_liminf (Eventually.of_forall h2)).trans
    (liminf_const (1 : ℝ≥0∞)).le)
  refine dimH_le_of_hausdorffMeasure_ne_top (d := (simDim M ρ).toNNReal) ?_
  rw [Real.coe_toNNReal _ hD.le]
  exact ne_top_of_le_ne_top ENNReal.one_ne_top h3

lemma Separated.support_eq : (homLaw M ρ t).support = Set.range (pt (fun _ : Fin M => ρ) t) := by
  have hP := h.isSelfSimilar.prob
  have hcpt : IsCompact (Set.range (pt (fun _ : Fin M => ρ) t)) := by
    refine isCompact_range ?_
    refine continuous_iff_continuousAt.2 fun ω => Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε h.ratio_lt
    have h1 : {ω' : Code M | ∀ i < n, ω' i = ω i} ∈ 𝓝 ω := by
      have h2 : {ω' : Code M | ∀ i < n, ω' i = ω i}
          = Set.pi (Finset.range n : Set ℕ) fun i => {ω i} := by ext ω'; simp [Set.mem_pi]
      rw [h2]
      exact set_pi_mem_nhds (Finset.range n).finite_toSet fun i _ =>
        (isOpen_discrete _).mem_nhds rfl
    filter_upwards [h1] with ω' hω'
    refine lt_of_le_of_lt ?_ hn
    have hρ := h.ratio_pos
    rw [Real.dist_eq, h.pt_split ω n, h.pt_split ω' n, trans_congr _ _ hω',
      add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
    refine mul_le_of_le_one_right (by positivity) ?_
    have h2 := h.pt_mem fun i => ω (n + i)
    have h3 := h.pt_mem fun i => ω' (n + i)
    have h4 := h.gap_pos
    exact abs_sub_le_iff.2 ⟨by linarith [h2.1, h3.2], by linarith [h3.1, h2.2]⟩
  refine Set.Subset.antisymm (fun x hx => ?_) ?_
  · by_contra hn
    refine Measure.notMem_support_iff_exists.2
      ⟨_, hcpt.isClosed.isOpen_compl.mem_nhds hn, ?_⟩ hx
    rw [homLaw, Measure.map_apply (measurable_pt _ t) hcpt.isClosed.measurableSet.compl]
    convert measure_empty (μ := codeLaw fun _ : Fin M => (M : ℝ)⁻¹) using 2
    ext ω; simp
  · rintro _ ⟨ω, rfl⟩
    exact h.isSelfSimilar.pt_mem_support ω

/-- The dimension of the law and of its support. -/
theorem Separated.dim_eq : lawDim (homLaw M ρ t) = ENNReal.ofReal (simDim M ρ) ∧
    dimH (homLaw M ρ t).support = ENNReal.ofReal (simDim M ρ) := by
  have hP := h.isSelfSimilar.prob
  have hfull : ∀ s, homLaw M ρ t sᶜ = 0 → homLaw M ρ t s ≠ 0 := by
    intro s hs h0
    have h1 := measure_union_le (μ := homLaw M ρ t) s sᶜ
    rw [Set.union_compl_self, measure_univ, h0, hs, add_zero] at h1
    exact absurd h1 (by simp)
  have hsupp : homLaw M ρ t (homLaw M ρ t).supportᶜ = 0 := Measure.measure_compl_support
  have h1 : dimH (homLaw M ρ t).support ≤ ENNReal.ofReal (simDim M ρ) := by
    rw [h.support_eq]; exact h.dimH_range_le
  have h2 := h.le_dimH (hfull _ hsupp)
  refine ⟨le_antisymm ((iInf₂_le (f := fun s (_ : homLaw M ρ t sᶜ = 0) => dimH s) _ hsupp).trans h1) (le_iInf₂ fun s hs => h.le_dimH (hfull s hs)),
    le_antisymm h1 h2⟩

/-- The images of the support are pairwise disjoint. -/
theorem Separated.disjoint_images : Pairwise fun i j =>
    Disjoint ((fun u => ρ * u + t i) '' (homLaw M ρ t).support)
      ((fun u => ρ * u + t j) '' (homLaw M ρ t).support) := by
  intro i j hij
  rw [h.support_eq, Set.disjoint_left]
  rintro x ⟨_, ⟨ω, rfl⟩, rfl⟩ ⟨_, ⟨ω', rfl⟩, h1⟩
  have h2 := h.pt_mem ω
  have h3 := h.pt_mem ω'
  have h4 := h.gap i j hij
  have h5 := h.ratio_pos
  have h6 := h.gap_pos
  simp only at h1
  have h7 : t i - t j = ρ * (pt (fun _ => ρ) t ω' - pt (fun _ => ρ) t ω) := by linarith
  have h8 : |pt (fun _ => ρ) t ω' - pt (fun _ => ρ) t ω| ≤ 1 - δ :=
    abs_sub_le_iff.2 ⟨by linarith [h2.1, h3.2], by linarith [h3.1, h2.2]⟩
  rw [h7, abs_mul, abs_of_pos h5] at h4
  nlinarith

end

end PisotRajchmanNormality
