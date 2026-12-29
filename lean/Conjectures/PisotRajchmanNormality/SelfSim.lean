import Conjectures.PisotRajchmanNormality.Code
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Self-similar probabilities on the line and their coding

A self-similar probability is the law of the coded point `∑_i r_{ω 0} ⋯ r_{ω (i-1)} t_{ω i}`.
No separation or orientation condition is imposed.
-/

open MeasureTheory Filter Topology Finset Set
open scoped ENNReal

namespace PisotRajchmanNormality

variable {m : ℕ}

/-- `μ` is a probability with `μ = ∑_j p_j (S_j)_* μ`, `S_j u = r_j u + t_j`, `0 < |r_j| < 1`,
`p_j > 0`, `∑ p_j = 1`. -/
structure IsSelfSimilar (μ : Measure ℝ) (p r t : Fin m → ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  weights : Weights p
  ratio_ne : ∀ j, r j ≠ 0
  ratio_lt : ∀ j, |r j| < 1
  invariant : μ = ∑ j, ENNReal.ofReal (p j) • μ.map fun u => r j * u + t j

/-- The slope of the composition of the first `n` maps. -/
noncomputable def scale (r : Fin m → ℝ) (ω : Code m) (n : ℕ) : ℝ := ∏ i ∈ range n, r (ω i)

/-- The translation part of the composition of the first `n` maps. -/
noncomputable def trans (r t : Fin m → ℝ) (ω : Code m) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, scale r ω i * t (ω i)

/-- The coded point. -/
noncomputable def pt (r t : Fin m → ℝ) (ω : Code m) : ℝ := ∑' i, scale r ω i * t (ω i)

/-- A contracting family of slopes. -/
def Contracting (r : Fin m → ℝ) : Prop := ∀ j, |r j| < 1

lemma Contracting.bound {r : Fin m → ℝ} (h : Contracting r) :
    ∃ c, 0 < c ∧ c < 1 ∧ ∀ j, |r j| ≤ c := by
  rcases (univ : Finset (Fin m)).eq_empty_or_nonempty with he | he
  · exact ⟨1 / 2, by norm_num, by norm_num, fun j => absurd (Finset.mem_univ j) (by simp [he])⟩
  · obtain ⟨j, _, hj⟩ := exists_max_image univ (fun j => |r j|) he
    exact ⟨max (1 / 2) |r j|, by positivity, max_lt (by norm_num) (h j),
      fun i => (hj i (Finset.mem_univ i)).trans (le_max_right _ _)⟩

lemma scale_congr (r : Fin m → ℝ) {ω ω' : Code m} {n : ℕ} (h : ∀ i < n, ω i = ω' i) :
    scale r ω n = scale r ω' n :=
  prod_congr rfl fun i hi => by rw [h i (Finset.mem_range.1 hi)]

lemma trans_congr (r t : Fin m → ℝ) {ω ω' : Code m} {n : ℕ} (h : ∀ i < n, ω i = ω' i) :
    trans r t ω n = trans r t ω' n :=
  sum_congr rfl fun i hi => by
    have hi := Finset.mem_range.1 hi
    rw [h i hi, scale_congr r fun k hk => h k (hk.trans hi)]

lemma scale_splice_add (r : Fin m → ℝ) (ω ω' : Code m) (n i : ℕ) :
    scale r (splice ω n ω') (n + i) = scale r ω n * scale r ω' i := by
  unfold scale
  rw [prod_range_add]
  congr 1
  · exact prod_congr rfl fun k hk => by rw [splice_lt (Finset.mem_range.1 hk)]
  · exact prod_congr rfl fun k _ => by rw [splice_add]

@[fun_prop]
lemma measurable_scale (r : Fin m → ℝ) (n : ℕ) : Measurable fun ω => scale r ω n := by
  unfold scale
  exact Finset.measurable_prod _ fun i _ => (measurable_of_finite r).comp (measurable_pi_apply i)

@[fun_prop]
lemma measurable_trans (r t : Fin m → ℝ) (n : ℕ) : Measurable fun ω => trans r t ω n := by
  unfold trans
  exact Finset.measurable_sum _ fun i _ =>
    (measurable_scale r i).mul ((measurable_of_finite t).comp (measurable_pi_apply i))

lemma measurable_pt (r t : Fin m → ℝ) : Measurable (pt r t) := by
  unfold pt
  exact Measurable.tsum fun i =>
    (measurable_scale r i).mul ((measurable_of_finite t).comp (measurable_pi_apply i))

section

variable {r : Fin m → ℝ} (hr : Contracting r) (t : Fin m → ℝ)
include hr

lemma exists_code_bounds : ∃ c D : ℝ, 0 < c ∧ c < 1 ∧ 0 ≤ D ∧ (∀ ω n, |scale r ω n| ≤ c ^ n) ∧
    (∀ ω, Summable fun i => scale r ω i * t (ω i)) ∧ ∀ ω, |pt r t ω| ≤ D := by
  obtain ⟨c, hc0, hc1, hc⟩ := hr.bound
  have h1 : ∀ ω n, |scale r ω n| ≤ c ^ n := by
    intro ω n
    rw [scale, abs_prod]
    exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => hc _).trans (by simp)
  set T := ∑ j, |t j|
  have h2 : ∀ ω i, ‖scale r ω i * t (ω i)‖ ≤ c ^ i * T := by
    intro ω i
    rw [norm_mul]
    exact mul_le_mul (h1 ω i) (single_le_sum (f := fun j => |t j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ (ω i))) (norm_nonneg _) (by positivity)
  have hs : Summable fun i => c ^ i * T := (summable_geometric_of_lt_one hc0.le hc1).mul_right T
  exact ⟨c, ∑' i, c ^ i * T, hc0, hc1, tsum_nonneg fun i => by positivity, h1,
    fun ω => Summable.of_norm_bounded hs (h2 ω), fun ω => tsum_of_norm_bounded hs.hasSum (h2 ω)⟩

lemma pt_splice (ω ω' : Code m) (n : ℕ) :
    pt r t (splice ω n ω') = trans r t ω n + scale r ω n * pt r t ω' := by
  obtain ⟨c, D, -, -, -, -, hs, -⟩ := exists_code_bounds hr t
  unfold pt
  rw [← (hs (splice ω n ω')).sum_add_tsum_nat_add n, ← tsum_mul_left]
  congr 1
  · exact trans_congr r t fun i hi => splice_lt hi
  · refine tsum_congr fun i => ?_
    rw [add_comm i n, scale_splice_add, splice_add, mul_assoc]

/-- The coded point in terms of its first `n` letters and its tail. -/
lemma pt_eq (ω : Code m) (n : ℕ) :
    pt r t ω = trans r t ω n + scale r ω n * pt r t fun i => ω (n + i) := by
  rw [← pt_splice hr t]
  congr 1; ext i
  unfold splice
  split_ifs with h
  · rfl
  · congr 2; omega

end

lemma codeLaw_cylinder_pos {p : Fin m → ℝ} (hp : Weights p) (ω : Code m) (n : ℕ) :
    0 < codeLaw p {ω' | ∀ i < n, ω' i = ω i} := by
  have := hp.isProbabilityMeasure
  have h1 : {ω' : Code m | ∀ i < n, ω' i = ω i} = Set.pi (Finset.range n : Set ℕ) fun i => {ω i} := by
    ext ω'; simp [Set.mem_pi]
  rw [h1, codeLaw, Measure.infinitePi_pi _ fun i _ => measurableSet_singleton _]
  refine pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => ne_of_gt ?_)
  have h2 : ENNReal.ofReal (p (ω i)) * Measure.dirac (ω i) {ω i} ≤ letterLaw p {ω i} := by
    rw [letterLaw, Measure.finsetSum_apply]
    exact single_le_sum (f := fun j => (ENNReal.ofReal (p j) • Measure.dirac j) {ω i})
      (fun _ _ => bot_le) (Finset.mem_univ (ω i))
  refine lt_of_lt_of_le ?_ h2
  simpa using hp.pos (ω i)

section

variable {μ : Measure ℝ} {p r t : Fin m → ℝ}

lemma IsSelfSimilar.contracting (h : IsSelfSimilar μ p r t) : Contracting r := h.ratio_lt

lemma IsSelfSimilar.integral_eq (h : IsSelfSimilar μ p r t) {f : ℝ → ℝ} (hf : Continuous f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    ∫ u, f u ∂μ = ∑ j, p j * ∫ u, f (r j * u + t j) ∂μ := by
  have := h.prob
  have hm : ∀ j, Measurable fun u : ℝ => r j * u + t j := fun j => by fun_prop
  conv_lhs => rw [h.invariant]
  rw [integral_finsetSum_measure]
  · refine sum_congr rfl fun j _ => ?_
    rw [integral_smul_measure, integral_map (hm j).aemeasurable hf.aestronglyMeasurable,
      ENNReal.toReal_ofReal (h.weights.pos j).le, smul_eq_mul]
  · intro j _
    have := Measure.isProbabilityMeasure_map_iff (μ := μ) (hm j).aemeasurable |>.2 h.prob
    exact (Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)).smul_measure
      ENNReal.ofReal_ne_top

lemma IsSelfSimilar.integral_iterate (h : IsSelfSimilar μ p r t) {f : ℝ → ℝ} (hf : Continuous f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) (n : ℕ) :
    ∫ u, f u ∂μ = ∫ ω, ∫ u, f (trans r t ω n + scale r ω n * u) ∂μ ∂(codeLaw p) := by
  have h1 := h.prob
  have h2 := h.weights.isProbabilityMeasure_code
  have h3 := h.weights.isProbabilityMeasure
  induction n with
  | zero => simp [trans, scale]
  | succ n ih =>
    set G : Code m → ℝ := fun ω => ∫ u, f (trans r t ω (n + 1) + scale r ω (n + 1) * u) ∂μ
    have hjm : ∀ k, Measurable fun z : Code m × ℝ => f (trans r t z.1 k + scale r z.1 k * z.2) :=
      fun k => hf.measurable.comp (((measurable_trans r t k).comp measurable_fst).add
        (((measurable_scale r k).comp measurable_fst).mul measurable_snd))
    have hGm : StronglyMeasurable G := (hjm (n + 1)).stronglyMeasurable.integral_prod_right'
    have hGb : ∀ ω, ‖G ω‖ ≤ C := fun ω =>
      (norm_integral_le_of_norm_le_const (ae_of_all _ fun u => hC _)).trans (by simp)
    rw [ih]
    conv_rhs => rw [← map_splice h.weights n]
    rw [integral_map (measurable_splice n).aemeasurable hGm.aestronglyMeasurable, integral_prod]
    · refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only
      rw [h.integral_eq (f := fun u => f (trans r t ω n + scale r ω n * u)) (by fun_prop)
        fun x => hC _]
      have e1 : ∀ ω', G (splice ω n ω')
          = ∫ u, f (trans r t ω n + scale r ω n * (r (ω' 0) * u + t (ω' 0))) ∂μ := by
        intro ω'
        have e2 : trans r t (splice ω n ω') (n + 1)
            = trans r t ω n + scale r ω n * t (ω' 0) := by
          rw [trans, sum_range_succ]
          congr 1
          · exact trans_congr r t fun i hi => splice_lt hi
          · have := splice_add ω ω' n 0
            rw [add_zero] at this
            rw [this, scale_congr r fun i hi => splice_lt hi]
        have e3 : scale r (splice ω n ω') (n + 1) = scale r ω n * r (ω' 0) := by
          rw [scale_splice_add]; simp [scale]
        simp only [G, e2, e3]
        congr 1; ext u; congr 1; ring
      simp only [e1]
      have e4 := integral_map (μ := codeLaw p) (φ := fun ω' : Code m => ω' 0)
        (measurable_pi_apply 0).aemeasurable (f := fun j => ∫ u, f (trans r t ω n
          + scale r ω n * (r j * u + t j)) ∂μ) (measurable_of_finite _).aestronglyMeasurable
      rw [← e4, codeLaw, (measurePreserving_eval_infinitePi (fun _ => letterLaw p) 0).map_eq,
        integral_letterLaw h.weights]
      rfl
    · exact Integrable.of_bound (hGm.measurable.comp (measurable_splice n)).aestronglyMeasurable C
        (ae_of_all _ fun z => hGb _)

/-- A self-similar probability is the law of the coded point. -/
theorem IsSelfSimilar.map_pt (h : IsSelfSimilar μ p r t) : (codeLaw p).map (pt r t) = μ := by
  have h1 := h.prob
  have h2 := h.weights.isProbabilityMeasure_code
  obtain ⟨c, D, hc0, hc1, hD, hsc, hs, hpt⟩ := exists_code_bounds h.contracting t
  have : IsProbabilityMeasure ((codeLaw p).map (pt r t)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pt r t).aemeasurable).2 h2
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  have hC : ∀ x, |f x| ≤ ‖f‖ := fun x => f.norm_coe_le_norm x
  rw [integral_map (measurable_pt r t).aemeasurable f.continuous.aestronglyMeasurable]
  have hjm : ∀ n, Measurable fun z : Code m × ℝ => f (trans r t z.1 n + scale r z.1 n * z.2) :=
    fun k => f.continuous.measurable.comp (((measurable_trans r t k).comp measurable_fst).add
      (((measurable_scale r k).comp measurable_fst).mul measurable_snd))
  have key : Tendsto (fun n => ∫ ω, ∫ u, f (trans r t ω n + scale r ω n * u) ∂μ ∂(codeLaw p))
      atTop (𝓝 (∫ ω, ∫ _, f (pt r t ω) ∂μ ∂(codeLaw p))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      (fun n => (hjm n).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun ω =>
        (norm_integral_le_of_norm_le_const (ae_of_all _ fun u => hC _)).trans (by simp))
      (ae_of_all _ fun ω => ?_)
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      (fun n => (f.continuous.comp (by fun_prop)).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun u => hC _) (ae_of_all _ fun u => ?_)
    refine (f.continuous.tendsto _).comp ?_
    have h3 : Tendsto (fun n => trans r t ω n) atTop (𝓝 (pt r t ω)) := (hs ω).hasSum.tendsto_sum_nat
    have h4 : Tendsto (fun n => scale r ω n) atTop (𝓝 0) :=
      squeeze_zero_norm (hsc ω) (tendsto_pow_atTop_nhds_zero_of_lt_one hc0.le hc1)
    simpa using h3.add (h4.mul_const u)
  simp only [← h.integral_iterate f.continuous hC] at key
  have := tendsto_nhds_unique tendsto_const_nhds key
  rw [this]; simp

/-- Every coded point lies in the support. -/
lemma IsSelfSimilar.pt_mem_support (h : IsSelfSimilar μ p r t) (ω : Code m) :
    pt r t ω ∈ μ.support := by
  obtain ⟨c, D, hc0, hc1, hD, hsc, hs, hpt⟩ := exists_code_bounds h.contracting t
  by_contra hn
  obtain ⟨U, hU, h0⟩ := Measure.notMem_support_iff_exists.1 hn
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  have h1 : Tendsto (fun n : ℕ => c ^ n * (2 * D)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0.le hc1).mul_const (2 * D)
  obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds hε)).exists
  have h2 : {ω' : Code m | ∀ i < n, ω' i = ω i} ⊆ pt r t ⁻¹' (Metric.ball (pt r t ω) ε) := by
    intro ω' hω'
    change dist (pt r t ω') (pt r t ω) < ε
    rw [Real.dist_eq, pt_eq h.contracting t ω' n, pt_eq h.contracting t ω n,
      trans_congr r t hω', scale_congr r hω', add_sub_add_left_eq_sub, ← mul_sub, abs_mul]
    refine lt_of_le_of_lt (mul_le_mul (hsc ω n) ?_ (abs_nonneg _) (by positivity)) hn
    refine (abs_sub _ _).trans ?_
    linarith [hpt fun i => ω' (n + i), hpt fun i => ω (n + i)]
  have h3 := (codeLaw_cylinder_pos h.weights ω n).trans_le (measure_mono h2)
  rw [← Measure.map_apply (measurable_pt r t) Metric.isOpen_ball.measurableSet, h.map_pt] at h3
  exact absurd (measure_mono_null hεU h0) h3.ne'

/-- The support of a self-similar probability is compact. -/
lemma IsSelfSimilar.isCompact_support (h : IsSelfSimilar μ p r t) : IsCompact μ.support := by
  obtain ⟨c, D, hc0, hc1, hD, hsc, hs, hpt⟩ := exists_code_bounds h.contracting t
  refine (isCompact_Icc (a := -D) (b := D)).of_isClosed_subset Measure.isClosed_support ?_
  intro x hx
  by_contra hn
  refine (Measure.notMem_support_iff_exists.2 ⟨_, isClosed_Icc.isOpen_compl.mem_nhds hn, ?_⟩) hx
  rw [← h.map_pt, Measure.map_apply (measurable_pt r t) measurableSet_Icc.compl]
  convert measure_empty (μ := codeLaw p)
  ext ω
  simpa using abs_le.1 (hpt ω)

end

/-! ### Stopping at a level -/

/-- Partial sums of the letter lengths. -/
noncomputable def len (l : Fin m → ℝ) (ω : Code m) (n : ℕ) : ℝ := ∑ i ∈ range n, l (ω i)

/-- The first time at which the partial sums reach the level `s`. -/
noncomputable def hit (l : Fin m → ℝ) (s : ℝ) (ω : Code m) : ℕ := sInf {n | s ≤ len l ω n}

/-- The overshoot at the level `s`. -/
noncomputable def over (l : Fin m → ℝ) (s : ℝ) (ω : Code m) : ℝ := len l ω (hit l s ω) - s

lemma len_succ (l : Fin m → ℝ) (ω : Code m) (n : ℕ) :
    len l ω (n + 1) = len l ω n + l (ω n) := sum_range_succ _ _

lemma len_congr (l : Fin m → ℝ) {ω ω' : Code m} {n : ℕ} (h : ∀ i < n, ω i = ω' i) :
    len l ω n = len l ω' n :=
  sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.1 hi)]

section

variable {l : Fin m → ℝ} (hl : ∀ j, 0 < l j)
include hl

lemma len_strictMono (ω : Code m) : StrictMono (len l ω) :=
  strictMono_nat_of_lt_succ fun n => by rw [len_succ]; linarith [hl (ω n)]

lemma exists_len_bounds : ∃ a A : ℝ, 0 < a ∧ (∀ j, a ≤ l j) ∧ (∀ j, l j ≤ A) ∧ 0 ≤ A := by
  rcases (univ : Finset (Fin m)).eq_empty_or_nonempty with he | he
  · exact ⟨1, 0, one_pos, fun j => absurd (Finset.mem_univ j) (by simp [he]),
      fun j => absurd (Finset.mem_univ j) (by simp [he]), le_rfl⟩
  · obtain ⟨j, _, hj⟩ := exists_min_image univ l he
    exact ⟨l j, ∑ i, l i, hl j, fun i => hj i (Finset.mem_univ i),
      fun i => single_le_sum (f := l) (fun k _ => (hl k).le) (Finset.mem_univ i),
      sum_nonneg fun k _ => (hl k).le⟩

lemma hit_nonempty (s : ℝ) (ω : Code m) : {n | s ≤ len l ω n}.Nonempty := by
  obtain ⟨a, A, ha, h1, -, -⟩ := exists_len_bounds hl
  obtain ⟨n, hn⟩ := exists_nat_ge (s / a)
  refine ⟨n, ?_⟩
  have : (n : ℝ) * a ≤ len l ω n := by
    rw [len]
    calc _ = ∑ _i ∈ range n, a := by simp
      _ ≤ _ := sum_le_sum fun i _ => h1 _
  exact ((div_le_iff₀ ha).1 hn).trans this

lemma le_len_hit (s : ℝ) (ω : Code m) : s ≤ len l ω (hit l s ω) := Nat.sInf_mem (hit_nonempty hl s ω)

omit hl in
lemma len_lt_of_lt_hit {s : ℝ} {ω : Code m} {n : ℕ} (h : n < hit l s ω) : len l ω n < s :=
  not_le.1 fun hh => absurd (Nat.sInf_le hh) (not_le.2 h)

lemma stopping_hit (s : ℝ) : Stopping (hit l s) := by
  intro ω ω' h
  refine le_antisymm (Nat.sInf_le ?_) ?_
  · change s ≤ len l ω' (hit l s ω)
    rw [← len_congr l h]; exact le_len_hit hl s ω
  · by_contra hn
    push Not at hn
    have h1 := len_lt_of_lt_hit hn
    rw [len_congr l fun i hi => h i (hi.trans hn)] at h1
    exact absurd (le_len_hit hl s ω') (not_le.2 h1)

lemma hit_mono {s s' : ℝ} (h : s ≤ s') (ω : Code m) : hit l s ω ≤ hit l s' ω :=
  Nat.sInf_le (h.trans (le_len_hit hl s' ω))

lemma over_nonneg (s : ℝ) (ω : Code m) : 0 ≤ over l s ω := sub_nonneg.2 (le_len_hit hl s ω)

omit hl in
lemma over_le {s : ℝ} (hs : 0 ≤ s) {A : ℝ} (hA0 : 0 ≤ A) (hA : ∀ j, l j ≤ A) (ω : Code m) :
    over l s ω ≤ A := by
  unfold over
  rcases Nat.eq_zero_or_pos (hit l s ω) with h | h
  · rw [h]; simp only [len, range_zero, sum_empty]; linarith
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' h
    have h1 : len l ω n < s := len_lt_of_lt_hit (by omega)
    rw [hn, len_succ]
    linarith [hA (ω n)]

end

end PisotRajchmanNormality
