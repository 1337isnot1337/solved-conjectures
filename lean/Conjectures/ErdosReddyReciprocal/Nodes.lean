import Conjectures.ErdosReddyReciprocal.Homogeneous
import Conjectures.ErdosReddyReciprocal.Mixture
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.CDF
import Mathlib.Topology.UniformSpace.Dini

/-!
# Products at quantiles of the arcsine mixture

The nodes `y 0 < … < y d` are quantiles of `mix ρ` at the levels `j / d`. Every cell between
consecutive nodes has mass `1 / d`, so monotonicity of the logarithm compares the sums over the
nodes with `d * pot ρ x`. The lower bound for the products of differences of nodes has no error
term. The upper bound, uniform on compact sets, uses a truncated logarithm and Dini's theorem.
-/

namespace ErdosReddyReciprocal

open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology

/-- `y 0, …, y d` are quantiles of `mix ρ` at the levels `0, 1 / d, …, 1`. -/
structure IsNodes (ρ : ℝ) (d : ℕ) (y : ℕ → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ y i
  le : ∀ i, y i ≤ edge ρ
  lt : ∀ i j, i < j → j ≤ d → y i < y j
  cell : ∀ i < d, (mix ρ).real (Ioc (y i) (y (i + 1))) = 1 / d
  first : cdf (mix ρ) (y 0) = 0
  last : cdf (mix ρ) (y d) = 1

variable {ρ : ℝ}

lemma continuous_cdf_mix (hρ : 0 < ρ) : Continuous (cdf (mix ρ)) := by
  have := isProbabilityMeasure_mix hρ
  have := nullSingleton_mix hρ
  refine continuous_iff_continuousAt.2 fun x => ?_
  rw [(monotone_cdf (mix ρ)).continuousAt_iff_leftLim_eq_rightLim, StieltjesFunction.rightLim_eq]
  have h := StieltjesFunction.measure_singleton (cdf (mix ρ)) x
  rw [measure_cdf, measure_singleton] at h
  have h1 := ENNReal.ofReal_eq_zero.1 h.symm
  exact le_antisymm ((monotone_cdf (mix ρ)).leftLim_le le_rfl) (by linarith)

lemma cdf_mix_zero (hρ : 0 < ρ) : cdf (mix ρ) 0 = 0 := by
  have := isProbabilityMeasure_mix hρ
  have := nullSingleton_mix hρ
  have h1 : ∀ᵐ y ∂mix ρ, y ∉ Iic 0 := by
    have h0 : ∀ᵐ y ∂mix ρ, y ∉ ({0} : Set ℝ) :=
      measure_eq_zero_iff_ae_notMem.1 (measure_singleton 0)
    filter_upwards [ae_mix hρ, h0] with y hy hy0 h
    exact hy0 (le_antisymm h hy.1)
  rw [cdf_eq_real, measureReal_def, measure_eq_zero_iff_ae_notMem.2 h1, ENNReal.toReal_zero]

lemma cdf_mix_edge (hρ : 0 < ρ) : cdf (mix ρ) (edge ρ) = 1 := by
  have := isProbabilityMeasure_mix hρ
  have h1 : ∀ᵐ y ∂mix ρ, y ∈ Iic (edge ρ) := (ae_mix hρ).mono fun y hy => hy.2
  rw [cdf_eq_real, measureReal_def, (mem_ae_iff_prob_eq_one measurableSet_Iic).1 h1,
    ENNReal.toReal_one]

lemma exists_quantile (hρ : 0 < ρ) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    ∃ x ∈ Icc 0 (edge ρ), cdf (mix ρ) x = v := by
  have := intermediate_value_Icc (edge_pos hρ).le (continuous_cdf_mix hρ).continuousOn
  rw [cdf_mix_zero hρ, cdf_mix_edge hρ] at this
  exact this hv

lemma exists_nodes (hρ : 0 < ρ) {d : ℕ} (hd : 0 < d) : ∃ y, IsNodes ρ d y := by
  have hprob := isProbabilityMeasure_mix hρ
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hq : ∀ i : ℕ, min ((i : ℝ) / d) 1 ∈ Icc (0 : ℝ) 1 := fun i =>
    ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩
  choose y hy hyc using fun i => exists_quantile hρ (hq i)
  have hval : ∀ i ≤ d, cdf (mix ρ) (y i) = i / d := fun i hi => by
    rw [hyc, min_eq_left ((div_le_one hd').2 (Nat.cast_le.2 hi))]
  have hlt : ∀ i j, i < j → j ≤ d → y i < y j := fun i j hij hj => by
    refine (monotone_cdf (mix ρ)).reflect_lt ?_
    rw [hval i (hij.le.trans hj), hval j hj]
    exact div_lt_div_of_pos_right (Nat.cast_lt.2 hij) hd'
  refine ⟨y, fun i => (hy i).1, fun i => (hy i).2, hlt, fun i hi => ?_, ?_, ?_⟩
  · have h := StieltjesFunction.measure_Ioc (cdf (mix ρ)) (y i) (y (i + 1))
    rw [measure_cdf, hval i hi.le, hval (i + 1) hi] at h
    rw [measureReal_def, h, ← sub_div, ENNReal.toReal_ofReal (by push_cast; simp)]
    push_cast; ring
  · rw [hval 0 (Nat.zero_le d)]; simp
  · rw [hval d le_rfl, div_self hd'.ne']

/-- A positive lower bound for the largest node. -/
lemma exists_last_lower (hρ : 0 < ρ) :
    ∃ c, 0 < c ∧ ∀ d y, IsNodes ρ d y → c ≤ y d := by
  obtain ⟨c, hc, hc'⟩ := exists_quantile hρ (v := 1 / 2) ⟨by norm_num, by norm_num⟩
  refine ⟨c, hc.1.lt_of_ne ?_, fun d y hy => ?_⟩
  · rintro rfl; rw [cdf_mix_zero hρ] at hc'; norm_num at hc'
  · refine ((monotone_cdf (mix ρ)).reflect_lt ?_).le
    rw [hc', hy.last]; norm_num

namespace IsNodes

variable {d : ℕ} {y : ℕ → ℝ}

lemma le_succ (h : IsNodes ρ d y) {i : ℕ} (hi : i < d) : y i ≤ y (i + 1) :=
  (h.lt i (i + 1) (Nat.lt_succ_self i) hi).le

/-- The integral against the mixture is the sum over the cells. -/
lemma integral_eq (hρ : 0 < ρ) (h : IsNodes ρ d y) {f : ℝ → ℝ} (hf : Integrable f (mix ρ)) :
    ∫ t, f t ∂mix ρ = ∑ i ∈ Finset.range d, ∫ t in Ioc (y i) (y (i + 1)), f t ∂mix ρ := by
  have hprob := isProbabilityMeasure_mix hρ
  have h1 := intervalIntegral.sum_integral_adjacent_intervals (μ := mix ρ) (f := f) (a := y)
    (n := d) fun k _ => hf.intervalIntegrable
  have h2 : y 0 ≤ y d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · rw [h0]
    · exact (h.lt 0 d h0 le_rfl).le
  rw [intervalIntegral.integral_of_le h2] at h1
  rw [Finset.sum_congr rfl fun i hi => (intervalIntegral.integral_of_le
    (h.le_succ (Finset.mem_range.1 hi))).symm, h1]
  have h3 : ∀ᵐ t ∂mix ρ, t ∈ Ioc (y 0) (y d) := by
    have := StieltjesFunction.measure_Ioc (cdf (mix ρ)) (y 0) (y d)
    rw [measure_cdf, h.first, h.last, sub_zero, ENNReal.ofReal_one] at this
    exact (prob_compl_eq_zero_iff measurableSet_Ioc).2 this
  rw [Measure.restrict_eq_self_of_ae_mem h3]

lemma cell_le (hρ : 0 < ρ) (h : IsNodes ρ d y) {i : ℕ} (hi : i < d) {f : ℝ → ℝ} {c : ℝ}
    (hf : Integrable f (mix ρ)) (hc : ∀ t ∈ Ioo (y i) (y (i + 1)), f t ≤ c) :
    d * ∫ t in Ioc (y i) (y (i + 1)), f t ∂mix ρ ≤ c := by
  have hprob := isProbabilityMeasure_mix hρ
  have := nullSingleton_mix hρ
  have h1 : ∫ t in Ioc (y i) (y (i + 1)), f t ∂mix ρ
      ≤ ∫ _ in Ioc (y i) (y (i + 1)), c ∂mix ρ := by
    rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_mono_on hf.integrableOn (integrable_const _).integrableOn
      measurableSet_Ioo hc
  rw [setIntegral_const, h.cell i hi, smul_eq_mul] at h1
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.zero_lt_of_lt hi)
  calc d * ∫ t in Ioc (y i) (y (i + 1)), f t ∂mix ρ ≤ d * (1 / d * c) :=
        mul_le_mul_of_nonneg_left h1 hd.le
    _ = c := by field_simp

/-- The product of the distances from one node to the others. -/
lemma le_prod_erase (hρ : 0 < ρ) (h : IsNodes ρ d y) {k : ℕ} (hk : k ≤ d) :
    exp (d * pot ρ (y k)) ≤ |∏ j ∈ (Finset.range (d + 1)).erase k, (y k - y j)| := by
  obtain ⟨hint, hpot⟩ := mix_potential hρ (h.nonneg k)
  have hne : ∀ j ∈ (Finset.range (d + 1)).erase k, y k - y j ≠ 0 := by
    intro j hj
    obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hj
    rcases h1.lt_or_gt with h3 | h3
    · exact (sub_pos.2 (h.lt j k h3 hk)).ne'
    · exact (sub_neg.2 (h.lt k j h3 (Nat.lt_succ_iff.1 (Finset.mem_range.1 h2)))).ne
  rw [Finset.abs_prod, ← le_log_iff_exp_le (Finset.prod_pos fun j hj => abs_pos.2 (hne j hj)),
    log_prod fun j hj => (abs_pos.2 (hne j hj)).ne', ← hpot, h.integral_eq hρ hint,
    Finset.mul_sum]
  have hset : (Finset.range (d + 1)).erase k = Finset.range k ∪ Finset.Ico (k + 1) (d + 1) := by
    ext j; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range k) (Finset.Ico (k + 1) (d + 1)) := by
    rw [Finset.disjoint_left]; intro j; simp only [Finset.mem_range, Finset.mem_Ico]; omega
  rw [hset, Finset.sum_union hdisj, ← Finset.sum_Ico_add' _ k d 1,
    ← Finset.sum_range_add_sum_Ico _ hk]
  refine add_le_add (Finset.sum_le_sum fun i hi => ?_) (Finset.sum_le_sum fun i hi => ?_)
  · have hik := Finset.mem_range.1 hi
    refine h.cell_le hρ (hik.trans_le hk) hint fun t ht => ?_
    have h1 : y (i + 1) ≤ y k := by
      rcases (Nat.succ_le_of_lt hik).eq_or_lt with h0 | h0
      · exact (congrArg y h0).le
      · exact (h.lt _ _ h0 hk).le
    have h2 : 0 < y k - t := by linarith [ht.2]
    rw [abs_of_pos h2, abs_of_pos (by linarith [ht.1])]
    exact log_le_log h2 (by linarith [ht.1])
  · have hik := Finset.mem_Ico.1 hi
    refine h.cell_le hρ hik.2 hint fun t ht => ?_
    have h1 : y k ≤ y i := by
      rcases hik.1.eq_or_lt with h0 | h0
      · exact (congrArg y h0).le
      · exact (h.lt _ _ h0 hik.2.le).le
    have h2 : 0 < t - y k := by linarith [ht.1]
    rw [abs_sub_comm (y k) t, abs_sub_comm (y k), abs_of_pos h2, abs_of_pos (by linarith [ht.2])]
    exact log_le_log h2 (by linarith [ht.2])

/-- The node product to the right of the support, from below. -/
lemma le_node (hρ : 0 < ρ) (h : IsNodes ρ d y) {x : ℝ} (hx : edge ρ < x) :
    (x - edge ρ) * exp (d * pot ρ x) ≤ node y (d + 1) x := by
  obtain ⟨hint, hpot⟩ := mix_potential hρ ((edge_pos hρ).trans hx).le
  have hpos : ∀ j, 0 < x - y j := fun j => by linarith [h.le j]
  have h1 : exp (d * pot ρ x) ≤ ∏ i ∈ Finset.range d, (x - y i) := by
    rw [← le_log_iff_exp_le (Finset.prod_pos fun j _ => hpos j),
      log_prod fun j _ => (hpos j).ne', ← hpot, h.integral_eq hρ hint, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    refine h.cell_le hρ (Finset.mem_range.1 hi) hint fun t ht => ?_
    have h2 : 0 < x - t := by linarith [ht.2, h.le (i + 1)]
    rw [abs_of_pos h2]
    exact log_le_log h2 (by linarith [ht.1])
  rw [node, Finset.prod_range_succ, mul_comm]
  exact mul_le_mul h1 (by linarith [h.le d]) (by linarith)
    (Finset.prod_nonneg fun j _ => (hpos j).le)

end IsNodes

/-! ### The truncated logarithm -/

/-- The logarithm of the distance, cut off at `η`. -/
noncomputable def cut (η z : ℝ) : ℝ := log (max |z| η)

lemma cut_sub_le {η : ℝ} (hη : 0 < η) (p q : ℝ) : cut η p - cut η q ≤ |p - q| / η := by
  have hp : 0 < max |p| η := lt_max_of_lt_right hη
  have hq : 0 < max |q| η := lt_max_of_lt_right hη
  have h1 : max |p| η ≤ max |q| η + |p - q| := by
    refine max_le ?_ (by linarith [le_max_right |q| η, abs_nonneg (p - q)])
    have := abs_sub_abs_le_abs_sub p q
    linarith [le_max_left |q| η]
  rw [cut, cut, ← log_div hp.ne' hq.ne']
  refine (log_le_sub_one_of_pos (div_pos hp hq)).trans ?_
  rw [div_sub_one hq.ne']
  exact div_le_div₀ (abs_nonneg _) (by linarith) hη (le_max_right _ _)

lemma continuous_cut {η : ℝ} (hη : 0 < η) : Continuous (cut η) :=
  (continuous_abs.max continuous_const).log fun z => (lt_max_of_lt_right (b := |z|) hη).ne'

lemma log_le_cut {η : ℝ} {z : ℝ} (hz : z ≠ 0) : log |z| ≤ cut η z :=
  log_le_log (abs_pos.2 hz) (le_max_left _ _)

lemma abs_cut_le {η : ℝ} (hη1 : η ≤ 1) {z : ℝ} (hz : z ≠ 0) :
    |cut η z| ≤ |log (|z|)| := by
  have hz' := abs_pos.2 hz
  rcases le_total η |z| with h | h
  · rw [cut, max_eq_left h]
  · have h1 := log_le_cut (η := η) hz
    have h2 : cut η z ≤ 0 := by
      rw [cut, max_eq_right h]; exact log_nonpos (hz'.le.trans h) hη1
    rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith

lemma ae_ne (hρ : 0 < ρ) (x : ℝ) : ∀ᵐ y ∂mix ρ, x - y ≠ 0 := by
  have := nullSingleton_mix hρ
  have h0 : ∀ᵐ y ∂mix ρ, y ∉ ({x} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.1 (measure_singleton x)
  filter_upwards [h0] with y hy h
  exact hy (by rw [mem_singleton_iff]; linarith)

lemma integrable_cut (hρ : 0 < ρ) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) {x : ℝ} (hx : 0 ≤ x) :
    Integrable (fun y => cut η (x - y)) (mix ρ) := by
  refine (mix_potential hρ hx).1.mono
    ((continuous_cut hη).comp (continuous_const.sub continuous_id)).aestronglyMeasurable ?_
  filter_upwards [ae_ne hρ x] with y hy
  exact abs_cut_le hη1 hy

/-- The potential with the truncated logarithm. -/
noncomputable def cutPot (ρ : ℝ) (n : ℕ) (x : ℝ) : ℝ := ∫ y, cut (1 / (n + 1)) (x - y) ∂mix ρ

lemma cutoff_pos (n : ℕ) : (0 : ℝ) < 1 / (n + 1) := by positivity

lemma cutoff_le (n : ℕ) : (1 : ℝ) / (n + 1) ≤ 1 := by
  rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Dini's theorem removes the truncation uniformly on bounded sets. -/
lemma cutPot_uniform (hρ : 0 < ρ) (X : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, ∀ x ∈ Icc 0 X, cutPot ρ n x ≤ pot ρ x + ε := by
  have hprob := isProbabilityMeasure_mix hρ
  have h : TendstoUniformlyOn (cutPot ρ) (pot ρ) atTop (Icc 0 X) := by
    refine Antitone.tendstoUniformlyOn_of_forall_tendsto isCompact_Icc (fun n => ?_)
      (fun x hx m n hmn => ?_) ((continuousOn_pot hρ).mono fun x hx => hx.1) fun x hx => ?_
    · have hL : ∀ x ∈ Icc 0 X, ∀ x' ∈ Icc 0 X,
          cutPot ρ n x - cutPot ρ n x' ≤ ((n : ℝ) + 1) * |x - x'| := by
        intro x hx x' hx'
        have i1 := integrable_cut hρ (cutoff_pos n) (cutoff_le n) hx.1
        have i2 := integrable_cut hρ (cutoff_pos n) (cutoff_le n) hx'.1
        rw [cutPot, cutPot, ← integral_sub i1 i2]
        calc _ ≤ ∫ _, ((n : ℝ) + 1) * |x - x'| ∂mix ρ := by
              refine integral_mono (i1.sub i2) (integrable_const _) fun y => ?_
              have := cut_sub_le (cutoff_pos n) (x - y) (x' - y)
              rw [sub_sub_sub_cancel_right] at this
              refine this.trans (le_of_eq ?_)
              field_simp
          _ = _ := by simp
      refine (LipschitzOnWith.of_dist_le_mul (K := (n : NNReal) + 1)
        fun x hx x' hx' => ?_).continuousOn
      rw [dist_eq, dist_eq, abs_le]
      push_cast
      have h1 := hL x hx x' hx'
      have h2 := hL x' hx' x hx
      rw [abs_sub_comm x' x] at h2
      constructor <;> linarith
    · refine integral_mono (integrable_cut hρ (cutoff_pos n) (cutoff_le n) hx.1)
        (integrable_cut hρ (cutoff_pos m) (cutoff_le m) hx.1) fun y => ?_
      refine log_le_log (lt_max_of_lt_right (cutoff_pos n)) (max_le_max le_rfl ?_)
      exact one_div_le_one_div_of_le (by positivity) (by
        have : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
        linarith)
    · obtain ⟨hint, hpot⟩ := mix_potential hρ hx.1
      rw [← hpot]
      refine tendsto_integral_of_dominated_convergence (fun y => |log (|x - y|)|)
        (fun n => ((continuous_cut (cutoff_pos n)).comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable) hint.abs (fun n => ?_) ?_
      · filter_upwards [ae_ne hρ x] with y hy using abs_cut_le (cutoff_le n) hy
      · filter_upwards [ae_ne hρ x] with y hy
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
          (gt_mem_nhds (abs_pos.2 hy))] with n hn
        rw [cut, max_eq_left (le_of_lt hn)]
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.1 h ε hε).exists
  refine ⟨n, fun x hx => ?_⟩
  have := hn x hx
  rw [dist_eq, abs_lt] at this
  linarith

/-- The node product from above, uniformly on a bounded interval. -/
lemma node_le (hρ : 0 < ρ) (X : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, ∀ d y, IsNodes ρ d y → ∀ x ∈ Icc 0 X,
      |node y (d + 1) x| ≤ exp (d * (pot ρ x + ε) + C) := by
  obtain ⟨n, hn⟩ := cutPot_uniform hρ X hε
  refine ⟨X + edge ρ + 1 + ((n : ℝ) + 1) * edge ρ, fun d y h x hx => ?_⟩
  have hη := cutoff_pos n
  by_cases h0 : node y (d + 1) x = 0
  · rw [h0, abs_zero]; exact (exp_pos _).le
  have hne : ∀ j ∈ Finset.range (d + 1), x - y j ≠ 0 := Finset.prod_ne_zero_iff.1 h0
  rw [← log_le_iff_le_exp (abs_pos.2 h0), node, Finset.abs_prod,
    log_prod fun j hj => (abs_pos.2 (hne j hj)).ne']
  refine (Finset.sum_le_sum fun j hj => log_le_cut (η := 1 / ((n : ℝ) + 1)) (hne j hj)).trans ?_
  rw [Finset.sum_range_succ']
  have h1 : cut (1 / ((n : ℝ) + 1)) (x - y 0) ≤ X + edge ρ + 1 := by
    refine (log_le_self (hη.le.trans (le_max_right _ _))).trans (max_le ?_ ?_)
    · rw [abs_le]
      constructor <;> linarith [hx.1, hx.2, h.nonneg 0, h.le 0, edge_pos hρ]
    · linarith [cutoff_le n, hx.1.trans hx.2, edge_pos hρ]
  have hint := integrable_cut hρ hη (cutoff_le n) hx.1
  have h2 : ∀ i ∈ Finset.range d, cut (1 / ((n : ℝ) + 1)) (x - y (i + 1))
      ≤ d * (∫ t in Ioc (y i) (y (i + 1)), cut (1 / ((n : ℝ) + 1)) (x - t) ∂mix ρ)
        + ((n : ℝ) + 1) * (y (i + 1) - y i) := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    have := h.cell_le hρ hi' hint.neg (c := -cut (1 / ((n : ℝ) + 1)) (x - y (i + 1))
      + ((n : ℝ) + 1) * (y (i + 1) - y i)) fun t ht => by
        have := cut_sub_le hη (x - y (i + 1)) (x - t)
        have e : x - y (i + 1) - (x - t) = -(y (i + 1) - t) := by ring
        rw [e, abs_neg, abs_of_pos (by linarith [ht.2]), div_div_eq_mul_div, div_one] at this
        have h3 : (y (i + 1) - t) * ((n : ℝ) + 1) ≤ (y (i + 1) - y i) * ((n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right (by linarith [ht.1]) (by positivity)
        simp only [Pi.neg_apply]
        linarith
    simp only [Pi.neg_apply, integral_neg] at this
    linarith
  have h3 := Finset.sum_le_sum h2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← h.integral_eq hρ hint,
    Finset.sum_range_sub] at h3
  have h4 : (d : ℝ) * cutPot ρ n x ≤ d * (pot ρ x + ε) :=
    mul_le_mul_of_nonneg_left (hn x hx) (Nat.cast_nonneg d)
  have h5 : ((n : ℝ) + 1) * (y d - y 0) ≤ ((n : ℝ) + 1) * edge ρ :=
    mul_le_mul_of_nonneg_left (by linarith [h.le d, h.nonneg 0]) (by positivity)
  unfold cutPot at h4
  linarith

end ErdosReddyReciprocal
