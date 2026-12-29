import Conjectures.BugeaudDigitFrequencies.Tree

/-!
# The upper bound

The digit blocks with frequencies close to `p` are weighted by independent digits with a strictly
positive law `q` close to `p`. The bound holds for every point at which `p` is an accumulation point
of the empirical frequencies.
-/

namespace BugeaudDigitFrequencies

open Filter Topology Finset MeasureTheory
open scoped ENNReal NNReal

/-- The vector of digit frequencies in the first `n` digits. -/
noncomputable def freqVec (b : ℕ) [NeZero b] (x : ℝ) (n : ℕ) : Fin b → ℝ :=
  fun i => (digitCount b x i n : ℝ) / n

/-- The points of `[0,1)` whose empirical frequencies accumulate at `p`. -/
def clusterSet (b : ℕ) [NeZero b] (p : Fin b → ℝ) : Set ℝ :=
  {x | x ∈ Set.Ico (0 : ℝ) 1 ∧ MapClusterPt p atTop (freqVec b x)}

theorem freqSet_subset_clusterSet (b : ℕ) [NeZero b] (p : Fin b → ℝ) :
    freqSet b p ⊆ clusterSet b p :=
  fun _ hx => ⟨hx.1, (tendsto_pi_nhds.2 hx.2).mapClusterPt⟩

/-- The base-`b` interval of the block `w`. -/
noncomputable def box {b n : ℕ} [NeZero b] (w : Fin n → Fin b) : Set ℝ :=
  Set.Icc ((pref (ext w) n : ℝ) / (b : ℝ) ^ n) (((pref (ext w) n : ℝ) + 1) / (b : ℝ) ^ n)

theorem ediam_box {b n : ℕ} [NeZero b] (w : Fin n → Fin b) :
    Metric.ediam (box w) = ENNReal.ofReal (((b : ℝ) ^ n)⁻¹) := by
  rw [box, Real.ediam_Icc]; congr 1; ring

theorem mem_box {b : ℕ} [NeZero b] (hb : 2 ≤ b) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) (n : ℕ) :
    x ∈ box fun r : Fin n => Real.digits x b r := by
  have h := ofDigits_mem_box hb (Real.digits x b) n
  rw [Real.ofDigits_digits hb hx] at h
  have e : pref (ext fun r : Fin n => Real.digits x b r) n = pref (Real.digits x b) n :=
    pref_congr fun i hi => by simp [ext, hi]
  have hp : (0 : ℝ) < (b : ℝ) ^ n := by have : 0 < b := by omega
                                        positivity
  rw [box, e]
  exact ⟨(div_le_iff₀ hp).2 h.1, (le_div_iff₀ hp).2 h.2⟩

/-- Blocks of positive length with frequencies within `δ` of `p`. -/
def Near {b n : ℕ} (p : Fin b → ℝ) (δ : ℝ) (w : Fin n → Fin b) : Prop :=
  ∀ i, |(#{r | w r = i} : ℝ) - n * p i| ≤ n * δ

/-- The weight of a near block under a positive product law. -/
theorem near_weight {b n : ℕ} {p q : Fin b → ℝ} (hq : ∀ i, 0 < q i) {δ : ℝ} {w : Fin n → Fin b}
    (hw : Near p δ w) :
    Real.exp (n * (∑ i, p i * Real.log (q i) - δ * ∑ i, |Real.log (q i)|)) ≤ ∏ r, q (w r) := by
  have e : ∏ r, q (w r) = Real.exp (∑ i, (#{r | w r = i} : ℝ) * Real.log (q i)) := by
    rw [← Real.exp_log (prod_pos fun r _ => hq (w r)), Real.log_prod fun r _ => (hq (w r)).ne']
    congr 1
    simp only [card_filter, Nat.cast_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    simp
  rw [e, Real.exp_le_exp, mul_sub, mul_sum, ← mul_assoc, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  have h1 := neg_abs_le (((#{r | w r = i} : ℝ) - n * p i) * Real.log (q i))
  rw [abs_mul] at h1
  have h2 := mul_le_mul_of_nonneg_right (hw i) (abs_nonneg (Real.log (q i)))
  linarith

theorem dim_cluster_le_of_law {b : ℕ} [NeZero b] (hb : 2 ≤ b) (p q : Fin b → ℝ)
    (hq : ∀ i, 0 < q i) (hq1 : ∑ i, q i = 1) {δ s : ℝ} (hδ : 0 < δ) (hs0 : 0 < s)
    (hs : -∑ i, p i * Real.log (q i) + δ * ∑ i, |Real.log (q i)| < s * Real.log b) :
    dimH (clusterSet b p) ≤ ENNReal.ofReal s := by
  classical
  have hbR : (1 : ℝ) < b := by exact_mod_cast (show 1 < b from hb)
  set A := -∑ i, p i * Real.log (q i) + δ * ∑ i, |Real.log (q i)| with hA
  set ρ := Real.exp (A - s * Real.log b) with hρ
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hρ1 : ρ < 1 := by rw [hρ, Real.exp_lt_one_iff]; linarith
  have weight : ∀ n (w : Fin n → Fin b), Near p δ w →
      (((b : ℝ) ^ n)⁻¹) ^ s ≤ ρ ^ n * ∏ r, q (w r) := by
    intro n w hw
    have h1 := near_weight hq hw
    have e : (((b : ℝ) ^ n)⁻¹) ^ s = ρ ^ n * Real.exp (n * (∑ i, p i * Real.log (q i) -
        δ * ∑ i, |Real.log (q i)|)) := by
      rw [hρ, ← Real.exp_nat_mul, ← Real.exp_add, Real.rpow_def_of_pos (by positivity),
        Real.log_inv, Real.log_pow, hA]
      congr 1; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have total : ∀ n, ∑ w : Fin n → Fin b, ∏ r, q (w r) = 1 := by
    intro n
    rw [← Fintype.sum_pow, hq1, one_pow]
  let t : ∀ N : ℕ, (Σ m : ℕ, (Fin (N + m) → Fin b)) → Set ℝ := fun N i =>
    if Near p δ i.2 then box i.2 else ∅
  have hdiam : ∀ N i, Metric.ediam (t N i) ≤ ENNReal.ofReal (((b : ℝ)⁻¹) ^ N) := by
    intro N i
    by_cases h : Near p δ i.2
    · simp only [t, h, ite_true, ediam_box]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← inv_pow]
      exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hbR.le) (by omega)
    · simp [t, h]
  have hsum : ∀ N, ∑' i, Metric.ediam (t N i) ^ s ≤ ENNReal.ofReal (ρ ^ N * (1 - ρ)⁻¹) := by
    intro N
    rw [ENNReal.tsum_sigma']
    calc ∑' m, ∑' w : Fin (N + m) → Fin b, Metric.ediam (t N ⟨m, w⟩) ^ s
        ≤ ∑' m : ℕ, ENNReal.ofReal (ρ ^ N * ρ ^ m) := by
          refine ENNReal.tsum_le_tsum fun m => ?_
          rw [tsum_fintype, ← pow_add]
          calc ∑ w : Fin (N + m) → Fin b, Metric.ediam (t N ⟨m, w⟩) ^ s
              ≤ ∑ w : Fin (N + m) → Fin b, ENNReal.ofReal (ρ ^ (N + m) * ∏ r, q (w r)) := by
                refine sum_le_sum fun w _ => ?_
                by_cases h : Near p δ w
                · simp only [t, h, ite_true, ediam_box]
                  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hs0.le]
                  exact ENNReal.ofReal_le_ofReal (weight _ w h)
                · simp [t, h, hs0]
            _ = ENNReal.ofReal (ρ ^ (N + m)) := by
                rw [← ENNReal.ofReal_sum_of_nonneg fun w _ =>
                  mul_nonneg (by positivity) (prod_nonneg fun r _ => (hq _).le), ← mul_sum, total,
                  mul_one]
      _ = _ := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity)
            ((summable_geometric_of_lt_one hρ0.le hρ1).mul_left _), tsum_mul_left,
            tsum_geometric_of_lt_one hρ0.le hρ1]
  have hcov : ∀ᶠ N in atTop, clusterSet b p ⊆ ⋃ i, t N i := by
    filter_upwards [eventually_gt_atTop 0] with N hN x hx
    have hball : {u : Fin b → ℝ | ∀ i, |u i - p i| < δ} ∈ 𝓝 p := by
      have : {u : Fin b → ℝ | ∀ i, |u i - p i| < δ} = ⋂ i, {u | |u i - p i| < δ} := by
        ext u; simp
      rw [this]
      refine iInter_mem.2 fun i => ?_
      refine IsOpen.mem_nhds (isOpen_lt (by fun_prop) continuous_const) (by simpa using hδ)
    obtain ⟨n, hn, hnear⟩ := (frequently_atTop.1 (mapClusterPt_iff_frequently.1 hx.2 _ hball)) N
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    refine Set.mem_iUnion.2 ⟨⟨m, fun r => Real.digits x b r⟩, ?_⟩
    have hN' : Near p δ fun r : Fin (N + m) => Real.digits x b r := by
      intro i
      have h := hnear i
      have hpos : (0 : ℝ) < (N + m : ℕ) := by exact_mod_cast (by omega : 0 < N + m)
      have hc : #{r : Fin (N + m) | Real.digits x b r = i} = digitCount b x i (N + m) := by
        rw [digitCount, card_filter, card_filter, sum_range]
      rw [hc]
      have e : (digitCount b x i (N + m) : ℝ) - (N + m : ℕ) * p i =
          (N + m : ℕ) * (freqVec b x (N + m) i - p i) := by
        rw [freqVec]; field_simp
      rw [e, abs_mul, abs_of_pos hpos]
      exact mul_le_mul_of_nonneg_left h.le hpos.le
    simp only [t, hN', ite_true]
    exact mem_box hb hx.1 _
  have hzero : Measure.hausdorffMeasure s (clusterSet b p) = 0 := by
    have h1 := Measure.hausdorffMeasure_le_liminf_tsum s (clusterSet b p)
      (fun N : ℕ => ENNReal.ofReal (((b : ℝ)⁻¹) ^ N)) (l := atTop) (by
        have := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (b : ℝ)⁻¹) (by positivity)
          (inv_lt_one_of_one_lt₀ hbR)
        simpa using ENNReal.tendsto_ofReal this) t (Eventually.of_forall hdiam) hcov
    have h2 : Tendsto (fun N => ∑' i, Metric.ediam (t N i) ^ s) atTop (𝓝 0) := by
      have h3 := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).mul_const (1 - ρ)⁻¹
      rw [zero_mul] at h3
      have h4 := ENNReal.tendsto_ofReal h3
      rw [ENNReal.ofReal_zero] at h4
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun _ => zero_le) hsum
    rw [h2.liminf_eq] at h1
    exact le_antisymm h1 zero_le
  exact dimH_le_of_hausdorffMeasure_ne_top (d := s.toNNReal)
    (by rw [Real.coe_toNNReal s hs0.le, hzero]; exact ENNReal.zero_ne_top)

theorem entropy_nonneg {b : ℕ} {p : Fin b → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    0 ≤ entropy p :=
  sum_nonneg fun i _ => Real.negMulLog_nonneg (hp i) (hs ▸ single_le_sum (fun j _ => hp j) (mem_univ i))

/-- **The upper bound**, already when `p` is only an accumulation point of the frequencies. -/
theorem dim_clusterSet_le {b : ℕ} [NeZero b] (hb : 2 ≤ b) (p : Fin b → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) :
    dimH (clusterSet b p) ≤ ENNReal.ofReal (entropy p / Real.log b) := by
  have hbR : (1 : ℝ) < b := by exact_mod_cast (show 1 < b from hb)
  have hlb := Real.log_pos hbR
  have hent := entropy_nonneg hp hs
  have main : ∀ s, entropy p / Real.log b < s → dimH (clusterSet b p) ≤ ENNReal.ofReal s := by
    intro s hsH
    have hs0 : 0 < s := lt_of_le_of_lt (by positivity) hsH
    rw [div_lt_iff₀ hlb] at hsH
    -- choose the mixing weight
    obtain ⟨ε, hε0, hε1, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
        entropy p - Real.log (1 - ε) < s * Real.log b := by
      have hc : Tendsto (fun ε : ℝ => entropy p - Real.log (1 - ε)) (𝓝[>] 0) (𝓝 (entropy p)) := by
        have : ContinuousAt (fun ε : ℝ => entropy p - Real.log (1 - ε)) 0 := by
          refine continuousAt_const.sub (ContinuousAt.log (by fun_prop) (by norm_num))
        have h := this.tendsto
        simp only [sub_zero, Real.log_one] at h
        exact h.mono_left nhdsWithin_le_nhds
      have h1 := (hc.eventually_lt_const hsH).and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))
      obtain ⟨ε, h2, h3⟩ := h1.exists
      exact ⟨ε, h3.1, h3.2, h2⟩
    set q : Fin b → ℝ := fun i => (1 - ε) * p i + ε / b with hq
    have hb0 : (0 : ℝ) < b := by linarith
    have h1ε : 0 < 1 - ε := by linarith
    have hq0 : ∀ i, 0 < q i := fun i =>
      add_pos_of_nonneg_of_pos (mul_nonneg h1ε.le (hp i)) (by positivity)
    have hq1 : ∑ i, q i = 1 := by
      simp only [hq, sum_add_distrib, ← mul_sum, hs, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp; ring
    have hce : -∑ i, p i * Real.log (q i) ≤ entropy p - Real.log (1 - ε) := by
      have h2 : ∀ i, -(p i * Real.log (q i)) ≤ Real.negMulLog (p i) - p i * Real.log (1 - ε) := by
        intro i
        rcases (hp i).eq_or_lt with h | h
        · rw [← h]; simp
        · have h3 : Real.log ((1 - ε) * p i) ≤ Real.log (q i) :=
            Real.log_le_log (by positivity) (by simp only [hq]; linarith [show 0 < ε / b by positivity])
          rw [Real.log_mul h1ε.ne' h.ne'] at h3
          have := mul_le_mul_of_nonneg_left h3 h.le
          rw [Real.negMulLog]; linarith
      have h4 := sum_le_sum fun i (_ : i ∈ univ) => h2 i
      rw [sum_sub_distrib, ← sum_mul, hs, one_mul, sum_neg_distrib] at h4
      exact h4
    set D := ∑ i, |Real.log (q i)| with hD
    have hD0 : 0 ≤ D := sum_nonneg fun i _ => abs_nonneg _
    set gap := s * Real.log b - (entropy p - Real.log (1 - ε)) with hgap
    have hgap0 : 0 < gap := by linarith
    refine dim_cluster_le_of_law hb p q hq0 hq1 (δ := gap / (D + 1)) (by positivity) hs0 ?_
    have : gap / (D + 1) * D < gap := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  have ht : Tendsto ENNReal.ofReal (𝓝[>] (entropy p / Real.log b))
      (𝓝 (ENNReal.ofReal (entropy p / Real.log b))) :=
    (ENNReal.continuous_ofReal.tendsto _).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with s hs' using main s hs'

end BugeaudDigitFrequencies
