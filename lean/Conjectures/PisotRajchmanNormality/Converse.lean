import Conjectures.PisotRajchmanNormality.Forward
import Conjectures.FPPLimitShape.AhlbergHoffman.Infra.Ergodic.Birkhoff
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Bad affine images of a self-similar probability that is not Rajchman

If all logarithms of the contraction ratios in a Pisot base are rational and the probability is not
Rajchman, some affine image is not pointwise normal. On the other hand almost every scalar image of
a fixed atomless probability is pointwise normal.
-/

open MeasureTheory Filter Topology Finset
open scoped ComplexConjugate BoundedContinuousFunction

namespace PisotRajchmanNormality

variable {m : ℕ}

/-- The normal points form a Borel set. -/
lemma measurableSet_normal {b : ℝ} (hb : 1 < b) : MeasurableSet {x | IsNormal b x} := by
  obtain ⟨g, hg⟩ := exists_countable_tests (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  have hP := isProbabilityMeasure_parry hb
  have h1 : {x | IsNormal b x} = ⋂ i, {x | Tendsto (avg fun n => g i ((greedy b)^[n] x)) atTop
      (𝓝 (∫ y, g i y ∂parry b))} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun h i => h (g i), fun h => hg _ _ hP (fun n hn => ?_) parry_compl_Icc h⟩
    have := iterate_greedy_mem' b x hn
    exact ⟨this.1, this.2.le⟩
  rw [h1]
  refine MeasurableSet.iInter fun i => ?_
  refine measurableSet_tendsto (f := fun N x => avg (fun n => g i ((greedy b)^[n] x)) N) _
    fun N => ?_
  unfold avg
  have h2 : Measurable fun x => ∑ n ∈ Icc 1 N, g i ((greedy b)^[n] x) :=
    Finset.measurable_sum _ fun n _ =>
      (g i).continuous.measurable.comp (measurable_iterate_greedy n)
  exact h2.const_mul _

/-- Lebesgue almost every real number is normal in base `b`, for every `b > 1`. -/
theorem ae_normal {b : ℝ} (hb : 1 < b) : ∀ᵐ x : ℝ, IsNormal b x := by
  obtain ⟨g, hg⟩ := exists_countable_tests (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  have hP := isProbabilityMeasure_parry hb
  have hPi := isProbabilityMeasure_parryPi (b := fun _ : Unit => b) fun _ => hb
  have hm := measurePreserving_eval (fun _ : Unit => parry b) ()
  -- the pointwise ergodic theorem for the greedy map
  have h1 : ∀ᵐ x ∂parry b, IsNormal b x := by
    have h2 : ∀ i, ∀ᵐ z ∂parryPi fun _ : Unit => b,
        Tendsto (avg fun n => g i ((greedy b)^[n] (z ()))) atTop (𝓝 (∫ y, g i y ∂parry b)) := by
      intro i
      have h3 := AhlbergHoffman.ae_tendsto_birkhoffAverage_integral_of_ergodic
        (ergodic_prodGreedy (b := fun _ : Unit => b) fun _ => hb)
        (f := fun z => g i (z ())) (Integrable.of_bound
          ((g i).continuous.comp (continuous_apply ())).aestronglyMeasurable ‖g i‖
          (ae_of_all _ fun z => (g i).norm_coe_le_norm _))
      have h4 : ∫ z, g i (z ()) ∂(parryPi fun _ : Unit => b) = ∫ y, g i y ∂parry b := by
        rw [← hm.map_eq]
        exact (integral_map hm.measurable.aemeasurable
          (g i).continuous.aestronglyMeasurable).symm
      filter_upwards [h3] with z hz
      rw [h4] at hz
      have h5 := (tendsto_avg_shift (a := fun n => g i ((greedy b)^[n - 1] (z ()))) (C := ‖g i‖)
        (fun n => (g i).norm_coe_le_norm _) 1).2 (hz.congr fun N => by
          rw [avg_eq_range, birkhoffAverage, birkhoffSum]
          simp only [add_tsub_cancel_right, iterate_prodGreedy])
      simpa using h5
    have h3 : ∀ᵐ z ∂parryPi fun _ : Unit => b, IsNormal b (z ()) := by
      filter_upwards [ae_all_iff.2 h2] with z hz
      refine hg _ _ hP (fun n hn => ?_) parry_compl_Icc hz
      have := iterate_greedy_mem' b (z ()) hn
      exact ⟨this.1, this.2.le⟩
    rw [← hm.map_eq]
    exact (ae_map_iff hm.measurable.aemeasurable (measurableSet_normal hb)).2 h3
  have h2 : volume ({x | ¬ IsNormal b x} ∩ Set.Icc 0 1) = 0 := by
    have h3 := absolutelyContinuous_parry hb h1
    rwa [Measure.restrict_apply' measurableSet_Icc] at h3
  -- pull back under one step
  have h3 : ∀ x, IsNormal b x ↔ IsNormal b (greedy b x) := by
    intro x
    refine forall_congr' fun f => ?_
    rw [← tendsto_avg_shift (C := ‖f‖) (fun n => f.norm_coe_le_norm _) 1]
    simp only [Function.iterate_succ_apply]
  have h4 : {x | ¬ IsNormal b x} ⊆
      ⋃ k : ℤ, (fun x : ℝ => b * x + (-k : ℝ)) ⁻¹' ({x | ¬ IsNormal b x} ∩ Set.Icc 0 1) := by
    intro x hx
    refine Set.mem_iUnion.2 ⟨⌊b * x⌋, ?_⟩
    have h5 : b * x + (-(⌊b * x⌋ : ℤ) : ℝ) = greedy b x := by rw [greedy]; ring
    rw [Set.mem_preimage, h5]
    exact ⟨fun h => hx ((h3 x).2 h), (greedy_nonneg b x), (greedy_lt_one b x).le⟩
  refine measure_mono_null h4 (measure_iUnion_null fun k => ?_)
  have hb0 : b ≠ 0 := by linarith
  have h5 : (fun x : ℝ => b * x + (-k : ℝ)) ⁻¹' ({x | ¬ IsNormal b x} ∩ Set.Icc 0 1)
      = (fun x => b * x) ⁻¹' ((fun x => x + (-k : ℝ)) ⁻¹' ({x | ¬ IsNormal b x} ∩ Set.Icc 0 1)) := rfl
  rw [h5, Real.volume_preimage_mul_left hb0, measure_preimage_add_right, h2, mul_zero]

/-- Almost every scalar makes a fixed atomless probability pointwise normal. -/
theorem ae_scalar_normal {b : ℝ} (hb : 1 < b) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] : ∀ᵐ a : ℝ, ∀ᵐ x ∂μ, IsNormal b (a * x) := by
  have hms : MeasurableSet {z : ℝ × ℝ | IsNormal b (z.1 * z.2)} :=
    (measurable_fst.mul measurable_snd) (measurableSet_normal hb)
  have h1 : ∀ᵐ x ∂μ, ∀ᵐ a : ℝ, IsNormal b (a * x) := by
    filter_upwards [Measure.ae_ne μ 0] with x hx
    have h2 := ae_normal hb
    rw [ae_iff] at h2 ⊢
    have h3 := Real.volume_preimage_mul_right hx {x | ¬ IsNormal b x}
    rw [h2, mul_zero] at h3
    exact h3
  exact (Measure.ae_ae_comm (p := fun a x => IsNormal b (a * x)) hms).2 h1

/-! ### Blocks of large Fourier coefficients -/

section Blocks

variable {μ : Measure ℝ} {p r t : Fin m → ℝ} (h : IsSelfSimilar μ p r t)
include h

/-- Iterating the self-similarity until a stopping rule. -/
lemma IsSelfSimilar.exists_ft_ge {τ : Code m → ℕ} (hτ : Stopping τ) {ε ξ : ℝ}
    (hε : ε ≤ ‖ft μ ξ‖) : ∃ ω : Code m, ε ≤ ‖ft μ (ξ * scale r ω (τ ω))‖ := by
  have h1 := h.prob
  have h2 := h.weights.isProbabilityMeasure_code
  by_contra! hn
  have hexm : Measurable fun u : ℝ => ex (ξ * u) := (continuous_ex.comp (by fun_prop)).measurable
  have e1 : ∀ c : ℝ, ft μ c = ∫ ω, ex (c * pt r t ω) ∂codeLaw p := by
    intro c
    unfold ft
    conv_lhs => rw [← h.map_pt]
    exact integral_map (measurable_pt r t).aemeasurable
      (continuous_ex.comp (by fun_prop)).aestronglyMeasurable
  have e2 := integral_condAvg h.weights hτ (F := fun ω => ex (ξ * pt r t ω))
    (hexm.comp (measurable_pt r t)) (C := 1) fun ω => (norm_ex _).le
  have e3 : ∀ ω, condAvg p τ (fun ω => ex (ξ * pt r t ω)) ω
      = ex (ξ * trans r t ω (τ ω)) * ft μ (ξ * scale r ω (τ ω)) := by
    intro ω
    unfold condAvg
    rw [e1, ← integral_const_mul]
    congr 1; ext ω'
    simp only
    rw [pt_splice h.contracting, ← ex_add]; congr 1; ring
  have hint : Integrable (condAvg p τ fun ω => ex (ξ * pt r t ω)) (codeLaw p) :=
    Integrable.of_bound ((determined_condAvg hτ _).measurable hτ).aestronglyMeasurable 1
      (ae_of_all _ fun ω => norm_condAvg_le h.weights (fun ω => (norm_ex _).le) ω)
  have e4 : ‖ft μ ξ‖ ≤ ∫ ω, ‖condAvg p τ (fun ω => ex (ξ * pt r t ω)) ω‖ ∂codeLaw p := by
    rw [e1, ← e2]; exact norm_integral_le_integral_norm _
  have e5 : ∫ ω, ‖condAvg p τ (fun ω => ex (ξ * pt r t ω)) ω‖ ∂codeLaw p < ε := by
    have e6 : ∀ ω, ‖condAvg p τ (fun ω => ex (ξ * pt r t ω)) ω‖ < ε := fun ω => by
      rw [e3, norm_mul, norm_ex, one_mul]; exact hn ω
    have e7 : 0 < ∫ ω, (ε - ‖condAvg p τ (fun ω => ex (ξ * pt r t ω)) ω‖) ∂codeLaw p := by
      rw [integral_pos_iff_support_of_nonneg (fun ω => (sub_pos.2 (e6 ω)).le)
        ((integrable_const _).sub hint.norm)]
      have : Function.support (fun ω => ε - ‖condAvg p τ (fun ω => ex (ξ * pt r t ω)) ω‖)
          = Set.univ := Set.eq_univ_of_forall fun ω => (sub_pos.2 (e6 ω)).ne'
      rw [this]; simp
    rw [integral_sub (integrable_const _) hint.norm] at e7
    simpa using e7
  linarith

/-- If all ratios are powers of `1/B` and `μ` is not Rajchman, then for some scale every block of
`L` consecutive exponents contains a large Fourier coefficient. -/
theorem IsSelfSimilar.exists_blocks {B : ℝ} (hB : 1 < B) {l : Fin m → ℕ} (hl : ∀ j, 0 < l j)
    (hr : ∀ j, |r j| = (B ^ l j)⁻¹) (hnR : ¬ IsRajchman μ) :
    ∃ (L : ℕ) (ε s : ℝ), 0 < L ∧ 0 < ε ∧ 0 < s ∧
      ∀ n : ℕ, ∃ u < L, ε ≤ ‖ft μ (s * B ^ (n + u))‖ := by
  have h1 := h.prob
  have hB0 : 0 < B := by linarith
  set L := ∑ j, l j + 1 with hL
  -- large frequencies with a large coefficient
  obtain ⟨ε, hε, hbig⟩ : ∃ ε > 0, ∀ T : ℝ, ∃ ξ, T ≤ ξ ∧ ε ≤ ‖ft μ ξ‖ := by
    by_contra! hn
    refine hnR (tendsto_zero_iff_norm_tendsto_zero.2 (Metric.tendsto_nhds.2 fun ε hε => ?_))
    obtain ⟨T, hT⟩ := hn ε hε
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]
    refine eventually_comap.2 ((eventually_ge_atTop T).mono fun x hx t ht => ?_)
    subst ht
    rw [Real.dist_eq, sub_zero, abs_norm, ← norm_ft_abs]
    exact hT _ hx
  -- one step down
  have hdown : ∀ (ξ : ℝ) (k : ℕ), ε ≤ ‖ft μ ξ‖ → ∃ u < L, ε ≤ ‖ft μ (ξ * (B ^ (k + u))⁻¹)‖ := by
    intro ξ k hξ
    have hl' : ∀ j, (0 : ℝ) < l j := fun j => by exact_mod_cast hl j
    obtain ⟨ω, hω⟩ := h.exists_ft_ge (stopping_hit (l := fun j => (l j : ℝ)) hl' k) hξ
    set τ := hit (fun j => (l j : ℝ)) k ω with hτ
    set N := ∑ i ∈ range τ, l (ω i) with hN
    have h2 : len (fun j => (l j : ℝ)) ω τ = N := by rw [len, hN]; push_cast; rfl
    have h3 : k ≤ N := by
      have := le_len_hit hl' k ω
      rw [← hτ, h2] at this; exact_mod_cast this
    have h4 : (N : ℝ) - k ≤ ∑ j, (l j : ℝ) := by
      have := over_le (l := fun j => (l j : ℝ)) (Nat.cast_nonneg k)
        (sum_nonneg fun j _ => (hl' j).le) (fun j => single_le_sum (f := fun j => (l j : ℝ))
          (fun j _ => (hl' j).le) (mem_univ j)) ω
      rwa [over, ← hτ, h2] at this
    have h5 : N ≤ k + ∑ j, l j := by
      have : (N : ℝ) ≤ k + ∑ j, (l j : ℝ) := by linarith
      exact_mod_cast this
    refine ⟨N - k, by omega, ?_⟩
    rw [show k + (N - k) = N by omega]
    have h6 : |scale r ω τ| = (B ^ N)⁻¹ := by
      rw [scale, abs_prod, hN, ← prod_pow_eq_pow_sum, ← prod_inv_distrib]
      exact prod_congr rfl fun i _ => hr _
    rw [← norm_ft_abs, abs_mul, h6] at hω
    rwa [← norm_ft_abs, abs_mul, abs_of_pos (show (0 : ℝ) < (B ^ N)⁻¹ by positivity)]
  -- compactness of the set of scales
  let K : ℕ → Set ℝ := fun N => Set.Icc 1 B ∩
    ⋂ n ∈ Set.Iic N, ⋃ u ∈ range L, {s | ε ≤ ‖ft μ (s * B ^ (n + u))‖}
  have hKc : ∀ N, IsClosed (K N) := fun N => by
    refine isClosed_Icc.inter (isClosed_biInter fun n _ => ?_)
    refine Set.Finite.isClosed_biUnion (range L).finite_toSet fun u _ => ?_
    exact isClosed_le continuous_const ((continuous_ft μ).comp (by fun_prop)).norm
  have hKn : ∀ N, (K N).Nonempty := by
    intro N
    obtain ⟨ξ, hξ1, hξ⟩ := hbig (B ^ (N + L))
    have hξ0 : 1 ≤ ξ := (one_le_pow₀ hB.le).trans hξ1
    obtain ⟨M, hM1, hM2⟩ := exists_nat_pow_near hξ0 hB
    have hMN : N + L ≤ M := by
      by_contra hlt
      have : B ^ (M + 1) ≤ B ^ (N + L) := pow_le_pow_right₀ hB.le (by omega)
      linarith
    have hBM : 0 < B ^ M := by positivity
    refine ⟨ξ * (B ^ M)⁻¹, ⟨?_, ?_⟩, ?_⟩
    · rw [← div_eq_mul_inv]; exact (one_le_div hBM).2 hM1
    · rw [← div_eq_mul_inv, div_le_iff₀ hBM, ← pow_succ']; exact hM2.le
    · simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_Iic, mem_range, Set.mem_ofPred_eq]
      intro n hn
      obtain ⟨u, hu, h3⟩ := hdown ξ (M - (n + (L - 1))) hξ
      refine ⟨L - 1 - u, by omega, ?_⟩
      convert h3 using 3
      rw [mul_assoc]
      congr 1
      rw [inv_mul_eq_div, div_eq_iff hBM.ne', inv_mul_eq_div, eq_div_iff (by positivity), ← pow_add]
      congr 1; omega
  have hKanti : ∀ N, K (N + 1) ⊆ K N := fun N => by
    refine Set.inter_subset_inter_right _ (Set.biInter_subset_biInter_left ?_)
    exact Set.Iic_subset_Iic.2 (Nat.le_succ N)
  obtain ⟨s, hs⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K hKanti hKn
    (isCompact_Icc.of_isClosed_subset (hKc 0) Set.inter_subset_left) hKc
  rw [Set.mem_iInter] at hs
  refine ⟨L, ε, s, by omega, hε, by linarith [(hs 0).1.1], fun n => ?_⟩
  have := (hs n).2
  simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_Iic, mem_range, Set.mem_ofPred_eq] at this
  obtain ⟨u, hu, h3⟩ := this n le_rfl
  exact ⟨u, hu, h3⟩

end Blocks

/-- The quadratic averages along the powers of `B` stay away from zero. -/
theorem liminf_ft_sq {μ : Measure ℝ} [IsProbabilityMeasure μ] {B ε s : ℝ} {L : ℕ} (hL : 0 < L)
    (hε : 0 < ε) (h : ∀ n : ℕ, ∃ u < L, ε ≤ ‖ft μ (s * B ^ (n + u))‖) :
    ε ^ 2 / L ≤ liminf (avg fun j => ‖ft μ (s * B ^ j)‖ ^ 2) atTop := by
  set g : ℕ → ℝ := fun j => ‖ft μ (s * B ^ j)‖ ^ 2 with hg
  have hg0 : ∀ j, 0 ≤ g j := fun j => by positivity
  have hg1 : ∀ j, g j ≤ 1 := fun j => pow_le_one₀ (norm_nonneg _) (norm_ft_le μ _)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have h1 : Tendsto (fun N => ∑ u ∈ range L, (avg (fun n => g (n + u)) N - avg g N)) atTop
      (𝓝 0) := by
    have := tendsto_finsetSum (range L) fun u _ => tendsto_avg_shift_sub (a := g) (C := 1)
      (fun n => by rw [Real.norm_of_nonneg (hg0 n)]; exact hg1 n) u
    simpa using this
  refine le_of_forall_lt fun c hc => ?_
  set δ := ε ^ 2 / L - c with hδ
  have hδ0 : 0 < δ := sub_pos.2 hc
  refine lt_of_lt_of_le (show c < c + δ / 2 by linarith) ?_
  refine le_liminf_of_le (isCoboundedUnder_ge_of_le atTop (x := 1) fun N => ?_) ?_
  · exact (le_abs_self _).trans (norm_avg_le_const zero_le_one (fun n _ => by
      rw [Real.norm_of_nonneg (hg0 n)]; exact hg1 n) N)
  filter_upwards [h1.eventually (gt_mem_nhds (show (0 : ℝ) < L * (δ / 2) by positivity)),
    eventually_ge_atTop 1] with N hN hN1
  have h2 : ε ^ 2 ≤ ∑ u ∈ range L, avg (fun n => g (n + u)) N := by
    have h3 : ∑ u ∈ range L, avg (fun n => g (n + u)) N
        = avg (fun n => ∑ u ∈ range L, g (n + u)) N := by
      simp only [avg, smul_eq_mul]; rw [← mul_sum, sum_comm]
    rw [h3]
    have h4 : avg (fun _ => ε ^ 2) N = ε ^ 2 := by
      have : (N : ℝ) ≠ 0 := by positivity
      simp [avg, this]
    rw [← h4]
    refine avg_mono fun n _ => ?_
    obtain ⟨u, hu, h5⟩ := h n
    refine le_trans ?_ (single_le_sum (f := fun u => g (n + u)) (fun u _ => hg0 _)
      (mem_range.2 hu))
    simp only [hg]; gcongr
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at hN
  have h6 : ε ^ 2 - L * avg g N < L * (δ / 2) := by linarith
  have h7 : ε ^ 2 = L * (c + δ) := by rw [hδ]; field_simp; ring
  rw [h7] at h6
  have : L * (c + δ / 2) < L * avg g N := by nlinarith
  exact (lt_of_mul_lt_mul_left this hL0.le).le

/-- **A bad affine image.** If the condition fails at a Pisot base `b`, there is a scale `a > 0`
for which the pairs `(x, y)` with `a (x - y)` not normal have positive `μ ⊗ μ`-measure. For centers
`y` in a set of positive measure, the failure occurs for `x` in a set of positive measure. -/
theorem exists_bad_scale {μ : Measure ℝ} {p r t : Fin m → ℝ} (h : IsSelfSimilar μ p r t) {b : ℝ}
    (hb : IsPisot b) (hbad : ¬ GoodBase μ r b) :
    ∃ a : ℝ, 0 < a ∧ 0 < (μ.prod μ) {z | ¬ IsNormal b (a * (z.1 - z.2))} ∧
      0 < μ {y | 0 < μ {x | ¬ IsNormal b (a * (x - y))}} := by
  have h1 := h.prob
  have hb1 := hb.2.1
  have hb0 : 0 < b := by linarith
  obtain ⟨hnR, hrat⟩ := not_or.1 hbad
  push Not at hrat
  -- common denominator
  have hq : ∃ (q : ℕ) (l : Fin m → ℕ), 0 < q ∧ (∀ j, 0 < l j) ∧
      ∀ j, (q : ℝ) * lens b r j = l j := by
    have h2 : ∀ j, ∃ x : ℚ, 0 < x ∧ lens b r j = x := by
      intro j
      have h3 := hrat j
      rw [Irrational, not_not] at h3
      obtain ⟨x, hx⟩ := h3
      refine ⟨-x, ?_, by rw [lens, ← hx]; push_cast; rfl⟩
      have h4 := lens_pos hb1 h.ratio_ne h.ratio_lt j
      rw [lens, ← hx] at h4
      exact_mod_cast h4
    choose x hx0 hx using h2
    refine ⟨∏ j, (x j).den, fun j => (∏ i ∈ univ.erase j, (x i).den) * (x j).num.toNat,
      prod_pos fun j _ => (x j).den_pos, fun j => ?_, fun j => ?_⟩
    · refine Nat.mul_pos (prod_pos fun i _ => (x i).den_pos) ?_
      have := Rat.num_pos.2 (hx0 j)
      omega
    · rw [hx, ← mul_prod_erase univ _ (mem_univ j)]
      have h5 : ((x j).num.toNat : ℝ) = (x j).num := by
        exact_mod_cast Int.toNat_of_nonneg (Rat.num_pos.2 (hx0 j)).le
      have h6 : (x j : ℝ) = (x j).num / (x j).den := by exact_mod_cast (Rat.num_div_den (x j)).symm
      have h7 : ((x j).den : ℝ) ≠ 0 := by exact_mod_cast (x j).den_ne_zero
      push_cast
      rw [h5, h6]; field_simp
  obtain ⟨q, l, hq0, hl, hql⟩ := hq
  have hq0' : (0 : ℝ) < q := by exact_mod_cast hq0
  set B := b ^ ((q : ℝ)⁻¹) with hB
  have hB1 : 1 < B := Real.one_lt_rpow hb1 (by positivity)
  have hBq : B ^ q = b := by
    rw [hB, ← Real.rpow_natCast, ← Real.rpow_mul hb0.le, inv_mul_cancel₀ hq0'.ne', Real.rpow_one]
  have hr : ∀ j, |r j| = (B ^ l j)⁻¹ := by
    intro j
    rw [hB, ← Real.rpow_natCast, ← Real.rpow_mul hb0.le, ← hql j, ← mul_assoc,
      inv_mul_cancel₀ hq0'.ne', one_mul, ← Real.rpow_neg hb0.le, lens, neg_neg,
      Real.rpow_logb hb0 hb1.ne' (abs_pos.2 (h.ratio_ne j))]
  obtain ⟨L, ε, s, hL, hε, hs, hblock⟩ := h.exists_blocks hB1 hl hr hnR
  have hms : ∀ a : ℝ, MeasurableSet {z : ℝ × ℝ | ¬ IsNormal b (a * (z.1 - z.2))} := fun a =>
    ((by fun_prop : Measurable fun z : ℝ × ℝ => a * (z.1 - z.2)) (measurableSet_normal hb1)).compl
  -- a scale with a failure
  obtain ⟨a, ha, hfail⟩ : ∃ a : ℝ, 0 < a ∧ 0 < (μ.prod μ) {z | ¬ IsNormal b (a * (z.1 - z.2))} := by
    by_contra! hn
    have h2 : ∀ u : ℕ, Tendsto (avg fun n => ‖ft μ (s * B ^ (q * n + u))‖ ^ 2) atTop (𝓝 0) := by
      intro u
      have h3 := hn (s * B ^ u) (by positivity)
      rw [nonpos_iff_eq_zero] at h3
      have h4 : ∀ᵐ z ∂μ.prod μ, Tendsto (avg fun n => ex (b ^ n * (s * B ^ u * (z.1 - z.2)))) atTop
          (𝓝 0) := by
        have h5 : ∀ᵐ z ∂μ.prod μ, IsNormal b (s * B ^ u * (z.1 - z.2)) := ae_iff.2 h3
        filter_upwards [h5] with z hz
        simpa using powers_character hb hz one_ne_zero
      have hexm : ∀ n, Measurable fun z : ℝ × ℝ => ex (b ^ n * (s * B ^ u * (z.1 - z.2))) :=
        fun n => (continuous_ex.comp (by fun_prop)).measurable
      have h5 := tendsto_integral_of_dominated_convergence (μ := μ.prod μ) (fun _ => (1 : ℝ))
        (F := fun N z => avg (fun n => ex (b ^ n * (s * B ^ u * (z.1 - z.2)))) N)
        (fun N => by
          unfold avg
          exact ((Finset.measurable_sum _ fun n _ => hexm n).const_smul _).aestronglyMeasurable)
        (integrable_const _) (fun N => ae_of_all _ fun z =>
          norm_avg_le_const zero_le_one (fun n _ => (norm_ex _).le) N) h4
      rw [integral_zero] at h5
      have h6 : ∀ n, ∫ z, ex (b ^ n * (s * B ^ u * (z.1 - z.2))) ∂μ.prod μ
          = ((‖ft μ (s * B ^ (q * n + u))‖ ^ 2 : ℝ) : ℂ) := by
        intro n
        set c := s * B ^ (q * n + u) with hc
        have e1 : ∀ z : ℝ × ℝ, ex (b ^ n * (s * B ^ u * (z.1 - z.2)))
            = ex (c * z.1) * conj (ex (c * z.2)) := by
          intro z
          rw [ex_conj, ← ex_add]; congr 1
          rw [hc, pow_add, pow_mul, hBq]; ring
        simp only [e1]
        rw [integral_prod_mul (fun x => ex (c * x)) fun y => conj (ex (c * y)), integral_conj]
        push_cast
        exact Complex.mul_conj' _
      have h7 := (Complex.continuous_re.tendsto _).comp h5
      refine h7.congr fun N => ?_
      simp only [Function.comp, avg]
      rw [integral_smul, integral_finsetSum]
      · simp only [h6]
        rw [← Complex.ofReal_sum, Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re,
          smul_eq_mul]
      · intro n _
        exact Integrable.of_bound (hexm n).aestronglyMeasurable 1 (ae_of_all _ fun z => (norm_ex _).le)
    have h3 : Tendsto (fun N => ∑ u ∈ range L, avg (fun n => ‖ft μ (s * B ^ (q * n + u))‖ ^ 2) N)
        atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (range L) fun u _ => h2 u
    have h4 : ε ^ 2 ≤ 0 := by
      refine ge_of_tendsto h3 ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have h5 : ∑ u ∈ range L, avg (fun n => ‖ft μ (s * B ^ (q * n + u))‖ ^ 2) N
          = avg (fun n => ∑ u ∈ range L, ‖ft μ (s * B ^ (q * n + u))‖ ^ 2) N := by
        simp only [avg, smul_eq_mul]; rw [← mul_sum, sum_comm]
      have h6 : avg (fun _ => ε ^ 2) N = ε ^ 2 := by
        have : (N : ℝ) ≠ 0 := by positivity
        simp [avg, this]
      rw [h5, ← h6]
      refine avg_mono fun n _ => ?_
      obtain ⟨u, hu, h7⟩ := hblock (q * n)
      refine le_trans ?_ (single_le_sum (f := fun u => ‖ft μ (s * B ^ (q * n + u))‖ ^ 2)
        (fun u _ => by positivity) (mem_range.2 hu))
      gcongr
    have : 0 < ε ^ 2 := by positivity
    linarith
  refine ⟨a, ha, hfail, ?_⟩
  rw [pos_iff_ne_zero] at hfail ⊢
  intro h0
  refine hfail ?_
  have h2 := Measure.measurePreserving_swap (μ := μ) (ν := μ)
  rw [← h2.measure_preimage (hms a).nullMeasurableSet, Measure.measure_prod_null (h2.measurable (hms a))]
  have h3 : ∀ᵐ y ∂μ, ¬ 0 < μ {x | ¬ IsNormal b (a * (x - y))} := by
    rw [ae_iff]; simpa only [not_not] using h0
  filter_upwards [h3] with y hy
  exact nonpos_iff_eq_zero.1 (not_lt.1 hy)

end PisotRajchmanNormality
