import Conjectures.NormalityBeyondPisot.CondLaw
import Conjectures.NormalityBeyondPisot.BranchCount
import Conjectures.FPPLimitShape.AhlbergHoffman.Infra.Ergodic.Birkhoff
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Conditional ergodic averages along slowly growing times

Ergodic averages converge under almost every conditional law. Along times that repeat a bounded
number of times the averages of nonnegative functions are dominated.
-/

open MeasureTheory Filter Topology Set ProbabilityTheory

namespace NormalityBeyondPisot

/-- **The conditional ergodic theorem** for all continuous functions of an observable with values
in a compact metrizable space. -/
theorem ae_tendsto_orbit_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Ω → Ω} (hS : Ergodic S P) {X : Type*} [MeasurableSpace X] {x : Ω → X} {κ : Kernel X Ω}
    [IsMarkovKernel κ] (hκ : κ ∘ₘ (P.map x) = P) {F : Type*} [TopologicalSpace F] [CompactSpace F]
    [T2Space F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] {V : Ω → F} (hV : Measurable V) :
    ∀ᵐ u ∂(P.map x), ∀ g : C(F, ℝ), Tendsto (fun J : ℕ => (J : ℝ)⁻¹ * ∑ j ∈ Finset.range J,
      ∫ ω, g (V (S^[j] ω)) ∂(κ u)) atTop (𝓝 (∫ ω, g (V ω) ∂P)) := by
  have hSm : ∀ j, Measurable fun ω => V (S^[j] ω) := fun j => hV.comp (hS.measurable.iterate j)
  have hint : ∀ (Q : Measure Ω) [IsProbabilityMeasure Q] (g : C(F, ℝ)) (j : ℕ),
      Integrable (fun ω => g (V (S^[j] ω))) Q := fun Q _ g j =>
    Integrable.of_bound (g.continuous.measurable.comp (hSm j)).aestronglyMeasurable ‖g‖
      (Eventually.of_forall fun ω => g.norm_coe_le_norm _)
  -- one function
  have h1 : ∀ g : C(F, ℝ), ∀ᵐ u ∂(P.map x), Tendsto (fun J : ℕ => (J : ℝ)⁻¹ * ∑ j ∈ Finset.range J,
      ∫ ω, g (V (S^[j] ω)) ∂(κ u)) atTop (𝓝 (∫ ω, g (V ω) ∂P)) := by
    intro g
    have h2 := AhlbergHoffman.ae_tendsto_birkhoffAverage_integral_of_ergodic hS (hint P g 0)
    have h3 := h2
    rw [← hκ] at h3
    filter_upwards [Measure.ae_ae_of_ae_comp h3] with u hu
    have h4 : Tendsto (fun J : ℕ => ∫ ω, (J : ℝ)⁻¹ * ∑ j ∈ Finset.range J, g (V (S^[j] ω)) ∂(κ u)) atTop
        (𝓝 (∫ _, (∫ ω, g (V ω) ∂P) ∂(κ u))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => ‖g‖) (fun J => ?_) (integrable_const _)
        (fun J => Eventually.of_forall fun ω => ?_) ?_
      · exact ((Finset.measurable_sum _ fun j _ =>
          g.continuous.measurable.comp (hSm j)).const_mul _).aestronglyMeasurable
      · rw [norm_mul, norm_inv, Real.norm_natCast]
        rcases Nat.eq_zero_or_pos J with rfl | hJ
        · simp
        · have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
          rw [inv_mul_le_iff₀ hJ']
          refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ ‖g‖
            fun j _ => g.norm_coe_le_norm _).trans ?_)
          simp
      · filter_upwards [hu] with ω hω
        rw [hκ] at hω
        refine hω.congr fun J => ?_
        rw [birkhoffAverage, birkhoffSum, smul_eq_mul]; rfl
    rw [integral_const, probReal_univ, one_smul] at h4
    refine h4.congr fun J => ?_
    rw [integral_const_mul, integral_finsetSum _ fun j _ => hint (κ u) g j]
  -- a countable dense family
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense C(F, ℝ)
  have h2 : ∀ᵐ u ∂(P.map x), ∀ g ∈ D, Tendsto (fun J : ℕ => (J : ℝ)⁻¹ * ∑ j ∈ Finset.range J,
      ∫ ω, g (V (S^[j] ω)) ∂(κ u)) atTop (𝓝 (∫ ω, g (V ω) ∂P)) :=
    (ae_ball_iff hDc).2 fun g _ => h1 g
  filter_upwards [h2] with u hu g
  have hclose : ∀ (Q : Measure Ω) [IsProbabilityMeasure Q] (g g' : C(F, ℝ)) (j : ℕ),
      |∫ ω, g (V (S^[j] ω)) ∂Q - ∫ ω, g' (V (S^[j] ω)) ∂Q| ≤ dist g g' := by
    intro Q _ g g' j
    rw [← integral_sub (hint Q g j) (hint Q g' j)]
    have := norm_integral_le_of_norm_le_const (μ := Q)
      (f := fun ω => g (V (S^[j] ω)) - g' (V (S^[j] ω))) (C := dist g g')
      (Eventually.of_forall fun ω => by rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist _)
    simpa using this
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨g', hg', hgg⟩ := Metric.dense_iff.1 hD g (ε / 3) (by positivity)
  rw [Metric.mem_ball, dist_comm] at hg'
  obtain ⟨J₀, hJ₀⟩ := Metric.tendsto_atTop.1 (hu g' hgg) (ε / 3) (by positivity)
  refine ⟨J₀, fun J hJ => ?_⟩
  have h3 := hJ₀ J hJ
  have h4 := hclose P g g' 0
  have h5 : |(J : ℝ)⁻¹ * ∑ j ∈ Finset.range J, ∫ ω, g (V (S^[j] ω)) ∂(κ u)
      - (J : ℝ)⁻¹ * ∑ j ∈ Finset.range J, ∫ ω, g' (V (S^[j] ω)) ∂(κ u)| ≤ dist g g' := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_inv, Nat.abs_cast]
    rcases Nat.eq_zero_or_pos J with rfl | hJ
    · simp
    · have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
      rw [inv_mul_le_iff₀ hJ']
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _
        fun j _ => hclose (κ u) g g' j).trans ?_)
      simp
  rw [Real.dist_eq] at h3 ⊢
  simp only [Function.iterate_zero, id] at h4
  have h6 := abs_le.1 h4
  have h7 := abs_le.1 h5
  have h8 := abs_lt.1 h3
  exact abs_lt.2 ⟨by linarith [h6.1, h6.2, h7.1, h7.2, h8.1, h8.2],
    by linarith [h6.1, h6.2, h7.1, h7.2, h8.1, h8.2]⟩

/-- **Averages along times with bounded multiplicity.** -/
theorem sparse_average_le {c : ℕ → ℝ} (h0 : ∀ j, 0 ≤ c j) {A : ℝ}
    (hc : Tendsto (fun J : ℕ => (J : ℝ)⁻¹ * ∑ j ∈ Finset.range J, c j) atTop (𝓝 A)) {l : ℝ} (hl : 0 < l)
    {d : ℕ → ℕ} (hd : ∀ k k', k ≤ k' → d k = d k' → (k' : ℝ) - k ≤ l) {K : ℝ} (hdK : ∀ k, (d k : ℝ) ≤ k / l + K)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ N : ℕ in atTop,
    (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, c (d (k + 1)) ≤ (⌊l⌋₊ + 1) / l * A + η := by
  have hK0 : 0 ≤ K := by have := hdK 0; simp at this; exact le_trans (by positivity) this
  set J : ℕ → ℕ := fun N => ⌊(N : ℝ) / l + K⌋₊ + 1 with hJ
  have hJt : Tendsto J atTop atTop := by
    refine (tendsto_add_atTop_nat 1).comp (tendsto_nat_floor_atTop.comp ?_)
    exact tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.atTop_div_const hl)
  have hJN : Tendsto (fun N : ℕ => (J N : ℝ) / N) atTop (𝓝 (1 / l)) := by
    have h1 : Tendsto (fun N : ℕ => 1 / l + K * (N : ℝ)⁻¹) atTop (𝓝 (1 / l + K * 0)) :=
      (tendsto_natCast_atTop_atTop.inv_tendsto_atTop.const_mul K).const_add _
    have h2 : Tendsto (fun N : ℕ => 1 / l + (K + 1) * (N : ℝ)⁻¹) atTop (𝓝 (1 / l + (K + 1) * 0)) :=
      (tendsto_natCast_atTop_atTop.inv_tendsto_atTop.const_mul (K + 1)).const_add _
    rw [mul_zero, add_zero] at h1 h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with N hN
      have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      have h3 : (N : ℝ) / l + K < J N := by
        have := Nat.lt_floor_add_one ((N : ℝ) / l + K); rw [hJ]; push_cast; exact this
      rw [le_div_iff₀ hN']
      have e : (1 / l + K * (N : ℝ)⁻¹) * N = N / l + K := by field_simp
      rw [e]; exact h3.le
    · filter_upwards [eventually_gt_atTop 0] with N hN
      have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      have h3 : (J N : ℝ) ≤ N / l + (K + 1) := by
        have := Nat.floor_le (by positivity : 0 ≤ (N : ℝ) / l + K); rw [hJ]; push_cast; linarith
      rw [div_le_iff₀ hN']
      have e : (1 / l + (K + 1) * (N : ℝ)⁻¹) * N = N / l + (K + 1) := by field_simp
      rw [e]; exact h3
  have hcard : ∀ N j, ((Finset.range N).filter fun k => d (k + 1) = j).card ≤ ⌊l⌋₊ + 1 := by
    intro N j
    set s := (Finset.range N).filter fun k => d (k + 1) = j with hs
    rcases s.eq_empty_or_nonempty with h | h
    · rw [h]; simp
    · have h1 : s ⊆ Finset.Icc (s.min' h) (s.min' h + ⌊l⌋₊) := by
        intro k hk
        have h2 := s.min'_le k hk
        have h3 := (Finset.mem_filter.1 (s.min'_mem h)).2
        have h4 := (Finset.mem_filter.1 hk).2
        have h5 := hd (s.min' h + 1) (k + 1) (by omega) (h3.trans h4.symm)
        refine Finset.mem_Icc.2 ⟨h2, ?_⟩
        have h6 : ((k - s.min' h : ℕ) : ℝ) ≤ l := by
          rw [Nat.cast_sub h2]; push_cast at h5; linarith
        have := Nat.le_floor h6
        omega
      refine (Finset.card_le_card h1).trans ?_
      rw [Nat.card_Icc]; omega
  have hlim : Tendsto (fun N : ℕ => (⌊l⌋₊ + 1) * ((J N : ℝ) / N)
      * ((J N : ℝ)⁻¹ * ∑ j ∈ Finset.range (J N), c j)) atTop (𝓝 ((⌊l⌋₊ + 1) * (1 / l) * A)) :=
    (hJN.const_mul _).mul (hc.comp hJt)
  have hlt : (⌊l⌋₊ + 1) * (1 / l) * A < (⌊l⌋₊ + 1) / l * A + η := by
    rw [mul_one_div]; linarith
  filter_upwards [hlim.eventually (gt_mem_nhds hlt), eventually_gt_atTop 0] with N hN hN0
  refine le_trans ?_ hN.le
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  have hJ0 : (0 : ℝ) < J N := by exact_mod_cast Nat.succ_pos _
  have h1 : ∑ k ∈ Finset.range N, c (d (k + 1)) ≤ (⌊l⌋₊ + 1) * ∑ j ∈ Finset.range (J N), c j := by
    have hmaps : ∀ k ∈ Finset.range N, d (k + 1) ∈ Finset.range (J N) := by
      intro k hk
      have h2 : ((k + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Finset.mem_range.1 hk
      have h3 : (d (k + 1) : ℝ) ≤ N / l + K := (hdK (k + 1)).trans (by gcongr)
      exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor h3))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.1 hk).2], Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard N j) (h0 j)
  calc (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, c (d (k + 1))
      ≤ (N : ℝ)⁻¹ * ((⌊l⌋₊ + 1) * ∑ j ∈ Finset.range (J N), c j) := by gcongr
    _ = _ := by field_simp

/-- The depths `⌊k / l⌋` repeat a bounded number of times. -/
lemma floor_div_spread {l : ℝ} (hl : 0 < l) {k k' : ℕ} (h : ⌊(k : ℝ) / l⌋₊ = ⌊(k' : ℝ) / l⌋₊) :
    (k' : ℝ) - k ≤ l := by
  have h1 := Nat.floor_le (by positivity : 0 ≤ (k : ℝ) / l)
  have h2 := Nat.lt_floor_add_one ((k' : ℝ) / l)
  rw [← h] at h2
  have h3 : (k' : ℝ) / l < k / l + 1 := by linarith
  rw [div_lt_iff₀ hl, add_mul, div_mul_cancel₀ _ hl.ne'] at h3
  linarith

/-- The depths `⌈(k + q) / l⌉` repeat a bounded number of times. -/
lemma depth_spread {a b : ℝ} (hl : 0 < Real.logb b a) {q k k' : ℕ} (h : depth a b q k = depth a b q k') :
    (k' : ℝ) - k ≤ Real.logb b a := by
  rw [depth, depth] at h
  have h1 := Nat.le_ceil (((k' : ℝ) + q) / Real.logb b a)
  have h2 := Nat.ceil_lt_add_one (by positivity : 0 ≤ ((k : ℝ) + q) / Real.logb b a)
  rw [h] at h2
  have h3 : ((k' : ℝ) + q) / Real.logb b a < (k + q) / Real.logb b a + 1 := by linarith
  rw [div_lt_iff₀ hl, add_mul, div_mul_cancel₀ _ hl.ne'] at h3
  linarith

lemma depth_le {a b : ℝ} (hl : 0 < Real.logb b a) (q k : ℕ) :
    (depth a b q k : ℝ) ≤ k / Real.logb b a + (q / Real.logb b a + 1) := by
  have h2 := Nat.ceil_lt_add_one (by positivity : 0 ≤ ((k : ℝ) + q) / Real.logb b a)
  rw [depth]; rw [add_div] at h2 ⊢; linarith

end NormalityBeyondPisot
