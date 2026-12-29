import Conjectures.PisotRajchmanNormality.Overshoot
import Conjectures.PisotRajchmanNormality.Wiener
import Conjectures.PisotRajchmanNormality.Localize

/-!
# Oscillatory averages of powers and of lacunary sequences
-/

open MeasureTheory Filter Topology Finset
open scoped BoundedContinuousFunction

namespace PisotRajchmanNormality

variable {m : ℕ}

lemma eventually_avg_le {a : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ᶠ n in atTop, a n ≤ c) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ N in atTop, avg a N ≤ c + ε := by
  have h1 : Tendsto (avg fun n => max (a n - c) 0) atTop (𝓝 0) := by
    refine tendsto_avg (tendsto_const_nhds.congr' ?_)
    filter_upwards [h] with n hn
    rw [max_eq_right (by linarith)]
  filter_upwards [h1.eventually (gt_mem_nhds hε)] with N hN
  have h2 : avg a N ≤ avg (fun n => c + max (a n - c) 0) N := avg_mono fun n _ => by
    linarith [le_max_left (a n - c) 0]
  rw [avg_add] at h2
  linarith [avg_const_le hc N]

/-- The end of the argument when the Fourier transform tends to zero. -/
lemma tendsto_of_reduction_rajchman {μ : Measure ℝ} {b : ℝ} (hb : 1 < b) (hR : IsRajchman μ)
    {l : Fin m → ℝ} {ω : Code m} {s : ℕ → ℝ} (hs : Tendsto s atTop atTop) {z : ℕ → ℂ}
    {C A : ℝ} (hA : 0 < A)
    (h : ∀ k : ℕ, ∀ ε > 0, ∀ᶠ N in atTop, ‖avg z N‖ ≤ C * b ^ (-(k : ℝ))
      + avg (fun n => ‖ft μ (A * b ^ ((k : ℝ) - over l (s n - k) ω))‖) N + ε)
    (hl : ∀ j, 0 < l j) : Tendsto (avg z) atTop (𝓝 0) := by
  have hb0 : 0 < b := by linarith
  obtain ⟨-, L, -, -, hL, hL0⟩ := exists_len_bounds hl
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨T, hT⟩ : ∃ T : ℝ, ∀ t, T ≤ |t| → ‖ft μ t‖ ≤ ε / 8 := by
    have h1 : ∀ᶠ t in cocompact ℝ, ‖ft μ t‖ < ε / 8 := by
      have := (tendsto_zero_iff_norm_tendsto_zero.1 hR).eventually
        (gt_mem_nhds (show (0 : ℝ) < ε / 8 by positivity))
      exact this
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop] at h1
    obtain ⟨T, hT⟩ := eventually_atTop.1 (eventually_comap.1 h1)
    exact ⟨T, fun t ht => (hT _ ht t rfl).le⟩
  have hpow : Tendsto (fun k : ℕ => b ^ k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hb
  have h2 : Tendsto (fun k : ℕ => C * b ^ (-(k : ℝ))) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp hpow).const_mul C
    simpa [Real.rpow_neg hb0.le, Function.comp_def] using this
  have h3 : Tendsto (fun k : ℕ => A * b ^ (-L) * b ^ k) atTop atTop :=
    hpow.const_mul_atTop (by positivity)
  obtain ⟨k, hk1, hk2⟩ := ((h2.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 by positivity))).and
    (h3.eventually_ge_atTop T)).exists
  have h4 : ∀ᶠ n in atTop, ‖ft μ (A * b ^ ((k : ℝ) - over l (s n - k) ω))‖ ≤ ε / 8 := by
    filter_upwards [hs.eventually_ge_atTop (k : ℝ)] with n hn
    refine hT _ (hk2.trans ?_)
    rw [abs_of_pos (by positivity), mul_assoc, ← Real.rpow_natCast b k, ← Real.rpow_add hb0]
    gcongr
    · exact hb.le
    · linarith [over_le (l := l) (sub_nonneg.2 hn) hL0 hL ω]
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 ((h k (ε / 4) (by positivity)).and
    (eventually_avg_le (by positivity) h4 (show (0 : ℝ) < ε / 8 by positivity)))
  refine ⟨N0, fun N hN => ?_⟩
  obtain ⟨h5, h6⟩ := hN0 N (le_of_lt hN)
  rw [Real.dist_eq, sub_zero, abs_norm]
  linarith

/-- The end of the argument at integer levels when the overshoots equidistribute. -/
lemma tendsto_of_reduction_overshoot {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {b : ℝ} (hb : 1 < b) {p l : Fin m → ℝ} (hp : Weights p)
    (hl : ∀ j, 0 < l j) {ω : Code m} {z : ℕ → ℂ} {C A : ℝ} (hA : 0 < A)
    (h : ∀ k : ℕ, ∀ ε > 0, ∀ᶠ N in atTop, ‖avg z N‖ ≤ C * b ^ (-(k : ℝ))
      + avg (fun n : ℕ => ‖ft μ (A * b ^ ((k : ℝ) - over l (n - k) ω))‖) N + ε)
    (hω : Equidistributes (fun k : ℕ => over l k ω) (overLaw p l)) :
    Tendsto (avg z) atTop (𝓝 0) := by
  have hb0 : 0 < b := by linarith
  obtain ⟨-, L, -, -, hL, hL0⟩ := exists_len_bounds hl
  have hE := mean_pos hp hl
  let φ : ℕ → ℝ → ℝ := fun k u => ‖ft μ (A * b ^ ((k : ℝ) - u))‖
  have hφc : ∀ k, Continuous (φ k) := fun k => by
    have : Continuous fun u : ℝ => A * b ^ ((k : ℝ) - u) :=
      continuous_const.mul (Continuous.rpow (by fun_prop) (by fun_prop) fun _ => Or.inl hb0.ne')
    exact ((continuous_ft μ).comp this).norm
  let J : ℕ → ℝ := fun k => ∫ u, φ k u ∂overLaw p l
  have h1 : ∀ k : ℕ, Tendsto (avg fun n : ℕ => ‖ft μ (A * b ^ ((k : ℝ) - over l (n - k) ω))‖) atTop
      (𝓝 (J k)) := by
    intro k
    rw [← tendsto_avg_shift (C := 1) (fun n => by rw [norm_norm]; exact norm_ft_le μ _) k]
    have h2 := hω (.ofNormedAddCommGroup (φ k) (hφc k) 1 fun u => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_ft_le μ _)
    refine h2.congr fun N => avg_congr fun n _ => ?_
    simp [φ]
  have h2 : Tendsto J atTop (𝓝 0) := by
    have h3 := tendsto_log_average (μ := μ) hb hA hL0
    rw [Metric.tendsto_atTop]
    intro ε hε
    set E := ∑ j, p j * l j
    -- `x ≤ δ + x² / δ`
    set δ := ε * E / (2 * (L + 1)) with hδ
    have hδ0 : 0 < δ := by positivity
    obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.1 h3 (δ * (ε * E / 2)) (by positivity)
    refine ⟨N0, fun k hk => ?_⟩
    have h4 := hN0 k hk
    rw [Real.dist_eq, sub_zero] at h4 ⊢
    have h5 := (le_abs_self _).trans_lt h4
    have hJ0 : 0 ≤ J k := integral_nonneg fun u => norm_nonneg _
    rw [abs_of_nonneg hJ0]
    have h6 : J k = (∑ j, p j * ∫ u in (0)..(l j), φ k u) / E := integral_overLaw hp hl (hφc k)
    have h7 : ∀ j, ∫ u in (0)..(l j), φ k u ≤ ∫ u in (0)..L, φ k u := fun j =>
      intervalIntegral.integral_mono_interval le_rfl (hl j).le (hL j)
        (ae_of_all _ fun u => norm_nonneg _) ((hφc k).intervalIntegrable _ _)
    have h8 : ∫ u in (0)..L, φ k u ≤ ∫ u in (0)..L, (δ + δ⁻¹ * φ k u ^ 2) := by
      refine intervalIntegral.integral_mono_on hL0 ((hφc k).intervalIntegrable _ _)
        ((continuous_const.add (continuous_const.mul ((hφc k).pow 2))).intervalIntegrable _ _)
        fun u _ => ?_
      have h9 : 0 ≤ (φ k u - δ) ^ 2 + δ * φ k u := by
        have : 0 ≤ φ k u := norm_nonneg _
        positivity
      rw [← sub_nonneg]
      have h10 : δ + δ⁻¹ * φ k u ^ 2 - φ k u = δ⁻¹ * ((φ k u - δ) ^ 2 + δ * φ k u) := by
        field_simp; ring
      rw [h10]; positivity
    have h9 : ∫ u in (0)..L, (δ + δ⁻¹ * φ k u ^ 2)
        = L * δ + δ⁻¹ * ∫ u in (0)..L, φ k u ^ 2 := by
      have hi : IntervalIntegrable (fun u => δ⁻¹ * φ k u ^ 2) volume 0 L :=
        (continuous_const.mul ((hφc k).pow 2)).intervalIntegrable _ _
      rw [intervalIntegral.integral_add intervalIntegrable_const hi,
        intervalIntegral.integral_const_mul]
      simp
    have h10 : δ⁻¹ * ∫ u in (0)..L, φ k u ^ 2 < ε * E / 2 := by
      rw [inv_mul_lt_iff₀ hδ0]; exact h5
    have h11 : L * δ ≤ ε * E / 2 := by
      have : L * δ ≤ (L + 1) * δ := by nlinarith
      refine this.trans (le_of_eq ?_)
      rw [hδ]; field_simp
    rw [h6, div_lt_iff₀ hE]
    calc _ ≤ ∑ j, p j * ∫ u in (0)..L, φ k u := sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (h7 j) (hp.pos j).le
      _ = ∫ u in (0)..L, φ k u := by rw [← sum_mul, hp.sum, one_mul]
      _ < _ := by linarith
  have h3 : Tendsto (fun k : ℕ => C * b ^ (-(k : ℝ))) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hb)).const_mul C
    simpa [Real.rpow_neg hb0.le, Function.comp_def] using this
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop']
  intro ε hε
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨k, hk1, hk2⟩ := ((h3.eventually (gt_mem_nhds hε4)).and
    (h2.eventually (gt_mem_nhds hε4))).exists
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 ((h k (ε / 4) hε4).and
    ((h1 k).eventually (gt_mem_nhds (show J k < J k + ε / 4 by linarith))))
  refine ⟨N0, fun N hN => ?_⟩
  obtain ⟨h5, h6⟩ := hN0 N (le_of_lt hN)
  rw [Real.dist_eq, sub_zero, abs_norm]
  linarith

/-- From codes to points. -/
lemma IsSelfSimilar.ae_of_code {μ : Measure ℝ} {p r t : Fin m → ℝ} (h : IsSelfSimilar μ p r t)
    {Ψ : ℕ → ℝ → ℝ} (hΨ : ∀ n, Continuous (Ψ n))
    (hω : ∀ᵐ ω ∂codeLaw p, Tendsto (avg fun n => ex (Ψ n (pt r t ω))) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, Tendsto (avg fun n => ex (Ψ n x)) atTop (𝓝 0) := by
  have hm : MeasurableSet {x | Tendsto (avg fun n => ex (Ψ n x)) atTop (𝓝 0)} := by
    refine measurableSet_tendsto (f := fun N x => avg (fun n => ex (Ψ n x)) N) _ fun N => ?_
    unfold avg
    exact (Finset.measurable_sum _ fun n _ => (continuous_ex.comp (hΨ n)).measurable).const_smul _
  rw [← h.map_pt]
  exact (ae_map_iff (measurable_pt r t).aemeasurable hm).2 hω

/-- **Averages at the largest frequency.** `i₀` is the index of the strictly largest base. The
other bases need not be ordered. -/
theorem powers_average {μ : Measure ℝ} {p r t : Fin m → ℝ} (h : IsSelfSimilar μ p r t)
    [NullSingletonClass μ] {ι : Type*} [Fintype ι] {b c : ι → ℝ} {i₀ : ι} (hb : ∀ i, 1 < b i)
    (hlt : ∀ i, i ≠ i₀ → b i < b i₀) (hc : c i₀ ≠ 0) {U : ι → Set ℝ} (hU : ∀ i, IsOpen (U i))
    (hKU : ∀ i, μ.support ⊆ U i) {f : ι → ℝ → ℝ} (hf : ∀ i, ContDiffOn ℝ 1 (f i) (U i))
    (hd : ∀ᵐ x ∂μ, deriv (f i₀) x ≠ 0)
    (hcase : IsRajchman μ ∨ ∃ j, Irrational (Real.logb (b i₀) |r j|)) :
    ∀ᵐ x ∂μ, Tendsto (avg fun n => ex (∑ i, c i * b i ^ n * f i x)) atTop (𝓝 0) := by
  classical
  have h1 := h.prob
  choose F C hC0 hlip hF using fun i =>
    exists_global h.isCompact_support (hU i) (hKU i) (hf i)
  have hb0 : ∀ i, 0 < b i := fun i => by linarith [hb i]
  set β := b i₀ with hβ
  have hβ1 : 1 < β := hb i₀
  have hble : ∀ i, b i ≤ β := fun i => by
    by_cases hi : i = i₀
    · rw [hi]
    · exact (hlt i hi).le
  let Ψ : ℕ → ℝ → ℝ := fun n x => ∑ i, c i * b i ^ n * F i x
  set D := ∑ i, |c i| * C i with hD
  have hlipΨ : ∀ n x y, |Ψ n x - Ψ n y| ≤ D * β ^ ((n : ℕ) : ℝ) * |x - y| := by
    intro n x y
    simp only [Ψ, ← sum_sub_distrib, ← mul_sub]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [hD, sum_mul, sum_mul, Real.rpow_natCast]
    refine sum_le_sum fun i _ => ?_
    rw [abs_mul, abs_mul, abs_of_pos (pow_pos (hb0 i) n)]
    calc _ ≤ |c i| * β ^ n * (C i * |x - y|) := by
          have := hlip i x y
          have := hble i
          have := (hb0 i).le
          gcongr
      _ = _ := by ring
  have hlin : ∀ᵐ x ∂μ, ∃ A : ℝ, A ≠ 0 ∧ ∀ R : ℝ, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∃ σ : ℝ, |σ| = 1 ∧
      ∀ z, |z - x| ≤ R * β ^ (-(n : ℝ)) →
        |Ψ n z - Ψ n x - A * σ * β ^ (n : ℝ) * (z - x)| ≤ ε := by
    filter_upwards [hd, Measure.support_mem_ae] with x hx hxK
    refine ⟨c i₀ * deriv (f i₀) x, mul_ne_zero hc hx, fun R ε hε => ?_⟩
    have hder := (hasDerivAt_iff_isLittleO.1 (hF i₀ x hxK).2)
    set η := ε / (2 * (|c i₀| * (|R| + 1))) with hη
    have hc' := abs_pos.2 hc
    have hη0 : 0 < η := by positivity
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 (hder.def hη0)
    have hβn : Tendsto (fun n : ℕ => R * β ^ (-(n : ℝ))) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hβ1)).const_mul R
      simpa [Real.rpow_neg (hb0 i₀).le, Function.comp_def] using this
    have hslow : Tendsto (fun n : ℕ => ∑ i ∈ univ.erase i₀, |c i| * C i * |R| * (b i / β) ^ n) atTop
        (𝓝 0) := by
      have : Tendsto (fun n : ℕ => ∑ i ∈ univ.erase i₀, |c i| * C i * |R| * (b i / β) ^ n) atTop
          (𝓝 (∑ i ∈ univ.erase i₀, |c i| * C i * |R| * 0)) := by
        refine tendsto_finsetSum _ fun i hi => (tendsto_pow_atTop_nhds_zero_of_lt_one
          (div_nonneg (hb0 i).le (hb0 i₀).le) ?_).const_mul _
        exact (div_lt_one (hb0 i₀)).2 (hlt i (ne_of_mem_erase hi))
      simpa using this
    filter_upwards [hβn.eventually (gt_mem_nhds hδ),
      hslow.eventually (gt_mem_nhds (half_pos hε))] with n hn1 hn2
    refine ⟨1, abs_one, fun z hz => ?_⟩
    have hβ0 : 0 < β ^ n := pow_pos (hb0 i₀) n
    rw [Real.rpow_neg (hb0 i₀).le, Real.rpow_natCast] at hz hn1
    have hz' : |z - x| ≤ |R| * (β ^ n)⁻¹ := hz.trans (by gcongr; exact le_abs_self R)
    have e1 : Ψ n z - Ψ n x - c i₀ * deriv (f i₀) x * 1 * β ^ (n : ℝ) * (z - x)
        = c i₀ * β ^ n * (F i₀ z - F i₀ x - (z - x) * deriv (f i₀) x)
          + ∑ i ∈ univ.erase i₀, c i * b i ^ n * (F i z - F i x) := by
      simp only [Ψ, ← sum_sub_distrib, ← mul_sub]
      rw [← add_sum_erase _ _ (mem_univ i₀), Real.rpow_natCast]; ring
    rw [e1]
    have e2 : |F i₀ z - F i₀ x - (z - x) * deriv (f i₀) x| ≤ η * |z - x| := by
      have := hδ' (y := z) (by rw [Real.dist_eq]; exact hz.trans_lt hn1)
      simpa using this
    have e3 : |c i₀ * β ^ n * (F i₀ z - F i₀ x - (z - x) * deriv (f i₀) x)| ≤ ε / 2 := by
      rw [abs_mul, abs_mul, abs_of_pos hβ0]
      calc _ ≤ |c i₀| * β ^ n * (η * (|R| * (β ^ n)⁻¹)) := by
            gcongr; exact e2.trans (by gcongr)
        _ = |c i₀| * |R| * η := by field_simp
        _ ≤ |c i₀| * (|R| + 1) * η := by gcongr; linarith
        _ = ε / 2 := by rw [hη]; field_simp
    have e4 : |∑ i ∈ univ.erase i₀, c i * b i ^ n * (F i z - F i x)| ≤ ε / 2 := by
      refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)).trans hn2.le
      rw [abs_mul, abs_mul, abs_of_pos (pow_pos (hb0 i) n)]
      calc _ ≤ |c i| * b i ^ n * (C i * (|R| * (β ^ n)⁻¹)) := by
            have := pow_pos (hb0 i) n
            gcongr
            exact (hlip i z x).trans (mul_le_mul_of_nonneg_left hz' (hC0 i))
        _ = _ := by rw [div_pow]; ring
    exact (abs_add_le _ _).trans (by linarith)
  have hD0 : 0 ≤ D := sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hC0 i)
  have hΨc : ∀ n, Continuous (Ψ n) := fun n => by
    refine (LipschitzWith.of_dist_le_mul (K := (D * β ^ (n : ℝ)).toNNReal)
      fun x y => ?_).continuous
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by have := hb0 i₀; positivity)]
    exact hlipΨ n x y
  have hl := lens_pos hβ1 h.ratio_ne h.ratio_lt
  obtain ⟨C', hred⟩ := ae_reduction h hβ1 (s := fun n => (n : ℝ)) (fun m n _ => le_rfl) hD0
    hlipΨ hlin
  have hcode : ∀ᵐ ω ∂codeLaw p, Tendsto (avg fun n => ex (Ψ n (pt r t ω))) atTop (𝓝 0) := by
    rcases hcase with hR | ⟨j, hj⟩
    · filter_upwards [hred] with ω hω
      obtain ⟨A, hA, hω⟩ := hω
      exact tendsto_of_reduction_rajchman hβ1 hR tendsto_natCast_atTop_atTop hA hω hl
    · filter_upwards [hred, ae_equidistributes_over h.weights hl (j₀ := j) hj.neg] with ω hω hω'
      obtain ⟨A, hA, hω⟩ := hω
      exact tendsto_of_reduction_overshoot hβ1 h.weights hl hA hω hω'
  filter_upwards [h.ae_of_code hΨc hcode, Measure.support_mem_ae] with x hx hxK
  refine hx.congr fun N => avg_congr fun n _ => ?_
  simp only [Ψ, (hF _ x hxK).1]

/-- **Lacunary sequences.** For a Rajchman self-similar probability and any fixed nonzero real
sequence growing at least geometrically, the values `lam n * f x` are uniformly distributed modulo
one for almost every `x`. -/
theorem lacunary_equidistributes {μ : Measure ℝ} {p r t : Fin m → ℝ} (h : IsSelfSimilar μ p r t)
    (hR : IsRajchman μ) {b : ℝ} (hb : 1 < b) {lam : ℕ → ℝ} (h0 : ∀ n, lam n ≠ 0)
    (hlam : ∀ n, b ≤ |lam (n + 1)| / |lam n|) {U : Set ℝ} (hU : IsOpen U) (hKU : μ.support ⊆ U)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f U) (hd : ∀ᵐ x ∂μ, deriv f x ≠ 0) :
    ∀ᵐ x ∂μ, Equidistributes (fun n => ((lam n * f x : ℝ) : UnitAddCircle)) volume := by
  have h1 := h.prob
  have hb0 : 0 < b := by linarith
  obtain ⟨F, C, hC0, hlip, hF⟩ := exists_global h.isCompact_support hU hKU hf
  simp only [equidistributes_circle_iff]
  refine ae_all_iff.2 fun a => ?_
  by_cases ha : a = 0
  · exact ae_of_all _ fun _ h => absurd ha h
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  set s : ℕ → ℝ := fun n => Real.logb b |lam n| with hs
  have hbs : ∀ n, b ^ s n = |lam n| := fun n =>
    Real.rpow_logb hb0 hb.ne' (abs_pos.2 (h0 n))
  have hs1 : ∀ n, s n + 1 ≤ s (n + 1) := by
    intro n
    have h2 := Real.logb_le_logb_of_le hb hb0 (hlam n)
    rw [Real.logb_self_eq_one hb, Real.logb_div (abs_ne_zero.2 (h0 _)) (abs_ne_zero.2 (h0 _))] at h2
    simp only [hs]; linarith
  have hsd : ∀ m n : ℕ, m ≤ n → (n : ℝ) - m ≤ s n - s m := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n _ ih => push_cast; linarith [hs1 n]
  have hst : Tendsto s atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_)
      (tendsto_atTop_add_const_right atTop (s 0) (tendsto_natCast_atTop_atTop (R := ℝ)))
    have := hsd 0 n (Nat.zero_le n)
    push_cast at this; linarith
  let Ψ : ℕ → ℝ → ℝ := fun n x => a * (lam n * F x)
  have hlipΨ : ∀ n x y, |Ψ n x - Ψ n y| ≤ |(a : ℝ)| * C * b ^ s n * |x - y| := by
    intro n x y
    simp only [Ψ, ← mul_sub]
    rw [abs_mul, abs_mul, hbs]
    calc _ ≤ |(a : ℝ)| * (|lam n| * (C * |x - y|)) := by gcongr; exact hlip x y
      _ = _ := by ring
  have hlin : ∀ᵐ x ∂μ, ∃ A : ℝ, A ≠ 0 ∧ ∀ R : ℝ, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∃ σ : ℝ, |σ| = 1 ∧
      ∀ z, |z - x| ≤ R * b ^ (-s n) →
        |Ψ n z - Ψ n x - A * σ * b ^ s n * (z - x)| ≤ ε := by
    filter_upwards [hd, Measure.support_mem_ae] with x hx hxK
    refine ⟨a * deriv f x, mul_ne_zero ha' hx, fun R ε hε => ?_⟩
    have hder := (hasDerivAt_iff_isLittleO.1 (hF x hxK).2)
    have hc' := abs_pos.2 ha'
    set η := ε / (|(a : ℝ)| * (|R| + 1)) with hη
    have hη0 : 0 < η := by positivity
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 (hder.def hη0)
    have hβn : Tendsto (fun n : ℕ => R * b ^ (-s n)) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_atBot_of_base_gt_one b hb).comp
        (tendsto_neg_atTop_atBot.comp hst)).const_mul R
    filter_upwards [hβn.eventually (gt_mem_nhds hδ)] with n hn1
    have hl0 := abs_pos.2 (h0 n)
    refine ⟨SignType.sign (lam n), ?_, fun z hz => ?_⟩
    · rcases (h0 n).lt_or_gt with h3 | h3 <;> simp [h3]
    have hz' : |z - x| ≤ |R| * |lam n|⁻¹ := by
      refine hz.trans ?_
      rw [Real.rpow_neg hb0.le, hbs]; gcongr; exact le_abs_self R
    have e1 : Ψ n z - Ψ n x - a * deriv f x * (SignType.sign (lam n) : ℝ) * b ^ s n * (z - x)
        = a * lam n * (F z - F x - (z - x) * deriv f x) := by
      rw [hbs]
      have : (SignType.sign (lam n) : ℝ) * |lam n| = lam n := sign_mul_abs _
      simp only [Ψ]
      calc _ = a * (lam n * F z) - a * (lam n * F x)
            - a * deriv f x * ((SignType.sign (lam n) : ℝ) * |lam n|) * (z - x) := by ring
        _ = _ := by rw [this]; ring
    have e2 : |F z - F x - (z - x) * deriv f x| ≤ η * |z - x| := by
      have := hδ' (y := z) (by rw [Real.dist_eq]; exact hz.trans_lt hn1)
      simpa using this
    rw [e1, abs_mul, abs_mul]
    calc _ ≤ |(a : ℝ)| * |lam n| * (η * (|R| * |lam n|⁻¹)) := by
          gcongr; exact e2.trans (by gcongr)
      _ = |(a : ℝ)| * |R| * η := by field_simp
      _ ≤ |(a : ℝ)| * (|R| + 1) * η := by gcongr; linarith
      _ = ε := by rw [hη]; field_simp
  have hΨc : ∀ n, Continuous (Ψ n) := fun n => by
    refine (LipschitzWith.of_dist_le_mul (K := (|(a : ℝ)| * C * b ^ s n).toNNReal)
      fun x y => ?_).continuous
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    exact hlipΨ n x y
  have hl := lens_pos hb h.ratio_ne h.ratio_lt
  obtain ⟨C', hred⟩ := ae_reduction h hb hsd (by positivity) hlipΨ hlin
  have hcode : ∀ᵐ ω ∂codeLaw p, Tendsto (avg fun n => ex (Ψ n (pt r t ω))) atTop (𝓝 0) := by
    filter_upwards [hred] with ω hω
    obtain ⟨A, hA, hω⟩ := hω
    exact tendsto_of_reduction_rajchman hb hR hst hA hω hl
  filter_upwards [h.ae_of_code hΨc hcode, Measure.support_mem_ae] with x hx hxK _
  refine hx.congr fun N => avg_congr fun n _ => ?_
  simp only [Ψ, (hF x hxK).1]

end PisotRajchmanNormality
