import Conjectures.PythagoreanAverages.Aperiodic

/-!
# Pythagorean averages: vectors with pretentious spectrum

Two characterizations.  The spectral measure of a vector gives no mass to the pretentious phases
if and only if the vector has mean zero along every arithmetic progression.  The spectral measure
is carried by the pretentious phases if and only if the translates of the vector are nearly
constant in mean square on suitable windows of the progressions `K! n + 1`.
-/

noncomputable section

namespace PythagoreanAverages

open Finset Filter MeasureTheory Topology
open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The translates of `f` have mean zero along every arithmetic progression of positive step. -/
def MeanZero (U : Rep H) (f : H) : Prop :=
  ∀ a : ℕ, 0 < a → ∀ b : ℕ,
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ • ∑ n ∈ Icc 1 N, U.op (pr (a * n + b)) f) atTop (𝓝 0)

theorem norm_smul_sum_sq {U : Rep H} {f : H} {ν : Measure Phase} (hν : IsSpec U f ν)
    (S : Finset ℕ) (r : ℝ) (g : ℕ → PosRat) :
    ‖r • ∑ n ∈ S, U.op (g n) f‖ ^ 2 = ∫ ξ, ‖(r : ℂ) * ∑ n ∈ S, (ξ (g n) : ℂ)‖ ^ 2 ∂ν := by
  have h := hν.norm_sum_sq S (fun _ => (r : ℂ)) g
  have h1 : ∑ n ∈ S, (r : ℂ) • U.op (g n) f = r • ∑ n ∈ S, U.op (g n) f := by
    rw [smul_sum]; rfl
  rw [h1] at h
  rw [h]
  simp only [mul_sum]

theorem measurable_phaseSum (S : Finset ℕ) (r : ℂ) (g : ℕ → PosRat) :
    Measurable fun ξ : Phase => r * ∑ n ∈ S, (ξ (g n) : ℂ) :=
  measurable_const.mul (Finset.measurable_sum _ fun _ _ => measurable_eval _)

theorem norm_mean_le (S : Finset ℕ) (z : ℕ → ℂ) (hz : ∀ n ∈ S, ‖z n‖ ≤ 1) :
    ‖((S.card : ℂ))⁻¹ * ∑ n ∈ S, z n‖ ≤ 1 := by
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  rcases Nat.eq_zero_or_pos S.card with h | h
  · rw [h]; simp
  rw [inv_mul_le_iff₀ (by exact_mod_cast h), mul_one]
  exact (norm_sum_le_of_le _ hz).trans (by simp)

/-- A vector whose spectral measure gives no mass to the pretentious phases has mean zero along
every arithmetic progression. -/
theorem meanZero_of_spec (hFKM : FKMTheorem) {U : Rep H} {f : H}
    (h : specMeasure U f pretSet = 0) : MeanZero U f := by
  intro a ha b
  have hν := isSpec_specMeasure U f
  set ν := specMeasure U f
  have h1 : Tendsto (fun N : ℕ => ∫ ξ, ‖(((N : ℝ)⁻¹ : ℝ) : ℂ) *
      ∑ n ∈ Icc 1 N, (ξ (pr (a * n + b)) : ℂ)‖ ^ 2 ∂ν) atTop (𝓝 (∫ _ : Phase, (0 : ℝ) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun N => ?_)
      (integrable_const _) (fun N => .of_forall fun ξ => ?_) ?_
    · exact ((measurable_phaseSum _ _ _).norm.pow_const 2).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      have := norm_mean_le (Icc 1 N) (fun n => (ξ (pr (a * n + b)) : ℂ)) fun n _ =>
        (norm_phase _ _).le
      rw [Nat.card_Icc, Nat.add_sub_cancel] at this
      push_cast
      exact pow_le_one₀ (norm_nonneg _) this
    · have h2 : ∀ᵐ ξ ∂ν, ξ ∉ pretSet := measure_eq_zero_iff_ae_notMem.mp h
      filter_upwards [h2] with ξ hξ
      have h3 := ((mean_progression hFKM hξ ha b).norm).pow 2
      rw [norm_zero, zero_pow two_ne_zero] at h3
      refine h3.congr fun N => ?_
      push_cast; rfl
  rw [integral_zero] at h1
  have h4 := (Real.continuous_sqrt.tendsto 0).comp h1
  rw [Real.sqrt_zero] at h4
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (h4.congr fun N => ?_)
  simp only [Function.comp]
  rw [← norm_smul_sum_sq hν, Real.sqrt_sq (norm_nonneg _)]

/-- The mean of a phase over a window of `K! n + 1`. -/
def winMean (K j : ℕ) (ξ : Phase) : ℂ :=
  ((j : ℝ)⁻¹ : ℝ) * ∑ n ∈ window K j, (ξ (pr (K.factorial * n + 1)) : ℂ)

theorem measurable_winMean (K j : ℕ) : Measurable (winMean K j) := measurable_phaseSum _ _ _

/-- For a pretentious phase the means over the windows stay away from zero. -/
theorem half_le_winMean {ξ : Phase} (hξ : ξ ∈ pretSet) :
    ∃ K, ∀ᶠ j in atTop, 1 / 2 ≤ ‖winMean K j ξ‖ := by
  obtain ⟨K, hK⟩ := pret_window hξ (show (0 : ℝ) < 1 / 4 by norm_num)
  refine ⟨K, ?_⟩
  filter_upwards [hK K le_rfl, eventually_ge_atTop 1] with j ⟨z, hz, h⟩ hj
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have h1 : z - winMean K j ξ = ((j : ℝ)⁻¹ : ℝ) * ∑ n ∈ window K j,
      (z - ξ (pr (K.factorial * n + 1))) := by
    rw [sum_sub_distrib, sum_const, card_window, mul_sub, nsmul_eq_mul, winMean]
    have : (j : ℂ) ≠ 0 := by exact_mod_cast hj0.ne'
    push_cast; rw [← mul_assoc, inv_mul_cancel₀ this, one_mul]
  have h2 : ‖z - winMean K j ξ‖ ^ 2 ≤ 1 / 4 := by
    rw [h1, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h3 : ‖∑ n ∈ window K j, (z - ξ (pr (K.factorial * n + 1)))‖ ^ 2 ≤ j * (1 / 4 * j) := by
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
      refine (sq_sum_le_card_mul_sum_sq).trans ?_
      rw [card_window]
      refine mul_le_mul_of_nonneg_left ?_ hj0.le
      refine le_trans (le_of_eq (sum_congr rfl fun n _ => ?_)) h
      rw [norm_sub_rev]; rfl
    calc _ ≤ ((j : ℝ)⁻¹) ^ 2 * (j * (1 / 4 * j)) := by gcongr
      _ = 1 / 4 := by field_simp
  have h3 : ‖z - winMean K j ξ‖ ≤ 1 / 2 := by
    refine le_of_sq_le_sq (h2.trans (by norm_num)) (by norm_num)
  have h4 := norm_sub_norm_le z (winMean K j ξ)
  rw [hz] at h4; linarith

theorem measure_le_of_sq_integral {ν : Measure Phase} [IsFiniteMeasure ν] {F : Phase → ℝ}
    (hF : Integrable F ν) (h0 : ∀ ξ, 0 ≤ F ξ) {S : Set Phase} (hS : MeasurableSet S) {c : ℝ}
    (hc : 0 < c) (h : ∀ ξ ∈ S, c ≤ F ξ) : ν.real S ≤ c⁻¹ * ∫ ξ, F ξ ∂ν := by
  have h1 : c * ν.real S ≤ ∫ ξ, F ξ ∂ν := by
    calc c * ν.real S = ∫ _ in S, c ∂ν := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ξ in S, F ξ ∂ν := setIntegral_mono_on (integrable_const _).integrableOn
          hF.integrableOn hS h
      _ ≤ _ := setIntegral_le_integral hF (.of_forall h0)
  rwa [le_inv_mul_iff₀ hc]

theorem norm_winMean_le (K j : ℕ) (ξ : Phase) : ‖winMean K j ξ‖ ≤ 1 := by
  have := norm_mean_le (window K j) (fun n => (ξ (pr (K.factorial * n + 1)) : ℂ)) fun n _ =>
    (norm_phase _ _).le
  rw [card_window] at this
  unfold winMean; push_cast; exact this

theorem integrable_winMean_sq (ν : Measure Phase) [IsFiniteMeasure ν] (K j : ℕ) :
    Integrable (fun ξ => ‖winMean K j ξ‖ ^ 2) ν :=
  Integrable.of_bound ((measurable_winMean K j).norm.pow_const 2).aestronglyMeasurable 1
    (.of_forall fun ξ => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (norm_nonneg _) (norm_winMean_le K j ξ))

/-- A vector with mean zero along every arithmetic progression has a spectral measure that gives
no mass to the pretentious phases.  This direction uses no published input. -/
theorem spec_of_meanZero {U : Rep H} {f : H} (h : MeanZero U f) :
    specMeasure U f pretSet = 0 := by
  have hν := isSpec_specMeasure U f
  set ν := specMeasure U f
  let S : ℕ → ℕ → Set Phase := fun K J => ⋂ j ≥ J, {ξ | 1 / 2 ≤ ‖winMean K j ξ‖}
  have hSm : ∀ K J, MeasurableSet (S K J) := fun K J => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_le measurable_const (measurable_winMean K j).norm
  have hsub : pretSet ⊆ ⋃ K, ⋃ J, S K J := by
    intro ξ hξ
    obtain ⟨K, hK⟩ := half_le_winMean hξ
    obtain ⟨J, hJ⟩ := eventually_atTop.mp hK
    exact Set.mem_iUnion₂.mpr ⟨K, J, Set.mem_iInter₂.mpr hJ⟩
  refine measure_mono_null hsub (measure_iUnion_null fun K => measure_iUnion_null fun J => ?_)
  have h1 := tendsto_window (h K.factorial (Nat.factorial_pos K) 1) K
  have h2 : Tendsto (fun j : ℕ => ∫ ξ, ‖winMean K j ξ‖ ^ 2 ∂ν) atTop (𝓝 0) := by
    have h3 := h1.norm.pow 2
    rw [norm_zero, zero_pow two_ne_zero] at h3
    exact h3.congr fun j => norm_smul_sum_sq hν _ _ _
  have h3 : ν.real (S K J) ≤ 0 := by
    refine ge_of_tendsto (x := atTop) (by
      have h6 := h2.const_mul ((1 / 4 : ℝ)⁻¹)
      rwa [mul_zero] at h6) ?_
    filter_upwards [eventually_ge_atTop J] with j hj
    refine measure_le_of_sq_integral (integrable_winMean_sq ν K j) (fun _ => sq_nonneg _)
      (hSm K J) (c := 1 / 4) (by norm_num) fun ξ hξ => ?_
    have h4 : 1 / 2 ≤ ‖winMean K j ξ‖ := Set.mem_iInter₂.mp hξ j hj
    nlinarith
  have h5 := le_antisymm h3 measureReal_nonneg
  exact (measureReal_eq_zero_iff).mp h5

/-! ### Near constancy on windows -/

/-- The total oscillation of the translates of a vector over a window of `K! n + 1`. -/
def osc (U : Rep H) (f : H) (K j : ℕ) : ℝ :=
  ∑ m ∈ window K j, ∑ n ∈ window K j,
    ‖U.op (pr (K.factorial * m + 1)) f - U.op (pr (K.factorial * n + 1)) f‖ ^ 2

/-- The translates of `f` are nearly constant in mean square on the windows `(K j, K j + j]` of
the progressions `K! n + 1`. -/
def NearConst (U : Rep H) (f : H) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K₀, ∀ K, K₀ ≤ K → ∀ᶠ j : ℕ in atTop, osc U f K j ≤ ε * (j : ℝ) ^ 2

/-- The oscillation of a phase over a window. -/
def phaseOsc (K j : ℕ) (ξ : Phase) : ℝ :=
  ∑ m ∈ window K j, ∑ n ∈ window K j,
    ‖(ξ (pr (K.factorial * m + 1)) : ℂ) - ξ (pr (K.factorial * n + 1))‖ ^ 2

theorem measurable_phaseOsc (K j : ℕ) : Measurable (phaseOsc K j) :=
  Finset.measurable_sum _ fun _ _ => Finset.measurable_sum _ fun _ _ =>
    ((measurable_eval _).sub (measurable_eval _)).norm.pow_const 2

theorem phaseOsc_nonneg (K j : ℕ) (ξ : Phase) : 0 ≤ phaseOsc K j ξ :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem phaseOsc_le (K j : ℕ) (ξ : Phase) : phaseOsc K j ξ ≤ 4 * (j : ℝ) ^ 2 := by
  have h : ∀ a b : PosRat, ‖(ξ a : ℂ) - ξ b‖ ^ 2 ≤ 4 := fun a b => by
    have h1 : ‖(ξ a : ℂ) - ξ b‖ ≤ 2 := (norm_sub_le _ _).trans (by
      rw [norm_phase, norm_phase]; norm_num)
    nlinarith [norm_nonneg ((ξ a : ℂ) - ξ b)]
  refine (sum_le_sum fun m _ => sum_le_sum fun n _ => h _ _).trans (le_of_eq ?_)
  simp only [sum_const, card_window, nsmul_eq_mul]; ring

theorem integrable_phaseOsc (ν : Measure Phase) [IsFiniteMeasure ν] (K j : ℕ) :
    Integrable (phaseOsc K j) ν :=
  Integrable.of_bound (measurable_phaseOsc K j).aestronglyMeasurable (4 * (j : ℝ) ^ 2)
    (.of_forall fun ξ => by
      rw [Real.norm_of_nonneg (phaseOsc_nonneg _ _ _)]; exact phaseOsc_le K j ξ)

theorem osc_eq {U : Rep H} {f : H} {ν : Measure Phase} (hν : IsSpec U f ν) (K j : ℕ) :
    osc U f K j = ∫ ξ, phaseOsc K j ξ ∂ν := by
  have := hν.finite
  have hint : ∀ a b : PosRat, Integrable (fun ξ : Phase => ‖(ξ a : ℂ) - ξ b‖ ^ 2) ν := fun a b =>
    Integrable.of_bound (((measurable_eval a).sub (measurable_eval b)).norm.pow_const
      2).aestronglyMeasurable 4 (.of_forall fun ξ => by
        have h1 : ‖(ξ a : ℂ) - ξ b‖ ≤ 2 := (norm_sub_le _ _).trans (by
          rw [norm_phase, norm_phase]; norm_num)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [norm_nonneg ((ξ a : ℂ) - ξ b)])
  unfold osc phaseOsc
  rw [integral_finsetSum _ fun m _ => integrable_finsetSum _ fun n _ => hint _ _]
  refine sum_congr rfl fun m _ => ?_
  rw [integral_finsetSum _ fun n _ => hint _ _]
  exact sum_congr rfl fun n _ => hν.norm_sub_sq _ _

theorem phaseOsc_of_near {K j : ℕ} {ξ : Phase} {z : ℂ} {ε : ℝ}
    (h : ∑ n ∈ window K j, ‖phaseFun ξ (K.factorial * n + 1) - z‖ ^ 2 ≤ ε * j) :
    phaseOsc K j ξ ≤ 4 * ε * (j : ℝ) ^ 2 := by
  have h1 : phaseOsc K j ξ ≤ ∑ m ∈ window K j, ∑ n ∈ window K j,
      (2 * ‖phaseFun ξ (K.factorial * m + 1) - z‖ ^ 2 +
        2 * ‖phaseFun ξ (K.factorial * n + 1) - z‖ ^ 2) := by
    refine sum_le_sum fun m _ => sum_le_sum fun n _ => ?_
    have := norm_sub_sq_le (phaseFun ξ (K.factorial * m + 1)) z (phaseFun ξ (K.factorial * n + 1))
    rwa [norm_sub_rev z] at this
  refine h1.trans ?_
  simp only [sum_add_distrib, sum_const, card_window, nsmul_eq_mul, ← mul_sum]
  nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

theorem phaseOsc_ge {K j : ℕ} (hj : 0 < j) {ξ : Phase} (h : ‖winMean K j ξ‖ ≤ 1 / 2) :
    (j : ℝ) ^ 2 ≤ phaseOsc K j ξ := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  set a : ℕ → ℂ := fun n => (ξ (pr (K.factorial * n + 1)) : ℂ) with ha
  have h1 : ∀ m n, ‖a m - a n‖ ^ 2 = 2 - 2 * (a m * conj (a n)).re := fun m n => by
    rw [Complex.sq_norm, Complex.normSq_sub, ← Complex.sq_norm, ← Complex.sq_norm]
    simp only [ha, norm_phase]; ring
  have h2 : phaseOsc K j ξ = 2 * (j : ℝ) ^ 2 - 2 * ‖∑ n ∈ window K j, a n‖ ^ 2 := by
    have h3 : ((‖∑ n ∈ window K j, a n‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ window K j, ∑ n ∈ window K j, a m * conj (a n) := by
      rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum]
    have h4 := congrArg Complex.re h3
    rw [Complex.ofReal_re, Complex.re_sum] at h4
    simp only [Complex.re_sum] at h4
    unfold phaseOsc
    simp only [show ∀ m n, ‖(ξ (pr (K.factorial * m + 1)) : ℂ) - ξ (pr (K.factorial * n + 1))‖ ^ 2 =
      2 - 2 * (a m * conj (a n)).re from h1, sum_sub_distrib, sum_const, card_window, nsmul_eq_mul,
      ← mul_sum]
    rw [h4]; ring
  have h3 : ‖∑ n ∈ window K j, a n‖ ≤ 1 / 2 * j := by
    unfold winMean at h
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ hj0] at h
    linarith
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  rw [h2]; nlinarith

/-- A vector with pretentious spectrum is nearly constant on windows. -/
theorem nearConst_of_spec {U : Rep H} {f : H} (h : specMeasure U f pretSetᶜ = 0) :
    NearConst U f := by
  have hν := isSpec_specMeasure U f
  set ν := specMeasure U f
  intro ε hε
  set V : ℝ := ν.real Set.univ
  have hV : 0 ≤ V := measureReal_nonneg
  set η : ℝ := ε / (4 * V + 8) with hη
  have hη0 : 0 < η := by positivity
  let G : ℕ → ℕ → Set Phase := fun K J => ⋂ j ≥ J, {ξ | phaseOsc K j ξ ≤ 4 * η * (j : ℝ) ^ 2}
  have hGm : ∀ K J, MeasurableSet (G K J) := fun K J => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_le (measurable_phaseOsc K j) measurable_const
  have hGmono : ∀ K, Monotone (G K) := fun K J J' hJ ξ hξ =>
    Set.mem_iInter₂.mpr fun j hj => Set.mem_iInter₂.mp hξ j (hJ.trans hj)
  let A : ℕ → Set Phase := fun K₀ => ⋂ K ≥ K₀, ⋃ J, G K J
  have hAm : ∀ K₀, MeasurableSet (A K₀) := fun K₀ => MeasurableSet.iInter fun K =>
    MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun J => hGm K J
  have hAmono : Monotone A := fun K K' hK ξ hξ =>
    Set.mem_iInter₂.mpr fun L hL => Set.mem_iInter₂.mp hξ L (hK.trans hL)
  have hsub : pretSet ⊆ ⋃ K₀, A K₀ := by
    intro ξ hξ
    obtain ⟨K₀, hK₀⟩ := pret_window hξ hη0
    refine Set.mem_iUnion.mpr ⟨K₀, Set.mem_iInter₂.mpr fun K hK => ?_⟩
    obtain ⟨J, hJ⟩ := eventually_atTop.mp (hK₀ K hK)
    refine Set.mem_iUnion.mpr ⟨J, Set.mem_iInter₂.mpr fun j hj => ?_⟩
    obtain ⟨z, -, hz⟩ := hJ j hj
    exact phaseOsc_of_near hz
  have hfull : ν.real (⋃ K₀, A K₀) = V := by
    refine measureReal_congr (ae_eq_univ.mpr (measure_mono_null (Set.compl_subset_compl.mpr hsub) h))
  have hlim : ∀ {B : ℕ → Set Phase}, Monotone B →
      Tendsto (fun n => ν.real (B n)) atTop (𝓝 (ν.real (⋃ n, B n))) := fun {B} hB =>
    (ENNReal.tendsto_toReal (measure_ne_top ν (⋃ n, B n))).comp (tendsto_measure_iUnion_atTop hB)
  obtain ⟨K₀, hK₀⟩ := ((hlim hAmono).eventually (lt_mem_nhds (sub_lt_self _ hη0))).exists
  rw [hfull] at hK₀
  refine ⟨K₀, fun K hK => ?_⟩
  obtain ⟨J, hJ⟩ := ((hlim (hGmono K)).eventually (lt_mem_nhds (sub_lt_self _ hη0))).exists
  have h1 : ν.real (A K₀) ≤ ν.real (⋃ J, G K J) :=
    measureReal_mono (fun ξ hξ => Set.mem_iInter₂.mp hξ K hK)
  have h2 : ν.real (G K J)ᶜ ≤ 2 * η := by
    rw [measureReal_compl (hGm K J)]
    change V - _ ≤ _; linarith
  filter_upwards [eventually_ge_atTop J] with j hj
  rw [osc_eq hν]
  have h3 : ∀ ξ, phaseOsc K j ξ ≤ 4 * η * (j : ℝ) ^ 2 +
      (G K J)ᶜ.indicator (fun _ => 4 * (j : ℝ) ^ 2) ξ := by
    intro ξ
    by_cases hξ : ξ ∈ G K J
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hξ), add_zero]
      exact Set.mem_iInter₂.mp hξ j hj
    · rw [Set.indicator_of_mem (show ξ ∈ (G K J)ᶜ from hξ)]
      have := phaseOsc_le K j ξ
      have : 0 ≤ 4 * η * (j : ℝ) ^ 2 := by positivity
      linarith
  calc _ ≤ ∫ ξ, (4 * η * (j : ℝ) ^ 2 +
        (G K J)ᶜ.indicator (fun _ => 4 * (j : ℝ) ^ 2) ξ) ∂ν :=
        integral_mono (integrable_phaseOsc ν K j)
          ((integrable_const _).add ((integrable_const _).indicator (hGm K J).compl)) h3
    _ = V * (4 * η * (j : ℝ) ^ 2) + ν.real (G K J)ᶜ * (4 * (j : ℝ) ^ 2) := by
        rw [integral_add (integrable_const _) ((integrable_const _).indicator (hGm K J).compl),
          integral_const, integral_indicator (hGm K J).compl, setIntegral_const, smul_eq_mul,
          smul_eq_mul]
    _ ≤ V * (4 * η * (j : ℝ) ^ 2) + 2 * η * (4 * (j : ℝ) ^ 2) := by gcongr
    _ = η * (4 * V + 8) * (j : ℝ) ^ 2 := by ring
    _ = ε * (j : ℝ) ^ 2 := by rw [hη, div_mul_cancel₀ _ (by positivity)]

/-- A vector that is nearly constant on windows has pretentious spectrum. -/
theorem spec_of_nearConst (hFKM : FKMTheorem) {U : Rep H} {f : H} (h : NearConst U f) :
    specMeasure U f pretSetᶜ = 0 := by
  have hν := isSpec_specMeasure U f
  set ν := specMeasure U f
  have key : ∀ ε : ℝ, 0 < ε → ν.real pretSetᶜ ≤ ε := by
    intro ε hε
    obtain ⟨K, hK⟩ := h ε hε
    let C : ℕ → Set Phase := fun J => ⋂ j ≥ J, {ξ | (j : ℝ) ^ 2 ≤ phaseOsc K j ξ}
    have hCm : ∀ J, MeasurableSet (C J) := fun J => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_le measurable_const (measurable_phaseOsc K j)
    have hCmono : Monotone C := fun J J' hJ ξ hξ =>
      Set.mem_iInter₂.mpr fun j hj => Set.mem_iInter₂.mp hξ j (hJ.trans hj)
    have hsub : pretSetᶜ ⊆ ⋃ J, C J := by
      intro ξ hξ
      have h1 := mean_progression hFKM hξ (Nat.factorial_pos K) 1
      have h2 : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ • ∑ n ∈ Icc 1 N, phaseFun ξ (K.factorial * n + 1))
          atTop (𝓝 0) := h1.congr fun N => by rw [Complex.real_smul]; push_cast; rfl
      have h3 := (tendsto_window h2 K).norm
      rw [norm_zero] at h3
      obtain ⟨J, hJ⟩ := eventually_atTop.mp ((h3.eventually_le_const
        (show (0 : ℝ) < 1 / 2 by norm_num)).and (eventually_ge_atTop 1))
      refine Set.mem_iUnion.mpr ⟨J, Set.mem_iInter₂.mpr fun j hj => phaseOsc_ge (hJ j hj).2 ?_⟩
      exact (hJ j hj).1
    have hC : ∀ J, ν.real (C J) ≤ ε := by
      intro J
      obtain ⟨j, h1, h2, h3⟩ := ((hK K le_rfl).and
        ((eventually_ge_atTop J).and (eventually_ge_atTop 1))).exists
      have hj0 : (0 : ℝ) < (j : ℝ) ^ 2 := by
        have : (0 : ℝ) < j := by exact_mod_cast h3
        positivity
      have h4 := measure_le_of_sq_integral (integrable_phaseOsc ν K j) (phaseOsc_nonneg K j)
        (hCm J) hj0 fun ξ hξ => Set.mem_iInter₂.mp hξ j h2
      rw [← osc_eq hν] at h4
      refine h4.trans ?_
      rw [inv_mul_le_iff₀ hj0]; linarith
    refine (measureReal_mono hsub).trans ?_
    exact le_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top ν (⋃ n, C n))).comp
      (tendsto_measure_iUnion_atTop hCmono)) (.of_forall hC)
  have h1 := le_antisymm (le_of_forall_pos_le_add fun ε hε => by
    rw [zero_add]; exact key ε hε) (measureReal_nonneg (μ := ν) (s := pretSetᶜ))
  exact (measureReal_eq_zero_iff).mp h1

end PythagoreanAverages

end
