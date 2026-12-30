import Conjectures.FinelyOpenFinitePaths.Cluster
import Conjectures.FinelyOpenFinitePaths.Source
import Conjectures.FinelyOpenFinitePaths.Polar
import Mathlib.MeasureTheory.Integral.Bochner.VitaliCaratheodory

/-!
# The limit of the gradient paths

For a function `U ≥ 0` with `ΔU = μ - δ_x` and a polar set `Z` that does not contain `x` there is a
probability measure on the space of paths from `x` with end distribution `μ`, with mean length at
most a constant times the radius, that almost surely avoid `Z` and the set where `U` is small.
-/

open MeasureTheory Set Filter Metric Topology
open scoped ENNReal NNReal Gradient unitInterval

namespace FinelyOpenFinitePaths

variable {n : ℕ}

/-- The points near which `U` is arbitrarily small almost everywhere. -/
def smallSet (U : Eu n → ℝ) : Set (Eu n) :=
  {z | ∀ t > 0, ∃ O, IsOpen O ∧ z ∈ O ∧ ∀ᵐ y, y ∈ O → U y ≤ t}

/-- `P` is a limit point of the laws `Q k` of the gradient paths of the mollifications of `U`. -/
structure IsLimitLaw (c : Eu n) (R : ℝ) (U : Eu n → ℝ) (μ : Measure (Eu n)) (x : Eu n)
    (Q : ℕ → ProbabilityMeasure (C(I, Eu n) × ℝ)) (P : ProbabilityMeasure (C(I, Eu n) × ℝ)) :
    Prop where
  source : IsSource c R U μ x
  law : ∀ᶠ k in atTop, eps k ≤ R ∧
    IsPathLaw (mol k U) (closedBall x (eps k)) (Q k : Measure (C(I, Eu n) × ℝ)) ∧
    ∀ O, IsOpen O → (Q k : Measure (C(I, Eu n) × ℝ)) {q | q.1 1 ∈ O} ≤ μ (thickening (eps k) O)
  tendsto : ∃ l : Filter ℕ, l.NeBot ∧ l ≤ atTop ∧ Tendsto Q l (𝓝 P)

lemma eventually_eps_le {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ k in atTop, eps k ≤ δ :=
  (tendsto_eps.eventually_lt_const hδ).mono fun _ h => h.le

lemma exists_limitLaw (hn : 2 ≤ n) {c x : Eu n} {R : ℝ} {U : Eu n → ℝ} {μ : Measure (Eu n)}
    [IsProbabilityMeasure μ] (h : IsSource c R U μ x) :
    ∃ (Q : ℕ → ProbabilityMeasure (C(I, Eu n) × ℝ)) (P : ProbabilityMeasure (C(I, Eu n) × ℝ)),
      IsLimitLaw c R U μ x Q P := by
  have h1 : ∀ k, ∃ P : ProbabilityMeasure (C(I, Eu n) × ℝ), eps k ≤ R →
      IsPathLaw (mol k U) (closedBall x (eps k)) (P : Measure (C(I, Eu n) × ℝ)) ∧
      ∀ O, IsOpen O →
        (P : Measure (C(I, Eu n) × ℝ)) {q | q.1 1 ∈ O} ≤ μ (thickening (eps k) O) := by
    intro k
    by_cases hk : eps k ≤ R
    · obtain ⟨P, hP⟩ := h.exists_law hk
      exact ⟨P, fun _ => hP⟩
    · exact ⟨⟨Measure.dirac (0, 0), inferInstance⟩, fun h => absurd h hk⟩
  choose Q hQ using h1
  have hlaw := (eventually_eps_le h.pos).mono fun k hk => And.intro hk (hQ k hk)
  obtain ⟨C, hC, hT⟩ := exists_total hn
  obtain ⟨P, l, hl, hl', hP⟩ := exists_cluster Q x 1 (T := ENNReal.ofReal (C * (2 * R)))
    ENNReal.ofReal_ne_top (by
      filter_upwards [hlaw] with k hk
      filter_upwards [hk.2.1.start, hk.2.1.lipschitz, hk.2.1.nonneg] with q h1 h2 h3
      exact ⟨closedBall_subset_closedBall (eps_le_one k) h1, h2, h3⟩) (by
      filter_upwards [hlaw] with k hk L hL
      refine (hk.2.1.length hL).trans (ENNReal.div_le_div_right ?_ _)
      exact hT c (2 * R) _ _ (by linarith [h.pos]) (h.isAdm hk.1))
  exact ⟨Q, P, h, hlaw, l, hl, hl', hP⟩

namespace IsLimitLaw
variable {c x : Eu n} {R : ℝ} {U : Eu n → ℝ} {μ : Measure (Eu n)}
  {Q : ℕ → ProbabilityMeasure (C(I, Eu n) × ℝ)} {P : ProbabilityMeasure (C(I, Eu n) × ℝ)}

lemma open_le (h : IsLimitLaw c R U μ x Q P) {O : Set (C(I, Eu n) × ℝ)} (hO : IsOpen O) {b : ℝ≥0∞}
    (hb : ∀ᶠ k in atTop, eps k ≤ R →
      IsPathLaw (mol k U) (closedBall x (eps k)) (Q k : Measure (C(I, Eu n) × ℝ)) →
      (∀ O, IsOpen O →
        (Q k : Measure (C(I, Eu n) × ℝ)) {q | q.1 1 ∈ O} ≤ μ (thickening (eps k) O)) →
      (Q k : Measure (C(I, Eu n) × ℝ)) O ≤ b) :
    (P : Measure (C(I, Eu n) × ℝ)) O ≤ b := by
  obtain ⟨l, hl, hl', hP⟩ := h.tendsto
  refine measure_open_le hl' hP hO ?_
  filter_upwards [h.law, hb] with k h1 h2 using h2 h1.1 h1.2.1 h1.2.2

lemma lipschitz (h : IsLimitLaw c R U μ x Q P) :
    ∀ᵐ q ∂(P : Measure (C(I, Eu n) × ℝ)), LipschitzWith q.2.toNNReal q.1 :=
  le_antisymm (h.open_le isClosed_lipschitz.isOpen_compl (Eventually.of_forall fun _ _ hk _ =>
    (show _ = _ from hk.lipschitz).le)) zero_le

lemma nonneg (h : IsLimitLaw c R U μ x Q P) :
    ∀ᵐ q ∂(P : Measure (C(I, Eu n) × ℝ)), 0 ≤ q.2 :=
  le_antisymm (h.open_le (isClosed_le continuous_const continuous_snd).isOpen_compl
    (Eventually.of_forall fun _ _ hk _ => (show _ = _ from hk.nonneg).le)) zero_le

lemma start (h : IsLimitLaw c R U μ x Q P) :
    ∀ᵐ q ∂(P : Measure (C(I, Eu n) × ℝ)), q.1 0 = x := by
  have h1 : ∀ j : ℕ, ∀ᵐ q ∂(P : Measure (C(I, Eu n) × ℝ)), q.1 0 ∈ closedBall x (eps j) := fun j =>
    le_antisymm (h.open_le (isClosed_closedBall.preimage (continuous_eval_fst 0)).isOpen_compl (by
      filter_upwards [eventually_eps_le (eps_pos j)] with k hk _ hk' _
      have h2 : (Q k : Measure (C(I, Eu n) × ℝ)) {q | ¬ q.1 0 ∈ closedBall x (eps k)} = 0 :=
        ae_iff.1 hk'.start
      rw [← h2]
      exact measure_mono fun q hq hq' => hq (closedBall_subset_closedBall hk hq'))) zero_le
  filter_upwards [ae_all_iff.2 h1] with q hq
  refine dist_le_zero.1 (ge_of_tendsto' tendsto_eps fun j => hq j)

lemma mean_speed (h : IsLimitLaw c R U μ x Q P) {C : ℝ}
    (hC : ∀ (c : Eu n) (R : ℝ) (U κ : Eu n → ℝ),
      0 < R → IsAdm c R U κ → ∫⁻ y, ‖∇ U y‖ₑ ≤ ENNReal.ofReal (C * R)) :
    ∫⁻ q, ENNReal.ofReal q.2 ∂(P : Measure (C(I, Eu n) × ℝ)) ≤ ENNReal.ofReal (C * (2 * R)) := by
  obtain ⟨l, hl, hl', hP⟩ := h.tendsto
  refine mean_speed_le hl' hP ?_
  filter_upwards [h.law] with k hk
  have h1 := hk.2.1.along_le 1 measurable_one
  simp only [along, Pi.one_apply, lintegral_const, one_mul, Measure.restrict_apply_univ,
    Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one] at h1
  exact h1.trans (hC c (2 * R) _ _ (by linarith [h.source.pos]) (h.source.isAdm hk.1))

lemma end_law [IsProbabilityMeasure μ] (h : IsLimitLaw c R U μ x Q P) :
    (P : Measure (C(I, Eu n) × ℝ)).map (fun q => q.1 1) = μ := by
  have hm : Measurable fun q : C(I, Eu n) × ℝ => q.1 1 := (continuous_eval_fst 1).measurable
  have hprob : IsProbabilityMeasure ((P : Measure (C(I, Eu n) × ℝ)).map fun q => q.1 1) := ⟨by
    rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have h1 : ∀ (O : Set (Eu n)) (δ : ℝ), IsOpen O → 0 < δ →
      ((P : Measure (C(I, Eu n) × ℝ)).map fun q => q.1 1) O ≤ μ (thickening δ O) := by
    intro O δ hO hδ
    rw [Measure.map_apply hm hO.measurableSet]
    refine h.open_le (hO.preimage (continuous_eval_fst 1)) ?_
    filter_upwards [eventually_eps_le hδ] with k hk _ _ h2
    exact (h2 O hO).trans (measure_mono (thickening_mono hk O))
  have h2 : ∀ F : Set (Eu n), IsClosed F →
      ((P : Measure (C(I, Eu n) × ℝ)).map fun q => q.1 1) F ≤ μ F := by
    intro F hF
    have h3 := tendsto_measure_thickening_of_isClosed (μ := μ) (s := F)
      ⟨1, one_pos, measure_ne_top _ _⟩ hF
    have h4 : Tendsto (fun δ : ℝ => δ + δ) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun δ : ℝ => δ + δ) (𝓝 0) (𝓝 (0 + 0)) :=
          (continuous_id.add continuous_id).tendsto 0
        rw [add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with δ hδ
        exact add_pos (mem_Ioi.1 hδ) (mem_Ioi.1 hδ)
    refine ge_of_tendsto (h3.comp h4) ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    refine (measure_mono (self_subset_thickening hδ F)).trans
      ((h1 _ δ isOpen_thickening hδ).trans (measure_mono ?_))
    exact thickening_thickening_subset δ δ F
  refine Measure.eq_of_le_of_isProbabilityMeasure (Measure.le_iff.2 fun A hA => ?_)
  rw [hA.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top _ _)]
  exact iSup₂_le fun F hF => iSup_le fun hF' => (h2 F hF').trans (measure_mono hF)

/-- The paths avoid the set where `U` is small. -/
lemma avoid_small (h : IsLimitLaw c R U μ x Q P) :
    ∀ᵐ q ∂(P : Measure (C(I, Eu n) × ℝ)), 0 < q.2 → ∀ p : ℝ, 0 ≤ p → p < 1 →
      ext q.1 p ∉ smallSet U := by
  set V : ℝ≥0∞ := volume (closedBall c (2 * R)) ^ (1 / 2 : ℝ) with hV
  have hVt : V ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (isCompact_closedBall _ _).measure_lt_top.ne
  have hUl := h.source.integrable.locallyIntegrable
  have key : ∀ b η t : ℝ, 0 ≤ b → b ≤ 1 → 0 < η → 0 < t →
      (P : Measure (C(I, Eu n) × ℝ)) {q | (∃ p ∈ Icc 0 b, ext q.1 p ∈ smallSet U) ∧
        η < (1 - b) * q.2} ≤ V * ENNReal.ofReal (Real.exp 1 * (2 * t)) ^ (1 / 2 : ℝ) /
          ENNReal.ofReal η := by
    intro b η t hb0 hb1 hη ht
    set δ : ℕ → ℝ := fun j => (1 / 2) ^ j with hδ
    have hδ0 : ∀ j, 0 < δ j := fun j => by positivity
    set N : ℕ → Set (Eu n) := fun j =>
      thickening (δ j) {w | ∀ᵐ y, y ∈ ball w (2 * δ j) → U y ≤ t} with hN
    have hNm : Monotone N := by
      refine monotone_nat_of_le_succ fun j z hz => ?_
      obtain ⟨w, hw, hzw⟩ := mem_thickening_iff.1 hz
      refine self_subset_thickening (hδ0 _) _ ?_
      have hw' : ∀ᵐ y, y ∈ ball w (2 * δ j) → U y ≤ t := hw
      change ∀ᵐ y, y ∈ ball z (2 * δ (j + 1)) → U y ≤ t
      filter_upwards [hw'] with y hy hy'
      refine hy ?_
      have h1 : 2 * δ (j + 1) = δ j := by simp only [hδ, pow_succ]; ring
      rw [h1, mem_ball] at hy'
      rw [mem_ball]
      linarith [dist_triangle y z w]
    set E : ℕ → Set (C(I, Eu n) × ℝ) := fun j =>
      {q | (∃ p ∈ Icc 0 b, ext q.1 p ∈ N j) ∧ η < (1 - b) * q.2} with hE
    have hEm : Monotone E := fun i j hij q ⟨⟨p, hp, hq⟩, hq'⟩ => ⟨⟨p, hp, hNm hij hq⟩, hq'⟩
    have hsub : {q : C(I, Eu n) × ℝ | (∃ p ∈ Icc 0 b, ext q.1 p ∈ smallSet U) ∧
        η < (1 - b) * q.2} ⊆ ⋃ j, E j := by
      rintro q ⟨⟨p, hp, hq⟩, hq'⟩
      obtain ⟨O, hO, hzO, hUO⟩ := hq t ht
      obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO _ hzO
      obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (half_pos hr) (by norm_num : (1 / 2 : ℝ) < 1)
      refine mem_iUnion.2 ⟨j, ⟨p, hp, self_subset_thickening (hδ0 j) _ ?_⟩, hq'⟩
      change ∀ᵐ y, y ∈ ball _ (2 * δ j) → U y ≤ t
      filter_upwards [hUO] with y hy hy'
      exact hy (hrO (ball_subset_ball (by simp only [hδ]; linarith) hy'))
    refine (measure_mono hsub).trans ?_
    rw [hEm.measure_iUnion]
    refine iSup_le fun j => ?_
    have hEo : IsOpen (E j) := by
      have h1 : E j = (⋃ p ∈ Icc 0 b, {q | ext q.1 p ∈ N j}) ∩ {q | η < (1 - b) * q.2} := by
        ext q; simp only [hE, mem_inter_iff, mem_iUnion]; exact ⟨fun ⟨⟨p, hp, h⟩, h'⟩ =>
          ⟨⟨p, hp, h⟩, h'⟩, fun ⟨⟨p, hp, h⟩, h'⟩ => ⟨⟨p, hp, h⟩, h'⟩⟩
      rw [h1]
      refine (isOpen_biUnion fun p _ => isOpen_thickening.preimage
        (continuous_ext.comp (continuous_fst.prodMk continuous_const))).inter
        (isOpen_lt continuous_const (continuous_const.mul continuous_snd))
    refine h.open_le hEo ?_
    filter_upwards [eventually_eps_le (hδ0 j)] with k hk hkR hlaw _
    have hadm := h.source.isAdm hkR
    refine le_trans (measure_mono_ae ?_) ((hlaw.low hadm.smooth.continuous (t := 2 * t)
      ⟨hb0, hb1⟩ hη).trans (ENNReal.div_le_div_right (hadm.low_volume (by positivity)) _))
    filter_upwards [hlaw.anti] with q hq ⟨⟨p, hp, h1⟩, h2⟩
    refine ⟨?_, h2⟩
    obtain ⟨w, hw, hzw⟩ := mem_thickening_iff.1 h1
    have hw' : ∀ᵐ y, y ∈ ball w (2 * δ j) → U y ≤ t := hw
    have h3 : mol k U (ext q.1 p) ≤ t := mol_le hUl (by
      filter_upwards [hw'] with y hy hy'
      refine hy ?_
      rw [mem_ball] at hy' ⊢
      linarith [dist_triangle y (ext q.1 p) w])
    exact lt_of_le_of_lt ((IsPathLaw.ext_anti hq hp.2).trans h3) (by linarith)
  have key2 : ∀ b η : ℝ, 0 ≤ b → b ≤ 1 → 0 < η →
      (P : Measure (C(I, Eu n) × ℝ)) {q | (∃ p ∈ Icc 0 b, ext q.1 p ∈ smallSet U) ∧
        η < (1 - b) * q.2} = 0 := by
    intro b η hb0 hb1 hη
    have h1 : Tendsto (fun t : ℝ => V * ENNReal.ofReal (Real.exp 1 * (2 * t)) ^ (1 / 2 : ℝ) /
        ENNReal.ofReal η) (𝓝[>] 0) (𝓝 0) := by
      have h2 : Tendsto (fun t : ℝ => ENNReal.ofReal (Real.exp 1 * (2 * t)) ^ (1 / 2 : ℝ))
          (𝓝 0) (𝓝 0) := by
        have : Continuous fun t : ℝ => ENNReal.ofReal (Real.exp 1 * (2 * t)) ^ (1 / 2 : ℝ) :=
          ENNReal.continuous_rpow_const.comp (ENNReal.continuous_ofReal.comp (by fun_prop))
        simpa using this.tendsto 0
      have h3 := ENNReal.Tendsto.div_const (ENNReal.Tendsto.const_mul (a := V) h2 (Or.inr hVt))
        (b := ENNReal.ofReal η) (Or.inr (ENNReal.ofReal_pos.2 hη).ne')
      simp only [mul_zero, ENNReal.zero_div] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    refine le_antisymm (ge_of_tendsto h1 ?_) zero_le
    filter_upwards [self_mem_nhdsWithin] with t ht using key b η t hb0 hb1 hη ht
  have key3 : ∀ i j : ℕ, ∀ᵐ q ∂(P : Measure (C(I, Eu n) × ℝ)),
      ¬ ((∃ p ∈ Icc 0 (1 - eps i), ext q.1 p ∈ smallSet U) ∧ eps j < (1 - (1 - eps i)) * q.2) :=
    fun i j => measure_eq_zero_iff_ae_notMem.1 (key2 _ _ (by linarith [eps_le_one i])
      (by linarith [eps_pos i]) (eps_pos j))
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (key3 i)] with q hq h0 p hp0 hp1 hp
  obtain ⟨i, hi⟩ := (eventually_eps_le (sub_pos.2 hp1)).exists
  obtain ⟨j, hj⟩ := (tendsto_eps.eventually_lt_const (mul_pos (eps_pos i) h0)).exists
  exact hq i j ⟨⟨p, ⟨hp0, by linarith⟩, hp⟩, by simpa using hj⟩

/-- Integrals of square integrable functions along the paths are finite away from the start. -/
lemma integral_ne_top (hn : 2 ≤ n) (h : IsLimitLaw c R U μ x Q P) {ρ : Eu n → ℝ≥0∞}
    (hρ : LowerSemicontinuous ρ) (hρ2 : ∫⁻ y, ρ y ^ 2 ≠ ∞) :
    ∀ᵐ q ∂(P : Measure (C(I, Eu n) × ℝ)), 0 < q.2 → ∀ a : ℝ, 0 < a →
      ∫⁻ p in Icc a 1, ρ (ext q.1 p) ≠ ∞ := by
  obtain ⟨C, hC, hH⟩ := exists_high hn
  have hR := h.source.pos
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < n - 1 := by linarith
  set b : ℝ := 1 / (2 * (n - 1)) with hb
  have hb0 : 0 < b := by positivity
  set H : ℝ → ℝ≥0∞ := fun T => ENNReal.ofReal (C * (2 * R) ^ (1 / 2 + b) * T ^ (-b)) with hHd
  have hH0 : Tendsto H atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => C * (2 * R) ^ (1 / 2 + b) * T ^ (-b)) atTop
        (𝓝 (C * (2 * R) ^ (1 / 2 + b) * 0)) := (tendsto_rpow_neg_atTop hb0).const_mul _
    rw [mul_zero] at h1
    have h2 := ENNReal.tendsto_ofReal h1
    rwa [ENNReal.ofReal_zero] at h2
  set A : ℝ≥0∞ := (∫⁻ y, ρ y ^ 2) ^ (1 / 2 : ℝ) with hA
  have hAt : A ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hρ2
  have key : ∀ a η T M : ℝ, 0 ≤ a → a ≤ 1 → 0 < η → 0 < T → 0 < M →
      (P : Measure (C(I, Eu n) × ℝ)) {q | η < a * q.2 ∧ ∫⁻ p in Icc a 1, ρ (ext q.1 p) = ∞} ≤
        H T / ENNReal.ofReal η +
          A * ENNReal.ofReal (Real.exp 1 * T) ^ (1 / 2 : ℝ) / ENNReal.ofReal (η * M) := by
    intro a η T M ha0 ha1 hη hT hM
    refine (measure_mono (t := {q | η < a * q.2 ∧
      ENNReal.ofReal M < ∫⁻ p in Icc a 1, ρ (ext q.1 p)}) fun q hq => ⟨hq.1, by
        rw [hq.2]; exact ENNReal.ofReal_lt_top⟩).trans ?_
    refine h.open_le ((isOpen_lt continuous_const (continuous_const.mul continuous_snd)).inter
      ((lowerSemicontinuous_integral a hρ).isOpen_preimage _)) (Eventually.of_forall
        fun k hkR hlaw _ => ?_)
    have hadm := h.source.isAdm hkR
    refine le_trans (measure_mono fun q hq => ?_) ((hlaw.density hadm.smooth.continuous (T := T)
      ⟨ha0, ha1⟩ hη (mul_pos hη hM) hρ.measurable).trans (add_le_add
        (ENNReal.div_le_div_right (hH c (2 * R) _ _ (by linarith) hadm T hT) _)
        (ENNReal.div_le_div_right (hadm.low_density hT hρ.measurable) _)))
    have h0 : η < a * q.2 := hq.1
    refine ⟨h0, ?_⟩
    have h1 : 0 < q.2 := by
      by_contra! h2
      nlinarith [mul_nonneg ha0 (neg_nonneg.2 h2)]
    rw [ENNReal.ofReal_mul hη.le, alongFrom]
    exact ENNReal.mul_lt_mul ((ENNReal.ofReal_lt_ofReal_iff h1).2 (by nlinarith)) hq.2
  have key2 : ∀ a η : ℝ, 0 ≤ a → a ≤ 1 → 0 < η →
      (P : Measure (C(I, Eu n) × ℝ)) {q | η < a * q.2 ∧ ∫⁻ p in Icc a 1, ρ (ext q.1 p) = ∞} = 0 := by
    intro a η ha0 ha1 hη
    have h1 : ∀ T, 0 < T → (P : Measure (C(I, Eu n) × ℝ))
        {q | η < a * q.2 ∧ ∫⁻ p in Icc a 1, ρ (ext q.1 p) = ∞} ≤ H T / ENNReal.ofReal η := by
      intro T hT
      set A' := A * ENNReal.ofReal (Real.exp 1 * T) ^ (1 / 2 : ℝ) with hA'
      have hA't : A' ≠ ∞ := ENNReal.mul_ne_top hAt
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
      have h2 : Tendsto (fun M : ℝ => H T / ENNReal.ofReal η + A' / ENNReal.ofReal (η * M)) atTop
          (𝓝 (H T / ENNReal.ofReal η + 0)) := by
        refine Tendsto.const_add _ ?_
        have h3 : Tendsto (fun M : ℝ => ENNReal.ofReal (η * M)) atTop (𝓝 ∞) :=
          ENNReal.tendsto_ofReal_atTop.comp (tendsto_id.const_mul_atTop hη)
        simpa using ENNReal.Tendsto.const_div (a := A') h3 (Or.inr hA't)
      rw [add_zero] at h2
      refine ge_of_tendsto h2 ?_
      filter_upwards [eventually_gt_atTop 0] with M hM using key a η T M ha0 ha1 hη hT hM
    have h2 : Tendsto (fun T => H T / ENNReal.ofReal η) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.div_const hH0 (b := ENNReal.ofReal η)
        (Or.inr (ENNReal.ofReal_pos.2 hη).ne')
      simpa using this
    refine le_antisymm (ge_of_tendsto h2 ?_) zero_le
    filter_upwards [eventually_gt_atTop 0] with T hT using h1 T hT
  have key3 : ∀ i j : ℕ, ∀ᵐ q ∂(P : Measure (C(I, Eu n) × ℝ)),
      ¬ (eps j < eps i * q.2 ∧ ∫⁻ p in Icc (eps i) 1, ρ (ext q.1 p) = ∞) :=
    fun i j => measure_eq_zero_iff_ae_notMem.1 (key2 _ _ (eps_pos i).le (eps_le_one i) (eps_pos j))
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (key3 i)] with q hq h0 a ha htop
  obtain ⟨i, hi⟩ := (eventually_eps_le ha).exists
  obtain ⟨j, hj⟩ := (tendsto_eps.eventually_lt_const (mul_pos (eps_pos i) h0)).exists
  exact hq i j ⟨hj, top_le_iff.1 (htop ▸ lintegral_mono_set (Icc_subset_Icc hi le_rfl))⟩

end IsLimitLaw

/-- A set of measure zero is contained in the set where some lower semicontinuous square integrable
function is `∞`. -/
lemma exists_infinite_on {N : Set (Eu n)} (hN : volume N = 0) :
    ∃ ρ : Eu n → ℝ≥0∞, LowerSemicontinuous ρ ∧ ∫⁻ y, ρ y ^ 2 ≠ ∞ ∧ ∀ y ∈ N, ρ y = ∞ := by
  set N' := toMeasurable volume N
  obtain ⟨g, hg1, hg2, hg3⟩ := exists_le_lowerSemicontinuous_lintegral_ge volume
    (N'.indicator fun _ => ∞) (measurable_const.indicator (measurableSet_toMeasurable _ _))
    one_ne_zero
  refine ⟨fun y => g y ^ (1 / 2 : ℝ), ?_, ?_, fun y hy => ?_⟩
  · exact ENNReal.continuous_rpow_const.comp_lowerSemicontinuous hg2
      fun _ _ h => ENNReal.rpow_le_rpow h (by norm_num)
  · have h1 : ∀ y, (g y ^ (1 / 2 : ℝ)) ^ 2 = g y := fun y => by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    simp_rw [h1]
    refine (hg3.trans_lt ?_).ne
    rw [lintegral_indicator (measurableSet_toMeasurable _ _), setLIntegral_measure_zero _ _
      ((measure_toMeasurable N).trans hN), zero_add]
    exact ENNReal.one_lt_top
  · have h1 := hg1 y
    rw [indicator_of_mem (subset_toMeasurable _ _ hy), top_le_iff] at h1
    simp only [h1]
    exact ENNReal.top_rpow_of_pos (by norm_num)

/-- **The main construction.** For `U ≥ 0` in a ball of radius `R` with `ΔU = μ - δ_x`, where `μ`
is a probability measure, and for a polar set `Z` that does not contain `x`, there is a probability
measure on the space of paths from `x` with their speeds such that the endpoint has the law `μ`,
the mean speed is at most a constant times `R`, and almost surely the path is constant, or avoids
the polar set, and before its end the set near which `U` is small. -/
theorem exists_path_measure (hn : 2 ≤ n) : ∃ C : ℝ, 0 < C ∧ ∀ (c : Eu n) (R : ℝ) (U : Eu n → ℝ)
    (μ : Measure (Eu n)) (x : Eu n) [IsProbabilityMeasure μ], IsSource c R U μ x →
    ∀ Z : Set (Eu n), IsPolar Z → x ∉ Z →
    ∃ P : ProbabilityMeasure (C(I, Eu n) × ℝ),
      (∀ᵐ q ∂(P : Measure (C(I, Eu n) × ℝ)), q.1 0 = x ∧ LipschitzWith q.2.toNNReal q.1 ∧ 0 ≤ q.2 ∧
        (0 < q.2 → (∀ s : I, s < 1 → q.1 s ∉ smallSet U) ∧ ∀ s : I, q.1 s ∉ Z)) ∧
      (P : Measure (C(I, Eu n) × ℝ)).map (fun q => q.1 1) = μ ∧
      ∫⁻ q, ENNReal.ofReal q.2 ∂(P : Measure (C(I, Eu n) × ℝ)) ≤ ENNReal.ofReal (C * R) := by
  obtain ⟨C, hC, hT⟩ := exists_total hn
  refine ⟨2 * C, by positivity, fun c R U μ x _ hS Z hZ hx => ?_⟩
  obtain ⟨Q, P, h⟩ := exists_limitLaw hn hS
  have hR := hS.pos
  obtain ⟨ρ, N, hρ, hρ2, hN, hρN⟩ := polar_upper_gradient (by omega) hZ
    (M := ‖c‖ + R + 1) (by positivity)
  obtain ⟨ρ', hρ', hρ2', hN'⟩ := exists_infinite_on hN
  refine ⟨P, ?_, h.end_law, (h.mean_speed hT).trans (le_of_eq (by congr 1; ring))⟩
  filter_upwards [h.start, h.lipschitz, h.nonneg, h.avoid_small, h.integral_ne_top hn hρ hρ2,
    h.integral_ne_top hn hρ' hρ2'] with q h1 h2 h3 h4 h5 h6
  refine ⟨h1, h2, h3, fun h0 => ⟨fun s hs => ?_, fun s hs => ?_⟩⟩
  · rw [← ext_coe]; exact h4 h0 s s.2.1 hs
  have hball : ∀ p : ℝ, ext q.1 p ∈ closedBall c R := by
    have h7 : ∀ p : ℝ, 0 ≤ p → p < 1 → ext q.1 p ∈ closedBall c R := by
      intro p hp0 hp1
      by_contra h8
      refine h4 h0 p hp0 hp1 fun t ht => ⟨(closedBall c R)ᶜ, isClosed_closedBall.isOpen_compl, h8,
        Eventually.of_forall fun y hy => ?_⟩
      rw [hS.support y hy]; exact ht.le
    have hc : Continuous fun p => ext q.1 p :=
      continuous_ext.comp (continuous_const.prodMk continuous_id)
    have h9 : Icc (0 : ℝ) 1 ⊆ (fun p => ext q.1 p) ⁻¹' closedBall c R := by
      rw [← closure_Ico zero_ne_one]
      exact closure_minimal (fun p hp => h7 p hp.1 hp.2) (isClosed_closedBall.preimage hc)
    intro p
    have := h9 (projIcc 0 1 zero_le_one p).2
    rwa [mem_preimage, ext_coe] at this
  have hs0 : 0 < (s : ℝ) := by
    refine lt_of_le_of_ne s.2.1 fun h8 => hx ?_
    have : s = 0 := Subtype.ext h8.symm
    rw [← h1, ← this]; exact hs
  have h7 := h6 h0 (s / 2) (half_pos hs0)
  have hmeas : Measurable fun p => ρ' (ext q.1 p) := hρ'.measurable.comp
    (continuous_ext.comp (continuous_const.prodMk continuous_id)).measurable
  have h8 := ae_lt_top hmeas h7
  have h9 : ∃ p ∈ Ioo (s / 2 : ℝ) s, ext q.1 p ∉ N := by
    by_contra! h10
    have h11 : volume (Ioo (s / 2 : ℝ) s) = 0 := by
      rw [ae_restrict_iff' measurableSet_Icc] at h8
      refine measure_mono_null ?_ (ae_iff.1 h8)
      intro p hp h12
      exact (h12 ⟨hp.1.le, hp.2.le.trans s.2.2⟩).ne (hN' _ (h10 p hp))
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h11
    linarith
  obtain ⟨p, hp, hpN⟩ := h9
  have hLip : LipschitzWith q.2.toNNReal (ext q.1) := by
    have := h2.comp (LipschitzWith.projIcc (zero_le_one' ℝ))
    rwa [mul_one] at this
  have h10 := hρN (ext q.1) q.2.toNNReal p s hp.2.le hLip (fun t _ => by
    have := hball t
    rw [mem_closedBall, dist_eq_norm] at this
    rw [mem_ball_zero_iff]
    have h12 := norm_add_le (ext q.1 t - c) c
    rw [sub_add_cancel] at h12
    linarith) hpN (by rw [ext_coe]; exact hs)
  refine absurd h10 (ENNReal.mul_ne_top ENNReal.coe_ne_top (ne_top_of_le_ne_top
    (h5 h0 (s / 2) (half_pos hs0)) (lintegral_mono_set (Icc_subset_Icc hp.1.le s.2.2))))

end FinelyOpenFinitePaths
