import Conjectures.HausdorffMeasuresPlaneLine.Blocks

/-!
# Intervals that carry much area

If a Borel function takes too much area to a set of values, then there are many short intervals whose
preimages have too much area, and these preimages can be cut into blocks.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace HausdorffMeasuresPlaneLine

/-- The interval `[k ℓ, (k + 1) ℓ)`. -/
def gr (l : ℝ) (k : ℤ) : Set ℝ := Ico (k * l) ((k + 1) * l)

theorem gr_disjoint {l : ℝ} (hl : 0 < l) {j k : ℤ} (h : j ≠ k) : Disjoint (gr l j) (gr l k) := by
  refine Set.disjoint_left.2 fun x hx hy => h ?_
  have h1 : (j : ℝ) < k + 1 := lt_of_mul_lt_mul_right (hx.1.trans_lt hy.2) hl.le
  have h2 : (k : ℝ) < j + 1 := lt_of_mul_lt_mul_right (hy.1.trans_lt hx.2) hl.le
  norm_cast at h1 h2
  omega

theorem mem_gr_floor {l : ℝ} (hl : 0 < l) (x : ℝ) : x ∈ gr l ⌊x / l⌋ :=
  ⟨(le_div_iff₀ hl).1 (Int.floor_le _), (div_lt_iff₀ hl).1 (Int.lt_floor_add_one _)⟩

theorem volume_gr {l : ℝ} (hl : 0 < l) (k : ℤ) : volume.real (gr l k) = l := by
  rw [gr, Real.volume_real_Ico_of_le (by nlinarith)]; ring

/-- If `ν` has density at least `c₀ (1 + ε)` on `Y`, then short intervals of density at least
`c₀ (1 + ε / 2)` carry a fixed part of the mass of `Y`. -/
theorem eventually_rich (ν : Measure ℝ) [IsFiniteMeasure ν] {c₀ ε : ℝ} (hc₀ : 0 < c₀) (hε : 0 < ε)
    (hε1 : ε ≤ 1) {Y : Set ℝ} (hY : MeasurableSet Y)
    (hνY : ∀ S ⊆ Y, MeasurableSet S → ENNReal.ofReal (c₀ * (1 + ε)) * volume S ≤ ν S) {e : ℝ}
    (he : 0 < e) : ∀ᶠ l in 𝓝[>] (0 : ℝ), ∃ K : Finset ℤ,
      (∀ k ∈ K, c₀ * (1 + ε / 2) * l ≤ ν.real (gr l k)) ∧
      ε / 4 * ν.real Y - e ≤ ∑ k ∈ K, ν.real (gr l k) := by
  classical
  set c := c₀ * (1 + ε)
  set c' := c₀ * (1 + ε / 2)
  have hc : 0 < c := by positivity
  have hc' : 0 < c' := by positivity
  set e₁ := e / (1 + c')
  have he₁ : 0 < e₁ := by positivity
  obtain ⟨K₀, hK₀Y, hK₀, hK₀ν⟩ := hY.exists_isCompact_sdiff_lt (μ := ν) (measure_ne_top _ _)
    (ε := ENNReal.ofReal e₁) (by simpa using he₁)
  have hK₀m := hK₀.measurableSet
  have hKf : volume K₀ ≠ ∞ := hK₀.measure_lt_top.ne
  have h1 : ν.real Y ≤ ν.real K₀ + e₁ := by
    have h2 : ν.real (Y \ K₀) ≤ e₁ := ENNReal.toReal_le_of_le_ofReal he₁.le hK₀ν.le
    rw [measureReal_sdiff hK₀Y hK₀m] at h2; linarith
  have h2 : c * volume.real K₀ ≤ ν.real K₀ := by
    have h3 := ENNReal.toReal_mono (measure_ne_top _ _) (hνY K₀ hK₀Y hK₀m)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le] at h3
  obtain ⟨O, hKO, hO, hOv⟩ := K₀.exists_isOpen_lt_of_lt (μ := volume)
    (volume K₀ + ENNReal.ofReal e₁) (ENNReal.lt_add_right hKf (by simpa using he₁))
  have hOf : volume O ≠ ∞ := ne_top_of_lt hOv
  have hOr : volume.real O ≤ volume.real K₀ + e₁ := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hOv.le.trans_eq ?_)
    rw [ENNReal.ofReal_add measureReal_nonneg he₁.le, ofReal_measureReal hKf]
  obtain ⟨δ, hδ, hδO⟩ := hK₀.exists_thickening_subset_open hO hKO
  obtain ⟨R, hR⟩ := hK₀.isBounded.subset_closedBall 0
  filter_upwards [Ioo_mem_nhdsGT hδ] with l hl
  have hl0 := hl.1
  let Q : Finset ℤ := (Finset.Icc ⌊-R / l⌋ ⌊R / l⌋).filter fun k => (gr l k ∩ K₀).Nonempty
  have hQK : K₀ ⊆ ⋃ k ∈ Q, gr l k := by
    intro x hx
    have hxR := abs_le.1 (by simpa using hR hx : |x| ≤ R)
    refine mem_iUnion₂.2 ⟨⌊x / l⌋, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨?_, ?_⟩,
      x, mem_gr_floor hl0 x, hx⟩, mem_gr_floor hl0 x⟩
    · exact Int.floor_le_floor ((div_le_div_iff_of_pos_right hl0).2 hxR.1)
    · exact Int.floor_le_floor ((div_le_div_iff_of_pos_right hl0).2 hxR.2)
  have hQO : ⋃ k ∈ Q, gr l k ⊆ O := by
    refine iUnion₂_subset fun k hk x hx => hδO ?_
    obtain ⟨y, hy, hyK⟩ := (Finset.mem_filter.1 hk).2
    refine Metric.mem_thickening_iff.2 ⟨y, hyK, ?_⟩
    rw [Real.dist_eq, abs_lt]
    have h3 := hx.1; have h4 := hx.2; have h5 := hy.1; have h6 := hy.2; have h7 := hl.2
    constructor <;> nlinarith
  refine ⟨Q.filter fun k => c' * l ≤ ν.real (gr l k), fun k hk => (Finset.mem_filter.1 hk).2, ?_⟩
  have h3 : ν.real K₀ ≤ ∑ k ∈ Q, ν.real (gr l k) :=
    (measureReal_mono hQK (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
  have h4 : ∑ k ∈ Q.filter (fun k => ¬ c' * l ≤ ν.real (gr l k)), ν.real (gr l k) ≤
      c' * volume.real O := by
    calc _ ≤ ∑ k ∈ Q.filter (fun k => ¬ c' * l ≤ ν.real (gr l k)), c' * volume.real (gr l k) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [volume_gr hl0]
          exact (not_le.1 (Finset.mem_filter.1 hk).2).le
      _ ≤ ∑ k ∈ Q, c' * volume.real (gr l k) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => mul_nonneg hc'.le measureReal_nonneg
      _ = c' * volume.real (⋃ k ∈ Q, gr l k) := by
          rw [← Finset.mul_sum, measureReal_biUnion_finset
            (fun j _ k _ h => gr_disjoint hl0 h) (fun k _ => measurableSet_Ico)
            fun k _ => by simp [gr]]
      _ ≤ _ := mul_le_mul_of_nonneg_left (measureReal_mono hQO hOf) hc'.le
  rw [← Finset.sum_filter_add_sum_filter_not Q (fun k => c' * l ≤ ν.real (gr l k))] at h3
  have h5 : (1 + c') * e₁ = e := by simp only [e₁]; field_simp
  have h6 : c' * volume.real K₀ ≤ (1 - ε / 4) * ν.real K₀ := by
    have h7 : c' ≤ (1 - ε / 4) * c := by
      simp only [c, c']
      nlinarith [mul_nonneg hc₀.le (mul_nonneg hε.le (sub_nonneg.2 hε1))]
    have h8 : 0 ≤ 1 - ε / 4 := by linarith
    calc _ ≤ (1 - ε / 4) * c * volume.real K₀ := mul_le_mul_of_nonneg_right h7 measureReal_nonneg
      _ = (1 - ε / 4) * (c * volume.real K₀) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 h8
  have h7 := mul_le_mul_of_nonneg_left hOr hc'.le
  nlinarith [mul_le_mul_of_nonneg_left h1 hε.le]

/-- Families of blocks on which `G` oscillates less than the area allows. -/
theorem exists_rich_fam {G : ℂ → ℝ} (hG : Measurable G) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (i n : ℕ) {Y : ℕ × ℕ → Set ℝ} (hY : ∀ c, MeasurableSet (Y c))
    (hνY : ∀ c, ∀ S ⊆ Y c, MeasurableSet S →
      ENNReal.ofReal (Real.pi / 4 * (1 + ε)) * volume S ≤ volume (cell n c ∩ G ⁻¹' S))
    {η : ℝ} (hη : 0 < η) (hηY : η ≤ ∑ c ∈ cells n, ar (cell n c ∩ G ⁻¹' Y c)) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ F : Fam, F.Valid n ((1 / 2) ^ i * (1 / 4) ^ n) ∧ F.m ≤ δ ∧
      ε / 16 * η ≤ F.total + 2 * (1 / 2) ^ i ∧
      ∀ p < F.K, ∀ x ∈ F.set p, ∀ y ∈ F.set p, dist (G x) (G y) ≤ F.m ^ 2 / (1 + ε / 2) := by
  classical
  have hpi := Real.pi_pos
  let ν : ℕ × ℕ → Measure ℝ := fun c => (volume.restrict (cell n c)).map G
  have hfin : ∀ c, IsFiniteMeasure (volume.restrict (cell n c)) := fun c =>
    ⟨by rw [Measure.restrict_apply_univ]; exact (volume_cell_ne_top n c).lt_top⟩
  have hνf : ∀ c, IsFiniteMeasure (ν c) := fun c => Measure.isFiniteMeasure_map _ _
  have hν : ∀ c, ∀ S, MeasurableSet S → ν c S = volume (cell n c ∩ G ⁻¹' S) := fun c S hS => by
    rw [Measure.map_apply hG hS, Measure.restrict_apply (hG hS), inter_comm]
  have hνr : ∀ c, ∀ S, MeasurableSet S → (ν c).real S = ar (cell n c ∩ G ⁻¹' S) := fun c S hS => by
    rw [Measure.real, hν c S hS]; rfl
  have hp4 : (0 : ℝ) < (1 / 4) ^ n := by positivity
  have h4 : (0 : ℝ) < 4 ^ n := by positivity
  have h4n : (4 : ℝ) ^ n * (1 / 4) ^ n = 1 := by rw [← mul_pow]; norm_num
  have hp2 : (0 : ℝ) < (1 / 2) ^ i := by positivity
  set e : ℝ := ε / 8 * η / 4 ^ n
  have he : 0 < e := by positivity
  set c' : ℝ := Real.pi / 4 * (1 + ε / 2)
  have hc' : 0 < c' := by positivity
  have h1 := (Finset.eventually_all (cells n)).2 fun c _ => eventually_rich (ν c)
    (by positivity : 0 < Real.pi / 4) hε hε1 (hY c)
    (fun S hS hSm => (hνY c S hS hSm).trans_eq (hν c S hSm).symm) he
  have h2 : ∀ᶠ l in 𝓝[>] (0 : ℝ),
      c' * l < min (Real.pi / 4 * δ ^ 2) ((1 / 2) ^ i / 2 * (1 / 4) ^ n) := by
    have h3 : Tendsto (fun l => c' * l) (𝓝 0) (𝓝 (c' * 0)) := tendsto_id.const_mul c'
    rw [mul_zero] at h3
    exact (h3.eventually (gt_mem_nhds (lt_min (by positivity) (by positivity)))).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨l, hl, hl2, hl0⟩ := (h1.and (h2.and eventually_mem_nhdsWithin)).exists
  have hl0 : 0 < l := hl0
  choose! K hK1 hK2 using hl
  set a : ℝ := c' * l
  have ha : 0 < a := by positivity
  have ha1 : a ≤ Real.pi / 4 * δ ^ 2 := hl2.le.trans (min_le_left _ _)
  have ha2 : a ≤ (1 / 2) ^ i / 2 * (1 / 4) ^ n := hl2.le.trans (min_le_right _ _)
  let A : ℕ × ℕ → ℤ → Set ℂ := fun c k => cell n c ∩ G ⁻¹' gr l k
  have hAm : ∀ c k, MeasurableSet (A c k) := fun c k =>
    (measurableSet_cell n c).inter (hG measurableSet_Ico)
  have hAf : ∀ c k, volume (A c k) ≠ ∞ := fun c k =>
    ne_top_of_le_ne_top (volume_cell_ne_top n c) (measure_mono inter_subset_left)
  let M : ℕ × ℕ → ℤ → ℕ := fun c k => ⌊ar (A c k) / a⌋₊
  have hM : ∀ c k, (M c k : ℝ) * a ≤ ar (A c k) := fun c k => by
    have := Nat.floor_le (div_nonneg (ar_nonneg (A c k)) ha.le)
    rwa [le_div_iff₀ ha] at this
  choose B hB hBd using fun c k => exists_cut ha (M c k) (hAm c k) (hAf c k) (hM c k)
  let J : Finset (Σ _ : ℕ × ℕ, Σ _ : ℤ, ℕ) :=
    (cells n).sigma fun c => (K c).sigma fun k => Finset.range (M c k)
  have hJ : ∀ q ∈ J, q.1 ∈ cells n ∧ q.2.1 ∈ K q.1 ∧ q.2.2 < M q.1 q.2.1 := fun q hq => by
    simpa [J] using hq
  have hi1 : (1 / 2 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨F, hF, hFm, hFB, hFt⟩ := exists_fam J (fun q => B q.1 q.2.1 q.2.2) n
    (r := (1 / 2) ^ i * (1 / 4) ^ n) ha (by positivity) (mul_le_of_le_one_left hp4.le hi1)
    (by nlinarith) (fun q hq => (hB _ _ _ (hJ q hq).2.2).1)
    (fun q hq q' hq' hne => by
      obtain ⟨c, k, j⟩ := q
      obtain ⟨c', k', j'⟩ := q'
      have h1 := hJ _ hq
      have h2 := hJ _ hq'
      have h3 := (hB _ _ _ h1.2.2).2.1
      have h4 := (hB _ _ _ h2.2.2).2.1
      by_cases hc : c = c'
      · subst hc
        by_cases hk : k = k'
        · subst hk
          exact hBd c k j h1.2.2 j' h2.2.2 fun h => hne (by rw [h])
        · exact ((gr_disjoint hl0 hk).preimage G).mono (h3.trans inter_subset_right)
            (h4.trans inter_subset_right)
      · exact (cell_disjoint hc).mono (h3.trans inter_subset_left) (h4.trans inter_subset_left))
    (fun q hq => ⟨q.1, (hJ q hq).1, (hB _ _ _ (hJ q hq).2.2).2.1.trans inter_subset_left⟩)
    (fun q hq => (hB _ _ _ (hJ q hq).2.2).2.2)
  have hm0 := hF.m_pos
  refine ⟨F, hF, ?_, ?_, fun p hp x hx y hy => ?_⟩
  · refine le_of_sq_le_sq ?_ hδ.le
    rw [← hFm] at ha1
    exact le_of_mul_le_mul_left ha1 (by positivity)
  · have h5 : (J.card : ℝ) * a = ∑ c ∈ cells n, ∑ k ∈ K c, (M c k : ℝ) * a := by
      simp only [J, Finset.card_sigma, Finset.card_range]
      push_cast
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_mul _ _ _
    have h6 : ∀ c ∈ cells n, 1 / 2 * (ε / 4 * ar (cell n c ∩ G ⁻¹' Y c) - e) ≤
        ∑ k ∈ K c, (M c k : ℝ) * a := by
      intro c hc
      have h7 := hK2 c hc
      rw [hνr c _ (hY c)] at h7
      refine (mul_le_mul_of_nonneg_left h7 (by norm_num)).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have h8 := hK1 c hc k hk
      have hgr : (ν c).real (gr l k) = ar (A c k) := hνr c _ measurableSet_Ico
      rw [hgr] at h8 ⊢
      have h9 : ar (A c k) < M c k * a + a := by
        have := Nat.lt_floor_add_one (ar (A c k) / a)
        rw [div_lt_iff₀ ha] at this
        linarith
      have h10 : (1 : ℝ) ≤ M c k := by
        have : 1 ≤ M c k := Nat.one_le_iff_ne_zero.2 (Nat.floor_pos.2 ((one_le_div ha).2 h8)).ne'
        exact_mod_cast this
      nlinarith
    have h7 := Finset.sum_le_sum h6
    rw [← h5, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      card_cells, nsmul_eq_mul] at h7
    push_cast at h7
    have h8 : (4 : ℝ) ^ n * e = ε / 8 * η := by simp only [e]; field_simp
    rw [h8] at h7
    have h9 : (4 : ℝ) ^ n * ((1 / 2) ^ i * (1 / 4) ^ n + 2 * a) ≤ 2 * (1 / 2) ^ i := by
      have := mul_le_mul_of_nonneg_left ha2 h4.le
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hηY hε.le]
  · obtain ⟨q, hq, hqp⟩ := hFB p hp
    have h5 := (hB _ _ _ (hJ q hq).2.2).2.1
    rw [hqp] at hx hy
    have hx' : G x ∈ gr l q.2.1 := (h5 hx).2
    have hy' : G y ∈ gr l q.2.1 := (h5 hy).2
    have h6 : F.m ^ 2 = (1 + ε / 2) * l := by
      have : Real.pi / 4 * F.m ^ 2 = Real.pi / 4 * ((1 + ε / 2) * l) := by
        rw [hFm]; simp only [a, c']; ring
      exact mul_left_cancel₀ (by positivity) this
    rw [h6, mul_div_cancel_left₀ _ (by positivity), Real.dist_eq, abs_le]
    have h7 := hx'.1; have h8 := hx'.2; have h9 := hy'.1; have h10 := hy'.2
    constructor <;> nlinarith

end HausdorffMeasuresPlaneLine
