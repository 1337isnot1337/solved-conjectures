import Conjectures.HausdorffMeasuresPlaneLine.Hits
import Conjectures.HausdorffMeasuresPlaneLine.BorelIso

/-!
# Families of blocks

Sets of given area can be cut out of measurable sets, and a finite collection of disjoint sets of
the same area can be thinned out to a valid family of blocks.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace HausdorffMeasuresPlaneLine

theorem ar_sdiff {A B : Set ℂ} (h : B ⊆ A) (hB : MeasurableSet B) (hA : volume A ≠ ∞) :
    ar (A \ B) = ar A - ar B := measureReal_sdiff h hB hA

theorem ar_biUnion {κ : Type*} {J : Finset κ} {B : κ → Set ℂ} {a : ℝ}
    (hd : ∀ k ∈ J, ∀ k' ∈ J, k ≠ k' → Disjoint (B k) (B k')) (hm : ∀ k ∈ J, MeasurableSet (B k))
    (hf : ∀ k ∈ J, volume (B k) ≠ ∞) (h : ∀ k ∈ J, ar (B k) = a) :
    ar (⋃ k ∈ J, B k) = J.card * a := by
  refine (measureReal_biUnion_finset (fun k hk k' hk' h => hd k hk k' hk' h) hm hf).trans ?_
  rw [← nsmul_eq_mul]
  exact Finset.sum_eq_card_nsmul h

/-- A measurable planar set contains measurable subsets of every smaller area. -/
theorem exists_subset_ar {A : Set ℂ} (hA : MeasurableSet A) (hAf : volume A ≠ ∞) {a : ℝ}
    (ha : 0 < a) (haA : a ≤ ar A) : ∃ B ⊆ A, MeasurableSet B ∧ ar B = a := by
  rcases haA.eq_or_lt with h | h
  · exact ⟨A, Subset.rfl, hA, h.symm⟩
  let ν : Measure ℝ := (volume.restrict A).map Complex.re
  have hre := Complex.measurable_re
  have hfin : IsFiniteMeasure (volume.restrict A) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hAf.lt_top⟩
  have hνf : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  have hν0 : ∀ x, ν {x} = 0 := fun x => by
    rw [Measure.map_apply hre (measurableSet_singleton x)]
    refine le_antisymm ((Measure.restrict_apply_le _ _).trans (le_of_eq ?_)) zero_le
    have h1 : Complex.re ⁻¹' {x} = Complex.measurableEquivRealProd ⁻¹' ({x} ×ˢ univ) := by
      ext y; simp
    rw [h1, Complex.volume_preserving_equiv_real_prod.measure_preimage
      ((measurableSet_singleton _).prod MeasurableSet.univ).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod]; simp
  have hνa : NullSingletonClass ν := ⟨hν0⟩
  have hval : ∀ x, distr ν x = ar (Complex.re ⁻¹' Iic x ∩ A) := fun x => by
    rw [distr, Measure.real, Measure.map_apply hre measurableSet_Iic,
      Measure.restrict_apply (hre measurableSet_Iic)]; rfl
  have huniv : ν.real univ = ar A := by
    rw [Measure.real, Measure.map_apply hre MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ]; rfl
  have h1 : Tendsto (distr ν) atBot (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (by
      have h3 := tendsto_measure_iInter_atBot (μ := ν) (s := fun x : ℝ => Iic x)
        (fun x => measurableSet_Iic.nullMeasurableSet) (fun _ _ h => Iic_subset_Iic.2 h)
        ⟨0, measure_ne_top _ _⟩
      rwa [iInter_Iic_eq_empty_iff.2 (by simp), measure_empty] at h3)
  have h2 : Tendsto (distr ν) atTop (𝓝 (ar A)) := by
    rw [← huniv]
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_Iic_atTop ν)
  obtain ⟨x, hx⟩ := (h1.eventually (gt_mem_nhds ha)).exists
  obtain ⟨y, hy⟩ := (h2.eventually (lt_mem_nhds h)).exists
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge (continuous_distr (ν := ν)) ⟨x, hx.le⟩ ⟨y, hy.le⟩
  exact ⟨_, inter_subset_right, (hre measurableSet_Iic).inter hA, (hval t).symm.trans ht⟩

/-- A measurable planar set can be cut into pieces of equal area. -/
theorem exists_cut {a : ℝ} (ha : 0 < a) (k : ℕ) : ∀ {A : Set ℂ}, MeasurableSet A → volume A ≠ ∞ →
    k * a ≤ ar A → ∃ B : ℕ → Set ℂ, (∀ j < k, MeasurableSet (B j) ∧ B j ⊆ A ∧ ar (B j) = a) ∧
      ∀ i < k, ∀ j < k, i ≠ j → Disjoint (B i) (B j) := by
  induction k with
  | zero =>
    intro A _ _ _
    exact ⟨fun _ => ∅, fun j hj => absurd hj (Nat.not_lt_zero j),
      fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ k ih =>
    intro A hA hAf hk
    push_cast at hk
    have hk0 : (0 : ℝ) ≤ k * a := by positivity
    obtain ⟨B₀, hB₀, hB₀m, hB₀a⟩ := exists_subset_ar hA hAf ha (by linarith)
    have h1 : ar (A \ B₀) = ar A - a := by
      rw [← hB₀a]
      exact ar_sdiff hB₀ hB₀m hAf
    obtain ⟨B, hB, hBd⟩ := ih (hA.diff hB₀m)
      (ne_top_of_le_ne_top hAf (measure_mono sdiff_subset)) (by rw [h1]; linarith)
    have h2 : ∀ j < k, Disjoint B₀ (B j) := fun j hj =>
      (disjoint_sdiff_right : Disjoint B₀ (A \ B₀)).mono_right (hB j hj).2.1
    refine ⟨fun j => Nat.casesOn j B₀ B, fun j hj => ?_, fun i hi j hj hij => ?_⟩
    · cases j with
      | zero => exact ⟨hB₀m, hB₀, hB₀a⟩
      | succ j =>
        obtain ⟨b1, b2, b3⟩ := hB j (by omega)
        exact ⟨b1, b2.trans sdiff_subset, b3⟩
    · cases i with
      | zero =>
        cases j with
        | zero => exact absurd rfl hij
        | succ j => exact h2 j (by omega)
      | succ i =>
        cases j with
        | zero => exact (h2 i (by omega)).symm
        | succ j => exact hBd i (by omega) j (by omega) (by omega)

/-- A finite collection of disjoint sets of area `a` can be thinned out to a valid family, and only
a small area is lost. -/
theorem exists_fam {κ : Type*} [DecidableEq κ] (J : Finset κ) (B : κ → Set ℂ) (n : ℕ) {r a : ℝ}
    (ha : 0 < a) (hr : 0 ≤ r) (hrA : r ≤ (1 / 4) ^ n) (haA : a ≤ (1 / 4) ^ n)
    (hm : ∀ k ∈ J, MeasurableSet (B k)) (hd : ∀ k ∈ J, ∀ k' ∈ J, k ≠ k' → Disjoint (B k) (B k'))
    (hc : ∀ k ∈ J, ∃ c ∈ cells n, B k ⊆ cell n c) (hB : ∀ k ∈ J, ar (B k) = a) :
    ∃ F : Fam, F.Valid n r ∧ Real.pi / 4 * F.m ^ 2 = a ∧ (∀ p < F.K, ∃ k ∈ J, F.set p = B k) ∧
      J.card * a ≤ F.total + 4 ^ n * (r + 2 * a) := by
  classical
  choose! cc hcc hsub using hc
  set A : ℝ := (1 / 4) ^ n
  let M : ℕ := ⌊(A - max r a) / a⌋₊
  have hM0 : 0 ≤ (A - max r a) / a := div_nonneg (sub_nonneg.2 (max_le hrA haA)) ha.le
  have hM1 : M * a ≤ A - max r a := by
    have := Nat.floor_le hM0; rwa [le_div_iff₀ ha] at this
  have hM2 : A - max r a < M * a + a := by
    have := Nat.lt_floor_add_one ((A - max r a) / a)
    rw [div_lt_iff₀ ha] at this; linarith
  let Jc : ℕ × ℕ → Finset κ := fun c => J.filter fun k => cc k = c
  have hex : ∀ c, ∃ t ⊆ Jc c, t.card = min (Jc c).card M := fun c =>
    Finset.exists_subset_card_eq (min_le_left _ _)
  choose t htJ htc using hex
  have htJ' : ∀ c, ∀ k ∈ t c, k ∈ J ∧ cc k = c := fun c k hk => Finset.mem_filter.1 (htJ c hk)
  let J' : Finset κ := (cells n).biUnion t
  have hJ' : ∀ k ∈ J', k ∈ J := fun k hk => by
    obtain ⟨c, _, hk⟩ := Finset.mem_biUnion.1 hk
    exact (htJ' c k hk).1
  have hJc : ∀ c ∈ cells n, J'.filter (fun k => cc k = c) = t c := fun c hc => by
    ext k
    simp only [Finset.mem_filter, J', Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨c', _, hk⟩, hkc⟩
      rw [← hkc, (htJ' c' k hk).2]; exact hk
    · exact fun hk => ⟨⟨c, hc, hk⟩, (htJ' c k hk).2⟩
  let e := J'.equivFin
  let st : ℕ → Set ℂ := fun p => if h : p < J'.card then B (e.symm ⟨p, h⟩).1 else ∅
  have hst : ∀ p (h : p < J'.card), st p = B (e.symm ⟨p, h⟩).1 := fun p h => by
    simp only [st, h, dite_true]
  let F : Fam := ⟨J'.card, st, √(4 * a / Real.pi)⟩
  have hpi := Real.pi_pos
  have hFm : Real.pi / 4 * F.m ^ 2 = a := by
    simp only [F]; rw [Real.sq_sqrt (by positivity)]; field_simp
  have hU : ⋃ p ∈ Finset.range F.K, F.set p = ⋃ k ∈ J', B k := by
    ext x
    simp only [mem_iUnion, exists_prop, Finset.mem_range]
    constructor
    · rintro ⟨p, hp, hx⟩
      rw [show F.set p = st p from rfl, hst p hp] at hx
      exact ⟨_, (e.symm ⟨p, hp⟩).2, hx⟩
    · rintro ⟨k, hk, hx⟩
      refine ⟨(e ⟨k, hk⟩).1, (e ⟨k, hk⟩).2, ?_⟩
      rw [show F.set (e ⟨k, hk⟩).1 = st (e ⟨k, hk⟩).1 from rfl, hst _ (e ⟨k, hk⟩).2]
      simpa using hx
  have hfin : ∀ k ∈ J, volume (B k) ≠ ∞ := fun k hk =>
    ne_top_of_le_ne_top (volume_cell_ne_top n (cc k)) (measure_mono (hsub k hk))
  have hrest : ∀ c ∈ cells n, max r a ≤ ar (cell n c \ ⋃ p ∈ Finset.range F.K, F.set p) := by
    intro c hc
    have h1 : cell n c \ ⋃ p ∈ Finset.range F.K, F.set p = cell n c \ ⋃ k ∈ t c, B k := by
      rw [hU]
      ext x
      simp only [Set.mem_sdiff, mem_iUnion, exists_prop, not_exists, not_and]
      refine and_congr_right fun hx => ⟨fun h k hk => h k ?_, fun h k hk hxk => ?_⟩
      · rw [← hJc c hc] at hk; exact (Finset.mem_filter.1 hk).1
      · by_cases hkc : cc k = c
        · exact h k (by rw [← hJc c hc]; exact Finset.mem_filter.2 ⟨hk, hkc⟩) hxk
        · exact Set.disjoint_left.1 (cell_disjoint hkc) (hsub k (hJ' k hk) hxk) hx
    have h2 : (⋃ k ∈ t c, B k) ⊆ cell n c := iUnion₂_subset fun k hk =>
      (htJ' c k hk).2 ▸ hsub k (htJ' c k hk).1
    have h3 : ar (⋃ k ∈ t c, B k) = (t c).card * a := by
      exact ar_biUnion
        (fun k hk k' hk' h => hd k (htJ' c k hk).1 k' (htJ' c k' hk').1 h)
        (fun k hk => hm k (htJ' c k hk).1) (fun k hk => hfin k (htJ' c k hk).1)
        fun k hk => hB k (htJ' c k hk).1
    have h4 : ar (cell n c \ ⋃ k ∈ t c, B k) = A - (t c).card * a := by
      rw [← h3, show A = ar (cell n c) from (ar_cell n c).symm]
      exact ar_sdiff h2 (Finset.measurableSet_biUnion _ fun k hk =>
        hm k (htJ' c k hk).1) (volume_cell_ne_top n c)
    rw [h1, h4]
    have h5 : ((t c).card : ℝ) ≤ M := by
      rw [htc]; exact_mod_cast min_le_right _ _
    have := mul_le_mul_of_nonneg_right h5 ha.le
    linarith
  have hFa : ∀ p < F.K, ar (F.set p) = a := fun p hp => by
    rw [show F.set p = st p from rfl, hst p hp]
    exact hB _ (hJ' _ (e.symm ⟨p, hp⟩).2)
  refine ⟨F, ⟨fun p hp => ?_, fun p hp q hq hpq => ?_, fun p hp => ?_, fun p hp => ?_, ?_,
    fun c hc => (le_max_left _ _).trans (hrest c hc), fun c hc => ?_⟩, hFm, fun p hp => ?_, ?_⟩
  · rw [show F.set p = st p from rfl, hst p hp]
    exact hm _ (hJ' _ (e.symm ⟨p, hp⟩).2)
  · rw [show F.set p = st p from rfl, hst p hp, show F.set q = st q from rfl, hst q hq]
    refine hd _ (hJ' _ (e.symm ⟨p, hp⟩).2) _ (hJ' _ (e.symm ⟨q, hq⟩).2) fun h => hpq ?_
    simpa using e.symm.injective (Subtype.ext h)
  · rw [show F.set p = st p from rfl, hst p hp]
    exact ⟨_, hcc _ (hJ' _ (e.symm ⟨p, hp⟩).2), hsub _ (hJ' _ (e.symm ⟨p, hp⟩).2)⟩
  · rw [hFa p hp, hFm]
  · exact Real.sqrt_pos.2 (by positivity)
  · rw [hFm]; exact (le_max_right _ _).trans (hrest c hc)
  · exact ⟨_, hJ' _ (e.symm ⟨p, hp⟩).2, hst p hp⟩
  · have h1 : F.total = J'.card * a := by
      rw [Fam.total, Finset.sum_congr rfl fun p hp => hFa p (Finset.mem_range.1 hp),
        Finset.sum_const, nsmul_eq_mul, Finset.card_range]
    have h2 : (J.card : ℝ) = ∑ c ∈ cells n, ((Jc c).card : ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_fiberwise fun k hk => hcc k hk
    have h3 : (J'.card : ℝ) = ∑ c ∈ cells n, ((t c).card : ℝ) := by
      have := Finset.card_eq_sum_card_fiberwise (s := J') (t := cells n) (f := cc)
        fun k hk => hcc k (hJ' k hk)
      rw [Finset.sum_congr rfl fun c hc => by rw [hJc c hc]] at this
      exact_mod_cast this
    have h4 : (4 : ℝ) ^ n * (r + 2 * a) = ∑ c ∈ cells n, (r + 2 * a) := by
      rw [Finset.sum_const, card_cells, nsmul_eq_mul]; push_cast; ring
    rw [h1, h2, h3, h4, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c hc => ?_
    rw [htc]
    rcases le_total (Jc c).card M with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]
      have h5 : ((Jc c).card : ℝ) * a ≤ A := by
        have h6 : (⋃ k ∈ Jc c, B k) ⊆ cell n c := iUnion₂_subset fun k hk =>
          (Finset.mem_filter.1 hk).2 ▸ hsub k (Finset.mem_filter.1 hk).1
        have h7 : ar (⋃ k ∈ Jc c, B k) = (Jc c).card * a := by
          exact ar_biUnion
            (fun k hk k' hk' h => hd k (Finset.mem_filter.1 hk).1 k' (Finset.mem_filter.1 hk').1 h)
            (fun k hk => hm k (Finset.mem_filter.1 hk).1)
            (fun k hk => hfin k (Finset.mem_filter.1 hk).1)
            fun k hk => hB k (Finset.mem_filter.1 hk).1
        rw [← h7, show A = ar (cell n c) from (ar_cell n c).symm]
        exact ar_mono h6 (volume_cell_ne_top n c)
      have h8 : max r a ≤ r + a := max_le (by linarith) (by linarith)
      linarith

/-- There are families of small dyadic squares that fill almost everything. -/
theorem exists_square_fam (i n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Fam, F.Valid n ((1 / 2) ^ i * (1 / 4) ^ n) ∧ F.m ≤ δ ∧
      1 ≤ F.total + 2 * (1 / 2) ^ i ∧
      ∀ p < F.K, ∀ x ∈ F.set p, ∀ y ∈ F.set p, dist x y ≤ 2 * F.m := by
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_four
  obtain ⟨d, hd1, hd2⟩ : ∃ d : ℕ, (1 / 2 : ℝ) ^ d < δ / 2 ∧ i + 1 ≤ d := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    exact ((h.eventually (gt_mem_nhds (half_pos hδ))).and (eventually_ge_atTop (i + 1))).exists
  have hp : (0 : ℝ) < (1 / 4) ^ n := by positivity
  have h4n : (4 : ℝ) ^ n * (1 / 4) ^ n = 1 := by rw [← mul_pow]; norm_num
  have ha : (1 / 4 : ℝ) ^ (n + d) ≤ (1 / 2) ^ i / 2 * (1 / 4) ^ n := by
    rw [pow_add, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hp.le
    calc (1 / 4 : ℝ) ^ d ≤ (1 / 2) ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
      _ ≤ (1 / 2) ^ (i + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd2
      _ = _ := by rw [pow_succ]; ring
  have hi1 : (1 / 2 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨F, hF, hFm, hFB, hFt⟩ := exists_fam (cells (n + d)) (cell (n + d)) n
    (r := (1 / 2) ^ i * (1 / 4) ^ n) (a := (1 / 4) ^ (n + d)) (by positivity) (by positivity)
    (mul_le_of_le_one_left hp.le hi1) (by nlinarith) (fun c _ => measurableSet_cell _ c)
    (fun c _ c' _ h => cell_disjoint h) (fun c hc => ⟨(c.1 / 2 ^ d, c.2 / 2 ^ d), by
      rw [mem_cells, pow_add] at hc
      rw [mem_cells]
      exact ⟨Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hc.1),
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hc.2)⟩, cell_subset_cell c⟩)
    (fun c _ => ar_cell _ c)
  have hq : (1 / 4 : ℝ) ^ (n + d) = ((1 / 2) ^ (n + d)) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hm0 := hF.m_pos
  have hq0 : (0 : ℝ) < (1 / 2) ^ (n + d) := by positivity
  rw [hq] at hFm
  have hle : (1 / 2 : ℝ) ^ (n + d) ≤ F.m := by
    refine le_of_sq_le_sq ?_ hm0.le
    rw [← hFm]; nlinarith [sq_nonneg F.m]
  refine ⟨F, hF, ?_, ?_, fun p hp x hx y hy => ?_⟩
  · have h1 : F.m ≤ 2 * (1 / 2) ^ (n + d) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, ← hFm]
      nlinarith [sq_nonneg F.m, Real.pi_gt_three]
    have h2 : (1 / 2 : ℝ) ^ (n + d) ≤ (1 / 2) ^ d :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  · rw [card_cells] at hFt
    push_cast at hFt
    have h1 : (4 : ℝ) ^ (n + d) * (1 / 4) ^ (n + d) = 1 := by rw [← mul_pow]; norm_num
    rw [h1] at hFt
    have h2 := mul_le_mul_of_nonneg_left ha (by positivity : (0 : ℝ) ≤ 4 ^ n)
    have h3 : (4 : ℝ) ^ n * ((1 / 2) ^ i / 2 * (1 / 4) ^ n) = (1 / 2) ^ i / 2 := by
      calc _ = (1 / 2 : ℝ) ^ i / 2 * (4 ^ n * (1 / 4) ^ n) := by ring
        _ = _ := by rw [h4n, mul_one]
    have h4 : (4 : ℝ) ^ n * ((1 / 2) ^ i * (1 / 4) ^ n) = (1 / 2) ^ i := by
      calc _ = (1 / 2 : ℝ) ^ i * (4 ^ n * (1 / 4) ^ n) := by ring
        _ = _ := by rw [h4n, mul_one]
    linarith
  · obtain ⟨c, _, hc⟩ := hFB p hp
    rw [hc] at hx hy
    have := dist_le_of_mem_ccell (cell_subset_ccell _ _ hx) (cell_subset_ccell _ _ hy)
    linarith

end HausdorffMeasuresPlaneLine
