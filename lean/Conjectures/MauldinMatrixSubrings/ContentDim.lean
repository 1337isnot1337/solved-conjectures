import Conjectures.MauldinMatrixSubrings.Content
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Content, Hausdorff dimension and compact subsets of analytic sets

Zero content in exponent `d` bounds the Hausdorff dimension by `d`, and sets of dimension below `d`
have zero content. An analytic set of positive content has a compact subset of positive content.
-/

namespace MauldinMatrixSubrings

open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- The `3^|ι|` cubes of level `ℓ` around the position `k`. -/
def nbr (ℓ : ℕ) (k : ι → ℤ) : Set (Cube ι) := {q | q.1 = ℓ ∧ ∀ i, q.2 i ∈ Icc (k i - 1) (k i + 1)}

theorem W_nbr_le (d : ℝ) (ℓ : ℕ) (k : ι → ℤ) :
    W d (nbr ℓ k) ≤ 3 ^ Fintype.card ι * wt d ℓ := by
  classical
  set F : Finset (Cube ι) :=
    (Fintype.piFinset fun i => Finset.Icc (k i - 1) (k i + 1)).image (Prod.mk ℓ) with hF
  have h1 : nbr ℓ k ⊆ ⋃ q ∈ F, {q} := by
    rintro ⟨a, b⟩ ⟨h, h'⟩
    simp only [mem_iUnion, mem_singleton_iff, exists_prop, exists_eq_right', hF, Finset.mem_image,
      Fintype.mem_piFinset, Finset.mem_Icc]
    exact ⟨b, h', by rw [← h]⟩
  have h2 : ∀ q ∈ F, W d {q} = wt d ℓ := by
    intro q hq
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hq
    exact W_singleton d _
  have h3 : F.card ≤ 3 ^ Fintype.card ι := by
    refine Finset.card_image_le.trans ?_
    rw [Fintype.card_piFinset]
    refine (Finset.prod_le_pow_card _ _ 3 fun i _ => ?_).trans (by simp)
    rw [Int.card_Icc]; omega
  calc W d (nbr ℓ k) ≤ ∑ q ∈ F, W d {q} := (measure_mono h1).trans (measure_biUnion_finset_le _ _)
    _ = F.card * wt d ℓ := by rw [Finset.sum_congr rfl h2]; simp
    _ ≤ _ := by gcongr; exact_mod_cast h3

omit [Fintype ι] in
theorem mem_nbr {ℓ : ℕ} {x y : ι → ℝ} (h : ∀ i, |x i - y i| ≤ (2 ^ ℓ)⁻¹) :
    (ℓ, idx ℓ y) ∈ nbr ℓ (idx ℓ x) := by
  refine ⟨rfl, fun i => ?_⟩
  have hp : (0 : ℝ) < 2 ^ ℓ := by positivity
  have h1 := abs_le.1 (h i)
  have e : (2 ^ ℓ : ℝ)⁻¹ * 2 ^ ℓ = 1 := inv_mul_cancel₀ hp.ne'
  have h2 : y i * 2 ^ ℓ ≤ x i * 2 ^ ℓ + 1 := by nlinarith [h1.1]
  have h3 : x i * 2 ^ ℓ ≤ y i * 2 ^ ℓ + 1 := by nlinarith [h1.2]
  simp only [idx, mem_Icc]
  constructor
  · have := Int.floor_le_floor h3; rw [Int.floor_add_one] at this; omega
  · have := Int.floor_le_floor h2; rw [Int.floor_add_one] at this; omega

omit [Fintype ι] in
theorem abs_sub_le_of_idx {ℓ : ℕ} {x y : ι → ℝ} (h : idx ℓ x = idx ℓ y) (i : ι) :
    |x i - y i| ≤ (2 ^ ℓ)⁻¹ := by
  have hp : (0 : ℝ) < 2 ^ ℓ := by positivity
  have h1 := (Int.abs_sub_lt_one_of_floor_eq_floor (congrFun h i)).le
  rw [← sub_mul, abs_mul, abs_of_pos hp] at h1
  rwa [← one_div, le_div_iff₀ hp]

theorem ediam_cset_le (q : Cube ι) : ediam (cset q) ≤ ENNReal.ofReal ((2 ^ q.1)⁻¹) := by
  refine ediam_le fun x hx y hy => ?_
  rw [edist_dist]
  refine ENNReal.ofReal_le_ofReal ((dist_pi_le_iff (by positivity)).2 fun i => ?_)
  exact abs_sub_le_of_idx (hx.trans hy.symm) i

theorem two_rpow_neg_mul (d : ℝ) (ℓ : ℕ) : (2 : ℝ) ^ (-(d * ℓ)) = ((2 ^ ℓ : ℝ)⁻¹) ^ d := by
  rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num), ← Real.rpow_mul (by norm_num)]
  congr 1; ring

theorem ediam_rpow_le {d : ℝ} (hd : 0 < d) (q : Cube ι) : ediam (cset q) ^ d ≤ wt d q.1 := by
  refine (ENNReal.rpow_le_rpow (ediam_cset_le q) hd.le).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hd.le, wt, two_rpow_neg_mul]

theorem W_eq_tsum (d : ℝ) (C : Set (Cube ι)) : W d C = ∑' q : C, wt d q.1.1 := by
  rw [W_apply, tsum_subtype C fun q => wt d q.1]

theorem wt_le_W (d : ℝ) {C : Set (Cube ι)} {q : Cube ι} (h : q ∈ C) : wt d q.1 ≤ W d C := by
  rw [← W_singleton]; exact measure_mono (singleton_subset_iff.2 h)

theorem dimH_le_of_content_eq_zero {d : ℝ} (hd : 0 < d) {E : Set (ι → ℝ)} (h : content d E = 0) :
    dimH E ≤ ENNReal.ofReal d := by
  have h1 : ∀ n : ℕ, ∃ C : Set (Cube ι), E ⊆ ⋃ q ∈ C, cset q ∧ W d C < ((n : ℝ≥0∞) + 1)⁻¹ :=
    fun n => exists_cover (by rw [h]; simp)
  choose C hC hW using h1
  have ht : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    have := (tendsto_add_atTop_iff_nat 1).2 ENNReal.tendsto_inv_nat_nhds_zero
    simpa using this
  have h0 : Measure.hausdorffMeasure d E ≤ 0 := by
    refine (Measure.hausdorffMeasure_le_liminf_tsum (l := atTop) d E
      (fun n : ℕ => (((n : ℝ≥0∞) + 1)⁻¹) ^ d⁻¹) ?_ (fun n (q : C n) => cset q.1)
      (Eventually.of_forall fun n q => ?_)
      (Eventually.of_forall fun n => by simpa [iUnion_subtype] using hC n)).trans ?_
    · simpa [hd] using ht.ennrpow_const d⁻¹
    · rw [← ENNReal.rpow_le_rpow_iff hd, ENNReal.rpow_inv_rpow hd.ne']
      exact (ediam_rpow_le hd _).trans ((wt_le_W d q.2).trans (hW n).le)
    · refine le_of_le_of_eq (liminf_le_liminf (Eventually.of_forall fun n => ?_)) ht.liminf_eq
      refine le_trans ?_ (hW n).le
      rw [W_eq_tsum]
      exact ENNReal.tsum_le_tsum fun q => ediam_rpow_le hd _
  have h2 := dimH_le_of_hausdorffMeasure_ne_top (d := d.toNNReal) (s := E)
    (by rw [Real.coe_toNNReal d hd.le, nonpos_iff_eq_zero.1 h0]; simp)
  exact h2

theorem content_le_ediam {d : ℝ} (hd : 0 < d) {S : Set (ι → ℝ)} (hS : ediam S ≤ 1) :
    content d S ≤ 3 ^ Fintype.card ι * ENNReal.ofReal (2 ^ d) * ediam S ^ d := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · refine (content_le d (C := ∅) (by simp)).trans (by simp)
  have key : ∀ ℓ : ℕ, ediam S ≤ ENNReal.ofReal ((2 ^ ℓ)⁻¹) →
      content d S ≤ 3 ^ Fintype.card ι * wt d ℓ := by
    intro ℓ hℓ
    refine (content_le d (C := nbr ℓ (idx ℓ x)) fun y hy => ?_).trans (W_nbr_le d ℓ _)
    refine mem_iUnion₂.2 ⟨(ℓ, idx ℓ y), mem_nbr fun i => ?_, rfl⟩
    have h1 := (edist_le_ediam_of_mem hx hy).trans hℓ
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    exact (dist_le_pi_dist x y i).trans h1
  rcases eq_or_ne (ediam S) 0 with h0 | h0
  · have ht : Tendsto (fun ℓ : ℕ => (3 ^ Fintype.card ι : ℝ≥0∞) * wt d ℓ) atTop (𝓝 0) := by
      have h1 : Tendsto (fun ℓ : ℕ => (2 : ℝ) ^ (-(d * ℓ))) atTop (𝓝 0) :=
        (tendsto_rpow_atBot_of_base_gt_one _ one_lt_two).comp
          (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hd))
      have h2 := ENNReal.Tendsto.const_mul (a := (3 ^ Fintype.card ι : ℝ≥0∞))
        (ENNReal.tendsto_ofReal h1) (Or.inr (by simp))
      simpa [wt] using h2
    exact (ge_of_tendsto' ht fun ℓ => key ℓ (by rw [h0]; exact zero_le)).trans zero_le
  · have hfin : ediam S ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hS
    set D := (ediam S).toReal with hD
    have hD0 : 0 < D := ENNReal.toReal_pos h0 hfin
    have hD1 : D ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hS
    have hDe : ediam S = ENNReal.ofReal D := (ENNReal.ofReal_toReal hfin).symm
    obtain ⟨n, n1, n2⟩ := exists_nat_pow_near_of_lt_one hD0 hD1 (y := (2 : ℝ)⁻¹) (by positivity)
      (by norm_num)
    refine (key n (by rw [hDe, ← inv_pow]; exact ENNReal.ofReal_le_ofReal n2)).trans ?_
    rw [mul_assoc]
    gcongr
    rw [hDe, ENNReal.ofReal_rpow_of_pos hD0, ← ENNReal.ofReal_mul (by positivity), wt,
      two_rpow_neg_mul, ← Real.mul_rpow (by norm_num) hD0.le]
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ hd.le)
    rw [pow_succ, inv_pow] at n1
    linarith

theorem content_eq_zero_of_dimH_lt {d : ℝ} (hd : 0 < d) {E : Set (ι → ℝ)}
    (h : dimH E < ENNReal.ofReal d) : content d E = 0 := by
  have h0 : Measure.hausdorffMeasure d E = 0 := by
    have := hausdorffMeasure_of_dimH_lt (d := d.toNNReal) (s := E) h
    rwa [Real.coe_toNNReal d hd.le] at this
  rw [Measure.hausdorffMeasure_apply, ← nonpos_iff_eq_zero] at h0
  have h1 := (le_iSup₂ (f := fun (r : ℝ≥0∞) (_ : 0 < r) => ⨅ (t : ℕ → Set (ι → ℝ))
    (_ : E ⊆ ⋃ n, t n) (_ : ∀ n, ediam (t n) ≤ r), ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ d)
    1 one_pos).trans h0
  set K : ℝ≥0∞ := 3 ^ Fintype.card ι * ENNReal.ofReal (2 ^ d) with hK
  have hKt : K ≠ ∞ := ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
  rw [← nonpos_iff_eq_zero]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hK0 : 0 < (ε : ℝ≥0∞) / (K + 1) :=
    ENNReal.div_pos (ENNReal.coe_pos.2 hε).ne' (ENNReal.add_ne_top.2 ⟨hKt, ENNReal.one_ne_top⟩)
  have h2 := lt_of_le_of_lt h1 hK0
  simp only [iInf_lt_iff] at h2
  obtain ⟨t, htE, ht1, hts⟩ := h2
  calc content d E ≤ ∑' n, content d (t n) := (content_mono d htE).trans (content_iUnion_le d t)
    _ ≤ ∑' n, (K * (⨆ _ : (t n).Nonempty, ediam (t n) ^ d)) := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        rcases (t n).eq_empty_or_nonempty with h' | h'
        · rw [h']; exact (content_le d (C := ∅) (by simp)).trans (by simp)
        · rw [ciSup_pos h']
          exact content_le_ediam hd (ht1 n)
    _ ≤ (K + 1) * ((ε : ℝ≥0∞) / (K + 1)) := by
        rw [ENNReal.tsum_mul_left]
        gcongr
        exact le_self_add
    _ ≤ 0 + ε := by rw [zero_add]; exact ENNReal.mul_div_le

/-! ### Compact subsets -/

/-- Sequences whose first `k` terms are bounded by those of `N`. -/
def box (k : ℕ) (N : ℕ → ℕ) : Set (ℕ → ℕ) := {x | ∀ i < k, x i ≤ N i}

theorem exists_bounds {f : (ℕ → ℕ) → ι → ℝ} {d : ℝ} {c : ℝ≥0∞} (h : c < content d (range f)) :
    ∃ N : ℕ → ℕ, ∀ k, c < content d (f '' box k N) := by
  have step : ∀ (k : ℕ) (N : ℕ → ℕ), c < content d (f '' box k N) →
      ∃ m, c < content d (f '' box (k + 1) (Function.update N k m)) := by
    intro k N hN
    have e : f '' box k N ⊆ ⋃ m, f '' box (k + 1) (Function.update N k m) := by
      rintro _ ⟨x, hx, rfl⟩
      refine mem_iUnion.2 ⟨x k, x, fun i hi => ?_, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · rw [Function.update_of_ne h.ne]; exact hx i h
      · simp
    have hm : Monotone fun m => f '' box (k + 1) (Function.update N k m) := by
      refine fun m m' h => image_mono fun x hx i hi => (hx i hi).trans ?_
      rcases eq_or_ne i k with rfl | h'
      · simpa using h
      · simp [Function.update_of_ne h']
    exact lt_iSup_iff.1 (hN.trans_le ((content_mono d e).trans (content_iUnion_of_monotone d hm)))
  let S : (k : ℕ) → {N : ℕ → ℕ // c < content d (f '' box k N)} := fun k =>
    Nat.rec ⟨fun _ => 0, by simpa [box] using h⟩
      (fun k N => ⟨Function.update N.1 k (step k N.1 N.2).choose, (step k N.1 N.2).choose_spec⟩) k
  have hS : ∀ k, (S (k + 1)).1 = Function.update (S k).1 k (step k (S k).1 (S k).2).choose :=
    fun k => rfl
  have hst : ∀ i k, i < k → (S k).1 i = (S (i + 1)).1 i := by
    intro i k hik
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hik with h | rfl
      · rw [hS, Function.update_of_ne h.ne, ih h]
      · rfl
  refine ⟨fun i => (S (i + 1)).1 i, fun k => ?_⟩
  have : box k (fun i => (S (i + 1)).1 i) = box k (S k).1 := by
    ext x; exact forall₂_congr fun i hi => by rw [hst i k hi]
  rw [this]; exact (S k).2

theorem exists_box_subset {V : Set (ℕ → ℕ)} (hV : IsOpen V) {N : ℕ → ℕ}
    (h : {x | ∀ i, x i ≤ N i} ⊆ V) : ∃ k, box k N ⊆ V := by
  by_contra hcon
  push Not at hcon
  simp only [not_subset] at hcon
  choose x hx hxV using hcon
  have hc : IsCompact {x : ℕ → ℕ | ∀ i, x i ≤ N i} := by
    have := isCompact_univ_pi fun i => (finite_Iic (N i)).isCompact
    convert this using 1
    ext x; simp [Pi.le_def]
  obtain ⟨z, hz, φ, hφ, hlim⟩ := hc.tendsto_subseq (x := fun k i => if i < k then x k i else 0)
    (fun k i => by
      by_cases h : i < k
      · simpa [h] using hx k i h
      · simp [h])
  have h2 : Tendsto (fun k => x (φ k)) atTop (𝓝 z) := by
    rw [tendsto_pi_nhds] at hlim ⊢
    intro i
    refine (hlim i).congr' ?_
    filter_upwards [eventually_gt_atTop i] with k hk
    simp [hk.trans_le (hφ.id_le k)]
  obtain ⟨k, hk⟩ := (h2.eventually (hV.mem_nhds (h hz))).exists
  exact hxV _ hk

theorem exists_compact_content_pos {d : ℝ} {A : Set (ι → ℝ)} (hA : AnalyticSet A)
    (h : content d A ≠ 0) : ∃ K ⊆ A, IsCompact K ∧ content d K ≠ 0 := by
  rw [AnalyticSet] at hA
  rcases hA with rfl | ⟨f, hf, rfl⟩
  · exact ⟨∅, subset_rfl, isCompact_empty, h⟩
  obtain ⟨c, hc0, hc⟩ := exists_between (pos_iff_ne_zero.2 h)
  obtain ⟨N, hN⟩ := exists_bounds hc
  have hcomp : IsCompact {x : ℕ → ℕ | ∀ i, x i ≤ N i} := by
    have := isCompact_univ_pi fun i => (finite_Iic (N i)).isCompact
    convert this using 1
    ext x; simp [Pi.le_def]
  refine ⟨f '' {x | ∀ i, x i ≤ N i}, image_subset_range _ _, hcomp.image hf, fun h0 => ?_⟩
  have hp : (3 ^ Fintype.card ι : ℝ≥0∞) ≠ 0 := by positivity
  have hpt : (3 ^ Fintype.card ι : ℝ≥0∞) ≠ ∞ := by simp
  obtain ⟨C, hC, hW⟩ := exists_cover (h0.trans_lt (ENNReal.div_pos hc0.ne' hpt))
  set U : Set (ι → ℝ) := ⋃ q ∈ C, thickening ((2 ^ q.1 : ℝ)⁻¹) (cset q) with hU
  have hUo : IsOpen U := isOpen_biUnion fun q _ => isOpen_thickening
  have hKU : {x : ℕ → ℕ | ∀ i, x i ≤ N i} ⊆ f ⁻¹' U := by
    intro x hx
    obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 (hC (mem_image_of_mem f hx))
    exact mem_iUnion₂.2 ⟨q, hq, self_subset_thickening (by positivity) _ hxq⟩
  obtain ⟨k, hk⟩ := exists_box_subset (hUo.preimage hf) hKU
  have h1 : f '' box k N ⊆ ⋃ q ∈ ⋃ q ∈ C, nbr q.1 q.2, cset q := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 (hk hx)
    obtain ⟨y, hy, hd⟩ := mem_thickening_iff.1 hxq
    refine mem_iUnion₂.2 ⟨(q.1, idx q.1 (f x)), mem_iUnion₂.2 ⟨q, hq, ?_⟩, rfl⟩
    rw [← show idx q.1 y = q.2 from hy]
    refine mem_nbr fun i => ?_
    rw [abs_sub_comm]
    exact (dist_le_pi_dist (f x) y i).trans hd.le
  have h2 : W d (⋃ q ∈ C, nbr q.1 q.2) ≤ 3 ^ Fintype.card ι * W d C := by
    refine (measure_biUnion_le _ C.to_countable _).trans ?_
    rw [W_eq_tsum d C, ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun q => W_nbr_le d _ _
  have h3 : c < c := by
    calc c < _ := hN k
      _ ≤ _ := (content_le d h1).trans h2
      _ ≤ 3 ^ Fintype.card ι * (c / 3 ^ Fintype.card ι) := by gcongr
      _ = c := ENNReal.mul_div_cancel hp hpt
  exact lt_irrefl _ h3

end

end MauldinMatrixSubrings
