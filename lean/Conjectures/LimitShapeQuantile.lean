import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Quantiles and rounding

A law on `[0, ∞)` is the image of the uniform law on `[0, 1)` under its right-continuous quantile
function. The quantile function is rounded in both variables: values go down to a grid of
mesh `1/N`, capped at `N`, and levels go down to a grid of mesh `1/K`.
-/

namespace LimitShapes

open MeasureTheory Set
open scoped NNReal ENNReal

/-- The uniform law on `[0, 1)`. -/
noncomputable def uni : Measure ℝ := volume.restrict (Ico 0 1)

instance : IsProbabilityMeasure uni := ⟨by simp [uni]⟩

section Quantile

variable (ν : Measure ℝ≥0)

/-- The right-continuous quantile function. -/
noncomputable def quantile (u : ℝ) : ℝ≥0 := sInf {t | u < ν.real (Iic t)}

variable [IsProbabilityMeasure ν]

theorem exists_lt_quantile {u : ℝ} (hu : u < 1) : ∃ t : ℝ≥0, u < ν.real (Iic t) := by
  have h : Filter.Tendsto (fun t : ℝ≥0 => ν.real (Iic t)) Filter.atTop (nhds 1) := by
    have := (ENNReal.tendsto_toReal (measure_ne_top ν univ)).comp (tendsto_measure_Iic_atTop ν)
    rw [measure_univ, ENNReal.toReal_one] at this
    exact this
  exact (h.eventually (lt_mem_nhds hu)).exists

theorem quantile_lt_iff {u : ℝ} (hu : u < 1) {s : ℝ≥0} (hs : 0 < s) :
    quantile ν u < s ↔ u < ν.real (Iio s) := by
  constructor
  · intro h
    obtain ⟨t, ht, hts⟩ := (csInf_lt_iff (OrderBot.bddBelow _) (exists_lt_quantile ν hu)).1 h
    exact lt_of_lt_of_le ht (measureReal_mono fun x hx => lt_of_le_of_lt hx hts)
  · intro h
    by_contra hc
    have hall : ∀ t < s, ν.real (Iic t) ≤ u := fun t ht => by
      by_contra h'
      have hq : quantile ν u ≤ t := csInf_le (OrderBot.bddBelow _) (not_le.1 h')
      exact hc (hq.trans_lt ht)
    obtain ⟨a, ha, has, hat⟩ := exists_seq_strictMono_tendsto' hs
    have hU : Iio s = ⋃ n, Iic (a n) := by
      ext x
      simp only [mem_Iio, mem_iUnion, mem_Iic]
      exact ⟨fun hx => ((hat.eventually (lt_mem_nhds hx)).exists).imp fun n hn => hn.le,
        fun ⟨n, hn⟩ => hn.trans_lt (has n).2⟩
    have ht := tendsto_measure_iUnion_atTop (μ := ν)
      (monotone_nat_of_le_succ fun n => Iic_subset_Iic.2 (ha n.lt_succ_self).le)
    rw [← hU] at ht
    have ht' := (ENNReal.tendsto_toReal (measure_ne_top ν (Iio s))).comp ht
    exact absurd (le_of_tendsto' ht' fun n => hall _ (has n).2) (not_le.2 h)

theorem quantile_mono {u u' : ℝ} (h : u ≤ u') (hu : u' < 1) : quantile ν u ≤ quantile ν u' :=
  csInf_le_csInf (OrderBot.bddBelow _) (exists_lt_quantile ν hu) fun _ ht => lt_of_le_of_lt h ht

theorem quantile_of_one_le {u : ℝ} (hu : 1 ≤ u) : quantile ν u = 0 := by
  have : {t | u < ν.real (Iic t)} = ∅ :=
    eq_empty_of_forall_notMem fun t ht => absurd (lt_of_lt_of_le ht measureReal_le_one) (not_lt.2 hu)
  rw [quantile, this, NNReal.sInf_empty]

theorem setOf_quantile_lt {s : ℝ≥0} (hs : 0 < s) :
    {u | quantile ν u < s} = Iio (ν.real (Iio s)) ∪ Ici 1 := by
  ext u
  rcases lt_or_ge u 1 with hu | hu
  · simp [quantile_lt_iff ν hu hs, not_le.2 hu]
  · simp [quantile_of_one_le ν hu, hs, hu]

theorem measurable_quantile : Measurable (quantile ν) := by
  refine measurable_of_Iio fun s => ?_
  rcases eq_zero_or_pos s with rfl | hs
  · simp
  · change MeasurableSet {u | quantile ν u < s}
    rw [setOf_quantile_lt ν hs]
    exact measurableSet_Iio.union measurableSet_Ici

/-- The quantile function carries the uniform law to the given law. -/
theorem map_quantile : uni.map (quantile ν) = ν := by
  have : IsProbabilityMeasure (uni.map (quantile ν)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_quantile ν).aemeasurable).2 inferInstance
  have key : ∀ s, (uni.map (quantile ν)) (Iio s) = ν (Iio s) := by
    intro s
    rcases eq_zero_or_pos s with rfl | hs
    · simp
    rw [Measure.map_apply (measurable_quantile ν) measurableSet_Iio]
    change uni {u | quantile ν u < s} = _
    have hp : ν.real (Iio s) ≤ 1 := measureReal_le_one
    rw [setOf_quantile_lt ν hs, uni,
      Measure.restrict_apply (measurableSet_Iio.union measurableSet_Ici)]
    have : (Iio (ν.real (Iio s)) ∪ Ici 1) ∩ Ico (0 : ℝ) 1 = Ico 0 (ν.real (Iio s)) := by
      ext u
      simp only [mem_inter_iff, mem_union, mem_Iio, mem_Ici, mem_Ico]
      constructor
      · rintro ⟨h | h, h1, h2⟩
        · exact ⟨h1, h⟩
        · exact absurd h2 (not_lt.2 h)
      · exact fun h => ⟨Or.inl h.2, h.1, h.2.trans_le hp⟩
    rw [this, Real.volume_Ico, sub_zero, ofReal_measureReal]
  refine Measure.ext_of_Ici _ _ fun s => ?_
  rw [← compl_Iio, measure_compl measurableSet_Iio (measure_ne_top _ _),
    measure_compl measurableSet_Iio (measure_ne_top _ _), key, measure_univ, measure_univ]

end Quantile

/-! ### Rounding -/

section Rounding

variable (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (N K : ℕ)

/-- The grid index of the quantile at a level, capped at `N²`. -/
noncomputable def cellIndex (u : ℝ) : ℕ := min ⌊(N : ℝ≥0) * quantile ν u⌋₊ (N ^ 2)

/-- The rounded law: the grid index at each level `k/K`. -/
noncomputable def roundLaw (k : Fin K) : Fin (N ^ 2 + 1) :=
  ⟨cellIndex ν N ((k : ℕ) / K), Nat.lt_succ_of_le (min_le_right _ _)⟩

variable [NeZero K]

/-- The label of a level. -/
noncomputable def label (u : ℝ) : Fin K := Fin.ofNat K ⌊(K : ℝ) * u⌋₊

theorem label_val {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) : (label K u : ℕ) = ⌊(K : ℝ) * u⌋₊ := by
  have hK : (0 : ℝ) < K := Nat.cast_pos.2 (NeZero.pos K)
  refine Nat.mod_eq_of_lt ((Nat.floor_lt (by have := hu.1; positivity)).2 ?_)
  exact mul_lt_of_lt_one_right hK hu.2

theorem label_eq_iff {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) (k : Fin K) :
    label K u = k ↔ u ∈ Ico ((k : ℕ) / K : ℝ) (((k : ℕ) + 1) / K) := by
  have hK : (0 : ℝ) < K := Nat.cast_pos.2 (NeZero.pos K)
  rw [Fin.ext_iff, label_val K hu, Nat.floor_eq_iff (by have := hu.1; positivity), mem_Ico,
    div_le_iff₀ hK, lt_div_iff₀ hK, mul_comm u]

theorem measurable_label : Measurable (label K) :=
  (measurable_of_countable _).comp ((Nat.measurable_floor).comp (measurable_const.mul measurable_id))

theorem cell_subset (k : Fin K) : Ico ((k : ℕ) / K : ℝ) (((k : ℕ) + 1) / K) ⊆ Ico 0 1 := by
  have hK : (0 : ℝ) < K := Nat.cast_pos.2 (NeZero.pos K)
  refine Ico_subset_Ico (by positivity) ((div_le_one hK).2 ?_)
  exact_mod_cast k.2

theorem uni_cell (k : Fin K) : uni {u | label K u = k} = (K : ℝ≥0∞)⁻¹ := by
  have hK : (0 : ℝ) < K := Nat.cast_pos.2 (NeZero.pos K)
  rw [uni, Measure.restrict_apply' measurableSet_Ico]
  have : {u | label K u = k} ∩ Ico (0 : ℝ) 1 = Ico ((k : ℕ) / K : ℝ) (((k : ℕ) + 1) / K) := by
    ext u
    exact ⟨fun h => (label_eq_iff K h.2 k).1 h.1,
      fun h => ⟨(label_eq_iff K (cell_subset K k h) k).2 h, cell_subset K k h⟩⟩
  rw [this, Real.volume_Ico, ← sub_div, add_sub_cancel_left, one_div, ENNReal.ofReal_inv_of_pos hK,
    ENNReal.ofReal_natCast]

variable {N K}

theorem cellIndex_mono {u u' : ℝ} (h : u ≤ u') (hu : u' < 1) : cellIndex ν N u ≤ cellIndex ν N u' :=
  min_le_min (Nat.floor_mono (by gcongr; exact quantile_mono ν h hu)) le_rfl

theorem label_div_le {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) : ((label K u : ℕ) : ℝ) / K ≤ u :=
  ((label_eq_iff K hu _).1 rfl).1

/-- Rounding lowers every weight. -/
theorem roundLaw_le (hN : 0 < N) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    ((roundLaw ν N K (label K u) : ℕ) : ℝ≥0) / N ≤ quantile ν u := by
  have hN' : (0 : ℝ≥0) < N := Nat.cast_pos.2 hN
  rw [div_le_iff₀ hN', mul_comm]
  have h1 : (roundLaw ν N K (label K u) : ℕ) ≤ ⌊(N : ℝ≥0) * quantile ν u⌋₊ :=
    (cellIndex_mono ν (label_div_le hu) hu.2).trans (min_le_left _ _)
  exact (Nat.cast_le.2 h1).trans (Nat.floor_le (zero_le))

omit [IsProbabilityMeasure ν] in
theorem min_quantile_le (hN : 0 < N) (u : ℝ) :
    min (quantile ν u) N ≤ (cellIndex ν N u : ℝ≥0) / N + 1 / N := by
  have hN' : (0 : ℝ≥0) < N := Nat.cast_pos.2 hN
  rw [← add_div, le_div_iff₀ hN']
  rcases le_total ⌊(N : ℝ≥0) * quantile ν u⌋₊ (N ^ 2) with h | h
  · rw [cellIndex, min_eq_left h]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hN'.le).trans
      (by rw [mul_comm]; exact (Nat.lt_floor_add_one _).le)
  · rw [cellIndex, min_eq_right h]
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hN'.le).trans ?_
    push_cast
    rw [pow_two]
    exact le_self_add

/-- Rounding the levels rarely changes the grid index. -/
theorem uni_round_ne (hN : 0 < N) :
    uni {u | ¬ min (quantile ν u) N ≤ ((roundLaw ν N K (label K u) : ℕ) : ℝ≥0) / N + 1 / N} ≤
      (N : ℝ≥0∞) ^ 2 / K := by
  have hK : (0 : ℝ) < K := Nat.cast_pos.2 (NeZero.pos K)
  let z : ℕ → ℕ := fun k => if k < K then cellIndex ν N (k / K) else N ^ 2
  have hz : Monotone z := by
    refine monotone_nat_of_le_succ fun k => ?_
    by_cases h1 : k + 1 < K
    · simp only [z, h1, (Nat.lt_succ_self k).trans h1, ite_true]
      refine cellIndex_mono ν (by gcongr; simp) ((div_lt_one hK).2 (by exact_mod_cast h1))
    · simp only [z, h1, ite_false]
      split_ifs
      · exact min_le_right _ _
      · exact le_rfl
  let S : Finset (Fin K) := Finset.univ.filter fun k : Fin K => z (k : ℕ) < z ((k : ℕ) + 1)
  have hsub : {u | ¬ min (quantile ν u) N ≤ ((roundLaw ν N K (label K u) : ℕ) : ℝ≥0) / N + 1 / N} ∩
      Ico 0 1 ⊆ ⋃ k ∈ S, {u | label K u = k} := by
    rintro u ⟨h, hu⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, mem_iUnion, mem_ofPred_eq, exists_prop,
      exists_eq_right']
    by_contra hc
    refine h ((min_quantile_le ν hN u).trans ?_)
    gcongr
    have hlt := (label K u).2
    have h2 := ((label_eq_iff K hu _).1 rfl).2
    have h3 : cellIndex ν N u ≤ z ((label K u : ℕ) + 1) := by
      simp only [z]
      split_ifs with h4
      · refine cellIndex_mono ν (by push_cast; exact h2.le) ((div_lt_one hK).2 (by exact_mod_cast h4))
      · exact min_le_right _ _
    refine (h3.trans (not_lt.1 hc)).trans ?_
    simp only [z, hlt, ite_true]
    exact le_rfl
  calc uni _ ≤ uni (⋃ k ∈ S, {u | label K u = k}) := by
        rw [uni, Measure.restrict_apply' measurableSet_Ico, Measure.restrict_apply' measurableSet_Ico]
        exact measure_mono fun u hu => ⟨hsub hu, hu.2⟩
    _ ≤ ∑ k ∈ S, uni {u | label K u = k} := measure_biUnion_finset_le _ _
    _ = S.card * (K : ℝ≥0∞)⁻¹ := by
        simp [uni_cell]
    _ ≤ _ := by
        rw [div_eq_mul_inv]
        gcongr
        have h1 : S.card ≤
            ∑ k ∈ Finset.range K, (z (k + 1) - z k) := by
          rw [Finset.card_filter,
            Fin.sum_univ_eq_sum_range (fun k => if z k < z (k + 1) then 1 else 0)]
          refine Finset.sum_le_sum fun k _ => ?_
          split_ifs <;> omega
        rw [Finset.sum_range_tsub hz] at h1
        have h2 : z K = N ^ 2 := by simp [z]
        exact_mod_cast h1.trans ((Nat.sub_le _ _).trans h2.le)

/-- A rounded weight is below a grid value only at levels below the mass of that range. -/
theorem lt_of_roundLaw_lt (hN : 0 < N) {q : ℕ} (hq : 0 < q) (hqN : q ≤ N ^ 2) {k : Fin K}
    (h : (roundLaw ν N K k : ℕ) < q) : ((k : ℕ) : ℝ) / K < ν.real (Iio ((q : ℝ≥0) / N)) := by
  have hK : (0 : ℝ) < K := Nat.cast_pos.2 (NeZero.pos K)
  have hN' : (0 : ℝ≥0) < N := Nat.cast_pos.2 hN
  refine (quantile_lt_iff ν ((div_lt_one hK).2 (by exact_mod_cast k.2)) (by positivity)).1 ?_
  rw [lt_div_iff₀ hN', mul_comm]
  rcases min_lt_iff.1 (show min _ _ < q from h) with h | h
  · exact (Nat.floor_lt (zero_le)).1 h
  · omega

end Rounding

end LimitShapes
