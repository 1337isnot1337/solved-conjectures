import Conjectures.NormalityBeyondPisot.GreedyLaw
import Conjectures.NormalityBeyondPisot.Stationary
import Conjectures.BugeaudCantorSelfNormal
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Algebra.Order.Floor.Extended

/-!
# Identification of an invariant law by its entropy

An invariant probability measure of a greedy map on `[0, 1)` whose dyadic entropies satisfy
`H([X]_n) = n + o(n)` (in bits) is the Parry measure.
-/

open MeasureTheory Filter Topology Set Real ProbabilityTheory
open PisotRajchmanNormality BugeaudCantorSelfNormal
open scoped ENNReal

namespace NormalityBeyondPisot

/-- A finite measure which is at most `K` times the length on every closed interval is at most `K`
times Lebesgue measure. -/
lemma le_smul_volume {ν : Measure ℝ} [IsFiniteMeasure ν] {K : ℝ}
    (h : ∀ c D : ℝ, 0 ≤ D → ν (Icc c (c + D)) ≤ ENNReal.ofReal (K * D)) :
    ν ≤ ENNReal.ofReal K • volume := by
  refine Measure.le_iff'.2 fun s => ?_
  have : IsLocallyFiniteMeasure (ENNReal.ofReal K • (volume : Measure ℝ)) :=
    ⟨fun x => ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), by
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioo_lt_top⟩⟩
  refine (Besicovitch.vitaliFamily ν).measure_le_of_frequently_le _ Measure.AbsolutelyContinuous.rfl s
    fun x _ => ?_
  refine (Besicovitch.tendsto_filterAt ν x).frequently (Eventually.frequently ?_)
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr : 0 < r := hr
  rw [Real.closedBall_eq_Icc, Measure.smul_apply, smul_eq_mul, Real.volume_Icc]
  have h1 := h (x - r) (2 * r) (by positivity)
  rw [show x - r + 2 * r = x + r by ring] at h1
  refine h1.trans_eq ?_
  rw [show x + r - (x - r) = 2 * r by ring, ENNReal.ofReal_mul' (by positivity)]

/-- The first greedy digit, truncated to a finite alphabet (the truncation is inactive on
`[0, 1)`). -/
noncomputable def digit (b x : ℝ) : Fin (⌊b⌋₊ + 1) :=
  ⟨min ⌊b * x⌋₊ ⌊b⌋₊, Nat.lt_succ_of_le (min_le_right _ _)⟩

lemma measurable_digit (b : ℝ) : Measurable (digit b) :=
  (measurable_of_countable fun n : ℕ => (⟨min n ⌊b⌋₊, Nat.lt_succ_of_le (min_le_right _ _)⟩ :
    Fin (⌊b⌋₊ + 1))).comp (Nat.measurable_floor.comp (measurable_const.mul measurable_id))

/-- The number with given first digits. -/
noncomputable def blockVal (b : ℝ) (m : ℕ) (w : Fin m → Fin (⌊b⌋₊ + 1)) : ℝ :=
  ∑ i : Fin m, (b⁻¹) ^ (i.1 + 1) * ((w i).1 : ℝ)

variable {b : ℝ} (hb : 1 < b)
include hb

lemma digit_add {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : ((digit b x).1 : ℝ) + greedy b x = b * x := by
  have hb0 : 0 < b := by linarith
  have h : min ⌊b * x⌋₊ ⌊b⌋₊ = ⌊b * x⌋₊ := min_eq_left (Nat.floor_mono (by nlinarith [hx.2]))
  rw [digit]; simp only [h]
  exact nfloor_add_greedy hb0.le hx.1

omit hb in
lemma iterate_mem_Ico (b : ℝ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (n : ℕ) : (greedy b)^[n] x ∈ Ico (0 : ℝ) 1 :=
  ⟨(iterate_greedy_mem b ⟨hx.1, hx.2.le⟩ n).1, iterate_lt_one (b := b) (n := n) hx.2⟩

lemma blockVal_block (m : ℕ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    blockVal b m (block (greedy b) (digit b) m x) = x - (b⁻¹) ^ m * (greedy b)^[m] x := by
  have hb0 : b ≠ 0 := by linarith
  induction m with
  | zero => simp [blockVal]
  | succ m ih =>
    have h := digit_add hb (iterate_mem_Ico b hx m)
    rw [blockVal] at ih ⊢
    rw [Fin.sum_univ_castSucc]
    have e : ∑ i : Fin m, (b⁻¹) ^ ((Fin.castSucc i).1 + 1)
        * ((block (greedy b) (digit b) (m + 1) x (Fin.castSucc i)).1 : ℝ)
        = x - (b⁻¹) ^ m * (greedy b)^[m] x := ih
    rw [e, Function.iterate_succ_apply', Fin.val_last]
    have e2 : ((block (greedy b) (digit b) (m + 1) x (Fin.last m)).1 : ℝ)
        = b * (greedy b)^[m] x - greedy b ((greedy b)^[m] x) := by
      rw [← h]; simp [block]
    rw [e2, pow_succ]; field_simp; ring

/-- The future digits determine the remainder. -/
lemma iSup_comap_eq : (⨆ m : ℕ, MeasurableSpace.comap
      (fun x => block (greedy b) (digit b) m (greedy b x)) inferInstance)
    = MeasurableSpace.comap (greedy b) inferInstance := by
  have hb0 : 0 < b := by linarith
  refine le_antisymm (iSup_le fun m => ?_) ?_
  · have : (fun x => block (greedy b) (digit b) m (greedy b x))
        = block (greedy b) (digit b) m ∘ greedy b := rfl
    rw [this, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_block (measurable_greedy b) (measurable_digit b) m).comap_le
  · rw [← measurable_iff_comap_le]
    have hlim : Tendsto (fun m : ℕ => fun x => blockVal b m
        (block (greedy b) (digit b) m (greedy b x))) atTop (𝓝 (greedy b)) := by
      rw [tendsto_pi_nhds]
      intro x
      have hx : greedy b x ∈ Ico (0 : ℝ) 1 := ⟨greedy_nonneg b x, greedy_lt_one b x⟩
      simp only [blockVal_block hb _ hx]
      have h0 : Tendsto (fun m : ℕ => (b⁻¹) ^ m * (greedy b)^[m] (greedy b x)) atTop (𝓝 0) := by
        refine squeeze_zero (fun m => ?_) (fun m => ?_) (pow_inv_tendsto hb)
        · have := (iterate_mem_Ico b hx m).1; positivity
        · exact mul_le_of_le_one_right (by positivity) (iterate_mem_Ico b hx m).2.le
      simpa using h0.const_sub (greedy b x)
    refine @measurable_of_tendsto_metrizable _ _ (⨆ m : ℕ, MeasurableSpace.comap
      (fun x => block (greedy b) (digit b) m (greedy b x)) inferInstance) _ _ _ _ _ _
      (fun m => ?_) hlim
    exact (measurable_of_countable (blockVal b m)).comp
      ((comap_measurable _).mono (le_iSup (fun m : ℕ => MeasurableSpace.comap
        (fun x => block (greedy b) (digit b) m (greedy b x)) inferInstance) m) le_rfl)

/-- The maximal entropy: the digit has entropy at least `log b` given the remainder. -/
lemma log_le_H_digit {ν : Measure ℝ} [IsProbabilityMeasure ν] (h01 : ∀ᵐ x ∂ν, x ∈ Ico (0 : ℝ) 1)
    (hinv : MeasurePreserving (greedy b) ν ν)
    (hH : Tendsto (fun n : ℕ => H ν ⊥ (cell n) / n) atTop (𝓝 (log 2))) :
    log b ≤ H ν (MeasurableSpace.comap (greedy b) inferInstance) (digit b) := by
  have hb0 : 0 < b := by linarith
  have hlb : 0 < log b := log_pos hb
  have hl2 : 0 < log 2 := log_pos one_lt_two
  have h1 := tendsto_rate_future hinv (measurable_digit b)
  rw [iSup_comap_eq hb] at h1
  set h := H ν (MeasurableSpace.comap (greedy b) inferInstance) (digit b)
  set m : ℕ → ℕ := fun n => ⌈log 2 / log b * n⌉₊ with hm
  have hm1 : Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 (log 2 / log b)) :=
    (tendsto_nat_ceil_mul_div_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  have hmt : Tendsto m atTop atTop :=
    tendsto_nat_ceil_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
  have h2 : Tendsto (fun n : ℕ => H ν ⊥ (block (greedy b) (digit b) (m n)) / m n * (m n / n)
      + log 2 * (n : ℝ)⁻¹) atTop (𝓝 (h * (log 2 / log b) + log 2 * 0)) :=
    ((h1.comp hmt).mul hm1).add (tendsto_natCast_atTop_atTop.inv_tendsto_atTop.const_mul _)
  have h3 : log 2 ≤ h * (log 2 / log b) + log 2 * 0 := by
    refine le_of_tendsto_of_tendsto hH h2 ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hmn : log 2 / log b * n ≤ m n := Nat.le_ceil _
    have hmpos : (0 : ℝ) < m n := lt_of_lt_of_le (by positivity) hmn
    have hpow : (b⁻¹) ^ m n ≤ (2⁻¹ : ℝ) ^ n := by
      rw [inv_pow, inv_pow]
      refine inv_anti₀ (by positivity) ?_
      rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow]
      rw [div_mul_eq_mul_div, div_le_iff₀ hlb] at hmn
      linarith
    have h4 := H_cell_le (P := ν) (m := ⊥) (n := n) bot_le measurable_id
      (measurable_block (measurable_greedy b) (measurable_digit b) (m n)) (blockVal b (m n)) (by
        filter_upwards [h01] with x hx
        have hT := iterate_mem_Ico b hx (m n)
        have h5 : 0 ≤ (b⁻¹) ^ m n * (greedy b)^[m n] x := by have := hT.1; positivity
        have h6 : (b⁻¹) ^ m n * (greedy b)^[m n] x ≤ (b⁻¹) ^ m n :=
          mul_le_of_le_one_right (by positivity) hT.2.le
        rw [blockVal_block hb _ hx]
        simp only [id]
        exact ⟨⟨hx.1, hx.2.le⟩, by linarith, by linarith⟩)
    have h7 : H ν ⊥ (block (greedy b) (digit b) (m n)) / m n * (m n / n) + log 2 * (n : ℝ)⁻¹
        = (H ν ⊥ (block (greedy b) (digit b) (m n)) + log 2) / n := by field_simp
    rw [h7]
    exact div_le_div_of_nonneg_right h4 hn0.le
  rw [mul_zero, add_zero, ← mul_div_assoc, le_div_iff₀ hlb, mul_comm] at h3
  exact le_of_mul_le_mul_right h3 hl2

/-- The transition weight of the branch `j` of the Parry measure. -/
noncomputable def branchWeight (b : ℝ) (j : ℕ) (v : ℝ) : ℝ :=
  if (j : ℝ) + v < b then parryDensity b (b⁻¹ * (j + v)) / (b * parryDensity b v) else 0

omit hb in
lemma measurable_branchWeight (b : ℝ) (j : ℕ) : Measurable (branchWeight b j) := by
  refine Measurable.ite (measurableSet_lt (measurable_const.add measurable_id) measurable_const)
    ?_ measurable_const
  exact ((measurable_parryDensity b).comp ((measurable_const.add measurable_id).const_mul _)).div
    ((measurable_parryDensity b).const_mul _)

end NormalityBeyondPisot
