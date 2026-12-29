import Conjectures.EffectiveSelfSimilarNormality.Discrepancy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.EMetricSpace.VariationOnFromTo

/-!
# Discrepancy and test functions

Continuous functions on the circle, through their modulus of continuity, and functions of bounded
variation, through the one-dimensional Koksma inequality.
-/

open MeasureTheory Filter Topology Finset
open PisotRajchmanNormality
open scoped Finset

namespace EffectiveSelfSimilarNormality

/-- The discrepancy of `y 1, …, y N` modulo one, for real numbers: the supremum of
`|#{1 ≤ n ≤ N : a ≤ fract (y n) < b} / N - (b - a)|` over `0 ≤ a ≤ b ≤ 1`. -/
noncomputable def disc₁ (y : ℕ → ℝ) (N : ℕ) : ℝ :=
  sSup {e | ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧
    e = |(#{n ∈ Icc 1 N | a ≤ Int.fract (y n) ∧ Int.fract (y n) < b} : ℝ) / N - (b - a)|}

lemma boxErr_unit (y : ℕ → ℝ) (N : ℕ) (a b : Unit → ℝ) :
    boxErr (fun n (_ : Unit) => y n) N a b
      = |(#{n ∈ Icc 1 N | a () ≤ Int.fract (y n) ∧ Int.fract (y n) < b ()} : ℝ) / N
          - (b () - a ())| := by
  unfold boxErr hits
  have h1 : ∏ i : Unit, (b i - a i) = b () - a () := Fintype.prod_unique _
  have h2 : ∀ n, (∀ i : Unit, a i ≤ Int.fract (y n) ∧ Int.fract (y n) < b i)
      ↔ a () ≤ Int.fract (y n) ∧ Int.fract (y n) < b () := fun n => ⟨fun h => h (), fun h _ => h⟩
  rw [h1]
  simp only [h2]

/-- The discrepancy of real numbers is the case of one coordinate. -/
lemma disc₁_eq (y : ℕ → ℝ) (N : ℕ) : disc₁ y N = disc (fun n (_ : Unit) => y n) N := by
  unfold disc₁ disc
  congr 1
  ext e
  constructor
  · rintro ⟨a, b, h1, h2, h3, rfl⟩
    exact ⟨fun _ => a, fun _ => b, fun _ => ⟨h1, h2, h3⟩, by rw [boxErr_unit]⟩
  · rintro ⟨a, b, h, rfl⟩
    exact ⟨a (), b (), (h ()).1, (h ()).2.1, (h ()).2.2, by rw [boxErr_unit]⟩

lemma disc₁_nonneg (y : ℕ → ℝ) (N : ℕ) : 0 ≤ disc₁ y N := disc₁_eq y N ▸ disc_nonneg _ N

lemma le_disc₁ (y : ℕ → ℝ) (N : ℕ) {a b : ℝ} (h1 : 0 ≤ a) (h2 : a ≤ b) (h3 : b ≤ 1) :
    |(#{n ∈ Icc 1 N | a ≤ Int.fract (y n) ∧ Int.fract (y n) < b} : ℝ) / N - (b - a)|
      ≤ disc₁ y N := by
  rw [disc₁_eq, ← boxErr_unit y N (fun _ => a) fun _ => b]
  exact boxErr_le_disc _ N fun _ => ⟨h1, h2, h3⟩

/-- The averages of an indicator function. -/
lemma avg_indicator (y : ℕ → ℝ) (N : ℕ) (P : ℝ → Prop) [DecidablePred P] :
    avg (fun n => if P (y n) then (1 : ℝ) else 0) N = (#{n ∈ Icc 1 N | P (y n)} : ℝ) / N := by
  unfold avg
  rw [smul_eq_mul, sum_boole, div_eq_inv_mul]

/-- Changing the first and the last sample. -/
lemma avg_range_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : ℕ → E) (N : ℕ) :
    (N : ℝ)⁻¹ • ∑ n ∈ range N, a n - avg a N = (N : ℝ)⁻¹ • (a 0 - a N) := by
  rw [avg_eq_range, ← smul_sub]
  congr 1
  have h1 := sum_range_succ a N
  rw [sum_range_succ'] at h1
  rw [sub_eq_sub_iff_add_eq_add, ← h1, add_comm]

/-! ### Step functions -/

/-- The index of the subinterval of length `1 / k` containing the fractional part. -/
noncomputable def cell (k : ℕ) (u : ℝ) : ℕ := ⌊(k : ℝ) * Int.fract u⌋₊

lemma cell_lt {k : ℕ} (hk : 1 ≤ k) (u : ℝ) : cell k u < k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  refine (Nat.floor_lt (mul_nonneg hk0.le (Int.fract_nonneg u))).2 ?_
  exact mul_lt_of_lt_one_right hk0 (Int.fract_lt_one u)

lemma cell_bounds {k : ℕ} (hk : 1 ≤ k) (u : ℝ) :
    (cell k u : ℝ) / k ≤ Int.fract u ∧ Int.fract u < ((cell k u : ℝ) + 1) / k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [div_le_iff₀ hk0, lt_div_iff₀ hk0, mul_comm (Int.fract u)]
  exact ⟨Nat.floor_le (mul_nonneg hk0.le (Int.fract_nonneg u)), Nat.lt_floor_add_one _⟩

lemma le_cell_iff {k : ℕ} (hk : 1 ≤ k) (u : ℝ) (i : ℕ) : i ≤ cell k u ↔ (i : ℝ) / k ≤ Int.fract u := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [cell, Nat.le_floor_iff (mul_nonneg hk0.le (Int.fract_nonneg u)), div_le_iff₀ hk0, mul_comm]

lemma step_eq (a : ℕ → ℝ) {K c : ℕ} (hc : c ≤ K) :
    a c = a 0 + ∑ i ∈ range K, (a (i + 1) - a i) * if i + 1 ≤ c then 1 else 0 := by
  have h1 : ∑ i ∈ range K, (a (i + 1) - a i) * (if i + 1 ≤ c then (1 : ℝ) else 0)
      = ∑ i ∈ range c, (a (i + 1) - a i) := by
    simp only [mul_ite, mul_one, mul_zero]
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext i; simp only [mem_filter, mem_range]; omega
  rw [h1, sum_range_sub]; ring

lemma sum_eq_abel (a : ℕ → ℝ) (K : ℕ) :
    ∑ j ∈ range (K + 1), a j = (K + 1) * a 0 + ∑ i ∈ range K, (a (i + 1) - a i) * (K - i) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun i => (a (i + 1) - a i) * (((K + 1 : ℕ) : ℝ) - i))]
    have h1 : ∑ i ∈ range K, (a (i + 1) - a i) * (((K + 1 : ℕ) : ℝ) - i)
        = ∑ i ∈ range K, (a (i + 1) - a i) * (K - i) + (a K - a 0) := by
      rw [← sum_range_sub a K, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by push_cast; ring
    rw [h1]; push_cast; ring

/-- Averages of increasing step functions. -/
lemma avg_step_le {a : ℕ → ℝ} (ha : Monotone a) (y : ℕ → ℝ) {N K : ℕ} (hN : 1 ≤ N) :
    |avg (fun n => a (cell (K + 1) (y n))) N - ((K + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ range (K + 1), a j|
      ≤ (a K - a 0) * disc₁ y N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hK0 : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
  let w : ℕ → ℝ := fun i =>
    (#{n ∈ Icc 1 N | ((i + 1 : ℕ) : ℝ) / (K + 1 : ℕ) ≤ Int.fract (y n) ∧ Int.fract (y n) < 1} : ℝ) / N
  have h1 : avg (fun n => a (cell (K + 1) (y n))) N = a 0 + ∑ i ∈ range K, (a (i + 1) - a i) * w i := by
    have e1 : ∀ n, a (cell (K + 1) (y n)) = a 0 + ∑ i ∈ range K, (a (i + 1) - a i) *
        if ((i + 1 : ℕ) : ℝ) / (K + 1 : ℕ) ≤ Int.fract (y n) ∧ Int.fract (y n) < 1 then 1 else 0 := by
      intro n
      rw [step_eq a (Nat.lt_succ_iff.1 (cell_lt (Nat.le_add_left 1 K) (y n)))]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      congr 1
      refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
      rw [le_cell_iff (Nat.le_add_left 1 K)]
      exact ⟨fun h => ⟨h, Int.fract_lt_one _⟩, fun h => h.1⟩
    have e2 : ∀ i, w i = avg (fun n => if ((i + 1 : ℕ) : ℝ) / (K + 1 : ℕ) ≤ Int.fract (y n)
        ∧ Int.fract (y n) < 1 then (1 : ℝ) else 0) N := fun i =>
      (avg_indicator y N fun u => ((i + 1 : ℕ) : ℝ) / (K + 1 : ℕ) ≤ Int.fract u ∧ Int.fract u < 1).symm
    simp only [e1, e2]
    unfold avg
    simp only [smul_eq_mul]
    rw [sum_add_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul, mul_add, sum_comm, mul_sum]
    congr 1
    · rw [Nat.add_sub_cancel, ← mul_assoc, inv_mul_cancel₀ hN0.ne', one_mul]
    · refine sum_congr rfl fun i _ => ?_
      rw [← mul_sum]; ring
  have h2 : ((K + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ range (K + 1), a j
      = a 0 + ∑ i ∈ range K, (a (i + 1) - a i) * (1 - ((i + 1 : ℕ) : ℝ) / (K + 1 : ℕ)) := by
    rw [sum_eq_abel, mul_add, mul_sum]
    congr 1
    · push_cast; field_simp
    · refine sum_congr rfl fun i _ => ?_
      push_cast; field_simp; ring
  rw [h1, h2, add_sub_add_left_eq_sub, ← sum_sub_distrib]
  calc _ ≤ ∑ i ∈ range K, (a (i + 1) - a i) * disc₁ y N := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
        have h3 : 0 ≤ a (i + 1) - a i := sub_nonneg.2 (ha (Nat.le_succ i))
        rw [← mul_sub, abs_mul, abs_of_nonneg h3]
        refine mul_le_mul_of_nonneg_left (le_disc₁ y N (by positivity) ?_ le_rfl) h3
        rw [div_le_one hK0]
        have := mem_range.1 hi
        exact_mod_cast (by omega : i + 1 ≤ K + 1)
    _ = _ := by rw [← sum_mul, sum_range_sub]

/-- The integral over the unit interval is the sum over the subintervals of length `1 / k`. -/
lemma integral_eq_sum_cells {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E}
    (hg : ∀ a b, IntervalIntegrable g volume a b) {k : ℕ} (hk : 1 ≤ k) :
    ∫ u in (0 : ℝ)..1, g u = ∑ j ∈ range k, ∫ u in ((j : ℝ) / k)..(((j + 1 : ℕ) : ℝ) / k), g u := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun j : ℕ => (j : ℝ) / k)
    fun j _ => hg _ _]
  simp [hk0]

lemma cell_length (k j : ℕ) : ((j + 1 : ℕ) : ℝ) / k - (j : ℝ) / k = (k : ℝ)⁻¹ := by
  push_cast; ring

/-! ### Koksma's inequality -/

/-- Koksma's inequality for an increasing function. -/
lemma koksma_monotone {g : ℝ → ℝ} (hg : Monotone g) (y : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    |avg (fun n => g (Int.fract (y n))) N - ∫ u in (0 : ℝ)..1, g u| ≤ (g 1 - g 0) * disc₁ y N := by
  have hD := disc₁_nonneg y N
  have hg01 : 0 ≤ g 1 - g 0 := sub_nonneg.2 (hg zero_le_one)
  -- the estimate with an error that tends to zero
  have key : ∀ K : ℕ, |avg (fun n => g (Int.fract (y n))) N - ∫ u in (0 : ℝ)..1, g u|
      ≤ (g 1 - g 0) * disc₁ y N + (g 1 - g 0) * ((K : ℝ) + 1)⁻¹ := by
    intro K
    have hK1 : 1 ≤ K + 1 := Nat.le_add_left 1 K
    have hk0 : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
    let lo : ℕ → ℝ := fun j => g ((j : ℝ) / (K + 1 : ℕ))
    let up : ℕ → ℝ := fun j => g (((j + 1 : ℕ) : ℝ) / (K + 1 : ℕ))
    have hlo : Monotone lo := fun i j hij => hg (by gcongr)
    have hup : Monotone up := fun i j hij => hg (by gcongr)
    have h1 := avg_step_le hlo y (K := K) hN
    have h2 := avg_step_le hup y (K := K) hN
    have h3 : avg (fun n => lo (cell (K + 1) (y n))) N ≤ avg (fun n => g (Int.fract (y n))) N :=
      avg_mono fun n _ => hg (cell_bounds hK1 (y n)).1
    have h4 : avg (fun n => g (Int.fract (y n))) N ≤ avg (fun n => up (cell (K + 1) (y n))) N :=
      avg_mono fun n _ => hg (by
        have := (cell_bounds hK1 (y n)).2.le
        push_cast at this ⊢; exact this)
    have hi : ∀ a b, IntervalIntegrable g volume a b := fun a b => hg.intervalIntegrable
    have h5 : ((K + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ range (K + 1), lo j ≤ ∫ u in (0 : ℝ)..1, g u := by
      rw [integral_eq_sum_cells hi hK1, mul_sum]
      refine sum_le_sum fun j _ => ?_
      have h6 : (j : ℝ) / (K + 1 : ℕ) ≤ ((j + 1 : ℕ) : ℝ) / (K + 1 : ℕ) := by gcongr; omega
      have h7 := intervalIntegral.integral_mono_on (f := fun _ => lo j) h6
        intervalIntegrable_const (hi _ _) fun u hu => hg hu.1
      rwa [intervalIntegral.integral_const, cell_length, smul_eq_mul] at h7
    have h6 : ∫ u in (0 : ℝ)..1, g u ≤ ((K + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ range (K + 1), up j := by
      rw [integral_eq_sum_cells hi hK1, mul_sum]
      refine sum_le_sum fun j _ => ?_
      have h6 : (j : ℝ) / (K + 1 : ℕ) ≤ ((j + 1 : ℕ) : ℝ) / (K + 1 : ℕ) := by gcongr; omega
      have h7 := intervalIntegral.integral_mono_on (g := fun _ => up j) h6
        (hi _ _) intervalIntegrable_const fun u hu => hg hu.2
      rwa [intervalIntegral.integral_const, cell_length, smul_eq_mul] at h7
    have h7 : ((K + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ range (K + 1), up j
        - ((K + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ range (K + 1), lo j = (g 1 - g 0) * ((K : ℝ) + 1)⁻¹ := by
      rw [← mul_sub, ← sum_sub_distrib, sum_range_sub lo (K + 1)]
      simp only [lo]
      rw [div_self hk0.ne', Nat.cast_zero, zero_div, mul_comm]; push_cast; rfl
    have h8 : up K - up 0 ≤ g 1 - g 0 := by
      have e1 : up K = g 1 := by simp only [up]; rw [div_self hk0.ne']
      have e2 : g 0 ≤ up 0 := hg (by positivity)
      linarith
    have h9 : lo K - lo 0 ≤ g 1 - g 0 := by
      have e1 : lo K ≤ g 1 := hg (by rw [div_le_one hk0]; exact_mod_cast Nat.le_succ K)
      have e2 : lo 0 = g 0 := by simp [lo]
      linarith
    have h10 := (abs_le.1 (h1.trans (mul_le_mul_of_nonneg_right h9 hD))).1
    have h11 := (abs_le.1 (h2.trans (mul_le_mul_of_nonneg_right h8 hD))).2
    rw [abs_le]
    constructor <;> linarith
  have hlim : Tendsto (fun K : ℕ => (g 1 - g 0) * disc₁ y N + (g 1 - g 0) * ((K : ℝ) + 1)⁻¹) atTop
      (𝓝 ((g 1 - g 0) * disc₁ y N + (g 1 - g 0) * 0)) := by
    refine tendsto_const_nhds.add (Tendsto.const_mul _ ?_)
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  rw [mul_zero, add_zero] at hlim
  exact ge_of_tendsto' hlim key

/-- **Koksma's inequality in dimension one.** The error for a function of bounded variation on
`[0, 1]` is at most its variation times the discrepancy. -/
theorem koksma {f : ℝ → ℝ} (hf : BoundedVariationOn f (Set.Icc 0 1)) (y : ℕ → ℝ) {N : ℕ}
    (hN : 1 ≤ N) :
    |avg (fun n => f (Int.fract (y n))) N - ∫ u in (0 : ℝ)..1, f u|
      ≤ (eVariationOn f (Set.Icc 0 1)).toReal * disc₁ y N := by
  have hl := hf.locallyBoundedVariationOn
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  let v : ℝ → ℝ := variationOnFromTo f (Set.Icc 0 1) 0
  let π : ℝ → ℝ := fun u => max 0 (min 1 u)
  have hπ : Monotone π := fun a b hab => max_le_max le_rfl (min_le_min le_rfl hab)
  have hπm : ∀ u, π u ∈ Set.Icc (0 : ℝ) 1 := fun u =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hπi : ∀ u ∈ Set.Icc (0 : ℝ) 1, π u = u := fun u hu => by
    simp only [π]; rw [min_eq_right hu.2, max_eq_right hu.1]
  have hv1 : v 1 = (eVariationOn f (Set.Icc 0 1)).toReal := by
    simp only [v]; rw [variationOnFromTo.eq_of_le _ _ zero_le_one, Set.inter_self]
  have hv0 : v 0 = 0 := variationOnFromTo.self f _ 0
  -- the increments of `f` are bounded by those of the variation
  have hinc : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, a ≤ b → |f b - f a| ≤ v b - v a := by
    intro a ha b hb hab
    have e1 : v b - v a = variationOnFromTo f (Set.Icc 0 1) a b := variationOnFromTo.sub_right hl h0 hb ha
    rw [e1, variationOnFromTo.eq_of_le _ _ hab, ← Real.dist_eq, dist_edist]
    refine ENNReal.toReal_mono (hl a b ha hb) (eVariationOn.edist_le f ?_ ?_)
    · exact ⟨hb, hab, le_rfl⟩
    · exact ⟨ha, le_rfl, hab⟩
  let g₁ : ℝ → ℝ := fun u => (v (π u) + f (π u)) / 2
  let g₂ : ℝ → ℝ := fun u => (v (π u) - f (π u)) / 2
  have hg₁ : Monotone g₁ := fun a b hab => by
    have := abs_le.1 (hinc _ (hπm a) _ (hπm b) (hπ hab))
    simp only [g₁]; linarith [this.1]
  have hg₂ : Monotone g₂ := fun a b hab => by
    have := abs_le.1 (hinc _ (hπm a) _ (hπm b) (hπ hab))
    simp only [g₂]; linarith [this.2]
  have hd : ∀ u ∈ Set.Icc (0 : ℝ) 1, f u = g₁ u - g₂ u := fun u hu => by
    simp only [g₁, g₂]; rw [hπi u hu]; ring
  have k1 := koksma_monotone hg₁ y hN
  have k2 := koksma_monotone hg₂ y hN
  have e1 : avg (fun n => f (Int.fract (y n))) N
      = avg (fun n => g₁ (Int.fract (y n))) N - avg (fun n => g₂ (Int.fract (y n))) N := by
    unfold avg
    rw [← smul_sub, ← sum_sub_distrib]
    congr 1
    exact sum_congr rfl fun n _ => hd _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have e2 : ∫ u in (0 : ℝ)..1, f u = (∫ u in (0 : ℝ)..1, g₁ u) - ∫ u in (0 : ℝ)..1, g₂ u := by
    rw [← intervalIntegral.integral_sub hg₁.intervalIntegrable hg₂.intervalIntegrable]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le zero_le_one] at hu
    exact hd u hu
  have e3 : (g₁ 1 - g₁ 0) + (g₂ 1 - g₂ 0) = (eVariationOn f (Set.Icc 0 1)).toReal := by
    simp only [g₁, g₂]
    rw [hπi 1 h1, hπi 0 h0, ← hv1, hv0]; ring
  rw [e1, e2, ← e3, add_mul]
  rw [abs_le] at k1 k2 ⊢
  constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]

/-- Koksma's inequality for the samples with indices `0, …, N - 1`. -/
theorem koksma_range {f : ℝ → ℝ} (hf : BoundedVariationOn f (Set.Icc 0 1)) (y : ℕ → ℝ) {N : ℕ}
    (hN : 1 ≤ N) :
    |(N : ℝ)⁻¹ * ∑ n ∈ range N, f (Int.fract (y n)) - ∫ u in (0 : ℝ)..1, f u|
      ≤ (eVariationOn f (Set.Icc 0 1)).toReal * (disc₁ y N + (N : ℝ)⁻¹) := by
  have h1 := avg_range_sub (fun n => f (Int.fract (y n))) N
  simp only [smul_eq_mul] at h1
  have h2 : |f (Int.fract (y 0)) - f (Int.fract (y N))| ≤ (eVariationOn f (Set.Icc 0 1)).toReal := by
    rw [← Real.dist_eq]
    exact hf.dist_le ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have h3 := koksma hf y hN
  calc _ = |(avg (fun n => f (Int.fract (y n))) N - ∫ u in (0 : ℝ)..1, f u)
        + (N : ℝ)⁻¹ * (f (Int.fract (y 0)) - f (Int.fract (y N)))| := by
        rw [← h1]; congr 1; ring
    _ ≤ _ := by
        refine (abs_add_le _ _).trans ?_
        rw [mul_add, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹), mul_comm (N : ℝ)⁻¹]
        gcongr

/-! ### Continuous functions -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The modulus of continuity of a function on the circle. -/
noncomputable def modulus (f : C(UnitAddCircle, E)) (δ : ℝ) : ℝ :=
  sSup {e | ∃ z w : UnitAddCircle, dist z w ≤ δ ∧ e = ‖f z - f w‖}

omit [NormedSpace ℝ E] in
lemma le_modulus (f : C(UnitAddCircle, E)) {δ : ℝ} {z w : UnitAddCircle} (h : dist z w ≤ δ) :
    ‖f z - f w‖ ≤ modulus f δ := by
  refine le_csSup ⟨‖f‖ + ‖f‖, ?_⟩ ⟨z, w, h, rfl⟩
  rintro e ⟨z, w, -, rfl⟩
  exact (norm_sub_le _ _).trans (add_le_add (f.norm_coe_le_norm z) (f.norm_coe_le_norm w))

lemma dist_coe_le (u v : ℝ) : dist (u : UnitAddCircle) (v : UnitAddCircle) ≤ |u - v| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_eq]
  simpa using round_le (u - v) 0

/-- **The error for a continuous function.** For every `k ≥ 1` the error over the samples with indices
`0, …, N - 1` is at most `2 ω_f(1/k) + k ‖f‖ D_N + 2 ‖f‖ / N`. -/
theorem continuous_error_le [CompleteSpace E] (f : C(UnitAddCircle, E)) (y : ℕ → ℝ) {N k : ℕ}
    (hN : 1 ≤ N) (hk : 1 ≤ k) :
    ‖(N : ℝ)⁻¹ • ∑ n ∈ range N, f (y n) - ∫ z, f z‖
      ≤ 2 * modulus f (1 / k) + k * ‖f‖ * disc₁ y N + 2 * ‖f‖ / N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  let P : ℕ → UnitAddCircle := fun j => (((j : ℝ) / k : ℝ) : UnitAddCircle)
  let S : E := avg (fun n => f (P (cell k (y n)))) N
  let R : E := ∑ j ∈ range k, (k : ℝ)⁻¹ • f (P j)
  -- the samples are close to the left end points
  have h1 : ‖avg (fun n => f (y n)) N - S‖ ≤ modulus f (1 / k) := by
    have e1 : avg (fun n => f (y n)) N - S = avg (fun n => f (y n) - f (P (cell k (y n)))) N := by
      simp only [S]; unfold avg; rw [← smul_sub, ← sum_sub_distrib]
    rw [e1]
    unfold avg
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hN0]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun n _ => le_modulus f (δ := 1 / k) ?_).trans
      (le_of_eq ?_))
    · rw [← AddCircle.coe_fract (y n)]
      refine (dist_coe_le _ _).trans ?_
      obtain ⟨h2, h3⟩ := cell_bounds hk (y n)
      rw [add_div] at h3
      rw [abs_of_nonneg (by linarith)]; linarith
    · rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
  -- the frequencies of the subintervals
  have h2 : ‖S - R‖ ≤ k * ‖f‖ * disc₁ y N := by
    have e1 : S = ∑ j ∈ range k, ((#{n ∈ Icc 1 N | cell k (y n) = j} : ℝ) / N) • f (P j) := by
      simp only [S]; unfold avg
      rw [← sum_fiberwise_of_maps_to (g := fun n => cell k (y n)) (t := range k)
        fun n _ => mem_range.2 (cell_lt hk (y n)), smul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_congr rfl fun n hn => by rw [(mem_filter.1 hn).2], sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul, inv_mul_eq_div]
    rw [e1, ← sum_sub_distrib]
    calc _ ≤ ∑ j ∈ range k, disc₁ y N * ‖f‖ := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
          rw [← sub_smul, norm_smul, Real.norm_eq_abs]
          refine mul_le_mul ?_ (f.norm_coe_le_norm _) (norm_nonneg _) (disc₁_nonneg y N)
          have h3 := le_disc₁ y N (a := (j : ℝ) / k) (b := ((j + 1 : ℕ) : ℝ) / k) (by positivity)
            (by gcongr; omega) (by
              rw [div_le_one hk0]; exact_mod_cast mem_range.1 hj)
          rw [cell_length] at h3
          refine le_trans (le_of_eq ?_) h3
          congr 4
          refine congrArg _ (filter_congr fun n _ => ?_)
          rw [← le_cell_iff hk, ← not_le, ← le_cell_iff hk]; omega
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring
  -- the Riemann sum
  have hc : Continuous fun u : ℝ => f (u : UnitAddCircle) :=
    f.continuous.comp (AddCircle.continuous_mk' 1)
  have h3 : ‖R - ∫ z, f z‖ ≤ modulus f (1 / k) := by
    have e1 : ∫ z, f z = ∫ u in (0 : ℝ)..1, f (u : UnitAddCircle) := by
      rw [← UnitAddCircle.intervalIntegral_preimage 0 f, zero_add]
    rw [e1, integral_eq_sum_cells (fun a b => hc.intervalIntegrable a b) hk, ← sum_sub_distrib]
    calc _ ≤ ∑ _j ∈ range k, modulus f (1 / k) * (k : ℝ)⁻¹ := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
          have h4 : (j : ℝ) / k ≤ ((j + 1 : ℕ) : ℝ) / k := by gcongr; omega
          have e2 : (k : ℝ)⁻¹ • f (P j) = ∫ _u in ((j : ℝ) / k)..(((j + 1 : ℕ) : ℝ) / k), f (P j) := by
            rw [intervalIntegral.integral_const, cell_length]
          rw [e2, ← intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _)]
          refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := modulus f (1 / k))
            fun u hu => ?_).trans (le_of_eq ?_)
          · rw [Set.uIoc_of_le h4] at hu
            refine le_modulus f ((dist_coe_le _ _).trans ?_)
            have h5 := cell_length k j
            rw [abs_sub_comm, abs_of_nonneg (by linarith [hu.1]), one_div]; linarith [hu.2]
          · rw [cell_length, abs_of_nonneg (by positivity)]
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; field_simp
  have h4 := avg_range_sub (fun n => f (y n)) N
  have h5 : ‖(N : ℝ)⁻¹ • (f (y 0) - f (y N))‖ ≤ 2 * ‖f‖ / N := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
    gcongr
    refine (norm_sub_le _ _).trans ?_
    linarith [f.norm_coe_le_norm (y 0), f.norm_coe_le_norm (y N)]
  have e : (N : ℝ)⁻¹ • ∑ n ∈ range N, f (y n) - ∫ z, f z
      = (N : ℝ)⁻¹ • (f (y 0) - f (y N)) + (avg (fun n => f (y n)) N - S) + (S - R)
        + (R - ∫ z, f z) := by
    rw [← h4]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h6 := norm_add₃_le (a := (N : ℝ)⁻¹ • (f (y 0) - f (y N))) (b := avg (fun n => f (y n)) N - S)
    (c := S - R)
  linarith

end EffectiveSelfSimilarNormality
