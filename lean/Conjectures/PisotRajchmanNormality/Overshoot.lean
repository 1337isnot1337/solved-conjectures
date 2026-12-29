import Conjectures.PisotRajchmanNormality.Average
import Conjectures.PisotRajchmanNormality.SelfSim
import Conjectures.PisotRajchmanNormality.Circle
import Mathlib.NumberTheory.Real.Irrational

/-!
# The overshoot law at integer levels

If one of the letter lengths is irrational, the overshoots of the partial sums at the levels
`1, 2, …` almost surely equidistribute for the probability with density
`∑ p_j 1_{[0, l_j]} / ∑ p_j l_j`.
-/

open MeasureTheory Filter Topology Finset
open scoped ComplexConjugate BoundedContinuousFunction ENNReal

namespace PisotRajchmanNormality

variable {m : ℕ}

section

variable {p : Fin m → ℝ} (hp : Weights p)
include hp

/-- A function of the first `n` letters is independent of the next letter. -/
lemma integral_mul_letter {n : ℕ} {W : Code m → Fin m → ℂ}
    (hd : ∀ j, Determined (fun _ => n) fun ω => W ω j) {C : ℝ} (hC : ∀ ω j, ‖W ω j‖ ≤ C) :
    ∫ ω, W ω (ω n) ∂codeLaw p = ∫ ω, ∑ j, (p j : ℂ) * W ω j ∂codeLaw p := by
  have h2 := hp.isProbabilityMeasure_code
  have hst : Stopping (fun _ : Code m => n) := fun _ _ _ => rfl
  have hWm : ∀ j, Measurable fun ω => W ω j := fun j => (hd j).measurable hst
  have hm : Measurable fun ω : Code m => W ω (ω n) := by
    have h3 : Measurable fun z : Code m × Fin m => W z.1 z.2 :=
      measurable_from_prod_countable_left hWm
    exact h3.comp (measurable_id.prodMk (measurable_pi_apply n))
  conv_lhs => rw [← map_splice hp n]
  rw [integral_map (measurable_splice n).aemeasurable hm.aestronglyMeasurable, integral_prod]
  · refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    have e1 : ∀ ω', W (splice ω n ω') (splice ω n ω' n) = W ω (ω' 0) := by
      intro ω'
      have := splice_add ω ω' n 0
      rw [add_zero] at this
      rw [this]; exact (hd _).splice ω ω'
    simp only [e1]
    have e4 := integral_map (μ := codeLaw p) (φ := fun ω' : Code m => ω' 0)
      (measurable_pi_apply 0).aemeasurable (f := fun j => W ω j)
      (measurable_of_finite _).aestronglyMeasurable
    have h3 := hp.isProbabilityMeasure
    rw [← e4, codeLaw, (measurePreserving_eval_infinitePi (fun _ => letterLaw p) 0).map_eq,
      integral_letterLaw hp]
    simp
  · exact Integrable.of_bound (hm.comp (measurable_splice n)).aestronglyMeasurable C
      (ae_of_all _ fun z => hC _ _)

/-- Averages of letter differences vanish. -/
lemma ae_avg_letter {W : ℕ → Code m → Fin m → ℂ}
    (hd : ∀ n j, Determined (fun _ => n) fun ω => W n ω j) {C : ℝ} (hC : ∀ n ω j, ‖W n ω j‖ ≤ C)
    (h0 : ∀ n ω, ∑ j, (p j : ℂ) * W n ω j = 0) :
    ∀ᵐ ω ∂codeLaw p, Tendsto (avg fun n => W n ω (ω n)) atTop (𝓝 0) := by
  have h2 := hp.isProbabilityMeasure_code
  have hst : ∀ n, Stopping (fun _ : Code m => n) := fun n _ _ _ => rfl
  have hC0 : 0 ≤ C := by
    have : Nonempty (Code m) := nonempty_of_isProbabilityMeasure (codeLaw p)
    obtain ⟨ω⟩ := this
    exact (norm_nonneg _).trans (hC 0 ω (ω 0))
  refine ae_tendsto_avg_zero (fun n => ?_) (fun n ω => hC n ω _) 1 fun i n hin => ?_
  · have h3 : Measurable fun z : Code m × Fin m => W n z.1 z.2 :=
      measurable_from_prod_countable_left fun j => (hd n j).measurable (hst n)
    exact h3.comp (measurable_id.prodMk (measurable_pi_apply n))
  · have h3 := integral_mul_letter hp (n := n) (W := fun ω j => conj (W i ω (ω i)) * W n ω j)
      (C := C * C) (fun j ω ω' h => ?_) (fun ω j => ?_)
    · rw [h3]
      convert integral_zero (Code m) ℂ with ω
      rw [← mul_zero (conj (W i ω (ω i))), ← h0 n ω, mul_sum]
      exact sum_congr rfl fun j _ => by ring
    · have h4 := hd n j ω ω' h
      have h5 := hd i (ω i) ω ω' fun k hk => h k (by simp only at hk ⊢; omega)
      simp only at h4 h5 h
      simp only [← h i (by omega), h4, h5]
    · rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul (hC _ _ _) (hC _ _ _) (norm_nonneg _) hC0

/-- The partial sums are uniformly distributed modulo one if some length is irrational. -/
lemma ae_equidistributes_len {l : Fin m → ℝ} {j₀ : Fin m} (hj : Irrational (l j₀)) :
    ∀ᵐ ω ∂codeLaw p, Equidistributes (fun n => (len l ω n : UnitAddCircle)) volume := by
  simp only [equidistributes_circle_iff]
  refine ae_all_iff.2 fun a => ?_
  by_cases ha : a = 0
  · exact ae_of_all _ fun ω h => absurd ha h
  set γ : ℂ := ∑ j, (p j : ℂ) * ex (a * l j) with hγ
  have hps : ∑ j, (p j : ℂ) = 1 := by exact_mod_cast hp.sum
  have hγ1 : γ ≠ 1 := by
    intro h1
    have h2 : ∑ j, p j * (1 - (ex (a * l j)).re) = 0 := by
      have h3 := congrArg Complex.re h1
      simp only [hγ, Complex.re_sum, Complex.re_ofReal_mul, Complex.one_re] at h3
      simp only [mul_sub, mul_one, sum_sub_distrib, hp.sum, h3, sub_self]
    have h4 : ∀ j ∈ univ, 0 ≤ p j * (1 - (ex (a * l j)).re) := fun j _ =>
      mul_nonneg (hp.pos j).le (sub_nonneg.2 ((Complex.re_le_norm _).trans (norm_ex _).le))
    have h5 := (sum_eq_zero_iff_of_nonneg h4).1 h2 j₀ (mem_univ _)
    have h6 : (ex (a * l j₀)).re = 1 := by
      rcases mul_eq_zero.1 h5 with h | h
      · exact absurd h (hp.pos _).ne'
      · linarith
    have h7 : ex (a * l j₀) = 1 := by
      have h8 := Complex.sq_norm (ex (a * l j₀))
      rw [norm_ex, Complex.normSq_apply, h6] at h8
      have h9 : (ex (a * l j₀)).im = 0 := by nlinarith
      exact Complex.ext (by simpa using h6) (by simpa using h9)
    obtain ⟨k, hk⟩ := (ex_eq_one_iff _).1 h7
    exact (hj.intCast_mul ha).ne_int k (by simpa using hk)
  have h3 := ae_avg_letter hp (W := fun n ω j => ex (a * len l ω n) * (ex (a * l j) - γ)) (C := 2)
    (fun n j ω ω' h => by simp only; rw [len_congr l h]) (fun n ω j => by
      rw [norm_mul, norm_ex, one_mul]
      refine (norm_sub_le _ _).trans ?_
      have : ‖γ‖ ≤ ∑ j, p j := norm_sum_le_of_le _ fun j _ => by
        rw [norm_mul, norm_ex, mul_one, Complex.norm_real, Real.norm_of_nonneg (hp.pos j).le]
      rw [hp.sum] at this
      rw [norm_ex]; linarith) (fun n ω => by
      calc _ = ex (a * len l ω n) * (∑ j, (p j : ℂ) * ex (a * l j) - (∑ j, (p j : ℂ)) * γ) := by
            rw [sum_mul, ← sum_sub_distrib, mul_sum]
            exact sum_congr rfl fun j _ => by ring
        _ = 0 := by rw [hps, one_mul, ← hγ, sub_self, mul_zero])
  filter_upwards [h3] with ω hω _
  have h4 := tendsto_avg_shift_sub (a := fun n => ex (a * len l ω n)) (C := 1)
    (fun n => (norm_ex _).le) 1
  have h5 : Tendsto (fun N => (1 - γ) * avg (fun n => ex (a * len l ω n)) N) atTop (𝓝 0) := by
    have := hω.sub h4
    rw [sub_zero] at this
    refine this.congr fun N => ?_
    rw [← avg_sub, ← avg_sub, ← avg_mul_left]
    refine avg_congr fun n _ => ?_
    rw [len_succ, mul_add, ex_add]; ring
  have h6 := h5.const_mul (1 - γ)⁻¹
  rw [mul_zero] at h6
  refine h6.congr fun N => ?_
  rw [← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.2 hγ1.symm), one_mul]

end

/-- The limit law of the overshoots. -/
noncomputable def overLaw (p l : Fin m → ℝ) : Measure ℝ :=
  volume.withDensity fun u =>
    ENNReal.ofReal ((∑ j, p j * (Set.Icc 0 (l j)).indicator 1 u) / ∑ j, p j * l j)

lemma mean_pos {p l : Fin m → ℝ} (hp : Weights p) (hl : ∀ j, 0 < l j) : 0 < ∑ j, p j * l j := by
  refine sum_pos (fun j _ => mul_pos (hp.pos j) (hl j)) ?_
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  have := hp.sum
  simp [h] at this

lemma integral_overLaw {p l : Fin m → ℝ} (hp : Weights p) (hl : ∀ j, 0 < l j) {g : ℝ → ℝ}
    (hg : Continuous g) :
    ∫ u, g u ∂overLaw p l = (∑ j, p j * ∫ u in (0)..(l j), g u) / ∑ j, p j * l j := by
  have hE := mean_pos hp hl
  have hm : Measurable fun u : ℝ =>
      (∑ j, p j * (Set.Icc 0 (l j)).indicator (1 : ℝ → ℝ) u) / ∑ j, p j * l j :=
    (Finset.measurable_sum _ fun j _ =>
      (measurable_one.indicator measurableSet_Icc).const_mul _).div_const _
  have h0 : ∀ u : ℝ, 0 ≤ (∑ j, p j * (Set.Icc 0 (l j)).indicator (1 : ℝ → ℝ) u)
      / ∑ j, p j * l j := fun u =>
    div_nonneg (sum_nonneg fun j _ => mul_nonneg (hp.pos j).le
      (Set.indicator_nonneg (fun _ _ => zero_le_one) _)) hE.le
  rw [overLaw, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (ae_of_all _ fun u => ENNReal.ofReal_lt_top)]
  have e1 : ∀ u, (ENNReal.ofReal ((∑ j, p j * (Set.Icc 0 (l j)).indicator (1 : ℝ → ℝ) u)
      / ∑ j, p j * l j)).toReal • g u
      = (∑ j, p j * (Set.Icc 0 (l j)).indicator g u) / ∑ j, p j * l j := by
    intro u
    rw [ENNReal.toReal_ofReal (h0 u), smul_eq_mul, div_mul_eq_mul_div, sum_mul]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    by_cases hu : u ∈ Set.Icc 0 (l j) <;> simp [hu]
  simp only [e1]
  rw [integral_div, integral_finsetSum]
  · congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le (hl j).le]
  · intro j _
    exact ((integrable_indicator_iff measurableSet_Icc).2
      (hg.integrableOn_Icc)).const_mul _

lemma isProbabilityMeasure_overLaw {p l : Fin m → ℝ} (hp : Weights p) (hl : ∀ j, 0 < l j) :
    IsProbabilityMeasure (overLaw p l) := by
  have h1 := integral_overLaw hp hl (g := fun _ => 1) continuous_const
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
    div_self (mean_pos hp hl).ne', integral_const] at h1
  constructor
  rw [Measure.real, ENNReal.toReal_eq_one_iff] at h1
  exact h1

/-- The sum of `g` over the levels passed by a step of length `l` that ends at fractional
part `v`. -/
noncomputable def groupSum (g : ℝ → ℝ) (K : ℕ) (l v : ℝ) : ℝ :=
  ∑ i ∈ range (K + 1), (Set.Ico 0 l).indicator g (v + i)

lemma groupSum_eq (g : ℝ → ℝ) {K : ℕ} {R l : ℝ} (hR : 0 ≤ R) (hl : 0 < l) (hK : l ≤ K) :
    groupSum g K l (Int.fract (R + l)) = ∑ k ∈ Ioc ⌊R⌋₊ ⌊R + l⌋₊, g (R + l - k) := by
  have hR' : 0 ≤ R + l := by linarith
  have h1 : ((⌊R + l⌋₊ : ℕ) : ℝ) = R + l - Int.fract (R + l) := by
    rw [natCast_floor_eq_intCast_floor hR']; exact (Int.self_sub_fract _).symm
  have hfr := Int.fract_nonneg (R + l)
  have h2 : ∀ i : ℕ, i ≤ ⌊R + l⌋₊ → (Int.fract (R + l) + i < l ↔ ⌊R⌋₊ < ⌊R + l⌋₊ - i) := by
    intro i hi
    rw [Nat.floor_lt hR, Nat.cast_sub hi, h1]
    constructor <;> intro h <;> linarith
  have h3 : ⌊R + l⌋₊ ≤ ⌊R⌋₊ + K := by
    rw [← Nat.floor_add_natCast hR]; exact Nat.floor_mono (by linarith)
  unfold groupSum
  have e1 : ∀ i ∈ range (K + 1), (Set.Ico 0 l).indicator g (Int.fract (R + l) + i)
      = if i < ⌊R + l⌋₊ - ⌊R⌋₊ then g (Int.fract (R + l) + i) else 0 := by
    intro i _
    have h4 : (Int.fract (R + l) + i ∈ Set.Ico 0 l) ↔ i < ⌊R + l⌋₊ - ⌊R⌋₊ := by
      constructor
      · intro h
        by_cases hi : i ≤ ⌊R + l⌋₊
        · have := (h2 i hi).1 h.2; omega
        · exfalso
          have h5 : ((⌊R + l⌋₊ : ℕ) : ℝ) + 1 ≤ i := by exact_mod_cast not_le.1 hi
          have h6 := h.2
          have := Int.fract_lt_one (R + l)
          linarith
      · intro h
        exact ⟨by positivity, (h2 i (by omega)).2 (by omega)⟩
    rw [Set.indicator_apply]
    exact if_congr h4 rfl rfl
  rw [sum_congr rfl e1, ← sum_filter]
  have h5 : (range (K + 1)).filter (· < ⌊R + l⌋₊ - ⌊R⌋₊) = range (⌊R + l⌋₊ - ⌊R⌋₊) := by
    ext i; simp only [mem_filter, mem_range]; omega
  rw [h5]
  refine sum_bij' (fun i _ => ⌊R + l⌋₊ - i) (fun k _ => ⌊R + l⌋₊ - k) ?_ ?_ ?_ ?_ ?_
  · intro i hi; rw [mem_range] at hi; rw [mem_Ioc]; omega
  · intro k hk; rw [mem_Ioc] at hk; rw [mem_range]; omega
  · intro i hi; rw [mem_range] at hi; omega
  · intro k hk; rw [mem_Ioc] at hk; omega
  · intro i hi
    rw [mem_range] at hi
    rw [Nat.cast_sub (by omega), h1]; congr 1; ring

lemma groupSum_bound {g : ℝ → ℝ} {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, |g x| ≤ C) (K : ℕ) (l v : ℝ) :
    |groupSum g K l v| ≤ (K + 1) * C := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _i ∈ range (K + 1), C := sum_le_sum fun i _ => by
        by_cases h : v + i ∈ Set.Ico 0 l <;> simp [h, hC, hC0]
    _ = _ := by simp

lemma measurable_groupSum {g : ℝ → ℝ} (hg : Continuous g) (K : ℕ) (l : ℝ) :
    Measurable (groupSum g K l) := by
  unfold groupSum
  exact Finset.measurable_sum _ fun i _ =>
    (hg.measurable.indicator measurableSet_Ico).comp (measurable_id.add_const _)

lemma continuousAt_indicator_Ico {g : ℝ → ℝ} (hg : Continuous g) {l u : ℝ} (h0 : u ≠ 0)
    (h1 : u ≠ l) : ContinuousAt ((Set.Ico 0 l).indicator g) u := by
  by_cases h : u ∈ Set.Icc 0 l
  · refine hg.continuousAt.congr ?_
    filter_upwards [isOpen_Ioo.mem_nhds (show u ∈ Set.Ioo 0 l from
      ⟨lt_of_le_of_ne h.1 h0.symm, lt_of_le_of_ne h.2 h1⟩)] with v hv
    rw [Set.indicator_of_mem (Set.Ioo_subset_Ico_self hv)]
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds h] with v hv
    rw [Set.indicator_of_notMem fun hh => hv (Set.Ico_subset_Icc_self hh)]

lemma continuousAt_groupSum {g : ℝ → ℝ} (hg : Continuous g) (K : ℕ) (l : ℝ) :
    ∀ᵐ v : ℝ, ContinuousAt (groupSum g K l) v := by
  have h1 : ∀ i : ℕ, ∀ᵐ v : ℝ, v ≠ 0 - i ∧ v ≠ l - i := fun i =>
    (Measure.ae_ne _ _).and (Measure.ae_ne _ _)
  filter_upwards [ae_all_iff.2 h1] with v hv
  unfold groupSum
  refine tendsto_finsetSum _ fun i _ => ?_
  have h2 : ContinuousAt ((Set.Ico 0 l).indicator g) (v + i) :=
    continuousAt_indicator_Ico hg (fun h => (hv i).1 (by linarith)) fun h => (hv i).2 (by linarith)
  exact ContinuousAt.comp (f := fun v : ℝ => v + i) h2 (by fun_prop)

lemma integral_groupSum {g : ℝ → ℝ} (hg : Continuous g) {K : ℕ} {l : ℝ} (hl : 0 ≤ l) (hK : l ≤ K) :
    ∫ v in Set.Ioc 0 1, groupSum g K l v = ∫ u in (0)..l, g u := by
  have hi : Integrable ((Set.Ico 0 l).indicator g) :=
    (integrable_indicator_iff measurableSet_Ico).2 (hg.integrableOn_Icc.mono_set
      Set.Ico_subset_Icc_self)
  rw [← intervalIntegral.integral_of_le zero_le_one]
  unfold groupSum
  have hi' : ∀ i ∈ range (K + 1), IntervalIntegrable
      (fun v => (Set.Ico 0 l).indicator g (v + (i : ℝ))) volume 0 1 := fun i _ =>
    (hi.comp_add_right (i : ℝ)).intervalIntegrable
  rw [intervalIntegral.integral_finsetSum hi']
  have e1 : ∀ i : ℕ, ∫ v in (0 : ℝ)..1, (Set.Ico 0 l).indicator g (v + i)
      = ∫ v in ((i : ℕ) : ℝ)..((i + 1 : ℕ) : ℝ), (Set.Ico 0 l).indicator g v := by
    intro i
    rw [intervalIntegral.integral_comp_add_right (fun v => (Set.Ico 0 l).indicator g v)]
    congr 1 <;> push_cast <;> ring
  simp only [e1]
  rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun i : ℕ => (i : ℝ))
    fun i _ => hi.intervalIntegrable, Nat.cast_zero, intervalIntegral.integral_of_le (by positivity),
    setIntegral_indicator measurableSet_Ico, intervalIntegral.integral_of_le hl]
  refine setIntegral_congr_set ?_
  have : Set.Ioc 0 ((K + 1 : ℕ) : ℝ) ∩ Set.Ico 0 l = Set.Ioo 0 l := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ico, Set.mem_Ioo]; push_cast
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨h1, h4⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by linarith⟩, h1.le, h2⟩
  rw [this]
  exact Ioo_ae_eq_Ioc

/-- Rotations preserve uniform distribution modulo one. -/
lemma Equidistributes.add_real {x : ℕ → ℝ}
    (h : Equidistributes (fun n => (x n : UnitAddCircle)) volume) (c : ℝ) :
    Equidistributes (fun n => ((x n + c : ℝ) : UnitAddCircle)) volume := by
  rw [equidistributes_circle_iff] at h ⊢
  intro a ha
  have h1 := (h a ha).const_mul (ex (a * c))
  rw [mul_zero] at h1
  refine h1.congr fun N => ?_
  rw [← avg_mul_left]
  exact avg_congr fun n _ => by rw [mul_add, ex_add, mul_comm]

/-- The levels up to the `M`-th partial sum are grouped by the steps that pass them. -/
lemma sum_levels {l : Fin m → ℝ} (hl : ∀ j, 0 < l j) {K : ℕ} (hK : ∀ j, l j ≤ K) (g : ℝ → ℝ)
    (ω : Code m) (M : ℕ) :
    ∑ k ∈ Icc 1 ⌊len l ω M⌋₊, g (over l k ω)
      = ∑ n ∈ range M, groupSum g K (l (ω n)) (Int.fract (len l ω n + l (ω n))) := by
  have hlen0 : ∀ n, 0 ≤ len l ω n := fun n => sum_nonneg fun _ _ => (hl _).le
  induction M with
  | zero => simp [len]
  | succ M ih =>
    have hle : ⌊len l ω M⌋₊ ≤ ⌊len l ω (M + 1)⌋₊ :=
      Nat.floor_mono ((len_strictMono hl ω).monotone (Nat.le_succ M))
    have h1 : Icc 1 ⌊len l ω (M + 1)⌋₊
        = Icc 1 ⌊len l ω M⌋₊ ∪ Ioc ⌊len l ω M⌋₊ ⌊len l ω (M + 1)⌋₊ := by
      ext k; simp only [mem_union, mem_Icc, mem_Ioc]; omega
    have h2 : Disjoint (Icc 1 ⌊len l ω M⌋₊) (Ioc ⌊len l ω M⌋₊ ⌊len l ω (M + 1)⌋₊) :=
      disjoint_left.2 fun k => by simp only [mem_Icc, mem_Ioc]; omega
    rw [h1, sum_union h2, ih, sum_range_succ, groupSum_eq g (hlen0 M) (hl _) (hK _), ← len_succ]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    rw [mem_Ioc, Nat.floor_lt (hlen0 M), Nat.le_floor_iff (hlen0 _)] at hk
    have h3 : hit l k ω = M + 1 := by
      refine le_antisymm (Nat.sInf_le hk.2) ?_
      by_contra hn
      have h4 := (len_strictMono hl ω).monotone (show hit l k ω ≤ M by omega)
      exact absurd (hk.1.trans_le (le_len_hit hl k ω)) (not_lt.2 h4)
    rw [over, h3]

/-- The averages of the group sums. -/
lemma ae_tendsto_groups {p l : Fin m → ℝ} (hp : Weights p) (hl : ∀ j, 0 < l j) {j₀ : Fin m}
    (hj : Irrational (l j₀)) (g : ℝ →ᵇ ℝ) :
    ∀ᵐ ω ∂codeLaw p, Tendsto
      (fun M : ℕ => (M : ℝ)⁻¹ * ∑ k ∈ Icc 1 ⌊len l ω M⌋₊, g (over l k ω)) atTop
      (𝓝 (∑ j, p j * ∫ u in (0)..(l j), g u)) := by
  obtain ⟨-, A, -, -, hA, -⟩ := exists_len_bounds hl
  obtain ⟨K, hK⟩ := exists_nat_ge A
  have hK' : ∀ j, l j ≤ K := fun j => (hA j).trans hK
  let Q : Fin m → ℝ → ℝ := fun j R => groupSum g K (l j) (Int.fract (R + l j))
  have hC : ∀ x, |g x| ≤ ‖g‖ := fun x => g.norm_coe_le_norm x
  have hQ : ∀ j R, |Q j R| ≤ (K + 1) * ‖g‖ := fun j R => groupSum_bound (norm_nonneg _) hC _ _ _
  have hps : ∑ j, (p j : ℂ) = 1 := by exact_mod_cast hp.sum
  have hmean : ∀ R, |∑ i, p i * Q i R| ≤ (K + 1) * ‖g‖ := fun R => by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ i, p i * ((K + 1) * ‖g‖) := sum_le_sum fun i _ => by
          rw [abs_mul, abs_of_pos (hp.pos i)]
          exact mul_le_mul_of_nonneg_left (hQ i R) (hp.pos i).le
      _ = _ := by rw [← sum_mul, hp.sum, one_mul]
  have h1 := ae_avg_letter hp
    (W := fun n ω j => ((Q j (len l ω n) - ∑ i, p i * Q i (len l ω n) : ℝ) : ℂ))
    (C := 2 * ((K + 1) * ‖g‖)) (fun n j ω ω' h => by simp only; rw [len_congr l h])
    (fun n ω j => by
      rw [Complex.norm_real]
      refine (norm_sub_le _ _).trans ?_
      have h2 := hQ j (len l ω n)
      have h3 := hmean (len l ω n)
      simp only [Real.norm_eq_abs]; linarith)
    (fun n ω => by
      push_cast
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hps, one_mul, sub_self])
  filter_upwards [h1, ae_equidistributes_len hp hj] with ω hω1 hω2
  have h2 : ∀ j, Tendsto (avg fun n => Q j (len l ω n)) atTop (𝓝 (∫ u in (0)..(l j), g u)) := by
    intro j
    rw [← integral_groupSum g.continuous (hl j).le (hK' j)]
    have h3 := (hω2.add_real (l j)).fract
    have : IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by simp⟩
    exact h3.tendsto_of_ae_continuousAt (measurable_groupSum g.continuous K (l j))
      (ae_restrict_of_ae (continuousAt_groupSum g.continuous K (l j)))
      (groupSum_bound (norm_nonneg _) hC K (l j))
  have h3 : Tendsto (avg fun n => ∑ i, p i * Q i (len l ω n)) atTop
      (𝓝 (∑ j, p j * ∫ u in (0)..(l j), g u)) := by
    refine (tendsto_finsetSum univ fun j _ => (h2 j).const_mul (p j)).congr fun N => ?_
    simp only [avg, smul_eq_mul]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_sum]; ring
  have h4 : Tendsto (avg fun n => Q (ω n) (len l ω n)) atTop
      (𝓝 (∑ j, p j * ∫ u in (0)..(l j), g u)) := by
    have h5 := ((Complex.continuous_re.tendsto _).comp hω1).add h3
    rw [Complex.zero_re, zero_add] at h5
    refine h5.congr fun N => ?_
    have h6 : (avg (fun n => ((Q (ω n) (len l ω n) - ∑ i, p i * Q i (len l ω n) : ℝ) : ℂ)) N).re
        = avg (fun n => Q (ω n) (len l ω n) - ∑ i, p i * Q i (len l ω n)) N := by
      simp only [avg, ← Complex.ofReal_sum, Complex.real_smul, ← Complex.ofReal_mul,
        Complex.ofReal_re, smul_eq_mul]
    simp only [Function.comp]
    rw [h6, avg_sub, sub_add_cancel]
  have h5 := (tendsto_avg_shift (a := fun n => Q (ω (n - 1)) (len l ω (n - 1)))
    (fun n => hQ _ _) 1).1 (by simpa using h4)
  refine h5.congr fun N => ?_
  rw [avg_eq_range, sum_levels hl hK' g ω N]
  simp only [add_tsub_cancel_right, smul_eq_mul, Q]

/-- Passing from the group ends to all levels. -/
lemma tendsto_avg_of_groups {l : Fin m → ℝ} (hl : ∀ j, 0 < l j) (ω : Code m) {a : ℕ → ℝ} {C : ℝ}
    (hC : ∀ k, |a k| ≤ C) {I E : ℝ} (hE : 0 < E)
    (h1 : Tendsto (fun M : ℕ => (M : ℝ)⁻¹ * ∑ k ∈ Icc 1 ⌊len l ω M⌋₊, a k) atTop (𝓝 I))
    (h2 : Tendsto (fun M : ℕ => (M : ℝ)⁻¹ * (⌊len l ω M⌋₊ : ℝ)) atTop (𝓝 E)) :
    Tendsto (avg a) atTop (𝓝 (I / E)) := by
  obtain ⟨-, A, -, -, hA, hA0⟩ := exists_len_bounds hl
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  set M : ℕ → ℕ := fun N => hit l N ω with hM
  have hlenA : ∀ n, len l ω n ≤ n * A := fun n => by
    unfold len
    calc _ ≤ ∑ _i ∈ range n, A := sum_le_sum fun i _ => hA _
      _ = _ := by simp
  have hMt : Tendsto M atTop atTop := by
    refine tendsto_atTop_atTop.2 fun K => ?_
    obtain ⟨N0, hN0⟩ := exists_nat_gt (K * A)
    refine ⟨N0, fun N hN => ?_⟩
    by_contra hlt
    have h3 := (le_len_hit hl N ω).trans (hlenA _)
    have h4 : (hit l N ω : ℝ) ≤ K := by exact_mod_cast (not_le.1 hlt).le
    have h5 : (N0 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  set T : ℕ → ℕ := fun N => ⌊len l ω (M N)⌋₊ with hT
  have hT1 : ∀ N, N ≤ T N := fun N => Nat.le_floor (le_len_hit hl N ω)
  have hT2 : ∀ N, (T N : ℝ) ≤ N + A := fun N => by
    have h3 := over_le (l := l) (Nat.cast_nonneg N) hA0 hA ω
    have h4 := Nat.floor_le (((Nat.cast_nonneg N).trans (le_len_hit hl N ω)))
    unfold over at h3
    simp only [hT, hM]; linarith
  have hinv := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul A
  rw [mul_zero] at hinv
  have h3 : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * T N) atTop (𝓝 1) := by
    have h4 : Tendsto (fun N : ℕ => 1 + A * (N : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using hinv.const_add 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4 ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have : (0 : ℝ) < N := by exact_mod_cast hN
      rw [inv_mul_eq_div, one_le_div this]; exact_mod_cast hT1 N
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have h5 : (0 : ℝ) < N := by exact_mod_cast hN
      calc _ ≤ (N : ℝ)⁻¹ * (N + A) := by gcongr; exact hT2 N
        _ = _ := by field_simp
  have h4 := (h1.comp hMt).mul (h3.div (h2.comp hMt) hE.ne')
  have h5 : Tendsto (fun N : ℕ => C * (A * (N : ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa using hinv.const_mul C
  have h6 : Tendsto (fun N => avg a N - (N : ℝ)⁻¹ * ∑ k ∈ Icc 1 (T N), a k) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N => ?_) h5
    have e1 : Icc 1 (T N) = Icc 1 N ∪ Ioc N (T N) := by
      ext k; simp only [mem_union, mem_Icc, mem_Ioc]; have := hT1 N; omega
    have e2 : Disjoint (Icc 1 N) (Ioc N (T N)) :=
      disjoint_left.2 fun k => by simp only [mem_Icc, mem_Ioc]; omega
    rw [e1, sum_union e2, avg, smul_eq_mul, ← mul_sub, sub_add_cancel_left, norm_mul, norm_neg,
      Real.norm_of_nonneg (by positivity)]
    calc _ ≤ (N : ℝ)⁻¹ * (A * C) := by
          gcongr
          refine (norm_sum_le_of_le _ fun k _ => hC k).trans ?_
          rw [sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.cast_sub (hT1 N)]
          gcongr
          linarith [hT2 N]
      _ = _ := by ring
  have h7 := h6.add h4
  rw [zero_add, mul_one_div] at h7
  refine h7.congr' ?_
  filter_upwards [(h2.comp hMt).eventually (lt_mem_nhds hE)] with N hN
  simp only [Function.comp, Pi.div_apply] at hN ⊢
  have h8 : ((M N : ℕ) : ℝ) ≠ 0 := by rintro h; simp [h] at hN
  have h9 : ((T N : ℕ) : ℝ) ≠ 0 := by
    rintro h; simp only [hT] at h; rw [h, mul_zero] at hN; exact lt_irrefl _ hN
  simp only [hT] at h9 ⊢
  field_simp
  ring

/-- **The overshoot law.** One irrational length suffices. -/
theorem ae_equidistributes_over {p l : Fin m → ℝ} (hp : Weights p) (hl : ∀ j, 0 < l j)
    {j₀ : Fin m} (hj : Irrational (l j₀)) :
    ∀ᵐ ω ∂codeLaw p, Equidistributes (fun k : ℕ => over l k ω) (overLaw p l) := by
  obtain ⟨-, A, -, -, hA, hA0⟩ := exists_len_bounds hl
  obtain ⟨g, hg⟩ := exists_countable_tests (isCompact_Icc (a := (0 : ℝ)) (b := A))
  have hE := mean_pos hp hl
  have hP := isProbabilityMeasure_overLaw hp hl
  filter_upwards [ae_all_iff.2 fun i => ae_tendsto_groups hp hl hj (g i),
    ae_tendsto_groups hp hl hj (BoundedContinuousFunction.const ℝ 1)] with ω h1 h2
  refine hg _ _ hP (fun n _ => ⟨over_nonneg hl _ _, over_le (Nat.cast_nonneg n) hA0 hA ω⟩) ?_
    fun i => ?_
  · rw [overLaw, withDensity_apply _ measurableSet_Icc.compl]
    refine setLIntegral_eq_zero measurableSet_Icc.compl fun u hu => ?_
    have : ∀ j, (Set.Icc 0 (l j)).indicator (1 : ℝ → ℝ) u = 0 := fun j =>
      Set.indicator_of_notMem (fun h => hu ⟨h.1, h.2.trans (hA j)⟩) _
    simp [this]
  · rw [integral_overLaw hp hl (g i).continuous]
    refine tendsto_avg_of_groups hl ω (fun k => (g i).norm_coe_le_norm _) hE (h1 i) ?_
    simpa using h2

end PisotRajchmanNormality
