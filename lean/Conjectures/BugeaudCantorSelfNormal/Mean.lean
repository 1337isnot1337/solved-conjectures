import Conjectures.BugeaudCantorSelfNormal.Blocks
import Mathlib.Dynamics.BirkhoffSum.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Occupation sums over full cylinders

The expected sum of a bounded function over one return word is a multiple of its integral for the
Rényi–Parry probability, and the expected sums add up over products of partitions.
-/

open MeasureTheory Filter Topology Set PisotRajchmanNormality
open scoped ENNReal

namespace BugeaudCantorSelfNormal

variable {b : ℝ} {h : ℝ → ℝ} {H : ℝ}

lemma abs_birkhoffSum_le {T : ℝ → ℝ} (hH : ∀ x, |h x| ≤ H) (n : ℕ) (x : ℝ) :
    |birkhoffSum T h n x| ≤ n * H := by
  unfold birkhoffSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => hH _).trans ?_
  simp

lemma measurable_birkhoffSum_greedy (b : ℝ) (hm : Measurable h) (n : ℕ) :
    Measurable (birkhoffSum (greedy b) h n) :=
  Finset.measurable_sum _ fun k _ => hm.comp (measurable_iterate_greedy k)

/-- The contribution of one block to the expected occupation sum. -/
noncomputable def term (b : ℝ) (h : ℝ → ℝ) {J : Type} (len : J → ℕ) (u : J → ℝ) (j : J) : ℝ :=
  (b⁻¹) ^ len j * ∫ z, birkhoffSum (greedy b) h (len j) (br b (len j) (u j) z) ∂uI

/-- The lengths of the blocks have an exponential moment. -/
def ExpMoment (b : ℝ) {J : Type} (len : J → ℕ) : Prop :=
  ∃ s : ℝ, 0 < s ∧ Summable fun j => (b⁻¹) ^ len j * Real.exp (s * len j)

lemma abs_term_le (hb : 1 < b) (hH : ∀ x, |h x| ≤ H) {J : Type} (len : J → ℕ)
    (u : J → ℝ) (j : J) : |term b h len u j| ≤ (b⁻¹) ^ len j * (len j * H) := by
  have hb0 : 0 < b := by linarith
  rw [term, abs_mul, abs_of_nonneg (by positivity)]
  gcongr
  have := norm_integral_le_of_norm_le_const (μ := uI) (C := len j * H)
    (f := fun z => birkhoffSum (greedy b) h (len j) (br b (len j) (u j) z)) (ae_of_all _ fun z =>
    abs_birkhoffSum_le (T := greedy b) hH (len j) (br b (len j) (u j) z))
  simpa using this

lemma ExpMoment.summable_len (hb : 1 < b) {J : Type} {len : J → ℕ} (hs : ExpMoment b len) :
    Summable fun j => (b⁻¹) ^ len j * (len j : ℝ) := by
  have hb0 : 0 < b := by linarith
  obtain ⟨s, hs0, hs⟩ := hs
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) (hs.mul_right s⁻¹)
  rw [mul_assoc]
  gcongr
  have := Real.add_one_le_exp (s * len j)
  rw [← div_eq_mul_inv, le_div_iff₀ hs0]
  linarith

lemma ExpMoment.summable_term (hb : 1 < b) (hH : ∀ x, |h x| ≤ H) {J : Type} {len : J → ℕ}
    (hs : ExpMoment b len) (u : J → ℝ) : Summable (term b h len u) := by
  refine Summable.of_norm_bounded ((hs.summable_len hb).mul_right H) fun j => ?_
  rw [mul_assoc]; exact abs_term_le hb hH len u j

/-- The partition of Lebesgue measure for integrals of bounded functions. -/
lemma Blocks.hasSum_integral (hb : 1 < b) {J : Type} {len : J → ℕ} {u : J → ℝ}
    (hB : Blocks b J len u) {F : ℝ → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ x, |F x| ≤ C) :
    HasSum (fun j => (b⁻¹) ^ len j * ∫ z, F (br b (len j) (u j) z) ∂uI) (∫ x, F x ∂uI) := by
  have hb0 : 0 < b := by linarith
  have h1 : Integrable F uI := Integrable.of_bound hF.aestronglyMeasurable C (ae_of_all _ hC)
  rw [hB.split] at h1
  have h2 := hasSum_integral_measure h1
  rw [← hB.split] at h2
  refine h2.congr_fun fun j => ?_
  rw [integral_smul_measure, integral_map (measurable_br _ _ _).aemeasurable
    hF.aestronglyMeasurable, ENNReal.toReal_ofReal (by positivity)]
  rfl

lemma Blocks.hasSum_one (hb : 1 < b) {J : Type} {len : J → ℕ} {u : J → ℝ}
    (hB : Blocks b J len u) : HasSum (fun j => (b⁻¹) ^ len j) 1 := by
  simpa using hB.hasSum_integral hb (F := fun _ => 1) measurable_const (C := 1) (by simp)

/-- Expected occupation sums add over products of partitions. -/
theorem Blocks.hasSum_term_prod (hb : 1 < b) (hm : Measurable h) (hH : ∀ x, |h x| ≤ H)
    {J J' : Type} {len : J → ℕ}
    {u : J → ℝ} {len' : J' → ℕ} {u' : J' → ℝ} (hB : Blocks b J len u) (hB' : Blocks b J' len' u')
    (hs : ExpMoment b fun j : J × J' => len j.1 + len' j.2) {M M' : ℝ}
    (hM : HasSum (term b h len u) M) (hM' : HasSum (term b h len' u') M') :
    HasSum (term b h (fun j : J × J' => len j.1 + len' j.2)
      (fun j => br b (len j.1) (u j.1) (u' j.2))) (M + M') := by
  have hb0 : 0 < b := by linarith
  have h1 := hs.summable_term hb hH (fun j : J × J' => br b (len j.1) (u j.1) (u' j.2))
  have h2 : ∀ j, HasSum (fun j' => term b h (fun j : J × J' => len j.1 + len' j.2)
      (fun j => br b (len j.1) (u j.1) (u' j.2)) (j, j'))
      (term b h len u j + (b⁻¹) ^ len j * M') := by
    intro j
    have hFm : Measurable fun y => birkhoffSum (greedy b) h (len j) (br b (len j) (u j) y) :=
      (measurable_birkhoffSum_greedy b hm _).comp (measurable_br _ _ _)
    have h3 := (hB'.hasSum_integral hb hFm fun x => abs_birkhoffSum_le hH _ _).mul_left
      ((b⁻¹) ^ len j)
    refine (h3.add (hM'.mul_left ((b⁻¹) ^ len j))).congr_fun fun j' => ?_
    have h4 : ∫ z, birkhoffSum (greedy b) h (len j + len' j')
        (br b (len j + len' j') (br b (len j) (u j) (u' j')) z) ∂uI
        = ∫ z, (birkhoffSum (greedy b) h (len j) (br b (len j) (u j) (br b (len' j') (u' j') z))
          + birkhoffSum (greedy b) h (len' j') (br b (len' j') (u' j') z)) ∂uI := by
      refine setIntegral_congr_fun measurableSet_Ico fun z hz => ?_
      have h5 : br b (len j + len' j') (br b (len j) (u j) (u' j')) z
          = br b (len j) (u j) (br b (len' j') (u' j') z) := by unfold br; rw [pow_add]; ring
      simp only [h5]
      rw [birkhoffSum_add_right_apply, iterate_br (hB.full j) (br_mem hb (hB'.full j') hz)]
    have h6 : Measurable fun z => birkhoffSum (greedy b) h (len' j') (br b (len' j') (u' j') z) :=
      (measurable_birkhoffSum_greedy b hm _).comp (measurable_br _ _ _)
    simp only [term]
    have h7 : Measurable fun z => birkhoffSum (greedy b) h (len j)
        (br b (len j) (u j) (br b (len' j') (u' j') z)) := hFm.comp (measurable_br _ _ _)
    rw [h4, integral_add
      (Integrable.of_bound h7.aestronglyMeasurable _
        (ae_of_all _ fun z => abs_birkhoffSum_le hH _ _))
      (Integrable.of_bound h6.aestronglyMeasurable _
        (ae_of_all _ fun z => abs_birkhoffSum_le hH _ _)), pow_add]
    ring
  have h7 := h1.hasSum.prod_fiberwise h2
  have h8 := hM.add ((hB.hasSum_one hb).mul_right M')
  rw [one_mul] at h8
  rw [← h7.unique h8]
  exact h1.hasSum

lemma ExpMoment.prod (hb : 1 < b) {J J' : Type} {len : J → ℕ} {len' : J' → ℕ}
    (hs : ExpMoment b len) (hs' : ExpMoment b len') :
    ExpMoment b fun j : J × J' => len j.1 + len' j.2 := by
  have hb0 : 0 < b := by linarith
  obtain ⟨s, hs0, hs⟩ := hs
  obtain ⟨s', hs0', hs'⟩ := hs'
  refine ⟨min s s', lt_min hs0 hs0', ?_⟩
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
    (hs.mul_of_nonneg hs' (fun j => by positivity) fun j => by positivity)
  have h1 : Real.exp (min s s' * ((len j.1 + len' j.2 : ℕ) : ℝ))
      ≤ Real.exp (s * len j.1) * Real.exp (s' * len' j.2) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    push_cast
    have := mul_le_mul_of_nonneg_right (min_le_left s s') (Nat.cast_nonneg (α := ℝ) (len j.1))
    have := mul_le_mul_of_nonneg_right (min_le_right s s') (Nat.cast_nonneg (α := ℝ) (len' j.2))
    linarith
  calc _ ≤ (b⁻¹) ^ (len j.1 + len' j.2) * (Real.exp (s * len j.1) * Real.exp (s' * len' j.2)) := by
        gcongr
    _ = _ := by rw [pow_add]; ring

section base

variable (hb : 1 < b)
include hb

lemma dOne_le (i : ℕ) : (dOne b i : ℝ) ≤ b := by
  have h0 := iterate_greedy_mem b one_mem i
  refine (Nat.floor_le (by have := h0.1; positivity)).trans ?_
  exact mul_le_of_le_one_right (by linarith) h0.2

lemma expMoment_base : ExpMoment b fun j : Σ i : ℕ, Fin (dOne b i) => j.1 + 1 := by
  have hb0 : 0 < b := by linarith
  have hl := Real.log_pos hb
  refine ⟨Real.log b / 2, by positivity, ?_⟩
  set ρ := b⁻¹ * Real.exp (Real.log b / 2) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := by
    have h1 : b⁻¹ = Real.exp (-Real.log b) := by rw [Real.exp_neg, Real.exp_log hb0]
    rw [hρ, h1, ← Real.exp_add, Real.exp_lt_one_iff]; linarith
  have h1 : ∀ i : ℕ, (b⁻¹) ^ (i + 1) * Real.exp (Real.log b / 2 * ((i + 1 : ℕ) : ℝ))
      = ρ ^ (i + 1) := by
    intro i
    rw [hρ, mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  rw [summable_sigma_of_nonneg fun j => by positivity]
  refine ⟨fun i => Summable.of_finite, ?_⟩
  simp only [h1, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_)
    (((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one hρ0.le hρ1)).mul_left b)
  gcongr
  exact dOne_le hb i

lemma iterate_of_sOne_le {t : ℕ} {y : ℝ} (h1 : sOne b t ≤ y) (h2 : y ≤ 1) :
    (greedy b)^[t] y = b ^ t * y + ((greedy b)^[t] 1 - b ^ t) := by
  have h0 : 0 ≤ sOne b t := val_nonneg (by linarith) _
  have h3 : digs b t y = digs b t 1 :=
    digs_eq_of_between hb h0 h1 h2 (digs_val hb t one_mem)
  have := iterate_sub hb (h0.trans h1) zero_le_one h3
  linarith

lemma integral_tail {F : ℝ → ℝ} (t : ℕ) : ∫ y in sOne b t..1, F ((greedy b)^[t] y)
    = (b⁻¹) ^ t * ∫ y in (0 : ℝ)..(greedy b)^[t] 1, F y := by
  have hb0 : 0 < b := by linarith
  have h1 : ∫ y in sOne b t..1, F ((greedy b)^[t] y)
      = ∫ y in sOne b t..1, F (b ^ t * y + ((greedy b)^[t] 1 - b ^ t)) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le (sOne_le hb t)] at hy
    simp only [iterate_of_sOne_le hb hy.1 hy.2]
  rw [h1, intervalIntegral.integral_comp_mul_add F (by positivity), sOne_eq hb, smul_eq_mul,
    inv_pow]
  congr 2
  · field_simp; ring
  · ring

/-- The expected occupation sum over the first return word. -/
theorem hasSum_term_base (hm : Measurable h) (hH : ∀ x, |h x| ≤ H) :
    HasSum (term b h (fun j : Σ i : ℕ, Fin (dOne b i) => j.1 + 1)
      (fun j => sOne b j.1 + (j.2 : ℕ) * (b⁻¹) ^ (j.1 + 1))) (mass b * ∫ x, h x ∂(parry b)) := by
  have hb0 : 0 < b := by linarith
  have hH0 : 0 ≤ H := (abs_nonneg _).trans (hH 0)
  have h1 := (expMoment_base hb).summable_term hb hH
    (fun j : Σ i : ℕ, Fin (dOne b i) => sOne b j.1 + (j.2 : ℕ) * (b⁻¹) ^ (j.1 + 1))
  have hint : ∀ n p q, IntervalIntegrable (birkhoffSum (greedy b) h n) volume p q := fun n p q =>
    (intervalIntegrable_const (c := (n * H : ℝ))).mono_fun
      (measurable_birkhoffSum_greedy b hm n).aestronglyMeasurable (ae_of_all _ fun x =>
        (abs_birkhoffSum_le hH n x).trans (le_abs_self _))
  have hinth : ∀ n p q, IntervalIntegrable (fun y => h ((greedy b)^[n] y)) volume p q :=
    fun n p q => (intervalIntegrable_const (c := H)).mono_fun
      (hm.comp (measurable_iterate_greedy n)).aestronglyMeasurable (ae_of_all _ fun x =>
        (hH _).trans (le_abs_self _))
  set A : ℕ → ℝ := fun i => ∫ y in sOne b i..sOne b (i + 1), birkhoffSum (greedy b) h (i + 1) y
    with hA
  -- one level
  have h2 : ∀ i : ℕ, HasSum (fun a : Fin (dOne b i) => term b h
      (fun j : Σ i : ℕ, Fin (dOne b i) => j.1 + 1)
      (fun j => sOne b j.1 + (j.2 : ℕ) * (b⁻¹) ^ (j.1 + 1)) ⟨i, a⟩) (A i) := by
    intro i
    have h3 : A i = ∑ a : Fin (dOne b i), term b h
      (fun j : Σ i : ℕ, Fin (dOne b i) => j.1 + 1)
      (fun j => sOne b j.1 + (j.2 : ℕ) * (b⁻¹) ^ (j.1 + 1)) ⟨i, a⟩ := by
      simp only [hA]
      rw [intervalIntegral.integral_of_le (monotone_sOne hb i.le_succ),
        integral_Ioc_eq_integral_Ioo, ← integral_Ico_eq_integral_Ioo, sOne_succ hb,
        restrict_Ico_sum (by positivity), integral_finsetSum_measure]
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [restrict_Ico_eq (by positivity), integral_smul_measure,
          integral_map (by fun_prop) (measurable_birkhoffSum_greedy b hm _).aestronglyMeasurable,
          ENNReal.toReal_ofReal (by positivity)]
        rfl
      · intro a _
        exact Integrable.of_bound (measurable_birkhoffSum_greedy b hm _).aestronglyMeasurable _
          (ae_of_all _ fun x => abs_birkhoffSum_le hH _ _)
    rw [h3]; exact hasSum_fintype _
  have h4 := h1.hasSum.sigma h2
  -- telescoping
  have h5 : ∀ n, ∑ i ∈ Finset.range n, A i + ∫ y in sOne b n..1, birkhoffSum (greedy b) h n y
      = ∑ t ∈ Finset.range n, (b⁻¹) ^ t * ∫ y in (0 : ℝ)..(greedy b)^[t] 1, h y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih, ← integral_tail hb, add_assoc,
        add_assoc, intervalIntegral.integral_add_adjacent_intervals (hint _ _ _) (hint _ _ _),
        ← intervalIntegral.integral_add (hint _ _ _) (hinth _ _ _)]
      congr 1
      exact intervalIntegral.integral_congr fun y _ => birkhoffSum_succ_apply _ _ _ _
  have h6 : Tendsto (fun n => ∫ y in sOne b n..1, birkhoffSum (greedy b) h n y) atTop (𝓝 0) := by
    have h7 : Tendsto (fun n : ℕ => H * ((n : ℝ) * (b⁻¹) ^ n)) atTop (𝓝 0) := by
      have := tendsto_self_mul_const_pow_of_lt_one (r := b⁻¹) (by positivity)
        (inv_lt_one_of_one_lt₀ hb)
      simpa using this.const_mul H
    refine squeeze_zero_norm (fun n => ?_) h7
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := n * H) fun x _ =>
      abs_birkhoffSum_le hH n x).trans ?_
    rw [abs_of_nonneg (by linarith [sOne_le hb n])]
    calc _ ≤ n * H * (b⁻¹) ^ n := by gcongr; exact one_sub_sOne_le hb n
      _ = _ := by ring
  have h8 : HasSum (fun t => (b⁻¹) ^ t * ∫ y in (0 : ℝ)..(greedy b)^[t] 1, h y)
      (mass b * ∫ x, h x ∂(parry b)) := by
    rw [integral_parry hb hm hH, mul_div_cancel₀ _ (by linarith [one_le_mass hb])]
    refine (summable_mass hb (C := H) fun j => ?_).hasSum
    have h9 := iterate_greedy_mem b one_mem j
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (f := h) (C := H) fun x _ => hH x).trans ?_
    rw [sub_zero, abs_of_nonneg h9.1]
    exact mul_le_of_le_one_right hH0 h9.2
  have h10 := (h8.tendsto_sum_nat.sub h6).congr fun n => (eq_sub_of_add_eq (h5 n)).symm
  rw [sub_zero] at h10
  rw [← tendsto_nhds_unique h4.tendsto_sum_nat h10]
  exact h1.hasSum

end base

end BugeaudCantorSelfNormal
