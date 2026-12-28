-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeErdosReveszLongestHeadRuns.Proof_longest_head_run_ties.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeErdosReveszLongestHeadRuns

open Prove2MeErdosReveszLongestHeadRuns
open scoped Classical

namespace Prove2MeErdosReveszLongestHeadRuns.Proof_longest_head_run_ties

/-- heads -/
def lhHd (ω : Draw) (i : ℕ) : Prop := (ω i : ℝ) < 1 / 2

/-- head suffix after n tosses, starting with suffix c -/
noncomputable def lhS (c : ℕ) (ω : Draw) : ℕ → ℕ
  | 0 => c
  | n + 1 => if lhHd ω n then lhS c ω n + 1 else 0

/-- shift -/
def lhSh (n : ℕ) (ω : Draw) : Draw := fun i => ω (i + n)

/-- A depends on the first n coordinates -/
def lhDep (n : ℕ) (A : Set Draw) : Prop :=
  ∀ ω ω' : Draw, (∀ i < n, ω i = ω' i) → (ω ∈ A ↔ ω' ∈ A)

/-- glue -/
def lhGlue (n : ℕ) (p : Draw × Draw) : Draw := fun i => if i < n then p.1 i else p.2 (i - n)

instance lh_prob : MeasureTheory.IsProbabilityMeasure drawLaw := by unfold drawLaw; infer_instance

theorem lh_glue_meas (n : ℕ) : Measurable (lhGlue n) := by
  rw [measurable_pi_iff]
  intro i
  unfold lhGlue
  by_cases h : i < n
  · simp only [h, if_true]; exact (measurable_pi_apply i).comp measurable_fst
  · simp only [h, if_false]; exact (measurable_pi_apply (i - n)).comp measurable_snd

theorem lh_sh_meas (n : ℕ) : Measurable (lhSh n) := by
  rw [measurable_pi_iff]
  intro i
  exact measurable_pi_apply (i + n)

theorem lh_glue_law (n : ℕ) :
    MeasureTheory.Measure.map (lhGlue n) (drawLaw.prod drawLaw) = drawLaw := by
  conv_rhs => unfold drawLaw
  apply MeasureTheory.Measure.eq_infinitePi
  intro s t ht
  have hms : MeasurableSet ((↑s : Set ℕ).pi t) :=
    MeasurableSet.pi s.countable_toSet (fun i _ => ht i)
  rw [MeasureTheory.Measure.map_apply (lh_glue_meas n) hms]
  have hpre : lhGlue n ⁻¹' ((↑s : Set ℕ).pi t) =
      ((↑(s.filter (· < n)) : Set ℕ).pi t) ×ˢ
      ((↑((s.filter (fun i => ¬ i < n)).image (fun i => i - n)) : Set ℕ).pi (fun i => t (i + n))) := by
    ext ⟨a, b⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_image, lhGlue]
    constructor
    · intro h
      refine ⟨fun i hi => by simpa [hi.2] using h i hi.1, ?_⟩
      rintro _ ⟨i, hi, rfl⟩
      have := h i hi.1
      simp only [hi.2, if_false] at this
      rwa [Nat.sub_add_cancel (by omega)]
    · rintro ⟨h1, h2⟩ i hi
      by_cases hin : i < n
      · simpa [hin] using h1 i ⟨hi, hin⟩
      · have := h2 (i - n) ⟨i, ⟨hi, hin⟩, rfl⟩
        rw [Nat.sub_add_cancel (by omega)] at this
        simpa [hin] using this
  rw [hpre, MeasureTheory.Measure.prod_prod]
  unfold drawLaw
  rw [MeasureTheory.Measure.infinitePi_pi _ (fun i _ => ht i),
    MeasureTheory.Measure.infinitePi_pi _ (fun i _ => ht (i + n)),
    Finset.prod_image, ← Finset.prod_filter_mul_prod_filter_not s (· < n)]
  · congr 1
    apply Finset.prod_congr rfl
    intro i hi
    simp only [Finset.mem_filter] at hi
    rw [Nat.sub_add_cancel (by omega)]
  · intro i hi j hj hij
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hi hj hij
    omega

theorem lh_markov (n : ℕ) (A B : Set Draw) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hd : lhDep n A) :
    drawLaw (A ∩ lhSh n ⁻¹' B) = drawLaw A * drawLaw B := by
  conv_lhs => rw [← lh_glue_law n]
  rw [MeasureTheory.Measure.map_apply (lh_glue_meas n) (hA.inter (lh_sh_meas n hB)),
    ← MeasureTheory.Measure.prod_prod]
  congr 1
  ext ⟨a, b⟩
  have h1 : lhSh n (lhGlue n (a, b)) = b := by
    funext i; simp [lhSh, lhGlue]
  have h2 : lhGlue n (a, b) ∈ A ↔ a ∈ A := by
    apply hd; intro i hi; simp [lhGlue, hi]
  simp [h1, h2]

theorem lh_sh_law (n : ℕ) (B : Set Draw) (hB : MeasurableSet B) :
    drawLaw (lhSh n ⁻¹' B) = drawLaw B := by
  have := lh_markov n Set.univ B MeasurableSet.univ hB (by intro _ _ _; simp)
  simpa using this

theorem lh_hd_meas (i : ℕ) : MeasurableSet {ω | lhHd ω i} := by
  unfold lhHd
  exact measurableSet_lt (measurable_subtype_coe.comp (measurable_pi_apply i)) measurable_const

theorem lh_hd_prob : drawLaw {ω | lhHd ω 0} = 1 / 2 := by
  have h : {ω : Draw | lhHd ω 0} = Function.eval 0 ⁻¹' {x : unitInterval | (x : ℝ) < 1 / 2} := rfl
  have hm : MeasurableSet {x : unitInterval | (x : ℝ) < 1 / 2} :=
    measurableSet_lt measurable_subtype_coe measurable_const
  unfold drawLaw
  rw [h, (measurePreserving_eval_infinitePi (fun _ : ℕ => (MeasureTheory.volume : MeasureTheory.Measure unitInterval)) 0).measure_preimage hm.nullMeasurableSet]
  have h2 : {x : unitInterval | (x : ℝ) < 1 / 2} = Set.Iio ⟨1 / 2, by norm_num, by norm_num⟩ := by
    ext x; simp [← Subtype.coe_lt_coe]
  rw [h2, unitInterval.volume_Iio]
  simp [ENNReal.ofReal_div_of_pos]

theorem lh_tl_prob : drawLaw {ω | ¬ lhHd ω 0} = 1 / 2 := by
  have := MeasureTheory.prob_compl_eq_one_sub (μ := drawLaw) (lh_hd_meas 0)
  rw [lh_hd_prob] at this
  have h2 : {ω : Draw | ¬ lhHd ω 0} = {ω | lhHd ω 0}ᶜ := rfl
  rw [h2, this]
  simp

theorem lhS_add (c : ℕ) (ω : Draw) (n m : ℕ) :
    lhS c ω (n + m) = lhS (lhS c ω n) (lhSh n ω) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← add_assoc]
    simp only [lhS, ih, lhHd, lhSh, add_comm m n]

theorem lhS_congr (c : ℕ) (ω ω' : Draw) (n : ℕ) (h : ∀ i < n, ω i = ω' i) :
    lhS c ω n = lhS c ω' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : lhHd ω n = lhHd ω' n := by unfold lhHd; rw [h n (by omega)]
    simp only [lhS, ih (fun i hi => h i (by omega)), h1]

theorem lhS_meas (c n : ℕ) : Measurable (fun ω => lhS c ω n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    simp only [lhS]
    exact Measurable.ite (lh_hd_meas n) (ih.add_const 1) measurable_const

theorem lh_headSuffix (ω : Draw) (n : ℕ) : headSuffix ω n = lhS 0 ω n := by
  have key : ∀ n, ((Finset.range n).filter fun i => (1 : ℝ) / 2 ≤ (ω i : ℝ)).sup (fun i => i + 1) ≤ n := by
    intro n
    apply Finset.sup_le
    intro i hi
    simp at hi
    omega
  induction n with
  | zero => simp [headSuffix, lhS]
  | succ n ih =>
    have hk := key n
    simp only [lhS, ← ih]
    unfold headSuffix
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases h : lhHd ω n
    · have h' : ¬ (1 : ℝ) / 2 ≤ (ω n : ℝ) := not_le.mpr h
      rw [if_neg h', if_pos h]
      omega
    · have h' : (1 : ℝ) / 2 ≤ (ω n : ℝ) := not_lt.mp h
      rw [if_pos h', if_neg h, Finset.sup_insert]
      have := le_max_left (n + 1) (((Finset.range n).filter fun i => (1 : ℝ) / 2 ≤ (ω i : ℝ)).sup (fun i => i + 1))
      simp only [Nat.sub_eq_zero_iff_le]
      exact this

/-- number of hits of level h at times 1..n -/
noncomputable def lhC (h c : ℕ) (ω : Draw) (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter fun j => lhS c ω j = h).card

/-- the level h is not exceeded at times 1..n -/
def lhOk (h c : ℕ) (ω : Draw) (n : ℕ) : Prop := ∀ j, 1 ≤ j → j ≤ n → lhS c ω j ≤ h

theorem lh_mult (ω : Draw) (n r : ℕ) (hr : 0 < r) :
    r ≤ longestMultiplicity ω n ↔
      ∃ h, 1 ≤ h ∧ lhOk h 0 ω n ∧ r ≤ lhC h 0 ω n := by
  have hf : headSuffix ω = lhS 0 ω := funext (lh_headSuffix ω)
  unfold longestMultiplicity
  simp only [hf]
  set L := (Finset.Icc 1 n).sup (lhS 0 ω) with hL
  have hle : ∀ j, 1 ≤ j → j ≤ n → lhS 0 ω j ≤ L := fun j h1 h2 =>
    Finset.le_sup (f := lhS 0 ω) (Finset.mem_Icc.mpr ⟨h1, h2⟩)
  constructor
  · intro h
    have hpos : 0 < L := by
      by_contra h0
      simp [h0] at h
      omega
    refine ⟨L, hpos, hle, ?_⟩
    simpa [lhC, hpos] using h
  · rintro ⟨h, h1, hok, hc⟩
    have : L = h := by
      apply le_antisymm
      · exact Finset.sup_le (fun j hj => hok j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)
      · have : 0 < lhC h 0 ω n := by omega
        obtain ⟨j, hj⟩ := Finset.card_pos.mp this
        simp only [Finset.mem_filter, Finset.mem_Icc] at hj
        rw [← hj.2]; exact hle j hj.1.1 hj.1.2
    rw [this]
    have h0 : 0 < h := h1
    simpa [lhC, h0] using hc

theorem lh_geo2 (i n : ℕ) :
    (n ≤ i + 1 → ∑ j ∈ Finset.range n, ((1:ℝ)/2)^(i-j) * (1/2)^(j-i) ≤ 2 * (1/2)^(i+1-n)) ∧
    (i + 1 ≤ n → ∑ j ∈ Finset.range n, ((1:ℝ)/2)^(i-j) * (1/2)^(j-i) ≤ 4 - 2 * (1/2)^(n-i-1)) := by
  induction n with
  | zero => constructor
            · intro _; simp
            · intro h; omega
  | succ n ih =>
    have A : n + 1 ≤ i + 1 → ∑ j ∈ Finset.range (n+1), ((1:ℝ)/2)^(i-j) * (1/2)^(j-i) ≤ 2 * (1/2)^(i+1-(n+1)) := by
      intro h
      rw [Finset.sum_range_succ]
      have h1 := ih.1 (by omega)
      have e1 : i + 1 - n = (i - n) + 1 := by omega
      have e2 : n - i = 0 := by omega
      have e3 : i + 1 - (n+1) = i - n := by omega
      rw [e1, pow_succ] at h1
      rw [e2, e3, pow_zero]
      linarith
    refine ⟨A, ?_⟩
    intro h
    rcases Nat.eq_or_lt_of_le h with h2 | h2
    · have h3 := A (by omega)
      have e1 : i + 1 - (n+1) = 0 := by omega
      have e2 : n + 1 - i - 1 = 0 := by omega
      rw [e1, pow_zero] at h3
      rw [e2, pow_zero]
      linarith
    · rw [Finset.sum_range_succ]
      have h1 := ih.2 (by omega)
      have e1 : i - n = 0 := by omega
      have e2 : n - i = (n - i - 1) + 1 := by omega
      have e3 : n + 1 - i - 1 = (n - i - 1) + 1 := by omega
      rw [e1, e2, e3, pow_succ, pow_zero]
      have : (0:ℝ) < (1/2)^(n-i-1) := by positivity
      linarith

theorem lh_geo3 (i n : ℕ) : ∑ j ∈ Finset.range n, ((1:ℝ)/2)^(i-j) * (1/2)^(j-i) ≤ 4 := by
  rcases le_total n (i+1) with h | h
  · have := (lh_geo2 i n).1 h
    have h2 : ((1:ℝ)/2)^(i+1-n) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  · have := (lh_geo2 i n).2 h
    have : (0:ℝ) < (1/2)^(n-i-1) := by positivity
    linarith

theorem lh_bc2 {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (A : ℕ → Set Ω) (hA : ∀ n, MeasurableSet (A n)) (C : ℝ)
    (hC : ∀ i j, i < j → μ.real (A i ∩ A j) ≤ μ.real (A i) * μ.real (A j) +
      C * (1/2)^(j-i) * (μ.real (A i) + μ.real (A j)))
    (hns : ¬ Summable (fun n => μ.real (A n))) :
    ∀ᵐ ω ∂μ, ∀ N, ∃ n, N ≤ n ∧ ω ∈ A n := by
  set a := fun n => μ.real (A n) with ha
  have ha0 : ∀ n, 0 ≤ a n := fun n => MeasureTheory.measureReal_nonneg
  set D := max C 1 with hD
  have hD1 : 1 ≤ D := le_max_right _ _
  have hDC : C ≤ D := le_max_left _ _
  set s := fun n => ∑ i ∈ Finset.range n, a i with hs
  have hsT : Filter.Tendsto s Filter.atTop Filter.atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg ha0).mp hns
  let X : ℕ → Ω → ℝ := fun n ω => ∑ i ∈ Finset.range n, (A i).indicator (fun _ => (1:ℝ)) ω
  have hint : ∀ i, MeasureTheory.Integrable ((A i).indicator (fun _ => (1:ℝ))) μ := fun i =>
    (MeasureTheory.integrable_const 1).indicator (hA i)
  have hpair : ∀ i j, μ.real (A i ∩ A j) ≤ a i * a j + D * ((1/2)^(i-j) * (1/2)^(j-i)) * (a i + a j) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · have h1 := hC i j h
      have e : i - j = 0 := by omega
      rw [e, pow_zero, one_mul]
      have : C * (1/2)^(j-i) * (a i + a j) ≤ D * (1/2)^(j-i) * (a i + a j) := by
        have := ha0 i; have := ha0 j
        gcongr
      simp only [ha] at *
      linarith
    · subst h
      have := ha0 i
      simp only [Set.inter_self, Nat.sub_self, pow_zero, mul_one]
      have h2 : a i ≤ D * (a i + a i) := by nlinarith
      have h3 : 0 ≤ a i * a i := by positivity
      simp only [ha] at *
      linarith
    · have h1 := hC j i h
      have e : j - i = 0 := by omega
      rw [e, pow_zero, mul_one, Set.inter_comm]
      have : C * (1/2)^(i-j) * (a j + a i) ≤ D * (1/2)^(i-j) * (a j + a i) := by
        have := ha0 i; have := ha0 j
        gcongr
      simp only [ha] at *
      nlinarith
  have hXint : ∀ n, MeasureTheory.Integrable (X n) μ := fun n => MeasureTheory.integrable_finsetSum _ (fun i _ => hint i)
  have hmean : ∀ n, ∫ ω, X n ω ∂μ = s n := by
    intro n
    simp only [X]
    rw [MeasureTheory.integral_finsetSum _ (fun i _ => hint i)]
    apply Finset.sum_congr rfl
    intro i _
    rw [MeasureTheory.integral_indicator (hA i)]
    simp [ha]
  have hsqe : ∀ n ω, X n ω ^ 2 = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (A i ∩ A j).indicator (fun _ => (1:ℝ)) ω := by
    intro n ω
    simp only [X, sq, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    by_cases h1 : ω ∈ A i <;> by_cases h2 : ω ∈ A j <;> simp [h1, h2]
  have hint2 : ∀ i j, MeasureTheory.Integrable ((A i ∩ A j).indicator (fun _ => (1:ℝ))) μ := fun i j =>
    (MeasureTheory.integrable_const 1).indicator ((hA i).inter (hA j))
  have hX2int : ∀ n, MeasureTheory.Integrable (fun ω => X n ω ^ 2) μ := by
    intro n
    simp only [hsqe]
    exact MeasureTheory.integrable_finsetSum _ (fun i _ => MeasureTheory.integrable_finsetSum _ (fun j _ => hint2 i j))
  have hX2 : ∀ n, ∫ ω, X n ω ^ 2 ∂μ ≤ s n ^ 2 + 8 * D * s n := by
    intro n
    simp only [hsqe]
    rw [MeasureTheory.integral_finsetSum _ (fun i _ => MeasureTheory.integrable_finsetSum _ (fun j _ => hint2 i j))]
    have h1 : ∀ i ∈ Finset.range n, ∫ ω, ∑ j ∈ Finset.range n, (A i ∩ A j).indicator (fun _ => (1:ℝ)) ω ∂μ
        ≤ ∑ j ∈ Finset.range n, (a i * a j + D * ((1/2)^(i-j) * (1/2)^(j-i)) * (a i + a j)) := by
      intro i _
      rw [MeasureTheory.integral_finsetSum _ (fun j _ => hint2 i j)]
      apply Finset.sum_le_sum
      intro j _
      rw [MeasureTheory.integral_indicator ((hA i).inter (hA j))]
      simpa using hpair i j
    refine (Finset.sum_le_sum h1).trans ?_
    have e0 : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (a i * a j + D * ((1/2)^(i-j) * (1/2)^(j-i)) * (a i + a j))
      = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, a i * a j +
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, D * (a i * ((1/2)^(i-j) * (1/2)^(j-i))) +
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, D * (a j * ((1/2)^(j-i) * (1/2)^(i-j))) := by
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      ring
    have e1 : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, a i * a j = s n ^ 2 := by
      simp only [hs, sq, Finset.sum_mul_sum]
    have e2 : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, D * (a i * (((1:ℝ)/2)^(i-j) * (1/2)^(j-i))) ≤ D * (s n * 4) := by
      simp only [hs, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_le_sum; intro i _
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (lh_geo3 i n) (ha0 i)) (by linarith)
    rw [Finset.sum_comm (f := fun i j => D * (a j * ((1/2)^(j-i) * (1/2)^(i-j))))] at e0
    rw [e0, e1]
    linarith
  have hdev : ∀ (M : ℝ) n, 0 < s n → 2 * M ≤ s n → μ.real {ω | X n ω ≤ M} ≤ 32 * D / s n := by
    intro M n hs0 hM
    have hee : (fun ω => (X n ω - s n)^2) = fun ω => X n ω ^ 2 - 2 * s n * X n ω + s n ^ 2 := by
      funext ω; ring
    have hi1 : MeasureTheory.Integrable (fun ω => 2 * s n * X n ω) μ := (hXint n).const_mul _
    have hi2 : MeasureTheory.Integrable (fun ω => X n ω ^ 2 - 2 * s n * X n ω) μ := (hX2int n).sub hi1
    have hi : MeasureTheory.Integrable (fun ω => (X n ω - s n)^2) μ := by
      rw [hee]
      exact hi2.add (MeasureTheory.integrable_const _)
    have hv : ∫ ω, (X n ω - s n)^2 ∂μ ≤ 8 * D * s n := by
      rw [hee, MeasureTheory.integral_add hi2 (MeasureTheory.integrable_const _),
        MeasureTheory.integral_sub (hX2int n) hi1, MeasureTheory.integral_const_mul, hmean]
      have := hX2 n
      simp
      nlinarith
    have hm := MeasureTheory.mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := fun ω => (X n ω - s n)^2)
      (Filter.Eventually.of_forall (fun ω => sq_nonneg _)) hi (s n ^ 2 / 4)
    have hsub : μ.real {ω | X n ω ≤ M} ≤ μ.real {ω | s n ^ 2 / 4 ≤ (X n ω - s n)^2} := by
      refine MeasureTheory.measureReal_mono ?_ (MeasureTheory.measure_ne_top _ _)
      intro ω hω
      have hω' : X n ω ≤ M := hω
      show s n ^ 2 / 4 ≤ (X n ω - s n)^2
      nlinarith
    rw [le_div_iff₀ hs0]
    have h5 : s n ^ 2 / 4 * μ.real {ω | X n ω ≤ M} ≤ 8 * D * s n :=
      (mul_le_mul_of_nonneg_left hsub (by positivity)).trans (hm.trans hv)
    have h6 : s n * (μ.real {ω | X n ω ≤ M} * s n) ≤ s n * (32 * D) := by nlinarith
    exact le_of_mul_le_mul_left h6 hs0
  have hnull : ∀ M : ℕ, μ {ω | ∀ n, X n ω ≤ M} = 0 := by
    intro M
    rw [← MeasureTheory.measureReal_eq_zero_iff]
    apply le_antisymm _ MeasureTheory.measureReal_nonneg
    have hlim : Filter.Tendsto (fun n => 32 * D / s n) Filter.atTop (nhds 0) :=
      Filter.Tendsto.div_atTop tendsto_const_nhds hsT
    apply ge_of_tendsto hlim
    filter_upwards [hsT.eventually_ge_atTop (2 * M + 1)] with n hn
    have : (0:ℝ) ≤ M := Nat.cast_nonneg M
    refine (MeasureTheory.measureReal_mono ?_ (MeasureTheory.measure_ne_top _ _)).trans (hdev M n (by linarith) (by linarith))
    intro ω hω; exact hω n
  have : ∀ᵐ ω ∂μ, ∀ M : ℕ, ¬ ∀ n, X n ω ≤ M := by
    rw [MeasureTheory.ae_all_iff]; intro M
    rw [MeasureTheory.ae_iff]; simpa using hnull M
  filter_upwards [this] with ω hω N
  by_contra hcon
  push Not at hcon
  apply hω N
  intro n
  have h1 : X n ω ≤ ∑ i ∈ Finset.range n, if i < N then (1:ℝ) else 0 := by
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i < N
    · by_cases h2 : ω ∈ A i <;> simp [hi, h2]
    · have := hcon i (by omega)
      simp [hi, this]
  refine h1.trans ?_
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  have : ((Finset.range n).filter (fun i => i < N)) ⊆ Finset.range N := by
    intro i hi; simp at hi ⊢; exact hi.2
  have := Finset.card_le_card this
  rw [Finset.card_range] at this
  exact_mod_cast this

/-- level-h success event, start at suffix c, date set shifted into K -/
def lhE (K : ℕ → ℕ) (h c : ℕ) : Set Draw :=
  {ω | ∃ m, lhOk h c ω m ∧ 1 ≤ lhC h c ω m ∧ K m ≤ lhC h c ω m}

theorem lhC_meas (h c n : ℕ) : Measurable (fun ω => lhC h c ω n) := by
  unfold lhC
  simp only [Finset.card_filter]
  apply Finset.measurable_sum
  intro j _
  exact Measurable.ite (measurableSet_eq_fun (lhS_meas c j) measurable_const) measurable_const measurable_const

theorem lhOk_meas (h c n : ℕ) : MeasurableSet {ω | lhOk h c ω n} := by
  have : {ω | lhOk h c ω n} = ⋂ j, ⋂ (_ : 1 ≤ j), ⋂ (_ : j ≤ n), {ω | lhS c ω j ≤ h} := by
    ext ω; simp [lhOk]
  rw [this]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    measurableSet_le (lhS_meas c j) measurable_const

theorem lhE_meas (K : ℕ → ℕ) (h c : ℕ) : MeasurableSet (lhE K h c) := by
  have : lhE K h c = ⋃ m, ({ω | lhOk h c ω m} ∩ ({ω | 1 ≤ lhC h c ω m} ∩ {ω | K m ≤ lhC h c ω m})) := by
    ext ω; simp [lhE]
  rw [this]
  exact MeasurableSet.iUnion fun m => (lhOk_meas h c m).inter
    ((measurableSet_le measurable_const (lhC_meas h c m)).inter
      (measurableSet_le measurable_const (lhC_meas h c m)))

theorem lhS_le (c : ℕ) (ω : Draw) (n : ℕ) : lhS c ω n ≤ c + n := by
  induction n with
  | zero => simp [lhS]
  | succ n ih => simp only [lhS]; split_ifs <;> omega

/-- the longest run is unbounded a.s. -/
theorem lh_allheads (n : ℕ) :
    MeasurableSet {ω : Draw | ∀ i < n, lhHd ω i} ∧ lhDep n {ω : Draw | ∀ i < n, lhHd ω i} ∧
    drawLaw {ω : Draw | ∀ i < n, lhHd ω i} = (1 / 2) ^ n := by
  have hm : ∀ n, MeasurableSet {ω : Draw | ∀ i < n, lhHd ω i} := by
    intro n
    have : {ω : Draw | ∀ i < n, lhHd ω i} = ⋂ i, ⋂ (_ : i < n), {ω | lhHd ω i} := by
      ext ω; simp
    rw [this]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => lh_hd_meas i
  have hd : ∀ n, lhDep n {ω : Draw | ∀ i < n, lhHd ω i} := by
    intro n ω ω' h
    show (∀ i < n, lhHd ω i) ↔ (∀ i < n, lhHd ω' i)
    refine forall_congr' fun i => forall_congr' fun hi => ?_
    unfold lhHd
    rw [h i hi]
  refine ⟨hm n, hd n, ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have : {ω : Draw | ∀ i < n + 1, lhHd ω i} =
        {ω : Draw | ∀ i < n, lhHd ω i} ∩ lhSh n ⁻¹' {ω | lhHd ω 0} := by
      ext ω
      show (∀ i < n + 1, lhHd ω i) ↔ ((∀ i < n, lhHd ω i) ∧ lhHd (lhSh n ω) 0)
      have e : lhHd (lhSh n ω) 0 ↔ lhHd ω n := by simp [lhHd, lhSh]
      rw [e]
      constructor
      · intro h; exact ⟨fun i hi => h i (by omega), h n (by omega)⟩
      · rintro ⟨h1, h2⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
        · exact h1 i h
        · rw [h]; exact h2
    rw [this, lh_markov n _ _ (hm n) (lh_hd_meas 0) (hd n), ih, lh_hd_prob, pow_succ]

theorem lhS_heads (c : ℕ) (ω : Draw) (n : ℕ) (h : ∀ i < n, lhHd ω i) : lhS c ω n = c + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [lhS, h n (by omega), if_true, ih (fun i hi => h i (by omega))]
    omega

/-- no all-heads block among the first m disjoint blocks of length L -/
theorem lh_blocks (L m : ℕ) :
    drawLaw {ω : Draw | ∀ j < m, ¬ ∀ i < L, lhHd (lhSh (j * L) ω) i} = (1 - (1 / 2) ^ L) ^ m := by
  have hB : MeasurableSet {ω : Draw | ¬ ∀ i < L, lhHd ω i} := (lh_allheads L).1.compl
  have hBp : drawLaw {ω : Draw | ¬ ∀ i < L, lhHd ω i} = 1 - (1 / 2) ^ L := by
    have := MeasureTheory.prob_compl_eq_one_sub (μ := drawLaw) (lh_allheads L).1
    rw [(lh_allheads L).2.2] at this
    exact this
  have hm : ∀ m, MeasurableSet {ω : Draw | ∀ j < m, ¬ ∀ i < L, lhHd (lhSh (j * L) ω) i} := by
    intro m
    have : {ω : Draw | ∀ j < m, ¬ ∀ i < L, lhHd (lhSh (j * L) ω) i} =
        ⋂ j, ⋂ (_ : j < m), lhSh (j * L) ⁻¹' {ω : Draw | ¬ ∀ i < L, lhHd ω i} := by
      ext ω; simp
    rw [this]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => lh_sh_meas _ hB
  induction m with
  | zero => simp
  | succ m ih =>
    have hd : lhDep (m * L) {ω : Draw | ∀ j < m, ¬ ∀ i < L, lhHd (lhSh (j * L) ω) i} := by
      intro ω ω' h
      show (∀ j < m, ¬ ∀ i < L, lhHd (lhSh (j * L) ω) i) ↔ (∀ j < m, ¬ ∀ i < L, lhHd (lhSh (j * L) ω') i)
      refine forall_congr' fun j => forall_congr' fun hj => not_congr (forall_congr' fun i => forall_congr' fun hi => ?_)
      unfold lhHd lhSh
      rw [h]
      have : (j + 1) * L ≤ m * L := Nat.mul_le_mul_right L hj
      nlinarith
    have : {ω : Draw | ∀ j < m + 1, ¬ ∀ i < L, lhHd (lhSh (j * L) ω) i} =
        {ω : Draw | ∀ j < m, ¬ ∀ i < L, lhHd (lhSh (j * L) ω) i} ∩
          lhSh (m * L) ⁻¹' {ω : Draw | ¬ ∀ i < L, lhHd ω i} := by
      ext ω
      show (∀ j < m + 1, ¬ ∀ i < L, lhHd (lhSh (j * L) ω) i) ↔
        ((∀ j < m, ¬ ∀ i < L, lhHd (lhSh (j * L) ω) i) ∧ ¬ ∀ i < L, lhHd (lhSh (m * L) ω) i)
      constructor
      · intro h; exact ⟨fun i hi => h i (by omega), h m (by omega)⟩
      · rintro ⟨h1, h2⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
        · exact h1 i h
        · rw [h]; exact h2
    rw [this, lh_markov _ _ _ (hm m) hB hd, ih, hBp, pow_succ]

/-- the longest run is unbounded a.s. -/
theorem lh_unbdd : ∀ᵐ ω ∂drawLaw, ∀ h, ∃ n, h < lhS 0 ω n := by
  rw [MeasureTheory.ae_all_iff]
  intro h
  rw [MeasureTheory.ae_iff]
  have hsub : ∀ m, drawLaw {ω | ¬ ∃ n, h < lhS 0 ω n} ≤ (1 - (1 / 2) ^ (h + 1)) ^ m := by
    intro m
    rw [← lh_blocks]
    apply MeasureTheory.measure_mono
    intro ω hω j _ hall
    apply hω
    refine ⟨j * (h + 1) + (h + 1), ?_⟩
    rw [lhS_add, lhS_heads _ _ _ hall]
    omega
  have hlt : (1 - (1 / 2) ^ (h + 1) : ENNReal) < 1 := by
    apply ENNReal.sub_lt_self (by simp) (by simp)
    exact pow_ne_zero _ (by simp)
  exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt) hsub) bot_le

theorem lhDep_inter {n : ℕ} {A B : Set Draw} (hA : lhDep n A) (hB : lhDep n B) : lhDep n (A ∩ B) := by
  intro ω ω' h
  exact and_congr (hA ω ω' h) (hB ω ω' h)

theorem lh_markovR (n : ℕ) (A B : Set Draw) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hd : lhDep n A) :
    drawLaw.real (A ∩ lhSh n ⁻¹' B) = drawLaw.real A * drawLaw.real B := by
  simp only [MeasureTheory.measureReal_def, lh_markov n A B hA hB hd, ENNReal.toReal_mul]

/-- stopping time decomposition -/
theorem lh_decomp (H B : ℕ → Set Draw) (E : Set Draw) (hH : ∀ t, MeasurableSet (H t))
    (hB : ∀ t, MeasurableSet (B t)) (hd : ∀ t, lhDep t (H t))
    (hdis : ∀ s t, s ≠ t → Disjoint (H s) (H t))
    (hE : E = ⋃ t, (H t ∩ lhSh t ⁻¹' (B t))) :
    HasSum (fun t => drawLaw.real (H t) * drawLaw.real (B t)) (drawLaw.real E) := by
  have h1 : drawLaw E = ∑' t, drawLaw (H t ∩ lhSh t ⁻¹' (B t)) := by
    rw [hE]
    apply MeasureTheory.measure_iUnion
    · intro s t hst
      exact (hdis s t hst).mono Set.inter_subset_left Set.inter_subset_left
    · intro t; exact (hH t).inter (lh_sh_meas t (hB t))
  have h2 : ∑' t, drawLaw (H t ∩ lhSh t ⁻¹' (B t)) ≠ ⊤ := by
    rw [← h1]; exact MeasureTheory.measure_ne_top _ _
  have h3 := (ENNReal.summable_toReal h2).hasSum
  rw [← ENNReal.tsum_toReal_eq (fun t => MeasureTheory.measure_ne_top _ _), ← h1] at h3
  have h4 : (fun t => drawLaw.real (H t) * drawLaw.real (B t)) =
      fun t => (drawLaw (H t ∩ lhSh t ⁻¹' (B t))).toReal := by
    funext t
    rw [← lh_markovR t _ _ (hH t) (hB t) (hd t)]; rfl
  rw [h4]; exact h3

/-- first hit of level l at time t, fresh start -/
def lhHit (l t : ℕ) : Set Draw := {ω | lhS 0 ω t = l ∧ ∀ j < t, lhS 0 ω j < l}
/-- no hit of level l up to t -/
def lhNo (l t : ℕ) : Set Draw := {ω | ∀ j ≤ t, lhS 0 ω j < l}

theorem lhHit_meas (l t : ℕ) : MeasurableSet (lhHit l t) := by
  have : lhHit l t = {ω | lhS 0 ω t = l} ∩ ⋂ j, ⋂ (_ : j < t), {ω | lhS 0 ω j < l} := by
    ext ω; simp [lhHit]
  rw [this]
  exact (measurableSet_eq_fun (lhS_meas 0 t) measurable_const).inter
    (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => measurableSet_lt (lhS_meas 0 j) measurable_const)

theorem lhNo_meas (l t : ℕ) : MeasurableSet (lhNo l t) := by
  have : lhNo l t = ⋂ j, ⋂ (_ : j ≤ t), {ω | lhS 0 ω j < l} := by
    ext ω; simp [lhNo]
  rw [this]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => measurableSet_lt (lhS_meas 0 j) measurable_const

theorem lhHit_dep (l t : ℕ) : lhDep t (lhHit l t) := by
  intro ω ω' h
  show (_ ∧ _) ↔ (_ ∧ _)
  rw [lhS_congr 0 ω ω' t h]
  refine and_congr Iff.rfl (forall_congr' fun j => forall_congr' fun hj => ?_)
  rw [lhS_congr 0 ω ω' j (fun i hi => h i (by omega))]

theorem lhNo_dep (l t : ℕ) : lhDep t (lhNo l t) := by
  intro ω ω' h
  refine (forall_congr' fun j => forall_congr' fun hj => ?_)
  rw [lhS_congr 0 ω ω' j (fun i hi => h i (by omega))]

theorem lhHit_disj (l s t : ℕ) (h : s ≠ t) : Disjoint (lhHit l s) (lhHit l t) := by
  rw [Set.disjoint_left]
  rintro ω ⟨h1, h2⟩ ⟨h3, h4⟩
  rcases lt_or_gt_of_ne h with h | h
  · have := h4 s h; omega
  · have := h2 t h; omega

theorem lhS_back (ω : Draw) (l : ℕ) : ∀ t, lhS 0 ω t = l →
    l ≤ t ∧ lhS 0 ω (t - l) = 0 ∧ ∀ i < l, lhHd (lhSh (t - l) ω) i := by
  induction l with
  | zero => intro t h; exact ⟨by omega, by simpa using h, by intro i hi; omega⟩
  | succ l ih =>
    intro t h
    cases t with
    | zero => simp [lhS] at h
    | succ t =>
      simp only [lhS] at h
      split_ifs at h with hh
      obtain ⟨h1, h2, h3⟩ := ih t (by omega)
      have e : t + 1 - (l + 1) = t - l := by omega
      rw [e]
      refine ⟨by omega, h2, ?_⟩
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · exact h3 i h
      · subst h
        have e2 : i + (t - i) = t := by omega
        simpa [lhHd, lhSh, e2] using hh

noncomputable def lhf (l t : ℕ) : ℝ := drawLaw.real (lhHit l t)
noncomputable def lhu (l t : ℕ) : ℝ := drawLaw.real (lhNo l t)

theorem lhf_nonneg (l t : ℕ) : 0 ≤ lhf l t := MeasureTheory.measureReal_nonneg
theorem lhu_nonneg (l t : ℕ) : 0 ≤ lhu l t := MeasureTheory.measureReal_nonneg
theorem lhu_le_one (l t : ℕ) : lhu l t ≤ 1 := MeasureTheory.measureReal_le_one

theorem lhf_lt (l t : ℕ) (h : t < l) : lhf l t = 0 := by
  have : lhHit l t = ∅ := by
    ext ω
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, _⟩
    have := lhS_le 0 ω t
    omega
  simp [lhf, this]

theorem lhu_lt (l t : ℕ) (h : t < l) : lhu l t = 1 := by
  have : lhNo l t = Set.univ := by
    ext ω
    simp only [Set.mem_univ, iff_true]
    intro j hj
    have := lhS_le 0 ω j
    omega
  simp [lhu, this]

theorem lhu_succ (l t : ℕ) : lhu l (t + 1) = lhu l t - lhf l (t + 1) := by
  have h1 : lhNo l t = lhNo l (t + 1) ∪ lhHit l (t + 1) := by
    ext ω
    constructor
    · intro h
      by_cases h2 : lhS 0 ω (t + 1) < l
      · left
        intro j hj
        rcases Nat.le_succ_iff_eq_or_le.mp hj with h3 | h3
        · rw [h3]; exact h2
        · exact h j h3
      · right
        refine ⟨?_, fun j hj => h j (by omega)⟩
        have h3 := h t le_rfl
        have : lhS 0 ω (t + 1) ≤ lhS 0 ω t + 1 := by
          simp only [lhS]; split_ifs <;> omega
        omega
    · rintro (h | h)
      · exact fun j hj => h j (by omega)
      · exact fun j hj => h.2 j (by omega)
  have h2 : Disjoint (lhNo l (t + 1)) (lhHit l (t + 1)) := by
    rw [Set.disjoint_left]
    intro ω h3 h4
    have := h3 (t + 1) le_rfl
    have := h4.1
    omega
  unfold lhu lhf
  rw [h1, MeasureTheory.measureReal_union h2 (lhHit_meas _ _)]
  ring

theorem lhf_self (l : ℕ) (hl : 1 ≤ l) : lhf l l = (1 / 2) ^ l := by
  have : lhHit l l = {ω : Draw | ∀ i < l, lhHd ω i} := by
    ext ω
    constructor
    · rintro ⟨h1, _⟩
      have := (lhS_back ω l l h1).2.2
      simpa [lhSh, lhHd] using this
    · intro h
      have h' : ∀ i < l, lhHd ω i := h
      refine ⟨by simpa using lhS_heads 0 ω l h', ?_⟩
      intro j hj
      have := lhS_le 0 ω j
      omega
  unfold lhf
  rw [this, MeasureTheory.measureReal_def, (lh_allheads l).2.2]
  simp

theorem lhf_far (l m : ℕ) (hl : 1 ≤ l) : lhf l (l + 1 + m) = (1 / 2) ^ (l + 1) * lhu l m := by
  let T : Set Draw := {ω | ¬ lhHd ω 0}
  let B : Set Draw := T ∩ lhSh 1 ⁻¹' {ω | ∀ i < l, lhHd ω i}
  have hT : MeasurableSet T := (lh_hd_meas 0).compl
  have hTd : lhDep 1 T := by
    intro ω ω' h
    show ¬ _ ↔ ¬ _
    unfold lhHd; rw [h 0 (by omega)]
  have hBm : MeasurableSet B := hT.inter (lh_sh_meas 1 (lh_allheads l).1)
  have hBp : drawLaw.real B = (1 / 2) ^ (l + 1) := by
    show drawLaw.real (T ∩ _) = _
    rw [lh_markovR 1 _ _ hT (lh_allheads l).1 hTd]
    rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def, (lh_allheads l).2.2]
    have : drawLaw T = 1 / 2 := lh_tl_prob
    rw [this]
    simp [pow_succ, mul_comm]
  have hset : lhHit l (l + 1 + m) = lhNo l m ∩ lhSh m ⁻¹' B := by
    ext ω
    have hB : ω ∈ lhSh m ⁻¹' B ↔ (¬ lhHd ω m ∧ ∀ i < l, lhHd (lhSh (m + 1) ω) i) := by
      show (¬ lhHd (lhSh m ω) 0 ∧ ∀ i < l, lhHd (lhSh 1 (lhSh m ω)) i) ↔ _
      have e1 : lhHd (lhSh m ω) 0 = lhHd ω m := by simp [lhHd, lhSh]
      have e2 : lhSh 1 (lhSh m ω) = lhSh (m + 1) ω := by
        funext i; simp only [lhSh]; congr 1; omega
      rw [e1, e2]
    rw [Set.mem_inter_iff, hB]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨_, h4, h5⟩ := lhS_back ω l _ h1
      have e : l + 1 + m - l = m + 1 := by omega
      rw [e] at h4 h5
      refine ⟨fun j hj => h2 j (by omega), ?_, h5⟩
      intro hh
      simp [lhS, hh] at h4
    · rintro ⟨h1, h2, h3⟩
      have h0 : lhS 0 ω (m + 1) = 0 := by simp [lhS, h2]
      have hx : ∀ i ≤ l, lhS 0 ω (m + 1 + i) = i := by
        intro i hi
        rw [lhS_add, h0, lhS_heads 0 _ i (fun a ha => h3 a (by omega))]
        omega
      refine ⟨?_, ?_⟩
      · have := hx l le_rfl
        rwa [show l + 1 + m = m + 1 + l by omega]
      · intro j hj
        by_cases hjm : j ≤ m
        · exact h1 j hjm
        · have := hx (j - (m + 1)) (by omega)
          rw [show m + 1 + (j - (m + 1)) = j by omega] at this
          omega
  unfold lhf lhu
  rw [hset, lh_markovR m _ _ (lhNo_meas l m) hBm (lhNo_dep l m), hBp, mul_comm]

theorem lh_nat_pow (l : ℕ) (hl : 1 ≤ l) : (l : ℝ) * (1 / 2) ^ l ≤ 1 / 2 := by
  induction l, hl using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have h2 : (0:ℝ) < (1/2)^n := by positivity
    rw [pow_succ]; push_cast
    nlinarith

theorem lh_bern (l : ℕ) (hl : 1 ≤ l) : (1:ℝ) / 2 ≤ (1 - (1 / 2) ^ l) ^ l := by
  have h1 : ((1:ℝ)/2)^l ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have := one_add_mul_le_pow (a := -((1:ℝ)/2)^l) (by linarith) l
  have h2 := lh_nat_pow l hl
  rw [← sub_eq_add_neg] at this
  nlinarith

theorem lhu_ratio (l : ℕ) (hl : 1 ≤ l) (t : ℕ) : (1 - (1 / 2) ^ l) * lhu l t ≤ lhu l (t + 1) := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    have hx1 : ((1:ℝ)/2)^l ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hx0 : (0:ℝ) < (1/2)^l := by positivity
    have hu := lhu_nonneg l t
    rw [lhu_succ]
    suffices h : lhf l (t + 1) ≤ (1/2)^l * lhu l t by linarith
    rcases lt_trichotomy (t + 1) l with h | h | h
    · rw [lhf_lt _ _ h]; positivity
    · rw [h, lhf_self l hl, lhu_lt l t (by omega), mul_one]
    · obtain ⟨m, hm⟩ : ∃ m, t = m + l := ⟨t - l, by omega⟩
      have e : t + 1 = l + 1 + m := by omega
      rw [e, lhf_far l m hl]
      have key : ∀ i ≤ l, (1 - (1/2)^l)^i * lhu l m ≤ lhu l (m + i) := by
        intro i
        induction i with
        | zero => intro _; simp
        | succ i ih2 =>
          intro hi
          have h1 := ih2 (by omega)
          have h2 := ih (m + i) (by omega)
          have h3 : (1 - (1/2)^l) * ((1 - (1/2)^l)^i * lhu l m) ≤ (1 - (1/2)^l) * lhu l (m + i) :=
            mul_le_mul_of_nonneg_left h1 (by linarith)
          rw [pow_succ, ← add_assoc]
          calc _ = (1 - (1/2)^l) * ((1 - (1/2)^l)^i * lhu l m) := by ring
            _ ≤ _ := h3.trans h2
      have h1 := key l le_rfl
      have h2 := lh_bern l hl
      have h3 := lhu_nonneg l m
      rw [hm, pow_succ]
      have h4 : 1/2 * lhu l m ≤ lhu l (m + l) := (mul_le_mul_of_nonneg_right h2 h3).trans h1
      calc _ = (1/2)^l * (1/2 * lhu l m) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h4 hx0.le

theorem lhu_ratio' (l : ℕ) (hl : 1 ≤ l) (t s : ℕ) : (1 - (1 / 2) ^ l) ^ s * lhu l t ≤ lhu l (t + s) := by
  have hx1 : ((1:ℝ)/2)^l ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  induction s with
  | zero => simp
  | succ s ih =>
    have h2 := lhu_ratio l hl (t + s)
    have h3 := mul_le_mul_of_nonneg_left ih (show (0:ℝ) ≤ 1 - (1/2)^l by linarith)
    rw [pow_succ, ← add_assoc]
    calc _ = (1 - (1/2)^l) * ((1 - (1/2)^l)^s * lhu l t) := by ring
      _ ≤ _ := h3.trans h2

theorem lhu_anti (l t s : ℕ) : lhu l (t + s) ≤ lhu l t := by
  apply MeasureTheory.measureReal_mono _ (MeasureTheory.measure_ne_top _ _)
  intro ω h j hj
  exact h j (by omega)

/-- upper exponential bound -/
theorem lhu_upper (l : ℕ) (hl : 1 ≤ l) (t : ℕ) :
    lhu l t * (1 - (1 / 2) ^ (l + 1)) ^ l ≤ (1 - (1 / 2) ^ (l + 1)) ^ t := by
  have hx1 : ((1:ℝ)/2)^(l+1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hx0 : (0:ℝ) < (1/2)^(l+1) := by positivity
  set x := 1 - ((1:ℝ)/2)^(l+1) with hx
  have hxn : 0 ≤ x := by linarith
  have hxo : x ≤ 1 := by linarith
  induction t with
  | zero =>
    have h1 := lhu_le_one l 0
    have h2 := lhu_nonneg l 0
    have h3 : x ^ l ≤ 1 := pow_le_one₀ hxn hxo
    have h4 : 0 ≤ x ^ l := by positivity
    rw [pow_zero]; nlinarith
  | succ t ih =>
    have h0 : 0 ≤ x ^ l := by positivity
    by_cases h : t + 1 < l
    · rw [lhu_lt l _ h, one_mul]
      exact pow_le_pow_of_le_one hxn hxo h.le
    · have hf : (1/2)^(l+1) * lhu l t ≤ lhf l (t + 1) := by
        rcases Nat.eq_or_lt_of_le (not_lt.mp h) with h2 | h2
        · rw [← h2, lhf_self l hl, pow_succ]
          have := lhu_le_one l t
          have h5 : (0:ℝ) < (1/2)^l := by positivity
          nlinarith
        · obtain ⟨m, hm⟩ : ∃ m, t = m + l := ⟨t - l, by omega⟩
          have e : t + 1 = l + 1 + m := by omega
          rw [e, lhf_far l m hl, hm]
          exact mul_le_mul_of_nonneg_left (lhu_anti l m l) hx0.le
      rw [lhu_succ, pow_succ]
      calc _ ≤ (x * lhu l t) * x ^ l := by
            apply mul_le_mul_of_nonneg_right _ h0
            rw [hx]; linarith
        _ = (lhu l t * x ^ l) * x := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right ih hxn

theorem lhf_upper (l : ℕ) (hl : 1 ≤ l) (t : ℕ) :
    lhf l t ≤ 4 * (1 / 2) ^ (l + 1) * (1 - (1 / 2) ^ (l + 1)) ^ t := by
  have hx1 : ((1:ℝ)/2)^(l+1) ≤ 1/2 := by
    rw [pow_succ]; have : ((1:ℝ)/2)^l ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hx0 : (0:ℝ) < (1/2)^(l+1) := by positivity
  have hb := lh_bern (l + 1) (by omega)
  have hU := lhu_upper l hl
  set w := ((1:ℝ)/2)^(l+1) with hw
  have hxn : 0 < 1 - w := by linarith
  rcases lt_trichotomy t l with h | h | h
  · rw [lhf_lt _ _ h]; positivity
  · rw [h, lhf_self l hl]
    have e : ((1:ℝ)/2)^l = 2 * w := by rw [hw, pow_succ]; ring
    rw [e]
    have h2 : (1 - w)^(l+1) ≤ (1 - w)^l := pow_le_pow_of_le_one hxn.le (by linarith) (by omega)
    nlinarith
  · obtain ⟨m, hm⟩ : ∃ m, t = l + 1 + m := ⟨t - l - 1, by omega⟩
    rw [hm, lhf_far l m hl]
    have h1 := hU m
    have h2 := lhu_nonneg l m
    have h3 : (1 - w)^(l+1) ≤ (1 - w)^l := pow_le_pow_of_le_one hxn.le (by linarith) (by omega)
    have h4 : lhu l m ≤ 2 * (1 - w)^m := by nlinarith
    have h5 : 0 < (1 - w)^m := by positivity
    rw [pow_add (1 - w)]
    have h6 : lhu l m ≤ 4 * ((1 - w)^(l+1) * (1 - w)^m) := by nlinarith
    calc _ ≤ w * (4 * ((1 - w)^(l+1) * (1 - w)^m)) := mul_le_mul_of_nonneg_left h6 hx0.le
      _ = _ := by ring

theorem lhC_succ (h c : ℕ) (ω : Draw) (n : ℕ) :
    lhC h c ω (n + 1) = lhC h c ω n + if lhS c ω (n + 1) = h then 1 else 0 := by
  unfold lhC
  rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.filter_insert]
  split_ifs with h1
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

theorem lhC_zero (h c : ℕ) (ω : Draw) : lhC h c ω 0 = 0 := by simp [lhC]

theorem lhC_add (h c : ℕ) (ω : Draw) (n m : ℕ) :
    lhC h c ω (n + m) = lhC h c ω n + lhC h (lhS c ω n) (lhSh n ω) m := by
  induction m with
  | zero => simp [lhC_zero]
  | succ m ih => rw [← add_assoc, lhC_succ, lhC_succ, ih, add_assoc n m 1, lhS_add, add_assoc]

theorem lhOk_add (h c : ℕ) (ω : Draw) (n m : ℕ) :
    lhOk h c ω (n + m) ↔ lhOk h c ω n ∧ lhOk h (lhS c ω n) (lhSh n ω) m := by
  constructor
  · intro H
    refine ⟨fun j h1 h2 => H j h1 (by omega), fun j h1 h2 => ?_⟩
    rw [← lhS_add]; exact H _ (by omega) (by omega)
  · rintro ⟨H1, H2⟩ j h1 h2
    by_cases hj : j ≤ n
    · exact H1 j h1 hj
    · have := H2 (j - n) (by omega) (by omega)
      rwa [← lhS_add, show n + (j - n) = j by omega] at this

theorem lhC_eq_zero (h c : ℕ) (ω : Draw) (n : ℕ) (H : ∀ j, 1 ≤ j → j ≤ n → lhS c ω j ≠ h) :
    lhC h c ω n = 0 := by
  unfold lhC
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j hj
  rw [Finset.mem_Icc] at hj
  exact H j hj.1 hj.2

/-- first hitting time exists -/
theorem lh_first (l : ℕ) (hl : 1 ≤ l) (ω : Draw) (j : ℕ) (hj : l ≤ lhS 0 ω j) :
    ∃ t, 1 ≤ t ∧ t ≤ j ∧ ω ∈ lhHit l t := by
  have hex : ∃ t, l ≤ lhS 0 ω t := ⟨j, hj⟩
  have h1 := Nat.find_spec hex
  have h2 : ∀ i < Nat.find hex, lhS 0 ω i < l := fun i hi => not_le.mp (Nat.find_min hex hi)
  have h3 := Nat.find_min' hex hj
  generalize Nat.find hex = t at h1 h2 h3
  cases t with
  | zero => simp [lhS] at h1; omega
  | succ t =>
    refine ⟨t + 1, by omega, h3, ?_, h2⟩
    have := h2 t (by omega)
    have : lhS 0 ω (t + 1) ≤ lhS 0 ω t + 1 := by simp only [lhS]; split_ifs <;> omega
    omega

def lhQ (K : ℕ → ℕ) (l t : ℕ) : Set Draw := {ω | ∃ m, lhOk l l ω m ∧ K (t + m) ≤ 1 + lhC l l ω m}

theorem lhQ_meas (K : ℕ → ℕ) (l t : ℕ) : MeasurableSet (lhQ K l t) := by
  have : lhQ K l t = ⋃ m, ({ω | lhOk l l ω m} ∩ {ω | K (t + m) ≤ 1 + lhC l l ω m}) := by
    ext ω; simp [lhQ]
  rw [this]
  exact MeasurableSet.iUnion fun m => (lhOk_meas l l m).inter
      (measurableSet_le measurable_const ((lhC_meas l l m).const_add 1))

theorem lhHit_C (l t : ℕ) (ht : 1 ≤ t) (ω : Draw) (h : ω ∈ lhHit l t) : lhC l 0 ω t = 1 := by
  obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  rw [lhC_succ, if_pos h.1, lhC_eq_zero]
  intro j _ hj
  have := h.2 j (by omega)
  omega

theorem lhE_hit (K : ℕ → ℕ) (l s : ℕ) (hl : 1 ≤ l) :
    lhE (fun m => K (s + m)) l 0 = ⋃ t, (lhHit l t ∩ lhSh t ⁻¹' (lhQ K l (s + t))) := by
  ext ω
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨m, h1, h2, h3⟩
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < lhC l 0 ω m by omega)
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj
    obtain ⟨t, ht1, ht2, ht⟩ := lh_first l hl ω j (by omega)
    obtain ⟨m', rfl⟩ : ∃ m', m = t + m' := ⟨m - t, by omega⟩
    rw [lhOk_add, ht.1] at h1
    refine ⟨t, ht, m', h1.2, ?_⟩
    simp only at h3
    rw [lhC_add, ht.1, lhHit_C l t ht1 ω ht] at h3
    rwa [add_assoc]
  · rintro ⟨t, ht, m', h1, h2⟩
    have ht1 : 1 ≤ t := by
      have := ht.1; have := lhS_le 0 ω t; omega
    have hC := lhC_add l 0 ω t m'
    rw [ht.1, lhHit_C l t ht1 ω ht] at hC
    refine ⟨t + m', ?_, by omega, ?_⟩
    · rw [lhOk_add, ht.1]
      refine ⟨fun j _ hj => ?_, h1⟩
      rcases Nat.eq_or_lt_of_le hj with h | h
      · rw [h, ht.1]
      · exact (ht.2 j h).le
    · simp only
      rw [hC, ← add_assoc]; exact h2

noncomputable def lhG (K : ℕ → ℕ) (l c s : ℕ) : ℝ := drawLaw.real (lhE (fun m => K (s + m)) l c)

theorem lhG_hasSum (K : ℕ → ℕ) (l s : ℕ) (hl : 1 ≤ l) :
    HasSum (fun t => lhf l t * drawLaw.real (lhQ K l (s + t))) (lhG K l 0 s) :=
  lh_decomp (lhHit l) (fun t => lhQ K l (s + t)) _ (lhHit_meas l) (fun t => lhQ_meas K l _)
    (lhHit_dep l) (lhHit_disj l) (lhE_hit K l s hl)

theorem lhG_shift (K : ℕ → ℕ) (l s : ℕ) (hl : 1 ≤ l) :
    lhG K l 0 s ≤ ((1 - (1 / 2) ^ l)⁻¹) ^ s * lhG K l 0 0 + (1 / 2) ^ (l + 1) := by
  have h1 := lhG_hasSum K l s hl
  have h0 := lhG_hasSum K l 0 hl
  have hx1 : ((1:ℝ)/2)^l ≤ 1/2 := by
    obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
    rw [pow_succ]; have : ((1:ℝ)/2)^m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hx0 : (0:ℝ) < (1/2)^l := by positivity
  have hratio : ∀ t s, lhu l t ≤ ((1 - (1 / 2) ^ l)⁻¹) ^ s * lhu l (t + s) := by
    intro t s
    have := lhu_ratio' l hl t s
    have hp : (0:ℝ) < (1 - (1/2)^l)^s := pow_pos (by linarith) s
    rw [inv_pow, inv_mul_eq_div, le_div_iff₀ hp, mul_comm]; exact this
  set r := (1 - ((1:ℝ) / 2) ^ l)⁻¹ with hr
  have hr1 : 1 ≤ r := (one_le_inv₀ (by linarith)).mpr (by linarith)
  have hrs : 1 ≤ r ^ s := one_le_pow₀ hr1
  have hf : ∀ t, lhf l t ≤ r ^ s * lhf l (s + t) + if t = l then (1/2)^(l+1) else 0 := by
    intro t
    have hn := lhf_nonneg l (s + t)
    rcases lt_trichotomy t l with h | h | h
    · rw [lhf_lt _ _ h, if_neg (by omega)]; positivity
    · rw [if_pos h, h]
      cases s with
      | zero =>
        have : (0:ℝ) < (1/2)^(l+1) := by positivity
        simp
      | succ s =>
        rw [show s + 1 + l = l + 1 + s by omega, lhf_far l s hl, lhf_self l hl]
        have h2 := hratio 0 s
        rw [lhu_lt l 0 (by omega), zero_add] at h2
        have h3 : 1 ≤ r ^ (s + 1) * lhu l s := by
          rw [pow_succ]
          nlinarith
        have h4 : (0:ℝ) < (1/2)^(l+1) := by positivity
        have e : ((1:ℝ)/2)^l = 2 * (1/2)^(l+1) := by rw [pow_succ]; ring
        rw [e]
        nlinarith
    · obtain ⟨m, rfl⟩ : ∃ m, t = l + 1 + m := ⟨t - l - 1, by omega⟩
      rw [if_neg (by omega), show s + (l + 1 + m) = l + 1 + (m + s) by omega, lhf_far l m hl,
        lhf_far l _ hl, add_zero]
      have h2 := hratio m s
      have h4 : (0:ℝ) < (1/2)^(l+1) := by positivity
      nlinarith
  have hq0 : ∀ t, 0 ≤ drawLaw.real (lhQ K l t) := fun t => MeasureTheory.measureReal_nonneg
  have hq1 : ∀ t, drawLaw.real (lhQ K l t) ≤ 1 := fun t => MeasureTheory.measureReal_le_one
  simp only [zero_add] at h0
  have hs2 : Summable (fun t => lhf l (s + t) * drawLaw.real (lhQ K l (s + t))) := by
    have := (summable_nat_add_iff s).mpr h0.summable
    simpa [add_comm] using this
  have hle2 : ∑' t, lhf l (s + t) * drawLaw.real (lhQ K l (s + t)) ≤ lhG K l 0 0 := by
    have := h0.summable.sum_add_tsum_nat_add s
    rw [h0.tsum_eq] at this
    have h5 : 0 ≤ ∑ i ∈ Finset.range s, lhf l i * drawLaw.real (lhQ K l i) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (lhf_nonneg l i) (hq0 i)
    simp only [add_comm _ s] at this
    linarith
  have h6 := (hs2.hasSum.mul_left (r ^ s)).add (hasSum_ite_eq l (((1:ℝ)/2)^(l+1)))
  have h7 := hasSum_le (fun t => ?_) h1 h6
  · refine h7.trans ?_
    have := mul_le_mul_of_nonneg_left hle2 (show 0 ≤ r ^ s by linarith)
    linarith
  · have a1 := mul_le_mul_of_nonneg_right (hf t) (hq0 (s + t))
    refine a1.trans ?_
    rw [add_mul]
    split_ifs with h
    · have h4 : (0:ℝ) < (1/2)^(l+1) := by positivity
      have := hq1 (s + t)
      nlinarith
    · simp [mul_assoc]

theorem lhG_step (K : ℕ → ℕ) (l c s : ℕ) (hc : c + 1 ≤ l) :
    lhG K l c s ≤ 1 / 2 * (if c + 1 = l then 1 else lhG K l (c + 1) (s + 1)) + 1 / 2 * lhG K l 0 (s + 1) := by
  let F : ℕ → Set Draw := fun c => lhE (fun m => K (s + 1 + m)) l c
  let T : Set Draw := {ω | lhHd ω 0}
  have hT : MeasurableSet T := lh_hd_meas 0
  have hTd : lhDep 1 T := by
    intro ω ω' h
    show lhHd _ _ ↔ lhHd _ _
    unfold lhHd; rw [h 0 (by omega)]
  have hTd' : lhDep 1 Tᶜ := fun ω ω' h => not_congr (hTd ω ω' h)
  have p1 : drawLaw.real T = 1 / 2 := by
    rw [MeasureTheory.measureReal_def, lh_hd_prob]; simp
  have p2 : drawLaw.real Tᶜ = 1 / 2 := by
    have : drawLaw Tᶜ = 1 / 2 := lh_tl_prob
    rw [MeasureTheory.measureReal_def, this]; simp
  have hF : ∀ c, MeasurableSet (F c) := fun c => lhE_meas _ l c
  have key : ∀ ω ∈ lhE (fun m => K (s + m)) l c, c + 1 = l ∧ ω ∈ T ∨
      ω ∈ T ∩ lhSh 1 ⁻¹' F (c + 1) ∨ ω ∈ Tᶜ ∩ lhSh 1 ⁻¹' F 0 := by
    rintro ω ⟨m, h1, h2, h3⟩
    cases m with
    | zero => rw [lhC_zero] at h2; omega
    | succ m =>
      rw [add_comm m 1] at h1 h2
      simp only [add_comm m 1] at h3
      rw [lhOk_add] at h1
      rw [lhC_add] at h2 h3
      by_cases hh : lhHd ω 0
      · have e : lhS c ω 1 = c + 1 := by simp [lhS, hh]
        by_cases hcl : c + 1 = l
        · left; exact ⟨hcl, hh⟩
        · right; left
          have e2 : lhC l c ω 1 = 0 := by
            rw [lhC_succ, e, if_neg hcl, lhC_zero]
          rw [e] at h1; rw [e, e2, zero_add] at h2 h3
          exact ⟨hh, m, h1.2, h2, by simpa only [add_assoc] using h3⟩
      · have e : lhS c ω 1 = 0 := by simp [lhS, hh]
        right; right
        have e2 : lhC l c ω 1 = 0 := by
          rw [lhC_succ, e, if_neg (by omega), lhC_zero]
        rw [e] at h1; rw [e, e2, zero_add] at h2 h3
        exact ⟨hh, m, h1.2, h2, by simpa only [add_assoc] using h3⟩
  have q1 := lh_markovR 1 T (F (c + 1)) hT (hF _) hTd
  have q2 := lh_markovR 1 Tᶜ (F 0) hT.compl (hF _) hTd'
  rw [p1] at q1; rw [p2] at q2
  by_cases hcl : c + 1 = l
  · rw [if_pos hcl]
    have hsub : lhE (fun m => K (s + m)) l c ⊆ T ∪ (Tᶜ ∩ lhSh 1 ⁻¹' F 0) := by
      intro ω hω
      rcases key ω hω with h | h | h
      · left; exact h.2
      · left; exact h.1
      · right; exact h
    have := (MeasureTheory.measureReal_mono hsub (MeasureTheory.measure_ne_top drawLaw _)).trans (MeasureTheory.measureReal_union_le _ _)
    rw [q2, p1] at this
    unfold lhG
    linarith
  · rw [if_neg hcl]
    have hsub : lhE (fun m => K (s + m)) l c ⊆ (T ∩ lhSh 1 ⁻¹' F (c + 1)) ∪ (Tᶜ ∩ lhSh 1 ⁻¹' F 0) := by
      intro ω hω
      rcases key ω hω with h | h | h
      · exact absurd h.1 hcl
      · left; exact h
      · right; exact h
    have := (MeasureTheory.measureReal_mono hsub (MeasureTheory.measure_ne_top drawLaw _)).trans (MeasureTheory.measureReal_union_le _ _)
    rw [q1, q2] at this
    unfold lhG
    linarith

theorem lhG_nonneg (K : ℕ → ℕ) (l c s : ℕ) : 0 ≤ lhG K l c s := MeasureTheory.measureReal_nonneg

theorem lhG_from (K : ℕ → ℕ) (l : ℕ) (hl : 2 ≤ l) (d : ℕ) : ∀ c s, c + (d + 1) = l →
    lhG K l c s ≤ (1 / 2) ^ (d + 1) + (1 / 2) ^ (l + 1) +
      (1 - 2 * (1 / 2) ^ l)⁻¹ * lhG K l 0 0 * ((1 - (1 / 2) ^ l)⁻¹) ^ s := by
  have hx1 : ((1:ℝ)/2)^l ≤ 1/4 := by
    obtain ⟨m, rfl⟩ : ∃ m, l = m + 2 := ⟨l - 2, by omega⟩
    rw [pow_add]; have : ((1:ℝ)/2)^m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hx0 : (0:ℝ) < (1/2)^l := by positivity
  have hG := lhG_shift K l
  have ha := lhG_nonneg K l 0 0
  set x := ((1:ℝ)/2)^l with hx
  have hRr : 1/2 * (1-x)⁻¹ * (1 - 2*x)⁻¹ + 1/2 * (1-x)⁻¹ = (1 - 2*x)⁻¹ := by
    have h1 : 1 - x ≠ 0 := by linarith
    have h2 : 1 - 2 * x ≠ 0 := by linarith
    field_simp; ring
  have hR1 : 1 ≤ (1 - 2*x)⁻¹ := (one_le_inv₀ (by linarith)).mpr (by linarith)
  have hr1 : 1 ≤ (1 - x)⁻¹ := (one_le_inv₀ (by linarith)).mpr (by linarith)
  set R := (1 - 2*x)⁻¹
  set r := (1 - x)⁻¹
  have hv : (0:ℝ) < (1/2)^(l+1) := by positivity
  induction d with
  | zero =>
    intro c s hc
    have h1 := lhG_step K l c s (by omega)
    rw [if_pos (by omega)] at h1
    have h2 := hG (s + 1) (by omega)
    have h3 : 0 ≤ lhG K l 0 0 * r ^ s := by positivity
    rw [pow_succ] at h2
    have h4 : 1/2 * r ≤ R := by nlinarith
    have h5 := mul_le_mul_of_nonneg_right h4 h3
    rw [zero_add, pow_one]
    nlinarith
  | succ d ih =>
    intro c s hc
    have h1 := lhG_step K l c s (by omega)
    rw [if_neg (by omega)] at h1
    have h2 := hG (s + 1) (by omega)
    have h3 := ih (c + 1) (s + 1) (by omega)
    rw [pow_succ] at h2 h3
    rw [pow_succ _ s] at h3
    have e : R * lhG K l 0 0 * r ^ s = 1/2 * (R * lhG K l 0 0 * (r ^ s * r)) + 1/2 * (r ^ s * r * lhG K l 0 0) := by
      conv_lhs => rw [← hRr]
      ring
    rw [e, pow_succ, pow_succ]
    linarith

def lhEb (K : ℕ → ℕ) (h s : ℕ) : Set Draw :=
  {ω | ∃ m, m < s ∧ lhOk h 0 ω m ∧ 1 ≤ lhC h 0 ω m ∧ K m ≤ lhC h 0 ω m}

theorem lhC_congr (h c : ℕ) (ω ω' : Draw) (n : ℕ) (H : ∀ i < n, ω i = ω' i) :
    lhC h c ω n = lhC h c ω' n := by
  unfold lhC
  congr 1
  apply Finset.filter_congr
  intro j hj
  rw [Finset.mem_Icc] at hj
  rw [lhS_congr c ω ω' j (fun i hi => H i (by omega))]

theorem lhOk_congr (h c : ℕ) (ω ω' : Draw) (n : ℕ) (H : ∀ i < n, ω i = ω' i) :
    lhOk h c ω n ↔ lhOk h c ω' n := by
  unfold lhOk
  refine forall_congr' fun j => forall_congr' fun _ => forall_congr' fun hj => ?_
  rw [lhS_congr c ω ω' j (fun i hi => H i (by omega))]

theorem lhEb_meas (K : ℕ → ℕ) (h s : ℕ) : MeasurableSet (lhEb K h s) := by
  have : lhEb K h s = ⋃ m, ⋃ (_ : m < s), ({ω | lhOk h 0 ω m} ∩ ({ω | 1 ≤ lhC h 0 ω m} ∩ {ω | K m ≤ lhC h 0 ω m})) := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
    rfl
  rw [this]
  exact MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ => (lhOk_meas h 0 m).inter
    ((measurableSet_le measurable_const (lhC_meas h 0 m)).inter
      (measurableSet_le measurable_const (lhC_meas h 0 m)))

theorem lhEb_dep (K : ℕ → ℕ) (h s : ℕ) : lhDep s (lhEb K h s) := by
  intro ω ω' H
  refine exists_congr fun m => and_congr_right fun hm => ?_
  rw [lhOk_congr h 0 ω ω' m (fun i hi => H i (by omega)), lhC_congr h 0 ω ω' m (fun i hi => H i (by omega))]

theorem lh_pair_set (K : ℕ → ℕ) (h l : ℕ) (hl : h + 1 < l) :
    lhE K h 0 ∩ lhE K l 0 = ⋃ t, ((lhEb K h t ∩ lhHit (h + 1) t) ∩
      lhSh t ⁻¹' (lhE (fun m => K (t + m)) l (h + 1))) := by
  ext ω
  rw [Set.mem_iUnion]
  have hC0 : ∀ t, ω ∈ lhHit (h + 1) t → lhC l 0 ω t = 0 := by
    intro t ht
    apply lhC_eq_zero
    intro j _ hj
    rcases Nat.eq_or_lt_of_le hj with h1 | h1
    · rw [h1, ht.1]; omega
    · have := ht.2 j h1; omega
  constructor
  · rintro ⟨⟨m, h1, h2, h3⟩, ⟨n, g1, g2, g3⟩⟩
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < lhC l 0 ω n by omega)
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj
    obtain ⟨t, ht1, ht2, ht⟩ := lh_first (h + 1) (by omega) ω j (by omega)
    obtain ⟨n', rfl⟩ : ∃ n', n = t + n' := ⟨n - t, by omega⟩
    refine ⟨t, ⟨⟨m, ?_, h1, h2, h3⟩, ht⟩, n', ?_, ?_, ?_⟩
    · by_contra hcon
      have := h1 t ht1 (by omega)
      have := ht.1
      omega
    · rw [lhOk_add, ht.1] at g1; exact g1.2
    · rw [lhC_add, hC0 t ht, ht.1, zero_add] at g2; exact g2
    · rw [lhC_add, hC0 t ht, ht.1, zero_add] at g3; exact g3
  · rintro ⟨t, ⟨⟨m, hm, h1, h2, h3⟩, ht⟩, n', g1, g2, g3⟩
    refine ⟨⟨m, h1, h2, h3⟩, t + n', ?_, ?_, ?_⟩
    · rw [lhOk_add, ht.1]
      refine ⟨fun j _ hj => ?_, g1⟩
      rcases Nat.eq_or_lt_of_le hj with h | h
      · rw [h, ht.1]; omega
      · have := ht.2 j h; omega
    · rw [lhC_add, hC0 t ht, ht.1, zero_add]; exact g2
    · rw [lhC_add, hC0 t ht, ht.1, zero_add]; exact g3

set_option maxHeartbeats 2000000 in
theorem lh_pair_far (K : ℕ → ℕ) (h d : ℕ) (hh : 1 ≤ h) :
    drawLaw.real (lhE K h 0 ∩ lhE K (h + 3 + d) 0) ≤
      drawLaw.real (lhE K h 0) * drawLaw.real (lhE K (h + 3 + d) 0) +
      100 * (1/2)^(3 + d) * (drawLaw.real (lhE K h 0) + drawLaw.real (lhE K (h + 3 + d) 0)) := by
  set l := h + 3 + d with hl
  let H : ℕ → Set Draw := fun t => lhEb K h t ∩ lhHit (h + 1) t
  have hHm : ∀ t, MeasurableSet (H t) := fun t => (lhEb_meas K h t).inter (lhHit_meas _ t)
  have hHd : ∀ t, lhDep t (H t) := fun t => lhDep_inter (lhEb_dep K h t) (lhHit_dep _ t)
  have hHdis : ∀ s t, s ≠ t → Disjoint (H s) (H t) := fun s t hst =>
    (lhHit_disj (h + 1) s t hst).mono Set.inter_subset_right Set.inter_subset_right
  have S1 := lh_decomp H (fun t => lhE (fun m => K (t + m)) l (h + 1)) _ hHm (fun t => lhE_meas _ _ _) hHd hHdis
    (lh_pair_set K h l (by omega))
  have S2 := lh_decomp H (fun _ => Set.univ) _ hHm (fun t => MeasurableSet.univ) hHd hHdis rfl
  simp only [Set.preimage_univ, Set.inter_univ, MeasureTheory.probReal_univ, mul_one] at S2
  have hp : drawLaw.real (⋃ t, H t) ≤ drawLaw.real (lhE K h 0) := by
    apply MeasureTheory.measureReal_mono _ (MeasureTheory.measure_ne_top _ _)
    intro ω hω
    obtain ⟨t, ⟨m, _, hm⟩, _⟩ := Set.mem_iUnion.mp hω
    exact ⟨m, hm⟩
  have hp0 : 0 ≤ drawLaw.real (⋃ t, H t) := MeasureTheory.measureReal_nonneg
  set p := drawLaw.real (⋃ t, H t)
  set ah := drawLaw.real (lhE K h 0)
  have hal : lhG K l 0 0 = drawLaw.real (lhE K l 0) := by simp [lhG]
  have hal0 : 0 ≤ drawLaw.real (lhE K l 0) := MeasureTheory.measureReal_nonneg
  have hah1 : ah ≤ 1 := MeasureTheory.measureReal_le_one
  have hG := fun s => lhG_from K l (by omega) (d + 1) (h + 1) s (by omega)
  rw [hal] at hG
  set al := drawLaw.real (lhE K l 0)
  have hf := lhf_upper (h + 1) (by omega)
  have hw1 : ((1:ℝ)/2)^(h+1+1) ≤ 1/4 := by
    rw [show h + 1 + 1 = h + 2 by omega, pow_add]
    have : ((1:ℝ)/2)^h ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hw0 : (0:ℝ) < (1/2)^(h+1+1) := by positivity
  have hxw : ((1:ℝ)/2)^l = (1/2)^(h+1+1) * (1/2)^(d+1) := by rw [← pow_add]; congr 1; omega
  have hD : ((1:ℝ)/2)^(3+d) = 1/4 * (1/2)^(d+1) := by rw [show 3 + d = 2 + (d+1) by omega, pow_add]; norm_num
  have hE1 : ((1:ℝ)/2)^(d+1+1) = 1/2 * (1/2)^(d+1) := by rw [pow_succ]; ring
  have hE2 : ((1:ℝ)/2)^(l+1) = 1/2 * (1/2)^l := by rw [pow_succ]; ring
  have hD1 : ((1:ℝ)/2)^(d+1) ≤ 1/2 := by
    rw [pow_succ]
    have : ((1:ℝ)/2)^d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hD0 : (0:ℝ) < (1/2)^(d+1) := by positivity
  rw [hE1, hE2] at hG
  rw [hD]
  set w := ((1:ℝ)/2)^(h+1+1)
  set D := ((1:ℝ)/2)^(d+1)
  set x := ((1:ℝ)/2)^l
  have hx0 : 0 < x := by rw [hxw]; positivity
  have hx1 : x ≤ w / 2 := by rw [hxw]; nlinarith
  have hx2 : x ≤ D / 4 := by rw [hxw]; nlinarith
  set r := (1 - x)⁻¹ with hr
  have hr1 : 1 ≤ r := (one_le_inv₀ (by linarith)).mpr (by linarith)
  set R := (1 - 2 * x)⁻¹ with hR
  have hR1 : R ≤ 1 + 4 * x := by
    rw [hR, inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  have hR0 : 0 ≤ R := by rw [hR]; exact inv_nonneg.mpr (by linarith)
  have e1 : 1 - (1 - w) * r = (w - x) / (1 - x) := by
    have : 1 - x ≠ 0 := by linarith
    rw [hr]; field_simp; ring
  have hrX : (1 - w) * r < 1 := by
    have : 0 < (w - x) / (1 - x) := div_pos (by linarith) (by linarith)
    linarith
  have g1 := hasSum_geometric_of_lt_one (mul_nonneg (by linarith) (by linarith)) hrX
  have g2 := hasSum_geometric_of_lt_one (show 0 ≤ 1 - w by linarith) (by linarith)
  have g3 := (g1.sub g2).mul_left (4 * w)
  set S := 4 * w * ((1 - (1 - w) * r)⁻¹ - (1 - (1 - w))⁻¹) with hS
  have hSle : S ≤ 8 * D := by
    have h1 : S = 4 * x * (1 - w) / (w - x) := by
      have h1 : 1 - x ≠ 0 := by linarith
      have h2 : w - x ≠ 0 := by linarith
      have h3 : w ≠ 0 := hw0.ne'
      rw [hS, e1, inv_div, show 1 - (1 - w) = w by ring]
      field_simp; ring
    rw [h1, div_le_iff₀ (by linarith)]
    have : x = w * D := hxw
    nlinarith
  have U := (S2.mul_left (1/2 * D + 1/2 * x)).add ((S2.add g3).mul_left (R * al))
  have hfin := hasSum_le (fun t => ?_) S1 U
  · have hRa : R * al * (p + S) ≤ (1 + 4 * x) * al * (ah + 8 * D) := by
      have h1 : 0 ≤ R * al := mul_nonneg hR0 hal0
      have h2 : R * al ≤ (1 + 4 * x) * al := mul_le_mul_of_nonneg_right hR1 hal0
      have h3 : p + S ≤ ah + 8 * D := by linarith
      have h4 : 0 ≤ ah + 8 * D := by linarith
      exact (mul_le_mul_of_nonneg_left h3 h1).trans (mul_le_mul_of_nonneg_right h2 h4)
    have hA : (1/2 * D + 1/2 * x) * p ≤ D * ah := by
      have : 1/2 * D + 1/2 * x ≤ D := by linarith
      exact (mul_le_mul_of_nonneg_right this hp0).trans (mul_le_mul_of_nonneg_left hp hD0.le)
    have hB : (1 + 4 * x) * al * (ah + 8 * D) ≤ al * ah + 17 * D * al := by
      have h1 : (1 + 4 * x) * (ah + 8 * D) ≤ ah + 17 * D := by
        have : x * ah ≤ D / 4 * 1 := mul_le_mul hx2 hah1 (by linarith) (by linarith)
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h1 hal0]
    have : 0 ≤ D * ah := mul_nonneg hD0.le (hp0.trans hp)
    have : 0 ≤ D * al := mul_nonneg hD0.le hal0
    linarith
  · have b1 : drawLaw.real (H t) ≤ lhf (h + 1) t :=
      MeasureTheory.measureReal_mono Set.inter_subset_right (MeasureTheory.measure_ne_top _ _)
    have b0 : 0 ≤ drawLaw.real (H t) := MeasureTheory.measureReal_nonneg
    have b2 := hf t
    have b3 := hG t
    have hrt : 1 ≤ r ^ t := one_le_pow₀ hr1
    have b4 : drawLaw.real (H t) * r ^ t ≤ drawLaw.real (H t) + 4 * w * (((1 - w) * r) ^ t - (1 - w) ^ t) := by
      rw [mul_pow]
      have : drawLaw.real (H t) * (r ^ t - 1) ≤ 4 * w * (1 - w) ^ t * (r ^ t - 1) :=
        mul_le_mul_of_nonneg_right (b1.trans b2) (by linarith)
      linarith
    have b5 := mul_le_mul_of_nonneg_left b4 (mul_nonneg hR0 hal0)
    have b6 := mul_le_mul_of_nonneg_left b3 b0
    refine b6.trans ?_
    linarith

/-- QUASI-INDEPENDENCE -/
theorem lh_pair (k : ℕ → ℕ) : ∃ C : ℝ, ∀ h l, h < l →
    drawLaw.real (lhE k (h + 1) 0 ∩ lhE k (l + 1) 0) ≤
      drawLaw.real (lhE k (h + 1) 0) * drawLaw.real (lhE k (l + 1) 0) +
      C * (1/2)^(l-h) * (drawLaw.real (lhE k (h + 1) 0) + drawLaw.real (lhE k (l + 1) 0)) := by
  refine ⟨100, fun h l hlt => ?_⟩
  by_cases hd : h + 3 ≤ l
  · obtain ⟨d, rfl⟩ : ∃ d, l = h + 3 + d := ⟨l - h - 3, by omega⟩
    have := lh_pair_far k (h + 1) d (by omega)
    rw [show h + 3 + d + 1 = h + 1 + 3 + d by omega, show h + 3 + d - h = 3 + d by omega]
    exact this
  · have h1 : drawLaw.real (lhE k (h + 1) 0 ∩ lhE k (l + 1) 0) ≤ drawLaw.real (lhE k (l + 1) 0) :=
      MeasureTheory.measureReal_mono Set.inter_subset_right (MeasureTheory.measure_ne_top _ _)
    have h2 : 0 ≤ drawLaw.real (lhE k (h + 1) 0) := MeasureTheory.measureReal_nonneg
    have h3 : 0 ≤ drawLaw.real (lhE k (l + 1) 0) := MeasureTheory.measureReal_nonneg
    have h4 : (1:ℝ)/4 ≤ (1/2)^(l-h) := by
      have : ((1:ℝ)/2)^2 ≤ (1/2)^(l-h) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith
    have h5 : 1 * (drawLaw.real (lhE k (h + 1) 0) + drawLaw.real (lhE k (l + 1) 0)) ≤
      100 * (1/2)^(l-h) * (drawLaw.real (lhE k (h + 1) 0) + drawLaw.real (lhE k (l + 1) 0)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have := mul_nonneg h2 h3
    linarith


theorem lhC_mono (h c : ℕ) (ω : Draw) (n m : ℕ) (hnm : n ≤ m) : lhC h c ω n ≤ lhC h c ω m := by
  obtain ⟨d, rfl⟩ : ∃ d, m = n + d := ⟨m - n, by omega⟩
  rw [lhC_add]; omega

theorem lhC_lt_of_hit (h c : ℕ) (ω : Draw) (n m : ℕ) (hnm : n < m) (hm : lhS c ω m = h) :
    lhC h c ω n < lhC h c ω m := by
  obtain ⟨m, rfl⟩ : ∃ s, m = s + 1 := ⟨m - 1, by omega⟩
  rw [lhC_succ, if_pos hm]
  have := lhC_mono h c ω n m (by omega)
  omega

theorem lh_last (h : ℕ) (ω : Draw) (n : ℕ) : 1 ≤ lhC h 0 ω n →
    ∃ t, 1 ≤ t ∧ t ≤ n ∧ lhS 0 ω t = h ∧ lhC h 0 ω t = lhC h 0 ω n := by
  induction n with
  | zero => intro H; rw [lhC_zero] at H; omega
  | succ n ih =>
    intro H
    by_cases hs : lhS 0 ω (n + 1) = h
    · exact ⟨n + 1, by omega, le_rfl, hs, rfl⟩
    · have e : lhC h 0 ω (n + 1) = lhC h 0 ω n := by rw [lhC_succ, if_neg hs]; rfl
      rw [e] at H ⊢
      obtain ⟨t, h1, h2, h3, h4⟩ := ih H
      exact ⟨t, h1, by omega, h3, h4⟩

theorem lh_tail (c : ℕ) (ω : Draw) (t j : ℕ) (ht : ¬ lhHd ω t) :
    lhS c ω (t + 1 + j) = lhS 0 (lhSh (t + 1) ω) j := by
  rw [lhS_add]
  have : lhS c ω (t + 1) = 0 := by simp [lhS, ht]
  rw [this]

theorem lh_tail_of (h : ℕ) (ω : Draw) (t : ℕ) (ht : lhS 0 ω t = h) (h1 : lhS 0 ω (t + 1) ≤ h) :
    ¬ lhHd ω t := by
  intro hh
  simp only [lhS, hh, if_true, ht] at h1
  omega

def lhA (h i T : ℕ) : Set Draw := {ω | lhS 0 ω T = h ∧ lhOk h 0 ω T ∧ lhC h 0 ω T = i}
noncomputable def lha (h i T : ℕ) : ℝ := drawLaw.real (lhA h i T)

theorem lhA_meas (h i T : ℕ) : MeasurableSet (lhA h i T) :=
  (measurableSet_eq_fun (lhS_meas 0 T) measurable_const).inter
    ((lhOk_meas h 0 T).inter (measurableSet_eq_fun (lhC_meas h 0 T) measurable_const))

theorem lhA_dep (h i T : ℕ) : lhDep T (lhA h i T) := by
  intro ω ω' H
  show (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  rw [lhS_congr 0 ω ω' T H, lhOk_congr h 0 ω ω' T H, lhC_congr h 0 ω ω' T H]

theorem lhA_disj (h i s t : ℕ) (hst : s ≠ t) : Disjoint (lhA h i s) (lhA h i t) := by
  rw [Set.disjoint_left]
  rintro ω ⟨h1, h2, h3⟩ ⟨g1, g2, g3⟩
  rcases lt_or_gt_of_ne hst with H | H
  · have := lhC_lt_of_hit h 0 ω s t H g1; omega
  · have := lhC_lt_of_hit h 0 ω t s H h1; omega

theorem lha_one (h T : ℕ) (hh : 1 ≤ h) : lha h 1 T = lhf h T := by
  unfold lha lhf
  congr 1
  ext ω
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun j hj => ?_⟩
    by_contra hcon
    have hj0 : 1 ≤ j := by
      by_contra h0
      have : j = 0 := by omega
      subst this
      simp [lhS] at hcon; omega
    have h4 : lhS 0 ω j = h := le_antisymm (h2 j hj0 hj.le) (not_lt.mp hcon)
    have h5 := lhC_lt_of_hit h 0 ω j T hj h1
    have h6 := lhC_lt_of_hit h 0 ω 0 j (by omega) h4
    omega
  · intro ht
    have ht1 : 1 ≤ T := by
      have := ht.1; have := lhS_le 0 ω T; omega
    refine ⟨ht.1, fun j _ hj => ?_, lhHit_C h T ht1 ω ht⟩
    rcases Nat.eq_or_lt_of_le hj with h | h
    · rw [h, ht.1]
    · exact (ht.2 j h).le

/-- tail, then event F afresh -/
def lhW (F : Set Draw) : Set Draw := {ω | ¬ lhHd ω 0} ∩ lhSh 1 ⁻¹' F

theorem lhW_meas (F : Set Draw) (hF : MeasurableSet F) : MeasurableSet (lhW F) :=
  (lh_hd_meas 0).compl.inter (lh_sh_meas 1 hF)

theorem lhW_prob (F : Set Draw) (hF : MeasurableSet F) : drawLaw.real (lhW F) = 1 / 2 * drawLaw.real F := by
  unfold lhW
  have hm : MeasurableSet {ω : Draw | ¬ lhHd ω 0} := (lh_hd_meas 0).compl
  rw [lh_markovR 1 _ _ hm hF]
  · congr 1
    have : drawLaw {ω | ¬ lhHd ω 0} = 1 / 2 := lh_tl_prob
    rw [MeasureTheory.measureReal_def, this]; simp
  · intro ω ω' h
    show ¬ _ ↔ ¬ _
    unfold lhHd; rw [h 0 (by omega)]

theorem lhW_mem (F : Set Draw) (t : ℕ) (ω : Draw) :
    ω ∈ lhSh t ⁻¹' lhW F ↔ ¬ lhHd ω t ∧ lhSh (t + 1) ω ∈ F := by
  show (¬ lhHd (lhSh t ω) 0 ∧ lhSh 1 (lhSh t ω) ∈ F) ↔ _
  have e1 : lhHd (lhSh t ω) 0 = lhHd ω t := by simp [lhHd, lhSh]
  have e2 : lhSh 1 (lhSh t ω) = lhSh (t + 1) ω := by
    funext i; simp only [lhSh]; congr 1; omega
  rw [e1, e2]

theorem lha_succ_set (h i T : ℕ) (hh : 1 ≤ h) (hi : 1 ≤ i) :
    lhA h (i + 1) T = ⋃ t, (lhA h i t ∩ lhSh t ⁻¹' (if t < T then lhW (lhHit h (T - t - 1)) else ∅)) := by
  ext ω
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨T, rfl⟩ : ∃ s, T = s + 1 := by
      cases T with
      | zero => rw [lhC_zero] at h3; omega
      | succ s => exact ⟨s, rfl⟩
    have h4 := lhC_succ h 0 ω T
    rw [if_pos h1, h3] at h4
    obtain ⟨t, t1, t2, t3, t4⟩ := lh_last h ω T (by omega)
    have htail : ¬ lhHd ω t := lh_tail_of h ω t t3 (h2 _ (by omega) (by omega))
    refine ⟨t, ⟨t3, fun j a b => h2 j a (by omega), by omega⟩, ?_⟩
    rw [if_pos (by omega), lhW_mem]
    refine ⟨htail, ?_, fun j hj => ?_⟩
    · rw [← lh_tail 0 ω t _ htail, show t + 1 + (T + 1 - t - 1) = T + 1 by omega]; exact h1
    · rw [← lh_tail 0 ω t _ htail]
      have a1 := h2 (t + 1 + j) (by omega) (by omega)
      rcases Nat.eq_or_lt_of_le a1 with a2 | a2
      · have a3 := lhC_lt_of_hit h 0 ω t _ (by omega) a2
        have a4 := lhC_mono h 0 ω (t + 1 + j) T (by omega)
        omega
      · exact a2
  · rintro ⟨t, ⟨t1, t2, t3⟩, ht⟩
    by_cases htT : t < T
    · rw [if_pos htT, lhW_mem] at ht
      obtain ⟨htail, g1, g2⟩ := ht
      obtain ⟨m, rfl⟩ : ∃ m, T = t + 1 + m := ⟨T - t - 1, by omega⟩
      rw [show t + 1 + m - t - 1 = m by omega] at g1 g2
      have hs : ∀ j, lhS 0 ω (t + 1 + j) = lhS 0 (lhSh (t + 1) ω) j := fun j => lh_tail 0 ω t j htail
      have hm : 1 ≤ m := by
        have := lhS_le 0 (lhSh (t + 1) ω) m; omega
      refine ⟨by rw [hs]; exact g1, ?_, ?_⟩
      · intro j a b
        by_cases hj : j ≤ t
        · exact t2 j a hj
        · rw [show j = t + 1 + (j - t - 1) by omega, hs]
          rcases Nat.eq_or_lt_of_le (show j - t - 1 ≤ m by omega) with a2 | a2
          · rw [a2, g1]
          · exact (g2 _ a2).le
      · have e1 := lhC_add h 0 ω (t + 1) m
        have e2 : lhS 0 ω (t + 1) = 0 := by have := hs 0; simpa [lhS] using this
        rw [e2, lhHit_C h m hm _ ⟨g1, g2⟩, lhC_succ, e2, if_neg (by omega), t3] at e1
        exact e1
    · rw [if_neg htT] at ht; exact absurd ht (by simp)

theorem lha_succ (h i T : ℕ) (hh : 1 ≤ h) (hi : 1 ≤ i) :
    lha h (i + 1) T = ∑ t ∈ Finset.range T, lha h i t * (1 / 2 * lhf h (T - t - 1)) := by
  have H := lh_decomp (lhA h i) (fun t => if t < T then lhW (lhHit h (T - t - 1)) else ∅) _ (lhA_meas h i)
    (fun t => by split_ifs; exacts [lhW_meas _ (lhHit_meas _ _), MeasurableSet.empty]) (lhA_dep h i) (lhA_disj h i)
    (lha_succ_set h i T hh hi)
  have H2 := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) (s := Finset.range T)
    (f := fun t => drawLaw.real (lhA h i t) * drawLaw.real (if t < T then lhW (lhHit h (T - t - 1)) else ∅))
    (fun t ht => by simp only [Finset.mem_range] at ht; simp [ht])
  unfold lha
  rw [H.unique H2]
  apply Finset.sum_congr rfl
  intro t ht
  rw [if_pos (Finset.mem_range.mp ht), lhW_prob _ (lhHit_meas _ _)]; rfl

/-- L_n=h, M_n=i, and the i-th hit is after b -/
def lhD (h i b n : ℕ) : Set Draw := {ω | lhOk h 0 ω n ∧ lhC h 0 ω n = i ∧ lhC h 0 ω b < i}

noncomputable def lhe (h m : ℕ) : ℝ := if m = 0 then 1 else 1 / 2 * lhu h (m - 1)

theorem lhD_set (h i b n : ℕ) (hh : 1 ≤ h) (hi : 1 ≤ i) :
    lhD h i b n = ⋃ t, (lhA h i t ∩ lhSh t ⁻¹' (if b < t ∧ t ≤ n then
      (if n - t = 0 then Set.univ else lhW (lhNo h (n - t - 1))) else ∅)) := by
  ext ω
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨h2, h3, h4⟩
    obtain ⟨t, t1, t2, t3, t4⟩ := lh_last h ω n (by omega)
    have hbt : b < t := by
      by_contra hcon
      have := lhC_mono h 0 ω t b (by omega)
      omega
    refine ⟨t, ⟨t3, fun j a b => h2 j a (by omega), by omega⟩, ?_⟩
    rw [if_pos ⟨hbt, t2⟩]
    split_ifs with hz
    · trivial
    · have htail : ¬ lhHd ω t := lh_tail_of h ω t t3 (h2 _ (by omega) (by omega))
      rw [lhW_mem]
      refine ⟨htail, fun j hj => ?_⟩
      rw [← lh_tail 0 ω t _ htail]
      have a1 := h2 (t + 1 + j) (by omega) (by omega)
      rcases Nat.eq_or_lt_of_le a1 with a2 | a2
      · have a3 := lhC_lt_of_hit h 0 ω t _ (by omega) a2
        have a4 := lhC_mono h 0 ω (t + 1 + j) n (by omega)
        omega
      · exact a2
  · rintro ⟨t, ⟨t1, t2, t3⟩, ht⟩
    by_cases htT : b < t ∧ t ≤ n
    · rw [if_pos htT] at ht
      have hb := lhC_lt_of_hit h 0 ω b t htT.1 t1
      split_ifs at ht with hz
      · have : t = n := by omega
        subst this
        exact ⟨t2, t3, by omega⟩
      · rw [lhW_mem] at ht
        obtain ⟨htail, g⟩ := ht
        obtain ⟨m, rfl⟩ : ∃ m, n = t + 1 + m := ⟨n - t - 1, by omega⟩
        rw [show t + 1 + m - t - 1 = m by omega] at g
        have hs : ∀ j, lhS 0 ω (t + 1 + j) = lhS 0 (lhSh (t + 1) ω) j := fun j => lh_tail 0 ω t j htail
        have e2 : lhS 0 ω (t + 1) = 0 := by have := hs 0; simpa [lhS] using this
        refine ⟨?_, ?_, by omega⟩
        · intro j a b
          by_cases hj : j ≤ t
          · exact t2 j a hj
          · rw [show j = t + 1 + (j - t - 1) by omega, hs]
            exact (g _ (by omega)).le
        · rw [lhC_add, e2, lhC_succ, e2, if_neg (by omega), t3, lhC_eq_zero]
          · omega
          · intro j _ hj
            exact (g j hj).ne
    · rw [if_neg htT] at ht; exact absurd ht (by simp)

theorem lhD_prob (h i b n : ℕ) (hh : 1 ≤ h) (hi : 1 ≤ i) :
    drawLaw.real (lhD h i b n) = ∑ t ∈ Finset.Ioc b n, lha h i t * lhe h (n - t) := by
  have H := lh_decomp (lhA h i) (fun t => if b < t ∧ t ≤ n then
      (if n - t = 0 then Set.univ else lhW (lhNo h (n - t - 1))) else ∅) _ (lhA_meas h i)
    (fun t => by split_ifs; exacts [MeasurableSet.univ, lhW_meas _ (lhNo_meas _ _), MeasurableSet.empty]) (lhA_dep h i) (lhA_disj h i)
    (lhD_set h i b n hh hi)
  have H2 := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) (s := Finset.Ioc b n)
    (f := fun t => drawLaw.real (lhA h i t) * drawLaw.real (if b < t ∧ t ≤ n then
      (if n - t = 0 then Set.univ else lhW (lhNo h (n - t - 1))) else ∅))
    (fun t ht => by rw [Finset.mem_Ioc] at ht; rw [if_neg ht]; simp)
  rw [H.unique H2]
  apply Finset.sum_congr rfl
  intro t ht
  rw [if_pos (Finset.mem_Ioc.mp ht)]
  unfold lhe lha
  split_ifs with hz
  · simp
  · rw [lhW_prob _ (lhNo_meas _ _)]; rfl

theorem lhD_meas (h i b n : ℕ) : MeasurableSet (lhD h i b n) :=
  (lhOk_meas h 0 n).inter ((measurableSet_eq_fun (lhC_meas h 0 n) measurable_const).inter
    (measurableSet_lt (lhC_meas h 0 b) measurable_const))

theorem lha_nonneg (h i t : ℕ) : 0 ≤ lha h i t := MeasureTheory.measureReal_nonneg

/-- the level h reaches count i -/
theorem lh_reach (h : ℕ) (hh : 1 ≤ h) (i : ℕ) :
    drawLaw.real (⋃ t, lhA h (i + 1) t) ≤ (1 / 2) ^ i := by
  have hsum : ∀ i, HasSum (fun t => lha h i t) (drawLaw.real (⋃ t, lhA h i t)) := by
    intro i
    have := lh_decomp (lhA h i) (fun _ => Set.univ) _ (lhA_meas h i) (fun _ => MeasurableSet.univ)
      (lhA_dep h i) (lhA_disj h i) rfl
    simpa [lha] using this
  induction i with
  | zero => simpa using (MeasureTheory.measureReal_le_one (μ := drawLaw))
  | succ i ih =>
    have hsub : (⋃ t, lhA h (i + 1 + 1) t) ⊆ ⋃ t, (lhA h (i + 1) t ∩ lhSh t ⁻¹' lhW Set.univ) := by
      intro ω hω
      obtain ⟨T, hT⟩ := Set.mem_iUnion.mp hω
      rw [lha_succ_set h (i + 1) T hh (by omega)] at hT
      obtain ⟨t, h1, h2⟩ := Set.mem_iUnion.mp hT
      refine Set.mem_iUnion.mpr ⟨t, h1, ?_⟩
      split_ifs at h2 with h3
      · rw [lhW_mem] at h2 ⊢; exact ⟨h2.1, trivial⟩
      · exact absurd h2 (by simp)
    have H := lh_decomp (lhA h (i + 1)) (fun _ => lhW Set.univ) _ (lhA_meas h _)
      (fun _ => lhW_meas _ MeasurableSet.univ) (lhA_dep h _) (lhA_disj h _) rfl
    have e : drawLaw.real (lhW Set.univ) = 1 / 2 := by
      rw [lhW_prob _ MeasurableSet.univ]; simp
    simp only [e] at H
    have H3 := H.unique ((hsum (i + 1)).mul_right (1 / 2))
    have := MeasureTheory.measureReal_mono hsub (MeasureTheory.measure_ne_top drawLaw _)
    rw [H3] at this
    rw [pow_succ]
    linarith

theorem lh_v_facts (h : ℕ) (hh : 1 ≤ h) : (0:ℝ) < (1/2)^(h+1) ∧ ((1:ℝ)/2)^(h+1) ≤ 1/4 := by
  refine ⟨by positivity, ?_⟩
  have : ((1:ℝ)/2)^(h+1) ≤ (1/2)^2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  linarith

theorem lh_powsum (i T : ℕ) : ((i:ℝ) + 1) * ∑ t ∈ Finset.range T, (t:ℝ)^i ≤ (T:ℝ)^(i+1) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, mul_add]
    have h1 : (T:ℝ)^(i+1) + ((i:ℝ)+1) * (T:ℝ)^i ≤ ((T:ℝ)+1)^(i+1) := by
      rcases Nat.eq_zero_or_pos T with h | h
      · subst h
        cases i with
        | zero => simp
        | succ i => simp
      · have hT : (0:ℝ) < T := by exact_mod_cast h
        have h20 : (0:ℝ) < 1/T := by positivity
        have h2 := one_add_mul_le_pow (a := 1/(T:ℝ)) (by linarith) (i+1)
        have h3 := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ (T:ℝ)^(i+1) by positivity)
        rw [← mul_pow] at h3
        have e1 : (T:ℝ) * (1 + 1/T) = T + 1 := by field_simp
        have e2 : (T:ℝ)^(i+1) * (1 + ((i+1:ℕ):ℝ) * (1/T)) = (T:ℝ)^(i+1) + ((i:ℝ)+1) * (T:ℝ)^i := by
          rw [pow_succ]; push_cast; field_simp
        rw [e1, e2] at h3; exact h3
    push_cast
    linarith

theorem lh_csum (h i T : ℕ) (hh : 1 ≤ h) :
    ∑ t ∈ Finset.range T, (t:ℝ)^i * (if T - t - 1 < h then 0 else if T - t - 1 = h then 2 else 1) ≤
      ∑ t ∈ Finset.range T, (t:ℝ)^i := by
  by_cases hT : h + 1 ≤ T
  · have h1 : ∀ t ∈ Finset.range T, (t:ℝ)^i * (if T - t - 1 < h then 0 else if T - t - 1 = h then 2 else 1) ≤
        (t:ℝ)^i + (if t = T - 1 - h then (t:ℝ)^i else 0) - (if t = T - h then (t:ℝ)^i else 0) := by
      intro t ht
      rw [Finset.mem_range] at ht
      have h0 : (0:ℝ) ≤ (t:ℝ)^i := by positivity
      by_cases a1 : T - t - 1 < h
      · rw [if_pos a1, if_neg (by omega)]
        split_ifs <;> linarith
      · rw [if_neg a1]
        by_cases a2 : T - t - 1 = h
        · rw [if_pos a2, if_pos (by omega), if_neg (by omega)]; linarith
        · rw [if_neg a2, if_neg (by omega), if_neg (by omega)]; linarith
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
      if_pos (Finset.mem_range.mpr (by omega)), if_pos (Finset.mem_range.mpr (by omega))]
    have : ((T - 1 - h : ℕ):ℝ)^i ≤ ((T - h : ℕ):ℝ)^i := by
      apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast (by omega : T - 1 - h ≤ T - h)
    linarith
  · apply Finset.sum_le_sum
    intro t ht
    rw [Finset.mem_range] at ht
    rw [if_pos (by omega), mul_zero]; positivity

theorem lhf_up2 (h t : ℕ) (hh : 1 ≤ h) :
    lhf h t ≤ (1/2)^(h+1) * ((1 - (1/2)^(h+1))^(2*h+2))⁻¹ * (1 - (1/2)^(h+1))^(t+1) *
      (if t < h then 0 else if t = h then 2 else 1) := by
  obtain ⟨hv0, hv1⟩ := lh_v_facts h hh
  have hu := lhu_upper h hh
  rcases lt_trichotomy t h with H | H | H
  · rw [lhf_lt _ _ H, if_pos H, mul_zero]
  · rw [H, lhf_self h hh, if_neg (lt_irrefl _), if_pos rfl]
    have e : ((1:ℝ)/2)^h = (1/2)^(h+1) * 2 := by rw [pow_succ]; ring
    rw [e]
    set v := ((1:ℝ)/2)^(h+1)
    have hX : 0 < 1 - v := by linarith
    have h1 : (1 - v)^(2*h+2) ≤ (1-v)^(h+1) := pow_le_pow_of_le_one hX.le (by linarith) (by omega)
    have h2 : 1 ≤ ((1 - v)^(2*h+2))⁻¹ * (1-v)^(h+1) := by
      rw [inv_mul_eq_div, one_le_div (by positivity)]; exact h1
    nlinarith
  · obtain ⟨m, rfl⟩ : ∃ m, t = h + 1 + m := ⟨t - h - 1, by omega⟩
    rw [lhf_far h m hh, if_neg (by omega), if_neg (by omega), mul_one, mul_assoc]
    have hu := hu m
    set v := ((1:ℝ)/2)^(h+1)
    have hX : 0 < 1 - v := by linarith
    apply mul_le_mul_of_nonneg_left _ hv0.le
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hu (show 0 ≤ (1-v)^(h+2) by positivity)
    calc _ = lhu h m * (1-v)^h * (1-v)^(h+2) := by rw [mul_assoc, ← pow_add]; congr 2; omega
      _ ≤ _ := this
      _ = _ := by rw [← pow_add]; congr 1; omega

theorem lha_upper (h : ℕ) (hh : 1 ≤ h) (i : ℕ) : ∀ T,
    lha h (i+1) T ≤ 4 * (1/2)^(i+1) * ((1/2)^(h+1) * ((1 - (1/2)^(h+1))^(2*h+2))⁻¹)^(i+1) *
      (1 - (1/2)^(h+1))^T * ((T:ℝ)^i / (i.factorial : ℝ)) := by
  obtain ⟨hv0, hv1⟩ := lh_v_facts h hh
  have hf := fun t => lhf_up2 h t hh
  set v := ((1:ℝ)/2)^(h+1)
  have hX : 0 < 1 - v := by linarith
  set W := v * ((1 - v)^(2*h+2))⁻¹ with hW
  have hW0 : 0 < W := by positivity
  induction i with
  | zero =>
    intro T
    rw [zero_add, lha_one h T hh]
    refine (hf T).trans ?_
    have h1 : (if T < h then (0:ℝ) else if T = h then 2 else 1) ≤ 2 := by split_ifs <;> norm_num
    have h2 : (1-v)^(T+1) ≤ (1-v)^T := pow_le_pow_of_le_one hX.le (by linarith) (by omega)
    have h3 : 0 < (1-v)^(T+1) := by positivity
    calc _ ≤ W * (1-v)^(T+1) * 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ W * (1-v)^T * 2 := by gcongr
      _ = _ := by simp; ring
  | succ i ih =>
    intro T
    rw [lha_succ h (i+1) T hh (by omega)]
    have h1 : ∀ t ∈ Finset.range T, lha h (i+1) t * (1/2 * lhf h (T - t - 1)) ≤
        (4 * (1/2)^(i+1+1) * W^(i+1+1) * (1-v)^T / (i.factorial:ℝ)) *
          ((t:ℝ)^i * (if T - t - 1 < h then 0 else if T - t - 1 = h then 2 else 1)) := by
      intro t ht
      rw [Finset.mem_range] at ht
      have a1 := ih t
      have a2 := hf (T - t - 1)
      have a3 := lhf_nonneg h (T - t - 1)
      have a4 := lha_nonneg h (i+1) t
      have a5 := mul_le_mul a1 (mul_le_mul_of_nonneg_left a2 (show (0:ℝ) ≤ 1/2 by norm_num)) (by positivity) (a4.trans a1)
      refine a5.trans (le_of_eq ?_)
      have e : (1-v)^T = (1-v)^t * (1-v)^(T-t-1+1) := by rw [← pow_add]; congr 1; omega
      rw [e, pow_succ _ (i+1), pow_succ W (i+1)]
      ring
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    have h2 := (lh_csum h i T hh)
    have h3 := lh_powsum i T
    have h4 : ∑ t ∈ Finset.range T, (t:ℝ)^i ≤ (T:ℝ)^(i+1) / ((i:ℝ)+1) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    refine (mul_le_mul_of_nonneg_left (h2.trans h4) (by positivity)).trans (le_of_eq ?_)
    rw [Nat.factorial_succ]; push_cast
    field_simp

theorem lhe_upper (h m : ℕ) (hh : 1 ≤ h) : lhe h m ≤ 2 * (1 - (1/2)^(h+1))^m := by
  obtain ⟨hv0, hv1⟩ := lh_v_facts h hh
  have hu := lhu_upper h hh
  have hb := lh_bern (h+1) (by omega)
  set v := ((1:ℝ)/2)^(h+1)
  have hX : 0 < 1 - v := by linarith
  unfold lhe
  cases m with
  | zero => simp
  | succ m =>
    rw [if_neg (by omega), Nat.add_sub_cancel]
    have h1 := hu m
    have h2 := lhu_nonneg h m
    have h3 : (1-v)^(h+1) ≤ (1-v)^h := pow_le_pow_of_le_one hX.le (by linarith) (by omega)
    have h5 : 0 < (1-v)^m := by positivity
    have h4 : lhu h m ≤ 2 * (1-v)^m := by nlinarith
    rw [pow_succ]
    nlinarith

noncomputable def lhg (x : ℝ) (i : ℕ) : ℝ := (1/2)^i * Real.exp (-x) * (x^i / (i.factorial:ℝ))

theorem lh_sq_pow (m : ℕ) (hm : 2 ≤ m) : (m:ℝ)^2 * (1/2)^m ≤ 9/8 := by
  rcases Nat.lt_or_ge m 3 with h | h
  · have : m = 2 := by omega
    subst this; norm_num
  · induction m, h using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      have h1 := ih (by omega)
      have h2 : (3:ℝ) ≤ n := by exact_mod_cast hn
      have h3 : (0:ℝ) < (1/2)^n := by positivity
      rw [pow_succ ((1:ℝ)/2)]; push_cast
      have h4 : ((n:ℝ)+1)^2 ≤ 2 * (n:ℝ)^2 := by nlinarith
      nlinarith

theorem lh_Lam (h i : ℕ) (hh : 1 ≤ h) (hi : i ≤ h + 1) :
    ((1 - ((1:ℝ)/2)^(h+1))^(2*h+2))⁻¹^i ≤ 150 := by
  obtain ⟨hv0, hv1⟩ := lh_v_facts h hh
  have hs := lh_sq_pow (h+1) (by omega)
  set v := ((1:ℝ)/2)^(h+1)
  have hX : 0 < 1 - v := by linarith
  have h1 : (1 - v)⁻¹ ≤ Real.exp (2*v) := by
    rw [inv_le_iff_one_le_mul₀ hX]
    have := Real.add_one_le_exp (2*v)
    nlinarith
  rw [← inv_pow, ← pow_mul]
  have hpos : 0 ≤ (1-v)⁻¹ := by positivity
  calc _ ≤ (Real.exp (2*v))^((2*h+2)*i) := pow_le_pow_left₀ hpos h1 _
    _ = Real.exp (((2*h+2)*i : ℕ) * (2*v)) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp 5 := by
        apply Real.exp_le_exp.mpr
        have hi' : (i:ℝ) ≤ (h:ℝ)+1 := by exact_mod_cast hi
        push_cast at hs ⊢
        have h2 : (i:ℝ) * v ≤ ((h:ℝ)+1) * v := mul_le_mul_of_nonneg_right hi' hv0.le
        have h3 : (0:ℝ) ≤ h := Nat.cast_nonneg h
        have h4 := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ (h:ℝ)+1 by linarith)
        nlinarith
    _ ≤ 150 := by
        have h5 : Real.exp 5 = (Real.exp 1)^5 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h5]
        have h6 := Real.exp_one_lt_d9
        have h7 : (Real.exp 1)^5 ≤ (2.72:ℝ)^5 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith) 5
        refine h7.trans (by norm_num)

theorem lhC_le (h c : ℕ) (ω : Draw) (n : ℕ) : lhC h c ω n ≤ n := by
  unfold lhC
  refine (Finset.card_filter_le _ _).trans (by simp)

theorem lhD_upper (h i b n : ℕ) (hh : 1 ≤ h) (hi1 : 1 ≤ i) (hi : i ≤ h + 1) (hb : b < n) :
    drawLaw.real (lhD h i b n) ≤ 3600 * lhg ((n:ℝ) * (1/2)^(h+1)) i *
      min 1 ((i:ℝ) * ((n:ℝ) - b) / n) := by
  have hn : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hbn : (b:ℝ) < n := by exact_mod_cast hb
  have hmin : 0 ≤ min 1 ((i:ℝ) * ((n:ℝ) - b) / n) := by
    apply le_min zero_le_one
    have : 0 ≤ (n:ℝ) - b := by linarith
    positivity
  by_cases hin : i ≤ n
  swap
  · have : lhD h i b n = ∅ := by
      ext ω
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, h2, _⟩
      have := lhC_le h 0 ω n
      omega
    rw [this]
    simp only [MeasureTheory.measureReal_empty]
    unfold lhg; positivity
  obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hL := lh_Lam h (i+1) hh hi
  obtain ⟨hv0, hv1⟩ := lh_v_facts h hh
  have ha := lha_upper h hh i
  have he := fun m => lhe_upper h m hh
  rw [lhD_prob h _ b n hh hi1]
  set v := ((1:ℝ)/2)^(h+1)
  have hX : 0 < 1 - v := by linarith
  set Λ := ((1 - v)^(2*h+2))⁻¹ with hΛ
  have hΛ0 : 0 < Λ := by positivity
  have h1 : ∀ t ∈ Finset.Ioc b n, lha h (i+1) t * lhe h (n-t) ≤
      (8 * (1/2)^(i+1) * (v*Λ)^(i+1) * (1-v)^n / (i.factorial:ℝ)) * (t:ℝ)^i := by
    intro t ht
    rw [Finset.mem_Ioc] at ht
    have a0 := lha_nonneg h (i+1) t
    have a1 : 0 ≤ lhe h (n-t) := by
      unfold lhe; have := lhu_nonneg h (n - t - 1); split_ifs <;> positivity
    refine (mul_le_mul (ha t) (he (n-t)) a1 (a0.trans (ha t))).trans (le_of_eq ?_)
    have e : (1-v)^n = (1-v)^t * (1-v)^(n-t) := by rw [← pow_add]; congr 1; omega
    rw [e]; ring
  have h2 : ∑ t ∈ Finset.Ioc b n, (t:ℝ)^i ≤ 3 * ((n:ℝ)^(i+1) / ((i:ℝ)+1)) * min 1 (((i+1:ℕ):ℝ) * ((n:ℝ) - b) / n) := by
    rw [mul_min_of_nonneg _ _ (by positivity)]
    apply le_min
    · have a1 : ∑ t ∈ Finset.Ioc b n, (t:ℝ)^i ≤ ∑ t ∈ Finset.range (n+1), (t:ℝ)^i := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro t ht; rw [Finset.mem_Ioc] at ht; rw [Finset.mem_range]; omega
        · intro t _ _; positivity
      have a2 := lh_powsum i (n+1)
      have a3 : (((n+1:ℕ):ℝ))^(i+1) ≤ 3 * (n:ℝ)^(i+1) := by
        have b1 : (((n+1:ℕ):ℝ)) = n * (1 + 1/n) := by push_cast; field_simp
        rw [b1, mul_pow, mul_comm]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have b2 : 1 + 1/(n:ℝ) ≤ Real.exp (1/n) := by
          have := Real.add_one_le_exp (1/(n:ℝ)); linarith
        have b3 : (0:ℝ) ≤ 1 + 1/(n:ℝ) := by positivity
        refine (pow_le_pow_left₀ b3 b2 _).trans ?_
        rw [← Real.exp_nat_mul]
        have b4 : ((i+1:ℕ):ℝ) * (1/n) ≤ 1 := by
          rw [mul_one_div, div_le_one hn]; exact_mod_cast hin
        exact (Real.exp_le_exp.mpr b4).trans (by have := Real.exp_one_lt_d9; linarith)
      rw [mul_one, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      have a4 := mul_le_mul_of_nonneg_left a1 (show (0:ℝ) ≤ (i:ℝ) + 1 by positivity)
      linarith
    · have a1 : ∑ t ∈ Finset.Ioc b n, (t:ℝ)^i ≤ ∑ t ∈ Finset.Ioc b n, (n:ℝ)^i := by
        apply Finset.sum_le_sum
        intro t ht; rw [Finset.mem_Ioc] at ht
        exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast ht.2) i
      rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.cast_sub hb.le] at a1
      have a2 : 3 * ((n:ℝ)^(i+1) / ((i:ℝ)+1)) * (((i+1:ℕ):ℝ) * ((n:ℝ) - b) / n) = 3 * (((n:ℝ) - b) * (n:ℝ)^i) := by
        push_cast; rw [pow_succ]; field_simp
      rw [a2]
      have : 0 ≤ ((n:ℝ) - b) * (n:ℝ)^i := mul_nonneg (by linarith) (by positivity)
      linarith
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
  have hXn : (1-v)^n ≤ Real.exp (-((n:ℝ)*v)) := by
    have : 1 - v ≤ Real.exp (-v) := by have := Real.add_one_le_exp (-v); linarith
    refine (pow_le_pow_left₀ hX.le this n).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hmin
  unfold lhg
  have e1 : 8 * (1/2)^(i+1) * (v*Λ)^(i+1) * (1-v)^n / (i.factorial:ℝ) * (3 * ((n:ℝ)^(i+1) / ((i:ℝ)+1))) =
      24 * ((1/2)^(i+1) * (((n:ℝ)*v)^(i+1) / (((i+1).factorial:ℕ):ℝ))) * (Λ^(i+1) * (1-v)^n) := by
    rw [Nat.factorial_succ, mul_pow, mul_pow]; push_cast
    field_simp; ring
  rw [e1]
  have h7 : Λ^(i+1) * (1-v)^n ≤ 150 * Real.exp (-((n:ℝ)*v)) := mul_le_mul hL hXn (by positivity) (by norm_num)
  refine (mul_le_mul_of_nonneg_left h7 (by positivity)).trans (le_of_eq ?_)
  ring

theorem lhg_nonneg (x : ℝ) (hx : 0 ≤ x) (i : ℕ) : 0 ≤ lhg x i := by unfold lhg; positivity

theorem lhg_half (x : ℝ) (hx : 0 < x) (i : ℕ) :
    lhg x i = lhg (x/2) i * (2^i * Real.exp (-(x/2))) := by
  unfold lhg
  have e : Real.exp (-x) = Real.exp (-(x/2)) * Real.exp (-(x/2)) := by rw [← Real.exp_add]; congr 1; ring
  have h3 : x^i = 2^i * (x/2)^i := by rw [← mul_pow]; congr 1; ring
  rw [e, h3]; ring

theorem lhg_succ (x : ℝ) (i : ℕ) : lhg x (i+1) = lhg x i * (x / (2 * ((i:ℝ)+1))) := by
  unfold lhg
  rw [Nat.factorial_succ]; push_cast
  field_simp
  ring

theorem lh_two_pow (i : ℕ) : (2:ℝ)^i = Real.exp (i * Real.log 2) := by
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]

theorem lhx_succ (n : ℝ) (h : ℕ) : n * (1/2)^(h+1+1) = n * (1/2)^(h+1) / 2 := by
  rw [pow_succ]; ring

theorem lhg_next (n : ℝ) (hn : 0 < n) (i : ℕ) (B : ℝ)
    (hB : ∀ h, 1 ≤ h → lhg (n * (1/2)^(h+1)) i ≤ B) :
    ∀ h, 1 ≤ h → lhg (n * (1/2)^(h+1)) (i+1) ≤ 7/10 * B := by
  have hl2 := Real.log_two_lt_d9
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB0 : 0 ≤ B := (lhg_nonneg _ (by positivity) i).trans (hB 1 le_rfl)
  have base : ∀ h, 1 ≤ h → n * (1/2)^(h+1) ≤ 2 * ((i:ℝ)+1) * Real.log 2 →
      lhg (n * (1/2)^(h+1)) (i+1) ≤ 7/10 * B := by
    intro h hh hx
    rw [lhg_succ]
    have h1 : n * (1/2)^(h+1) / (2 * ((i:ℝ)+1)) ≤ 7/10 := by
      rw [div_le_iff₀ (by positivity)]
      have : (0:ℝ) < 2 * ((i:ℝ)+1) := by positivity
      nlinarith
    have h2 := lhg_nonneg (n * (1/2)^(h+1)) (by positivity) i
    calc _ ≤ B * (7/10) := mul_le_mul (hB h hh) h1 (by positivity) hB0
      _ = _ := by ring
  have key : ∀ J h, 1 ≤ h → n * (1/2)^(h+1) ≤ 2 * ((i:ℝ)+1) * Real.log 2 * 2^J →
      lhg (n * (1/2)^(h+1)) (i+1) ≤ 7/10 * B := by
    intro J
    induction J with
    | zero => intro h hh hx; exact base h hh (by simpa using hx)
    | succ J ih =>
      intro h hh hx
      by_cases hc : n * (1/2)^(h+1) ≤ 2 * ((i:ℝ)+1) * Real.log 2
      · exact base h hh hc
      · have h1 := ih (h+1) (by omega) (by rw [lhx_succ]; rw [pow_succ (2:ℝ)] at hx; linarith)
        rw [lhx_succ] at h1
        rw [lhg_half _ (by positivity)]
        refine le_trans ?_ h1
        apply mul_le_of_le_one_right (lhg_nonneg _ (by positivity) _)
        rw [lh_two_pow, ← Real.exp_add]
        apply Real.exp_le_one_iff.mpr
        push_cast; push Not at hc; linarith
  intro h hh
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (n * (1/2)^(h+1) / (2 * ((i:ℝ)+1) * Real.log 2)) (show (1:ℝ) < 2 by norm_num)
  apply key J h hh
  rw [div_lt_iff₀ (by positivity)] at hJ
  linarith

theorem lhg_iter (n : ℝ) (hn : 0 < n) (i : ℕ) (B : ℝ)
    (hB : ∀ h, 1 ≤ h → lhg (n * (1/2)^(h+1)) i ≤ B) (r : ℕ) :
    ∀ h, 1 ≤ h → lhg (n * (1/2)^(h+1)) (i+r) ≤ (7/10)^r * B := by
  induction r with
  | zero => simpa using hB
  | succ r ih =>
    intro h hh
    have := lhg_next n hn (i+r) _ ih h hh
    rw [← add_assoc, pow_succ (7/10:ℝ)]; linarith

theorem lhg_sum (n : ℝ) (hn : 0 < n) (i : ℕ) (hi : 1 ≤ i) (B : ℝ)
    (hB : ∀ h, 1 ≤ h → lhg (n * (1/2)^(h+1)) i ≤ B) (N : ℕ) :
    ∑ h ∈ Finset.range N, lhg (n * (1/2)^(h+1+1)) i ≤ 20 * B := by
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast hi
  have hl2 := Real.log_two_lt_d9
  have hl3 := Real.log_two_gt_d9
  set G := fun h : ℕ => lhg (n * (1/2)^(h+1+1)) i with hG
  have hG0 : ∀ h, 0 ≤ G h := fun h => lhg_nonneg _ (by positivity) i
  have hGB : ∀ h, G h ≤ B := fun h => hB (h+1) (by omega)
  have hB0 : 0 ≤ B := (hG0 0).trans (hGB 0)
  have hrel : ∀ h, G h = G (h+1) * (2^i * Real.exp (-(n * (1/2)^(h+1+1)/2))) := by
    intro h
    simp only [hG]
    rw [lhg_half _ (by positivity), ← lhx_succ n (h+1)]
  have hsmall : ∀ t : ℝ, t ≤ -(19/100) → Real.exp t ≤ 9/10 := by
    intro t ht
    have h1 := Real.add_one_le_exp (-t)
    have h2 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    have h3 := Real.exp_pos t
    nlinarith
  have up : ∀ h, 2 * (i:ℝ) ≤ n * (1/2)^(h+1+1) → G h ≤ 9/10 * G (h+1) := by
    intro h hx
    rw [hrel h, mul_comm (9/10)]
    apply mul_le_mul_of_nonneg_left _ (hG0 _)
    rw [lh_two_pow, ← Real.exp_add]
    apply hsmall
    nlinarith
  have down : ∀ h, n * (1/2)^(h+1+1) ≤ i → G (h+1) ≤ 9/10 * G h := by
    intro h hx
    have h1 := hrel h
    have h2 : 1 ≤ 9/10 * (2^i * Real.exp (-(n * (1/2)^(h+1+1)/2))) := by
      rw [lh_two_pow, ← Real.exp_add]
      have h3 : (19/100:ℝ) ≤ i * Real.log 2 + -(n * (1/2)^(h+1+1)/2) := by nlinarith
      have h4 := hsmall (-(i * Real.log 2 + -(n * (1/2)^(h+1+1)/2))) (by linarith)
      have h5 : Real.exp (i * Real.log 2 + -(n * (1/2)^(h+1+1)/2)) * Real.exp (-(i * Real.log 2 + -(n * (1/2)^(h+1+1)/2))) = 1 := by
        rw [← Real.exp_add]; simp
      have h6 := Real.exp_pos (i * Real.log 2 + -(n * (1/2)^(h+1+1)/2))
      nlinarith
    have h7 := mul_le_mul_of_nonneg_left h2 (hG0 (h+1))
    rw [h1]; linarith
  have hex : ∃ h : ℕ, n * (1/2)^(h+1+1) < 2 * i := by
    obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 2 * i / n by positivity) (show (1/2:ℝ) < 1 by norm_num)
    refine ⟨J, ?_⟩
    rw [lt_div_iff₀ hn] at hJ
    have : ((1:ℝ)/2)^(J+1+1) ≤ (1/2)^J := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    nlinarith
  set h0 := Nat.find hex with hh0
  have hs := Nat.find_spec hex
  have hm : ∀ h < h0, 2 * (i:ℝ) ≤ n * (1/2)^(h+1+1) := fun h hh => not_lt.mp (Nat.find_min hex hh)
  have A : ∀ N ≤ h0, ∑ h ∈ Finset.range N, G h ≤ 9 * G N := by
    intro N
    induction N with
    | zero => intro _; simpa using hG0 0
    | succ N ih =>
      intro hN
      rw [Finset.sum_range_succ]
      have := ih (by omega)
      have := up N (hm N (by omega))
      linarith
  have Bd : ∀ j, ∑ h ∈ Finset.range (h0+1+j), G h + 10 * G (h0+1+j) ≤ 20 * B := by
    intro j
    induction j with
    | zero =>
      rw [add_zero, Finset.sum_range_succ]
      have := A h0 le_rfl
      have := hGB h0
      have := hGB (h0+1)
      linarith
    | succ j ih =>
      rw [← add_assoc, Finset.sum_range_succ]
      have hx : n * (1/2)^(h0+1+j+1+1) ≤ i := by
        have h1 : ((1:ℝ)/2)^(h0+1+j+1+1) ≤ (1/2)^(h0+1+1+1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have h2 : ((1:ℝ)/2)^(h0+1+1+1) = (1/2)^(h0+1+1) / 2 := by rw [pow_succ]; ring
        rw [h2] at h1
        have := mul_le_mul_of_nonneg_left h1 hn.le
        linarith
      have := down (h0+1+j) hx
      linarith
  by_cases hN : N ≤ h0
  · have := A N hN; have := hGB N
    show ∑ h ∈ Finset.range N, G h ≤ _
    linarith
  · obtain ⟨j, rfl⟩ : ∃ j, N = h0+1+j := ⟨N - h0 - 1, by omega⟩
    have := Bd j; have := hG0 (h0+1+j)
    show ∑ h ∈ Finset.range _, G h ≤ _
    linarith

theorem lh_rsum (k M : ℕ) : ∑ i ∈ Finset.range M, (if k ≤ i then (1 + ((i-k:ℕ):ℝ)) * (7/10)^(i-k) else 0) +
    (100/9 + 10/3 * ((M-k:ℕ):ℝ)) * (7/10)^(M-k) ≤ 12 := by
  induction M with
  | zero => simp; norm_num
  | succ M ih =>
    rw [Finset.sum_range_succ]
    by_cases h : k ≤ M
    · rw [if_pos h, show M + 1 - k = (M - k) + 1 by omega, pow_succ]
      push_cast
      have : (0:ℝ) < (7/10)^(M-k) := by positivity
      nlinarith
    · rw [if_neg h]
      rw [show M - k = 0 by omega] at ih
      rw [show M + 1 - k = 0 by omega]
      linarith

theorem lh_phi_nonneg (y : ℝ) (hy : 0 < y) : 0 ≤ phi y := by
  unfold phi; have := Real.log_le_sub_one_of_pos hy; linarith

theorem lh_pen_le (n r h : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r) (hh : 1 ≤ h) :
    latticePenalty n r ≤ phi ((n : ℝ) / ((2 : ℝ) ^ (h + 1) * (r : ℝ))) := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro z ⟨h, _, rfl⟩
    apply lh_phi_nonneg
    have : (0:ℝ) < n := by exact_mod_cast hn
    have : (0:ℝ) < r := by exact_mod_cast hr
    positivity
  · exact ⟨h, hh, rfl⟩

noncomputable def lhst (n r : ℕ) : ℝ :=
  (1/2)^r / Real.sqrt r * Real.exp (-(r:ℝ) * latticePenalty n r)

theorem lhg_st (n r h : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r) (hh : 1 ≤ h) :
    lhg ((n:ℝ) * (1/2)^(h+1)) r ≤ lhst n r := by
  have h1 := lh_pen_le n r h hn hr hh
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hr0 : (0:ℝ) < r := by exact_mod_cast hr
  have ey : (n : ℝ) / ((2 : ℝ) ^ (h + 1) * (r : ℝ)) = (n:ℝ) * (1/2)^(h+1) / r := by
    rw [one_div, inv_pow]; field_simp
  rw [ey] at h1
  set x := (n:ℝ) * (1/2)^(h+1) with hx
  have hx0 : 0 < x := by positivity
  have h2 : Real.exp (-(r:ℝ) * phi (x/r)) ≤ Real.exp (-(r:ℝ) * latticePenalty n r) := by
    apply Real.exp_le_exp.mpr; nlinarith
  have h3 : Real.exp (-(r:ℝ) * phi (x/r)) = Real.exp (-x) * Real.exp r * (x/r)^r := by
    have : (x/r)^r = Real.exp (r * Real.log (x/r)) := by
      rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
    rw [this, ← Real.exp_add, ← Real.exp_add]; congr 1
    unfold phi; field_simp; ring
  have h4 := Stirling.le_factorial_stirling r
  have h5 : Real.sqrt r * (r / Real.exp 1)^r ≤ (r.factorial:ℝ) := by
    refine le_trans ?_ h4
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply Real.sqrt_le_sqrt
    have := Real.pi_gt_three
    nlinarith
  have h6 : x^r / (r.factorial:ℝ) ≤ 1 / Real.sqrt r * (Real.exp r * (x/r)^r) := by
    have hs : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) h5).trans (le_of_eq ?_)
    have e : Real.exp r = (Real.exp 1)^r := by rw [← Real.exp_nat_mul]; simp
    rw [e, div_pow, div_pow]
    field_simp
  unfold lhg lhst
  calc _ ≤ (1/2)^r * Real.exp (-x) * (1 / Real.sqrt r * (Real.exp r * (x/r)^r)) :=
        mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = (1/2)^r / Real.sqrt r * (Real.exp (-x) * Real.exp r * (x/r)^r) := by ring
    _ ≤ _ := by rw [← h3]; exact mul_le_mul_of_nonneg_left h2 (by positivity)

theorem lh_prev (k : ℕ → ℕ) (n : ℕ) : previousDate k n = 0 ∨
    (1 ≤ previousDate k n ∧ previousDate k n < n ∧ k (previousDate k n) ≤ k n) := by
  unfold previousDate
  rcases ((Finset.Ico 1 n).filter fun m => k m ≤ k n).eq_empty_or_nonempty with h | h
  · left; rw [h]; rfl
  · right
    obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup _ h id
    rw [he]
    simp only [Finset.mem_filter, Finset.mem_Ico] at hm
    exact ⟨hm.1.1, hm.1.2, hm.2⟩

theorem lh_prev_max (k : ℕ → ℕ) (n m : ℕ) (h1 : 1 ≤ m) (h2 : m < n) (h3 : k m ≤ k n) : m ≤ previousDate k n := by
  unfold previousDate
  exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h1, h2⟩, h3⟩)

noncomputable def lhw (k : ℕ → ℕ) (n : ℕ) : ℝ :=
  min (1 : ℝ) ((k n : ℝ) * ((n : ℝ) - (previousDate k n : ℝ)) / (n : ℝ))

theorem lh_series (k : ℕ → ℕ) (n : ℕ) : seriesTerm k n = lhw k n * lhst n (k n) := by
  unfold seriesTerm lhw lhst; ring

theorem lhw_nonneg (k : ℕ → ℕ) (n : ℕ) : 0 ≤ lhw k n := by
  unfold lhw
  apply le_min zero_le_one
  have : (previousDate k n : ℝ) ≤ n := by
    rcases lh_prev k n with h | h
    · rw [h]; simp
    · exact_mod_cast h.2.1.le
  have : 0 ≤ (n:ℝ) - previousDate k n := by linarith
  positivity

/-- summand in the upper bound -/
noncomputable def lhR (k : ℕ → ℕ) (h i n : ℕ) : ℝ :=
  if 1 ≤ i ∧ k n ≤ i then 3600 * lhg ((n:ℝ) * (1/2)^(h+1)) i *
      min 1 ((i:ℝ) * ((n:ℝ) - previousDate k n) / n) else 0

theorem lhR_sum (k : ℕ → ℕ) (n N : ℕ) (hn : 1 ≤ n) (hkn : 1 ≤ k n) :
    ∑ h ∈ Finset.range N, ∑ i ∈ Finset.range (h+3), lhR k (h+1) i n ≤ 864000 * seriesTerm k n := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hk0 : (0:ℝ) < k n := by exact_mod_cast hkn
  have hw := lhw_nonneg k n
  have hB := fun h hh => lhg_st n (k n) h hn hkn hh
  have hB0 : 0 ≤ lhst n (k n) := (lhg_nonneg _ (by positivity) _).trans (hB 1 le_rfl)
  have hbn : 0 ≤ (n:ℝ) - previousDate k n := by
    have : (previousDate k n : ℝ) ≤ n := by
      rcases lh_prev k n with h | h
      · rw [h]; simp
      · exact_mod_cast h.2.1.le
    linarith
  have hterm : ∀ h i, lhR k h i n ≤ if k n ≤ i then
      3600 * lhw k n * ((1 + ((i - k n:ℕ):ℝ)) * lhg ((n:ℝ) * (1/2)^(h+1)) i) else 0 := by
    intro h i
    unfold lhR
    by_cases hi : k n ≤ i
    · rw [if_pos ⟨by omega, hi⟩, if_pos hi]
      have hg := lhg_nonneg ((n:ℝ) * (1/2)^(h+1)) (by positivity) i
      have h1 : min 1 ((i:ℝ) * ((n:ℝ) - previousDate k n) / n) ≤ (1 + ((i - k n:ℕ):ℝ)) * lhw k n := by
        have hc : (i:ℝ) ≤ (1 + ((i - k n:ℕ):ℝ)) * k n := by
          have : 1 ≤ (k n:ℝ) := by exact_mod_cast hkn
          have h2 : (i:ℝ) = ((i - k n:ℕ):ℝ) + k n := by exact_mod_cast (by omega : i = i - k n + k n)
          have h3 : (0:ℝ) ≤ ((i - k n:ℕ):ℝ) := Nat.cast_nonneg _
          nlinarith
        unfold lhw
        rw [mul_min_of_nonneg _ _ (by positivity)]
        apply min_le_min
        · have h3 : (0:ℝ) ≤ ((i - k n:ℕ):ℝ) := Nat.cast_nonneg _
          linarith
        · rw [← mul_div_assoc, ← mul_assoc]
          gcongr
      calc _ ≤ 3600 * lhg ((n:ℝ) * (1/2)^(h+1)) i * ((1 + ((i - k n:ℕ):ℝ)) * lhw k n) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by ring
    · rw [if_neg (by tauto), if_neg hi]
  have hpos : ∀ h i, 0 ≤ if k n ≤ i then
      3600 * lhw k n * ((1 + ((i - k n:ℕ):ℝ)) * lhg ((n:ℝ) * (1/2)^(h+1)) i) else 0 := by
    intro h i
    have hg := lhg_nonneg ((n:ℝ) * (1/2)^(h+1)) (by positivity) i
    split_ifs <;> positivity
  calc _ ≤ ∑ h ∈ Finset.range N, ∑ i ∈ Finset.range (N+3), (if k n ≤ i then
      3600 * lhw k n * ((1 + ((i - k n:ℕ):ℝ)) * lhg ((n:ℝ) * (1/2)^(h+1+1)) i) else 0) := by
        apply Finset.sum_le_sum
        intro h hh
        rw [Finset.mem_range] at hh
        refine (Finset.sum_le_sum (fun i _ => hterm (h+1) i)).trans ?_
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
        · intro i _ _; exact hpos (h+1) i
    _ = ∑ i ∈ Finset.range (N+3), (if k n ≤ i then
      3600 * lhw k n * ((1 + ((i - k n:ℕ):ℝ)) * ∑ h ∈ Finset.range N, lhg ((n:ℝ) * (1/2)^(h+1+1)) i) else 0) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        split_ifs
        · rw [Finset.mul_sum, Finset.mul_sum]
        · simp
    _ ≤ ∑ i ∈ Finset.range (N+3), 3600 * lhw k n * (20 * lhst n (k n)) *
        (if k n ≤ i then (1 + ((i - k n:ℕ):ℝ)) * (7/10)^(i - k n) else 0) := by
        apply Finset.sum_le_sum
        intro i _
        split_ifs with hi
        · have h1 := lhg_iter n hn0 (k n) _ hB (i - k n)
          rw [show k n + (i - k n) = i by omega] at h1
          have h2 := lhg_sum n hn0 i (by omega) _ h1 N
          calc _ ≤ 3600 * lhw k n * ((1 + ((i - k n:ℕ):ℝ)) * (20 * ((7/10)^(i - k n) * lhst n (k n)))) := by
                gcongr
            _ = _ := by ring
        · simp
    _ ≤ 3600 * lhw k n * (20 * lhst n (k n)) * 12 := by
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have := lh_rsum (k n) (N+3)
        have h2 : (0:ℝ) ≤ (100/9 + 10/3 * ((N+3-k n:ℕ):ℝ)) * (7/10)^(N+3-k n) := by positivity
        linarith
    _ = _ := by rw [lh_series]; ring

theorem lh_intermediate (h : ℕ) (ω : Draw) (j : ℕ) (hj : 1 ≤ j) (n : ℕ) : j ≤ lhC h 0 ω n →
    ∃ t, t ≤ n ∧ lhS 0 ω t = h ∧ lhC h 0 ω t = j := by
  induction n with
  | zero => intro H; rw [lhC_zero] at H; omega
  | succ n ih =>
    intro H
    by_cases h1 : j ≤ lhC h 0 ω n
    · obtain ⟨t, a, b, c⟩ := ih h1; exact ⟨t, by omega, b, c⟩
    · have h2 := lhC_succ h 0 ω n
      by_cases hs : lhS 0 ω (n+1) = h
      · rw [if_pos hs] at h2; exact ⟨n+1, le_rfl, hs, by omega⟩
      · rw [if_neg hs] at h2; omega

theorem lhE_cover (k : ℕ → ℕ) (h : ℕ) (hh : 1 ≤ h) :
    lhE k h 0 ⊆ (⋃ t, lhA h (h+1+1) t) ∪ ⋃ m, ⋃ i ∈ Finset.range (h+2),
      (if 1 ≤ i ∧ k (m+1) ≤ i then lhD h i (previousDate k (m+1)) (m+1) else ∅) := by
  rintro ω ⟨m, h1, h2, h3⟩
  by_cases hc : h + 2 ≤ lhC h 0 ω m
  · left
    obtain ⟨t, a, b, c⟩ := lh_intermediate h ω (h+2) (by omega) m hc
    exact Set.mem_iUnion.mpr ⟨t, b, fun j x y => h1 j x (by omega), c⟩
  · right
    set i := lhC h 0 ω m with hi
    have hex : ∃ n, lhOk h 0 ω n ∧ lhC h 0 ω n = i ∧ k n ≤ i := ⟨m, h1, rfl, h3⟩
    obtain ⟨g1, g2, g3⟩ := Nat.find_spec hex
    have g4 : ∀ n' < Nat.find hex, ¬ _ := fun n' hn' => Nat.find_min hex hn'
    generalize Nat.find hex = n at g1 g2 g3 g4
    cases n with
    | zero => rw [lhC_zero] at g2; omega
    | succ n =>
      refine Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩⟩
      rw [if_pos ⟨h2, g3⟩]
      refine ⟨g1, g2, ?_⟩
      rcases lh_prev k (n+1) with hb | ⟨b1, b2, b3⟩
      · rw [hb, lhC_zero]; omega
      · by_contra hcon
        have := lhC_mono h 0 ω _ _ b2.le
        exact g4 _ b2 ⟨fun j x y => g1 j x (by omega), by omega, by omega⟩

/-- CONVERGENCE estimate -/
theorem lh_conv (k : ℕ → ℕ) (hk : ∀ n : ℕ, 0 < n → 0 < k n)
    (hs : Summable (fun j : ℕ => seriesTerm k (j + 1))) :
    Summable (fun h => drawLaw.real (lhE k (h + 1) 0)) := by
  have hR0 : ∀ h i n, 0 ≤ lhR k h i n := by
    intro h i n
    unfold lhR
    split_ifs
    · have hg := lhg_nonneg ((n:ℝ) * (1/2)^(h+1)) (by positivity) i
      have : 0 ≤ min 1 ((i:ℝ) * ((n:ℝ) - previousDate k n) / n) := by
        apply le_min zero_le_one
        have : (previousDate k n : ℝ) ≤ n := by
          rcases lh_prev k n with h | h
          · rw [h]; simp
          · exact_mod_cast h.2.1.le
        have : 0 ≤ (n:ℝ) - previousDate k n := by linarith
        positivity
      positivity
    · exact le_rfl
  have hE : ∀ h, drawLaw (lhE k (h+1) 0) ≤ ENNReal.ofReal ((1/2)^(h+1+1)) +
      ∑' m, ENNReal.ofReal (∑ i ∈ Finset.range (h+3), lhR k (h+1) i (m+1)) := by
    intro h
    refine (MeasureTheory.measure_mono (lhE_cover k (h+1) (by omega))).trans ?_
    refine (MeasureTheory.measure_union_le _ _).trans (add_le_add ?_ ?_)
    · rw [← MeasureTheory.ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (lh_reach (h+1) (by omega) (h+1+1))
    · refine (MeasureTheory.measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun m => ?_)
      refine (MeasureTheory.measure_biUnion_finset_le _ _).trans ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hR0 _ _ _)]
      apply Finset.sum_le_sum
      intro i hi
      rw [Finset.mem_range] at hi
      unfold lhR
      split_ifs with hc
      · rw [← MeasureTheory.ofReal_measureReal]
        apply ENNReal.ofReal_le_ofReal
        apply lhD_upper (h+1) i _ (m+1) (by omega) hc.1 (by omega)
        rcases lh_prev k (m+1) with hb | hb
        · rw [hb]; omega
        · exact hb.2.1
      · simp
  have hfin : ∑' h, drawLaw (lhE k (h+1) 0) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hE)
    rw [ENNReal.tsum_add, ENNReal.tsum_comm]
    apply ENNReal.add_ne_top.mpr
    constructor
    · have : Summable (fun h : ℕ => ((1:ℝ)/2)^(h+1+1)) := by
        have := (summable_nat_add_iff 2).mpr (summable_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num))
        exact this
      exact this.tsum_ofReal_ne_top
    · refine ne_top_of_le_ne_top (hs.mul_left 864000).tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun m => ?_)
      apply ENNReal.tsum_le_of_sum_range_le
      intro N
      rw [← ENNReal.ofReal_sum_of_nonneg (fun h _ => Finset.sum_nonneg fun i _ => hR0 _ _ _)]
      exact ENNReal.ofReal_le_ofReal (lhR_sum k (m+1) N (by omega) (hk _ (by omega)))
  exact ENNReal.summable_toReal hfin


theorem lh_powsum_lo (i N : ℕ) : (N:ℝ)^(i+1) ≤ ((i:ℝ) + 1) * ∑ s ∈ Finset.range (N+1), (s:ℝ)^i := by
  induction N with
  | zero => simp; positivity
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hT : (0:ℝ) < (N:ℝ) + 1 := by positivity
    have h20 : 1/((N:ℝ)+1) ≤ 1 := by rw [div_le_one hT]; have : (0:ℝ) ≤ N := Nat.cast_nonneg N; linarith
    have h2 := one_add_mul_le_pow (a := -(1/((N:ℝ)+1))) (by linarith) (i+1)
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ ((N:ℝ)+1)^(i+1) by positivity)
    rw [← mul_pow] at h3
    have e1 : ((N:ℝ)+1) * (1 + -(1/((N:ℝ)+1))) = N := by field_simp; ring
    have e2 : ((N:ℝ)+1)^(i+1) * (1 + ((i+1:ℕ):ℝ) * -(1/((N:ℝ)+1))) = ((N:ℝ)+1)^(i+1) - ((i:ℝ)+1) * ((N:ℝ)+1)^i := by
      rw [pow_succ]; push_cast; field_simp; ring
    rw [e1, e2] at h3
    push_cast
    linarith

noncomputable def lhY (h : ℕ) : ℝ := 1 - ((1/2)^(h+1) + 4 * h * ((1/2)^(h+1))^2)

theorem lhY_facts (h : ℕ) (hh : 1 ≤ h) : 1/2 ≤ lhY h ∧ lhY h ≤ 1 := by
  obtain ⟨hv0, hv1⟩ := lh_v_facts h hh
  have h1 := lh_nat_pow h hh
  have e : ((1:ℝ)/2)^h = 2 * (1/2)^(h+1) := by rw [pow_succ]; ring
  rw [e] at h1
  unfold lhY
  set v := ((1:ℝ)/2)^(h+1)
  have h0 : (0:ℝ) ≤ h := Nat.cast_nonneg h
  constructor <;> nlinarith [mul_nonneg h0 hv0.le]

theorem lhu_lower (h : ℕ) (hh : 1 ≤ h) (m : ℕ) :
    (1 - 2 * (1/2)^(h+1)) * lhY h ^ m ≤ lhu h m := by
  obtain ⟨hY0, hY1⟩ := lhY_facts h hh
  obtain ⟨hv0, hv1⟩ := lh_v_facts h hh
  have hn := lh_nat_pow h hh
  have e : ((1:ℝ)/2)^h = 2 * (1/2)^(h+1) := by rw [pow_succ]; ring
  have hself := lhf_self h hh
  have hrat := lhu_ratio' h hh
  have hfar := fun m => lhf_far h m hh
  rw [e] at hn hself
  simp only [e] at hrat
  have hYd : lhY h = 1 - ((1/2)^(h+1) + 4 * h * ((1/2)^(h+1))^2) := rfl
  set v := ((1:ℝ)/2)^(h+1)
  set Y := lhY h
  have hYm : ∀ m, Y^m ≤ 1 := fun m => pow_le_one₀ (by linarith) hY1
  have hstep : ∀ m, Y * lhu h (m+h) ≤ lhu h (m+h+1) := by
    intro m
    have h1 := hrat m h
    have h2 := lhu_nonneg h m
    have h3 := lhu_nonneg h (m+h)
    have h4 := one_add_mul_le_pow (a := -(2*v)) (by linarith) h
    have h0 : (0:ℝ) ≤ h := Nat.cast_nonneg h
    have h5 : (1 - 2*h*v) * lhu h m ≤ lhu h (m+h) := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ h2) h1
      have : 1 - 2*v = 1 + -(2*v) := by ring
      rw [this]; linarith
    have hq : 0 ≤ h * v := by positivity
    have h6 : lhu h m ≤ (1 + 4*h*v) * lhu h (m+h) := by
      have a1 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 1 + 4*(h*v) by linarith)
      have a2 : 1 ≤ (1 + 4*(h*v)) * (1 - 2*(h*v)) := by nlinarith
      have a3 := mul_le_mul_of_nonneg_right a2 h2
      calc lhu h m = 1 * lhu h m := by ring
        _ ≤ _ := a3
        _ = (1 + 4*(h*v)) * ((1 - 2*h*v) * lhu h m) := by ring
        _ ≤ _ := a1
        _ = _ := by ring
    rw [lhu_succ, show m + h + 1 = h + 1 + m by omega, hfar, hYd]
    have h7 := mul_le_mul_of_nonneg_left h6 hv0.le
    nlinarith
  rcases Nat.lt_or_ge m h with H | H
  · rw [lhu_lt h m H]
    have := hYm m
    have : 0 ≤ Y^m := by positivity
    nlinarith
  · obtain ⟨d, rfl⟩ : ∃ d, m = d + h := ⟨m - h, by omega⟩
    induction d with
    | zero =>
      have h1 : lhu h h = 1 - 2*v := by
        obtain ⟨g, rfl⟩ : ∃ g, h = g + 1 := ⟨h - 1, by omega⟩
        rw [lhu_succ, lhu_lt _ g (by omega), hself]
      rw [zero_add, h1]
      have := hYm h
      nlinarith
    | succ d ih =>
      have h1 := ih (by omega)
      have h2 := hstep d
      rw [show d + 1 + h = d + h + 1 by omega, pow_succ]
      have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ Y by linarith)
      calc _ = Y * ((1 - 2*v) * Y^(d+h)) := by ring
        _ ≤ _ := h3.trans h2

theorem lha_lower (h : ℕ) (hh : 1 ≤ h) (i : ℕ) : ∀ N,
    (1/2)^i * ((1/2)^(h+1) * (1 - 2 * (1/2)^(h+1)))^(i+1) * lhY h ^ ((i+1)*(h+2) + N) *
      ((N:ℝ)^i / (i.factorial:ℝ)) ≤ lha h (i+1) ((i+1)*(h+2) + N) := by
  obtain ⟨hY0, hY1⟩ := lhY_facts h hh
  obtain ⟨hv0, hv1⟩ := lh_v_facts h hh
  have hu := lhu_lower h hh
  have hfar := fun m => lhf_far h m hh
  set v := ((1:ℝ)/2)^(h+1)
  set Y := lhY h
  have hYp : 0 < Y := by linarith
  set Z := v * (1 - 2*v) with hZ
  have hZ0 : 0 < Z := mul_pos hv0 (by linarith)
  have hf : ∀ m, Z * Y^m ≤ lhf h (h+1+m) := by
    intro m
    rw [hfar, hZ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hu m) hv0.le
  induction i with
  | zero =>
    intro N
    rw [zero_add, one_mul, lha_one h _ hh, show h + 2 + N = h + 1 + (N + 1) by omega]
    refine le_trans ?_ (hf (N+1))
    have : Y^(h+1+(N+1)) ≤ Y^(N+1) := pow_le_pow_of_le_one hYp.le hY1 (by omega)
    simp
    exact mul_le_mul_of_nonneg_left this hZ0.le
  | succ i ih =>
    intro N
    rw [lha_succ h (i+1) _ hh (by omega)]
    set T := (i+1+1)*(h+2) + N with hT
    have hTe : T = (i+1)*(h+2) + (h+2) + N := by rw [hT]; ring
    have h1 : ∑ s ∈ Finset.range (N+1), lha h (i+1) ((i+1)*(h+2)+s) * (1/2 * lhf h (T - ((i+1)*(h+2)+s) - 1)) ≤
        ∑ t ∈ Finset.range T, lha h (i+1) t * (1/2 * lhf h (T - t - 1)) := by
      rw [← Finset.sum_image (f := fun t => lha h (i+1) t * (1/2 * lhf h (T - t - 1))) (g := fun s => (i+1)*(h+2)+s)
        (by intro a _ b _ hab; simp only at hab; omega)]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro t ht
        rw [Finset.mem_image] at ht
        obtain ⟨s, hs, rfl⟩ := ht
        rw [Finset.mem_range] at hs ⊢
        omega
      · intro t _ _
        have := lha_nonneg h (i+1) t; have := lhf_nonneg h (T - t - 1)
        positivity
    refine le_trans ?_ h1
    have h2 : ∀ s ∈ Finset.range (N+1), (1/2)^(i+1) * Z^(i+1+1) * Y^T / (i.factorial:ℝ) * (s:ℝ)^i ≤
        lha h (i+1) ((i+1)*(h+2)+s) * (1/2 * lhf h (T - ((i+1)*(h+2)+s) - 1)) := by
      intro s hs
      rw [Finset.mem_range] at hs
      have a1 := ih s
      have a2 := hf (N - s)
      rw [show T - ((i+1)*(h+2)+s) - 1 = h + 1 + (N - s) by omega]
      have a3 : Y^T ≤ Y^((i+1)*(h+2)+s) * Y^(N-s) := by
        rw [← pow_add]; exact pow_le_pow_of_le_one hYp.le hY1 (by omega)
      have a4 := mul_le_mul a1 (mul_le_mul_of_nonneg_left a2 (show (0:ℝ) ≤ 1/2 by norm_num)) (by positivity) (lha_nonneg _ _ _)
      refine le_trans ?_ a4
      calc _ ≤ (1/2)^(i+1) * Z^(i+1+1) * (Y^((i+1)*(h+2)+s) * Y^(N-s)) / (i.factorial:ℝ) * (s:ℝ)^i := by gcongr
        _ = _ := by rw [pow_succ _ i, pow_succ Z (i+1)]; ring
    refine le_trans ?_ (Finset.sum_le_sum h2)
    rw [← Finset.mul_sum]
    have h3 := lh_powsum_lo i N
    have h4 : (N:ℝ)^(i+1) / ((i:ℝ)+1) ≤ ∑ s ∈ Finset.range (N+1), (s:ℝ)^i := by
      rw [div_le_iff₀ (by positivity)]; linarith
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h4 (by positivity))
    rw [Nat.factorial_succ]; push_cast
    field_simp

theorem lhe_lower (h m : ℕ) (hh : 1 ≤ h) : 1/4 * lhY h ^ m ≤ lhe h m := by
  obtain ⟨hY0, hY1⟩ := lhY_facts h hh
  obtain ⟨hv0, hv1⟩ := lh_v_facts h hh
  have hu := lhu_lower h hh
  unfold lhe
  cases m with
  | zero => norm_num
  | succ m =>
    rw [if_neg (by omega), Nat.add_sub_cancel, pow_succ]
    have h1 := hu m
    have h2 : 0 ≤ lhY h ^ m := pow_nonneg (by linarith) m
    nlinarith

theorem lh_exp_lo (z : ℝ) (hz : z < 1) : Real.exp (-(z/(1-z))) ≤ 1 - z := by
  have h1 : 0 < 1 - z := by linarith
  have h2 := Real.add_one_le_exp (z/(1-z))
  have h3 : z/(1-z) + 1 = 1/(1-z) := by field_simp; ring
  rw [h3, div_le_iff₀ h1] at h2
  have h4 : Real.exp (-(z/(1-z))) * Real.exp (z/(1-z)) = 1 := by rw [← Real.exp_add]; simp
  have h5 := Real.exp_pos (-(z/(1-z)))
  nlinarith

theorem lh_theta (v H : ℝ) (hv : 0 < v) (hH : 0 ≤ H) (hHv : H * v ≤ 35/100) :
    (v + 4*H*v^2)/(1-(v + 4*H*v^2)) ≤ v + 8*(H+2)*v^2 ∨ 1/2 < v + 4*H*v^2 := by
  by_cases q1 : v + 4*H*v^2 ≤ 1/2
  swap
  · right; linarith
  left
  have q2 : 0 ≤ v + 4*H*v^2 := by positivity
  have p4 : v + 4*H*v^2 ≤ 24/10 * v := by
    have := mul_le_mul_of_nonneg_right hHv hv.le
    linarith
  have p5 : (v + 4*H*v^2)^2 ≤ (24/10*v)^2 := pow_le_pow_left₀ q2 p4 2
  have p3 : (v + 4*H*v^2)/(1-(v + 4*H*v^2)) ≤ (v + 4*H*v^2) + 2*(v + 4*H*v^2)^2 := by
    generalize v + 4*H*v^2 = θ at q1 q2
    rw [div_le_iff₀ (by linarith)]
    have := mul_nonneg (sq_nonneg θ) (show 0 ≤ 1 - 2*θ by linarith)
    linarith
  have p9 : 0 ≤ H * v^2 := by positivity
  have p10 : 0 < v^2 := by positivity
  linarith

set_option maxHeartbeats 2000000 in
theorem lhD_lower (h i b n : ℕ) (hh : 1 ≤ h) (hb : b < n) (hg : 4 * (i+1)^2 * (h+2) ≤ n)
    (hx : (n:ℝ) * (1/2)^(h+1) ≤ 14/10 * ((i:ℝ)+1)) :
    1/16 * Real.exp (-7) * lhg ((n:ℝ) * (1/2)^(h+1)) (i+1) * min 1 (((i+1:ℕ):ℝ) * ((n:ℝ) - b) / n) ≤
      drawLaw.real (lhD h (i+1) b n) := by
  obtain ⟨hY0, hY1⟩ := lhY_facts h hh
  obtain ⟨hv0, hv1⟩ := lh_v_facts h hh
  have ha := lha_lower h hh i
  have he := fun m => lhe_lower h m hh
  have hYd : lhY h = 1 - ((1/2)^(h+1) + 4 * h * ((1/2)^(h+1))^2) := rfl
  rw [lhD_prob h _ b n hh (by omega)]
  set v := ((1:ℝ)/2)^(h+1)
  set Y := lhY h
  have hYp : 0 < Y := by linarith
  have hbn : (b:ℝ) < n := by exact_mod_cast hb
  have hn : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set I : ℝ := (i:ℝ) + 1 with hI
  have hI1 : 1 ≤ I := by rw [hI]; have : (0:ℝ) ≤ i := Nat.cast_nonneg i; linarith
  have hgR : 4 * I^2 * ((h:ℝ)+2) ≤ n := by rw [hI]; exact_mod_cast hg
  have hh1 : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hIv : I * ((h:ℝ)+2) * v ≤ 35/100 := by
    have h1 : 4 * I^2 * ((h:ℝ)+2) * v ≤ 14/10 * I := (mul_le_mul_of_nonneg_right hgR hv0.le).trans hx
    have h2 : I * (4 * (I * ((h:ℝ)+2) * v)) ≤ I * (14/10) := by linarith
    have := le_of_mul_le_mul_left h2 (by linarith)
    linarith
  -- the window
  set c := n / (2*(i+1)) with hc
  have hc2 : c * (2*(i+1)) ≤ n := Nat.div_mul_le_self _ _
  have hc3 : n < (c+1) * (2*(i+1)) := by
    have := Nat.lt_div_mul_add (a := n) (b := 2*(i+1)) (by omega)
    rw [← hc] at this; linarith
  have hc2R : (c:ℝ) * (2*I) ≤ n := by rw [hI]; exact_mod_cast hc2
  have hc3R : (n:ℝ) < ((c:ℝ)+1) * (2*I) := by rw [hI]; exact_mod_cast hc3
  have hcn : (n:ℝ) / (4*I) ≤ c := by
    rw [div_le_iff₀ (by positivity)]
    have h12 : 12 * I ≤ n := by nlinarith
    linarith
  have hcle : c ≤ n := Nat.div_le_self _ _
  have hz : ∀ t ∈ Finset.Ioc (max b (n - c)) n,
      1/4 * ((1/2)^i * (v * (1 - 2*v))^(i+1) * Y^n / (i.factorial:ℝ)) * (Real.exp (-3) * (n:ℝ)^i) ≤
        lha h (i+1) t * lhe h (n-t) := by
    intro t ht
    rw [Finset.mem_Ioc, max_lt_iff] at ht
    obtain ⟨⟨t1, t2⟩, t3⟩ := ht
    have t2R : (n:ℝ) ≤ t + c := by exact_mod_cast (by omega : n ≤ t + c)
    have hq : (n:ℝ) * (1 - 3/(4*I)) ≤ (t:ℝ) - (I * ((h:ℝ)+2)) := by
      have e1 : (n:ℝ) * (1 - 3/(4*I)) = n - n/(2*I) - n/(4*I) := by field_simp; ring
      have e2 : (c:ℝ) ≤ n/(2*I) := by rw [le_div_iff₀ (by positivity)]; exact hc2R
      have e3 : I * ((h:ℝ)+2) ≤ n/(4*I) := by rw [le_div_iff₀ (by positivity)]; linarith
      rw [e1]; linarith
    have hz1 : 3/(4*I) ≤ 3/4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hq0 : 0 < (t:ℝ) - (I * ((h:ℝ)+2)) := lt_of_lt_of_le (mul_pos hn (by linarith)) hq
    have htN : (i+1)*(h+2) < t := by
      have : I * ((h:ℝ)+2) < t := by linarith
      rw [hI] at this; exact_mod_cast this
    obtain ⟨N, rfl⟩ : ∃ N, t = (i+1)*(h+2) + N := ⟨t - (i+1)*(h+2), by omega⟩
    have hNq : (((i+1)*(h+2)+N : ℕ):ℝ) - I * ((h:ℝ)+2) = N := by push_cast; rw [hI]; ring
    rw [hNq] at hq
    have hpow : Real.exp (-3) * (n:ℝ)^i ≤ (N:ℝ)^i := by
      have p1 : ((n:ℝ) * (1 - 3/(4*I)))^i ≤ (N:ℝ)^i := pow_le_pow_left₀ (mul_nonneg hn.le (by linarith)) hq i
      refine le_trans ?_ p1
      rw [mul_pow, mul_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have p2 := lh_exp_lo (3/(4*I)) (by linarith)
      refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le p2 i)
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have p3 : 3/(4*I)/(1 - 3/(4*I)) ≤ 3/I := by
        have : 1/4 ≤ 1 - 3/(4*I) := by linarith
        rw [div_le_iff₀ (by linarith)]
        have e : 3/(4*I) = 3/I * (1/4) := by field_simp
        calc 3/(4*I) = 3/I * (1/4) := e
          _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
      have p4 : (i:ℝ) * (3/I) ≤ 3 := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; rw [hI]; linarith
      have p5 := mul_le_mul_of_nonneg_left p3 (Nat.cast_nonneg (α := ℝ) i)
      linarith
    have a1 := ha N
    have a2 := he (n - ((i+1)*(h+2)+N))
    have hZ0 : 0 < v * (1 - 2*v) := mul_pos hv0 (by linarith)
    refine le_trans ?_ (mul_le_mul a1 a2 (by positivity) (lha_nonneg _ _ _))
    have e : Y^n = Y^((i+1)*(h+2)+N) * Y^(n - ((i+1)*(h+2)+N)) := by rw [← pow_add]; congr 1; omega
    calc _ ≤ 1/4 * ((1/2)^i * (v * (1 - 2*v))^(i+1) * Y^n / (i.factorial:ℝ)) * (N:ℝ)^i :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by rw [e]; ring
  have hsub : ∑ t ∈ Finset.Ioc (max b (n - c)) n, lha h (i+1) t * lhe h (n-t) ≤
      ∑ t ∈ Finset.Ioc b n, lha h (i+1) t * lhe h (n-t) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro t ht
      rw [Finset.mem_Ioc, max_lt_iff] at ht
      exact Finset.mem_Ioc.mpr ⟨ht.1.1, ht.2⟩
    · intro t _ _
      have a1 := lha_nonneg h (i+1) t
      have a2 : 0 ≤ lhe h (n-t) := le_trans (by positivity) (he (n-t))
      positivity
  refine le_trans ?_ hsub
  refine le_trans ?_ (Finset.sum_le_sum hz)
  rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
  set w := min 1 (((i+1:ℕ):ℝ) * ((n:ℝ) - b) / n) with hw
  have hw0 : 0 ≤ w := by
    apply le_min zero_le_one
    have : 0 ≤ (n:ℝ) - b := by linarith
    positivity
  have hcount : (n:ℝ)/(4*I) * w ≤ ((n - max b (n-c) : ℕ):ℝ) := by
    rcases le_total b (n-c) with H | H
    · rw [max_eq_right H, Nat.sub_sub_self hcle]
      have : (n:ℝ)/(4*I) * w ≤ (n:ℝ)/(4*I) * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      linarith
    · rw [max_eq_left H, Nat.cast_sub hb.le]
      have h1 : (n:ℝ)/(4*I) * w ≤ (n:ℝ)/(4*I) * (((i+1:ℕ):ℝ) * ((n:ℝ) - b) / n) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      have h2 : (n:ℝ)/(4*I) * (((i+1:ℕ):ℝ) * ((n:ℝ) - b) / n) = ((n:ℝ) - b)/4 := by
        push_cast; rw [← hI]; field_simp
      rw [h2] at h1; linarith
  have hYn : Real.exp (-((n:ℝ)*v)) * Real.exp (-4) ≤ Y^n := by
    set θ := v + 4*h*v^2 with hθ
    have q0 : 0 ≤ h * v := by positivity
    have q3 : (h:ℝ)*v ≤ 35/100 := by nlinarith
    have q1 : θ ≤ 1/2 := by linarith
    have q2 : 0 ≤ θ := by positivity
    have p2 := lh_exp_lo θ (by linarith)
    rw [hYd]
    refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le p2 n)
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have p6 : θ/(1-θ) ≤ v + 8*((h:ℝ)+2)*v^2 := (lh_theta v h hv0 (by linarith) q3).resolve_right (by linarith)
    have p7 := mul_le_mul_of_nonneg_left p6 hn.le
    have p8 : (n:ℝ) * (8*((h:ℝ)+2)*v^2) ≤ 4 := by
      have : (n:ℝ) * v * (8*((h:ℝ)+2)*v) ≤ 14/10*I * (8*((h:ℝ)+2)*v) := mul_le_mul_of_nonneg_right hx (by positivity)
      have e9 : 14/10*I * (8*((h:ℝ)+2)*v) = 112/10 * (I * ((h:ℝ)+2) * v) := by ring
      have e10 : (n:ℝ) * (8*((h:ℝ)+2)*v^2) = (n:ℝ) * v * (8*((h:ℝ)+2)*v) := by ring
      rw [e10]; rw [e9] at this; linarith
    linarith
  have hZI : 1/2 * v^(i+1) ≤ (v * (1 - 2*v))^(i+1) := by
    rw [mul_pow, mul_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have := one_add_mul_le_pow (a := -(2*v)) (by linarith) (i+1)
    rw [← sub_eq_add_neg] at this
    refine le_trans ?_ this
    push_cast; rw [← hI]
    have q0 : 0 ≤ I * v := by positivity
    nlinarith
  have hZ0 : 0 < v * (1 - 2*v) := mul_pos hv0 (by linarith)
  have e7 : Real.exp (-7) = Real.exp (-3) * Real.exp (-4) := by rw [← Real.exp_add]; norm_num
  unfold lhg
  calc _ = (n:ℝ)/(4*I) * w * (1/4 * ((1/2)^i * (1/2 * v^(i+1)) * (Real.exp (-((n:ℝ)*v)) * Real.exp (-4)) / (i.factorial:ℝ)) * (Real.exp (-3) * (n:ℝ)^i)) := by
        rw [e7, Nat.factorial_succ, mul_pow, pow_succ (1/2:ℝ), pow_succ (n:ℝ)]; push_cast; rw [← hI]
        field_simp; ring
    _ ≤ (n:ℝ)/(4*I) * w * (1/4 * ((1/2)^i * (v * (1 - 2*v))^(i+1) * Y^n / (i.factorial:ℝ)) * (Real.exp (-3) * (n:ℝ)^i)) := by
        gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right hcount (by positivity)

def lhHc (c h T : ℕ) : Set Draw := {ω | lhS c ω T = h ∧ ∀ j < T, lhS c ω j < h}

theorem lhHc_meas (c h T : ℕ) : MeasurableSet (lhHc c h T) := by
  have : lhHc c h T = {ω | lhS c ω T = h} ∩ ⋂ j, ⋂ (_ : j < T), {ω | lhS c ω j < h} := by
    ext ω; simp [lhHc]
  rw [this]
  exact (measurableSet_eq_fun (lhS_meas c T) measurable_const).inter
    (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => measurableSet_lt (lhS_meas c j) measurable_const)

theorem lhHc_dep (c h T : ℕ) : lhDep T (lhHc c h T) := by
  intro ω ω' H
  show (_ ∧ _) ↔ (_ ∧ _)
  rw [lhS_congr c ω ω' T H]
  refine and_congr Iff.rfl (forall_congr' fun j => forall_congr' fun hj => ?_)
  rw [lhS_congr c ω ω' j (fun i hi => H i (by omega))]

theorem lhHc_disj (c h s t : ℕ) (hst : s ≠ t) : Disjoint (lhHc c h s) (lhHc c h t) := by
  rw [Set.disjoint_left]
  rintro ω ⟨h1, h2⟩ ⟨h3, h4⟩
  rcases lt_or_gt_of_ne hst with h | h
  · have := h4 s h; omega
  · have := h2 t h; omega

def lhNx (c h : ℕ) : Set Draw := ⋃ T, (lhHc c h T ∩ lhSh T ⁻¹' {ω | lhHd ω 0})

theorem lhNx_meas (c h : ℕ) : MeasurableSet (lhNx c h) :=
  MeasurableSet.iUnion fun T => (lhHc_meas c h T).inter (lh_sh_meas T (lh_hd_meas 0))

theorem lhS_mono0 (c : ℕ) (ω : Draw) (n : ℕ) : lhS 0 ω n ≤ lhS c ω n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => simp only [lhS]; split_ifs <;> omega

theorem lhNx_prob (c h : ℕ) (hc : c < h) : drawLaw.real (lhNx c h) = 1/2 := by
  have H1 := lh_decomp (lhHc c h) (fun _ => {ω | lhHd ω 0}) _ (lhHc_meas c h) (fun _ => lh_hd_meas 0)
    (lhHc_dep c h) (lhHc_disj c h) rfl
  have H2 := lh_decomp (lhHc c h) (fun _ => Set.univ) _ (lhHc_meas c h) (fun _ => MeasurableSet.univ)
    (lhHc_dep c h) (lhHc_disj c h) rfl
  have p1 : drawLaw.real {ω | lhHd ω 0} = 1/2 := by
    rw [MeasureTheory.measureReal_def, lh_hd_prob]; simp
  simp only [p1] at H1
  simp only [Set.preimage_univ, Set.inter_univ, MeasureTheory.probReal_univ, mul_one] at H2
  have hfull : drawLaw (⋃ T, lhHc c h T) = 1 := by
    have hae : ∀ᵐ ω ∂drawLaw, ω ∈ ⋃ T, lhHc c h T := by
      filter_upwards [lh_unbdd] with ω hω
      obtain ⟨n, hn⟩ := hω h
      have hex : ∃ t, h ≤ lhS c ω t := ⟨n, hn.le.trans (lhS_mono0 c ω n)⟩
      have h1 := Nat.find_spec hex
      have h2 : ∀ i < Nat.find hex, lhS c ω i < h := fun i hi => not_le.mp (Nat.find_min hex hi)
      generalize Nat.find hex = t at h1 h2
      refine Set.mem_iUnion.mpr ⟨t, ?_, h2⟩
      cases t with
      | zero => simp [lhS] at h1; omega
      | succ t =>
        have := h2 t (by omega)
        have : lhS c ω (t + 1) ≤ lhS c ω t + 1 := by simp only [lhS]; split_ifs <;> omega
        omega
    exact (MeasureTheory.measure_congr (Filter.eventuallyEq_univ.mpr hae)).trans MeasureTheory.measure_univ
  have h3 := H1.unique (H2.mul_right (1/2))
  unfold lhNx
  rw [h3, MeasureTheory.measureReal_def, hfull]; simp

def lhFin (h j : ℕ) : Set Draw := ⋃ T, (lhA h j T ∩ {ω | lhHd ω T})

theorem lhFin_meas (h j : ℕ) : MeasurableSet (lhFin h j) :=
  MeasurableSet.iUnion fun T => (lhA_meas h j T).inter (lh_hd_meas T)

theorem lhFin_unique (h i j : ℕ) (ω : Draw) (h1 : ω ∈ lhFin h i) (h2 : ω ∈ lhFin h j) : i = j := by
  obtain ⟨T, ⟨a1, a2, a3⟩, a4⟩ := Set.mem_iUnion.mp h1
  obtain ⟨T', ⟨b1, b2, b3⟩, b4⟩ := Set.mem_iUnion.mp h2
  have key : ∀ t, lhS 0 ω t = h → lhHd ω t → lhS 0 ω (t+1) = h + 1 := by
    intro t x y
    have y' : lhHd ω t := y
    simp [lhS, y', x]
  rcases lt_trichotomy T T' with H | H | H
  · have := b2 (T+1) (by omega) (by omega)
    rw [key T a1 a4] at this; omega
  · subst H; omega
  · have := a2 (T'+1) (by omega) (by omega)
    rw [key T' b1 b4] at this; omega

theorem lh_fin_aux (h i c n : ℕ) (ω : Draw) (hc : c < h) (h1 : lhOk h 0 ω n) (h2 : lhC h 0 ω n = i)
    (h3 : lhS 0 ω n = c) (h4 : lhSh n ω ∈ lhNx c h) : ω ∈ lhFin h (i+1) := by
  obtain ⟨T, ⟨a1, a2⟩, a3⟩ := Set.mem_iUnion.mp h4
  obtain ⟨T, rfl⟩ : ∃ s, T = s + 1 := by
    cases T with
    | zero => simp [lhS] at a1; omega
    | succ s => exact ⟨s, rfl⟩
  refine Set.mem_iUnion.mpr ⟨n + (T+1), ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [lhS_add, h3]; exact a1
  · rw [lhOk_add, h3]
    refine ⟨h1, fun j _ hj => ?_⟩
    rcases Nat.eq_or_lt_of_le hj with H | H
    · rw [H, a1]
    · exact (a2 j H).le
  · rw [lhC_add, h3, h2, lhC_succ, if_pos a1, lhC_eq_zero]
    intro j _ hj
    exact (a2 j (by omega)).ne
  · have e : lhHd (lhSh (T+1) (lhSh n ω)) 0 = lhHd ω (n + (T+1)) := by
      unfold lhHd lhSh; rw [show 0 + (T+1) + n = n + (T+1) by omega]
    have a3' : lhHd (lhSh (T+1) (lhSh n ω)) 0 := a3
    rw [e] at a3'; exact a3'

theorem lh_fin_quarter (h i b n : ℕ) (hh : 1 ≤ h) (hb : b < n) :
    1/4 * drawLaw.real (lhD h i b n) ≤ drawLaw.real (lhD h i b n ∩ lhFin h (i+1)) := by
  let P : ℕ → Set Draw := fun c => lhD h i b n ∩ {ω | lhS 0 ω n = c}
  let N : ℕ → Set Draw := fun c => if c < h then lhNx c h else lhW (lhNx 0 h)
  have hPm : ∀ c, MeasurableSet (P c) := fun c =>
    (lhD_meas h i b n).inter (measurableSet_eq_fun (lhS_meas 0 n) measurable_const)
  have hNm : ∀ c, MeasurableSet (N c) := fun c => by
    show MeasurableSet (if c < h then lhNx c h else lhW (lhNx 0 h))
    split_ifs; exacts [lhNx_meas c h, lhW_meas _ (lhNx_meas 0 h)]
  have hNp : ∀ c, 1/4 ≤ drawLaw.real (N c) := fun c => by
    show 1/4 ≤ drawLaw.real (if c < h then lhNx c h else lhW (lhNx 0 h))
    split_ifs with hc
    · rw [lhNx_prob c h hc]; norm_num
    · rw [lhW_prob _ (lhNx_meas 0 h), lhNx_prob 0 h (by omega)]; norm_num
  have hPd : ∀ c, lhDep n (P c) := by
    intro c ω ω' H
    show ((_ ∧ _ ∧ _) ∧ _) ↔ ((_ ∧ _ ∧ _) ∧ _)
    rw [lhOk_congr h 0 ω ω' n H, lhC_congr h 0 ω ω' n H, lhC_congr h 0 ω ω' b (fun i hi => H i (by omega))]
    show (_ ∧ lhS 0 ω n = c) ↔ (_ ∧ lhS 0 ω' n = c)
    rw [lhS_congr 0 ω ω' n H]
  have hdisj : ∀ a c, a ≠ c → Disjoint (P a) (P c) := by
    intro a c hac
    rw [Set.disjoint_left]
    rintro ω ⟨_, h1⟩ ⟨_, h2⟩
    have h1' : lhS 0 ω n = a := h1
    have h2' : lhS 0 ω n = c := h2
    omega
  have hU : lhD h i b n = ⋃ c ∈ Finset.range (h+1), P c := by
    ext ω
    constructor
    · intro hω
      have := hω.1 n (by omega) le_rfl
      exact Set.mem_iUnion.mpr ⟨lhS 0 ω n, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr (by omega), hω, rfl⟩⟩
    · intro hω
      obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hω
      obtain ⟨_, hc⟩ := Set.mem_iUnion.mp hc
      exact hc.1
  have e1 : drawLaw.real (lhD h i b n) = ∑ c ∈ Finset.range (h+1), drawLaw.real (P c) := by
    conv_lhs => rw [hU]
    exact MeasureTheory.measureReal_biUnion_finset (fun a _ c _ hac => hdisj a c hac) (fun c _ => hPm c)
  have hsub : (⋃ c ∈ Finset.range (h+1), (P c ∩ lhSh n ⁻¹' N c)) ⊆ lhD h i b n ∩ lhFin h (i+1) := by
    intro ω hω
    obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hω
    obtain ⟨hcr, ⟨hD, hS⟩, hN⟩ := Set.mem_iUnion.mp hc
    rw [Finset.mem_range] at hcr
    have hS' : lhS 0 ω n = c := hS
    refine ⟨hD, ?_⟩
    by_cases hch : c < h
    · have hN' : lhSh n ω ∈ (if c < h then lhNx c h else lhW (lhNx 0 h)) := hN
      rw [if_pos hch] at hN'
      exact lh_fin_aux h i c n ω hch hD.1 hD.2.1 hS' hN'
    · have hN' : lhSh n ω ∈ (if c < h then lhNx c h else lhW (lhNx 0 h)) := hN
      rw [if_neg hch] at hN'
      obtain ⟨t1, t2⟩ := (lhW_mem _ n ω).mp hN'
      have hS1 : lhS 0 ω (n+1) = 0 := by simp [lhS, t1]
      apply lh_fin_aux h i 0 (n+1) ω (by omega) _ _ hS1 t2
      · intro j a b
        by_cases hj : j ≤ n
        · exact hD.1 j a hj
        · rw [show j = n + 1 by omega, hS1]; omega
      · rw [lhC_succ, hS1, if_neg (by omega), hD.2.1, add_zero]
  refine le_trans ?_ (MeasureTheory.measureReal_mono hsub (MeasureTheory.measure_ne_top _ _))
  rw [MeasureTheory.measureReal_biUnion_finset (fun a _ c _ hac => (hdisj a c hac).mono Set.inter_subset_left Set.inter_subset_left)
    (fun c _ => (hPm c).inter (lh_sh_meas n (hNm c))), e1, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro c _
  rw [lh_markovR n _ _ (hPm c) (hNm c) (hPd c), mul_comm]
  exact mul_le_mul_of_nonneg_left (hNp c) MeasureTheory.measureReal_nonneg

theorem lh_quarter (k : ℕ → ℕ) (h : ℕ) (hh : 1 ≤ h) (F : Finset ℕ) (hF : ∀ n ∈ F, 1 ≤ n ∧ 1 ≤ k n) :
    ∑ n ∈ F, drawLaw.real (lhD h (k n) (previousDate k n) n) ≤ 4 * drawLaw.real (lhE k h 0) := by
  let D : ℕ → Set Draw := fun n => lhD h (k n) (previousDate k n) n ∩ lhFin h (k n + 1)
  have hbn : ∀ n ∈ F, previousDate k n < n := by
    intro n hn
    have := (hF n hn).1
    rcases lh_prev k n with hb | hb
    · omega
    · exact hb.2.1
  have key : ∀ a ∈ F, ∀ c ∈ F, a < c → Disjoint (D a) (D c) := by
    intro a ha c hc hac
    rw [Set.disjoint_left]
    rintro ω ⟨⟨x1, x2, x3⟩, x4⟩ ⟨⟨y1, y2, y3⟩, y4⟩
    have e := lhFin_unique h _ _ ω x4 y4
    have h1 := lh_prev_max k c a (hF a ha).1 hac (by omega)
    have h2 := lhC_mono h 0 ω a _ h1
    omega
  have hdis : (↑F : Set ℕ).PairwiseDisjoint D := by
    intro a ha c hc hac
    rcases lt_or_gt_of_ne hac with H | H
    · exact key a ha c hc H
    · exact (key c hc a ha H).symm
  have hsub : (⋃ n ∈ F, D n) ⊆ lhE k h 0 := by
    intro ω hω
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hω
    obtain ⟨hnF, ⟨x1, x2, x3⟩, _⟩ := Set.mem_iUnion.mp hn
    have := (hF n hnF).2
    exact ⟨n, x1, by omega, by omega⟩
  have h1 := MeasureTheory.measureReal_mono hsub (MeasureTheory.measure_ne_top drawLaw _)
  rw [MeasureTheory.measureReal_biUnion_finset hdis (fun n _ => (lhD_meas _ _ _ _).inter (lhFin_meas _ _))] at h1
  have h2 : ∑ n ∈ F, 1/4 * drawLaw.real (lhD h (k n) (previousDate k n) n) ≤ ∑ n ∈ F, drawLaw.real (D n) :=
    Finset.sum_le_sum fun n hn => lh_fin_quarter h (k n) _ n hh (hbn n hn)
  rw [← Finset.mul_sum] at h2
  linarith

theorem lh_stir_up (r : ℕ) (hr : 1 ≤ r) :
    (r.factorial:ℝ) ≤ Real.exp 1 * (Real.sqrt r * (r / Real.exp 1)^r) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have h1 := Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  simp only [Function.comp, Nat.succ_eq_add_one, zero_add, Stirling.stirlingSeq_one] at h1
  unfold Stirling.stirlingSeq at h1
  have hr0 : (0:ℝ) < ((m+1:ℕ):ℝ) := by positivity
  rw [div_le_iff₀ (by positivity)] at h1
  refine h1.trans (le_of_eq ?_)
  rw [Real.sqrt_mul (by norm_num)]
  have : Real.sqrt 2 ≠ 0 := by positivity
  field_simp

theorem lhst_le (n r h : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r) (hh : 1 ≤ h)
    (h1 : (n:ℝ) * (1/2)^(h+1) ≤ 2 * r * Real.log 2)
    (h2 : ∀ g, 1 ≤ g → g < h → 2 * r * Real.log 2 < (n:ℝ) * (1/2)^(g+1)) :
    lhst n r ≤ 3 * lhg ((n:ℝ) * (1/2)^(h+1)) r := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hr0 : (0:ℝ) < r := by exact_mod_cast hr
  let y : ℕ → ℝ := fun g => (n:ℝ) * (1/2)^(g+1) / r
  have hy0 : ∀ g, 0 < y g := fun g => by show 0 < (n:ℝ) * (1/2)^(g+1) / r; positivity
  have hys : ∀ g, y (g+1) = y g / 2 := fun g => by
    show (n:ℝ) * (1/2)^(g+1+1) / r = (n:ℝ) * (1/2)^(g+1) / r / 2
    rw [lhx_succ]; ring
  have hphi : ∀ g, phi (y g) - phi (y (g+1)) = y g / 2 - Real.log 2 := by
    intro g
    rw [hys]; unfold phi
    rw [Real.log_div (hy0 g).ne' (by norm_num)]; ring
  have hyh : y h ≤ 2 * Real.log 2 := by
    show (n:ℝ) * (1/2)^(h+1) / r ≤ _
    rw [div_le_iff₀ hr0]; linarith
  have up : ∀ d, y (h+d) ≤ 2 * Real.log 2 ∧ phi (y h) ≤ phi (y (h+d)) := by
    intro d
    induction d with
    | zero => exact ⟨hyh, le_rfl⟩
    | succ d ih =>
      have a := hphi (h+d); have b := hys (h+d); have c := hy0 (h+d)
      rw [← add_assoc]
      exact ⟨by rw [b]; linarith [ih.1], by linarith [ih.1, ih.2]⟩
  have down : ∀ d g, 1 ≤ g → g + d = h → phi (y h) ≤ phi (y g) := by
    intro d
    induction d with
    | zero => intro g _ hg; rw [show g = h by omega]
    | succ d ih =>
      intro g hg1 hg
      have a := ih (g+1) (by omega) (by omega)
      have b := hphi g
      have c : 2 * Real.log 2 < y g := by
        show _ < (n:ℝ) * (1/2)^(g+1) / r
        rw [lt_div_iff₀ hr0]; have := h2 g hg1 (by omega); linarith
      linarith
  have hpen : phi (y h) ≤ latticePenalty n r := by
    unfold latticePenalty
    apply le_csInf
    · exact ⟨phi ((n : ℝ) / ((2 : ℝ) ^ (1 + 1) * (r : ℝ))), 1, le_rfl, rfl⟩
    rintro z ⟨g, hg, rfl⟩
    have ey : (n : ℝ) / ((2 : ℝ) ^ (g + 1) * (r : ℝ)) = y g := by
      show _ = (n:ℝ) * (1/2)^(g+1) / r
      rw [one_div, inv_pow]; field_simp
    rw [ey]
    rcases le_total h g with H | H
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le H; exact (up d).2
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le H; exact down d g hg hd.symm
  have hyx : y h = (n:ℝ) * (1/2)^(h+1) / r := rfl
  rw [hyx] at hpen
  set x := (n:ℝ) * (1/2)^(h+1) with hx
  have hx0 : 0 < x := by positivity
  have a2 : Real.exp (-(r:ℝ) * latticePenalty n r) ≤ Real.exp (-(r:ℝ) * phi (x/r)) := by
    apply Real.exp_le_exp.mpr; nlinarith
  have a3 : Real.exp (-(r:ℝ) * phi (x/r)) = Real.exp (-x) * Real.exp r * (x/r)^r := by
    have : (x/r)^r = Real.exp (r * Real.log (x/r)) := by
      rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
    rw [this, ← Real.exp_add, ← Real.exp_add]; congr 1
    unfold phi; field_simp; ring
  have a5 := lh_stir_up r hr
  have hs : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
  have a6 : 1 / Real.sqrt r * (Real.exp r * (x/r)^r) ≤ Real.exp 1 * (x^r / (r.factorial:ℝ)) := by
    have b1 : Real.exp 1 * (x^r / (Real.exp 1 * (Real.sqrt r * (r / Real.exp 1)^r))) ≤ Real.exp 1 * (x^r / (r.factorial:ℝ)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) a5) (by positivity)
    refine le_trans (le_of_eq ?_) b1
    have e : Real.exp r = (Real.exp 1)^r := by rw [← Real.exp_nat_mul]; simp
    rw [e, div_pow, div_pow]
    field_simp
  have a7 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  unfold lhg lhst
  calc _ ≤ (1/2)^r / Real.sqrt r * (Real.exp (-x) * Real.exp r * (x/r)^r) := by
        rw [← a3]; exact mul_le_mul_of_nonneg_left a2 (by positivity)
    _ = (1/2)^r * Real.exp (-x) * (1 / Real.sqrt r * (Real.exp r * (x/r)^r)) := by ring
    _ ≤ (1/2)^r * Real.exp (-x) * (Real.exp 1 * (x^r / (r.factorial:ℝ))) := mul_le_mul_of_nonneg_left a6 (by positivity)
    _ ≤ (1/2)^r * Real.exp (-x) * (3 * (x^r / (r.factorial:ℝ))) := by gcongr
    _ = _ := by ring

theorem lh_natpow (L : ℕ) (hL : 17 ≤ L) : 16 * L^2 * (L+2) ≤ 2^L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ 2 n]
    have h1 : (n+1)^2 * (n+1+2) ≤ 2 * (n^2 * (n+2)) := by nlinarith [mul_le_mul hn hn (by omega) (by omega)]
    calc _ = 16 * ((n+1)^2 * (n+1+2)) := by ring
      _ ≤ 16 * (2 * (n^2 * (n+2))) := Nat.mul_le_mul_left _ h1
      _ = (16 * n^2 * (n+2)) * 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ih

theorem lh_perdate (k : ℕ → ℕ) (n : ℕ) (hn : 131072 ≤ n) (hkn : 1 ≤ k n) :
    ∃ h, 1 ≤ h ∧ ((1/2:ℝ)^(k n) ≤ 4 * (1 / (n:ℝ)^2) ∨
      seriesTerm k n ≤ 48 * Real.exp 7 * drawLaw.real (lhD h (k n) (previousDate k n) n)) := by
  have hl2 := Real.log_two_lt_d9
  have hl3 := Real.log_two_gt_d9
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk1 : (1:ℝ) ≤ k n := by exact_mod_cast hkn
  have hex : ∃ h : ℕ, 1 ≤ h ∧ (n:ℝ) * (1/2)^(h+1) ≤ 2 * (k n) * Real.log 2 := by
    obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 1 / n by positivity) (show (1/2:ℝ) < 1 by norm_num)
    refine ⟨J+1, by omega, ?_⟩
    rw [lt_div_iff₀ hn0] at hJ
    have : ((1:ℝ)/2)^(J+1+1) ≤ (1/2)^J := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    nlinarith
  obtain ⟨g1, g2⟩ := Nat.find_spec hex
  have g3 : ∀ g < Nat.find hex, ¬ _ := fun g hg => Nat.find_min hex hg
  generalize Nat.find hex = h at g1 g2 g3
  have g4 : ∀ g, 1 ≤ g → g < h → 2 * (k n) * Real.log 2 < (n:ℝ) * (1/2)^(g+1) := by
    intro g a b
    have := g3 g b
    by_contra hcon
    exact this ⟨a, not_lt.mp hcon⟩
  refine ⟨h, g1, ?_⟩
  by_cases hg : 4 * (k n)^2 * (h+2) ≤ n
  · right
    have hst := lhst_le n (k n) h (by omega) hkn g1 g2 g4
    have hw := lhw_nonneg k n
    have hbn : previousDate k n < n := by
      rcases lh_prev k n with hb | hb
      · omega
      · exact hb.2.1
    obtain ⟨i, hi⟩ : ∃ i, k n = i + 1 := ⟨k n - 1, by omega⟩
    have hiR : (k n : ℝ) = (i:ℝ) + 1 := by rw [hi]; push_cast; rfl
    have hlow := lhD_lower h i (previousDate k n) n g1 hbn (by rw [← hi]; exact hg)
      (by rw [← hiR]; nlinarith)
    rw [← hi] at hlow
    rw [lh_series]
    have e7 : Real.exp 7 * Real.exp (-7) = 1 := by rw [← Real.exp_add]; simp
    have h1 := mul_le_mul_of_nonneg_left hlow (show 0 ≤ 48 * Real.exp 7 by positivity)
    refine le_trans ?_ h1
    calc _ ≤ lhw k n * (3 * lhg ((n:ℝ) * (1/2)^(h+1)) (k n)) := mul_le_mul_of_nonneg_left hst hw
      _ = (Real.exp 7 * Real.exp (-7)) * (3 * lhg ((n:ℝ) * (1/2)^(h+1)) (k n) * lhw k n) := by rw [e7]; ring
      _ = _ := by unfold lhw; ring
  · left
    set L := Nat.log 2 n with hL
    have L1 : 2^L ≤ n := Nat.pow_log_le_self 2 (by omega)
    have L2 : n < 2^(L+1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have L3 : 17 ≤ L := by
      rw [hL]; exact Nat.le_log_of_pow_le (by norm_num) (by norm_num; exact hn)
    have L4 : h ≤ L := by
      by_cases h1 : h = 1
      · omega
      · have a := g4 (h-1) (by omega) (by omega)
        rw [show h - 1 + 1 = h by omega] at a
        have b : 1 < (n:ℝ) * (1/2)^h := by nlinarith
        have c : (2:ℝ)^h < n := by
          rw [one_div, inv_pow, ← div_eq_mul_inv, lt_div_iff₀ (by positivity)] at b; linarith
        have d : 2^h < n := by exact_mod_cast c
        exact Nat.le_log_of_pow_le (by norm_num) d.le
    have L5 : 2 * L ≤ k n := by
      by_contra hcon
      have a : (k n)^2 ≤ (2*L)^2 := Nat.pow_le_pow_left (by omega) 2
      have b : 4 * (k n)^2 * (h+2) ≤ 4 * (2*L)^2 * (L+2) := Nat.mul_le_mul (Nat.mul_le_mul_left _ a) (by omega)
      have c := lh_natpow L L3
      have d : 4 * (2*L)^2 * (L+2) = 16 * L^2 * (L+2) := by ring
      omega
    have a : (1/2:ℝ)^(k n) ≤ (1/2)^(2*L) := pow_le_pow_of_le_one (by norm_num) (by norm_num) L5
    refine a.trans ?_
    have b : (n:ℝ) ≤ 2 * 2^L := by
      have : (n:ℝ) ≤ 2^(L+1) := by exact_mod_cast L2.le
      rw [pow_succ] at this; linarith
    have c : (n:ℝ)^2 ≤ (2 * 2^L)^2 := pow_le_pow_left₀ hn0.le b 2
    have d : (1/2:ℝ)^(2*L) = 1 / ((2:ℝ)^L)^2 := by rw [one_div, inv_pow, ← pow_mul, mul_comm L 2]; simp
    rw [d, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

theorem lh_series_le (k : ℕ → ℕ) (n : ℕ) (hn : 1 ≤ n) (hkn : 1 ≤ k n) :
    0 ≤ seriesTerm k n ∧ seriesTerm k n ≤ (1/2)^(k n) := by
  have hk0 : (1:ℝ) ≤ k n := by exact_mod_cast hkn
  have hD : 0 ≤ latticePenalty n (k n) := by
    apply Real.sInf_nonneg
    rintro z ⟨h, _, rfl⟩
    apply lh_phi_nonneg
    have : (0:ℝ) < n := by exact_mod_cast hn
    positivity
  have h1 : Real.exp (-(k n:ℝ) * latticePenalty n (k n)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr; nlinarith
  have hs : 1 ≤ Real.sqrt (k n) := Real.one_le_sqrt.mpr hk0
  have hw := lhw_nonneg k n
  have hw1 : lhw k n ≤ 1 := min_le_left _ _
  have h2 : 0 ≤ lhst n (k n) := by unfold lhst; positivity
  have h3 : lhst n (k n) ≤ (1/2)^(k n) := by
    unfold lhst
    have : (1/2:ℝ)^(k n) / Real.sqrt (k n) ≤ (1/2)^(k n) := div_le_self (by positivity) hs
    calc _ ≤ (1/2:ℝ)^(k n) * 1 := mul_le_mul this h1 (Real.exp_pos _).le (by positivity)
      _ = _ := mul_one _
  rw [lh_series]
  exact ⟨mul_nonneg hw h2, (mul_le_of_le_one_left h2 hw1).trans h3⟩

/-- DIVERGENCE estimate -/
theorem lh_div (k : ℕ → ℕ) (hk : ∀ n : ℕ, 0 < n → 0 < k n)
    (hs : ¬ Summable (fun j : ℕ => seriesTerm k (j + 1))) :
    ¬ Summable (fun h => drawLaw.real (lhE k (h + 1) 0)) := by
  intro ha
  apply hs
  have ha' : Summable (fun h => drawLaw.real (lhE k h 0)) := (summable_nat_add_iff 1).mp ha
  have hch : ∀ n, ∃ h, 1 ≤ h ∧ (131072 ≤ n → ((1/2:ℝ)^(k n) ≤ 4 * (1 / (n:ℝ)^2) ∨
      seriesTerm k n ≤ 48 * Real.exp 7 * drawLaw.real (lhD h (k n) (previousDate k n) n))) := by
    intro n
    by_cases hn : 131072 ≤ n
    · obtain ⟨h, h1, h2⟩ := lh_perdate k n hn (hk n (by omega))
      exact ⟨h, h1, fun _ => h2⟩
    · exact ⟨1, le_rfl, fun h => absurd h hn⟩
  choose H hH1 hH2 using hch
  let g3 : ℕ → ℝ := fun n => if 1 ≤ n then drawLaw.real (lhD (H n) (k n) (previousDate k n) n) else 0
  have hg30 : ∀ n, 0 ≤ g3 n := fun n => by
    show 0 ≤ if 1 ≤ n then drawLaw.real (lhD (H n) (k n) (previousDate k n) n) else 0
    split_ifs
    · exact MeasureTheory.measureReal_nonneg
    · exact le_rfl
  have hg3 : Summable g3 := by
    apply summable_of_sum_range_le (c := 4 * ∑' h, drawLaw.real (lhE k h 0)) hg30
    intro N
    set F := (Finset.range N).filter (fun n => 1 ≤ n) with hF
    have e1 : ∑ n ∈ Finset.range N, g3 n = ∑ n ∈ F, drawLaw.real (lhD (H n) (k n) (previousDate k n) n) := by
      rw [hF, Finset.sum_filter]
    rw [e1, ← Finset.sum_fiberwise_of_maps_to (t := F.image H) (g := H) (fun n hn => Finset.mem_image_of_mem H hn)]
    have e2 : ∀ y ∈ F.image H, ∑ n ∈ F.filter (fun n => H n = y), drawLaw.real (lhD (H n) (k n) (previousDate k n) n) ≤
        4 * drawLaw.real (lhE k y 0) := by
      intro y hy
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hy
      have e3 : ∑ n ∈ F.filter (fun n => H n = H m), drawLaw.real (lhD (H n) (k n) (previousDate k n) n) =
          ∑ n ∈ F.filter (fun n => H n = H m), drawLaw.real (lhD (H m) (k n) (previousDate k n) n) := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [(Finset.mem_filter.mp hn).2]
      rw [e3]
      apply lh_quarter k (H m) (hH1 m)
      intro n hn
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2
      exact ⟨h1, hk n (by omega)⟩
    refine (Finset.sum_le_sum e2).trans ?_
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact ha'.sum_le_tsum _ (fun _ _ => MeasureTheory.measureReal_nonneg)
  let g1 : ℕ → ℝ := fun n => if n < 131072 then 1 else 0
  have hg1 : Summable g1 := by
    apply summable_of_ne_finset_zero (s := Finset.range 131072)
    intro n hn
    rw [Finset.mem_range] at hn
    show (if n < 131072 then (1:ℝ) else 0) = 0
    rw [if_neg hn]
  have hg2 : Summable (fun n : ℕ => 4 * (1 / (n:ℝ)^2)) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num)).mul_left 4
  have hb := (hg1.add hg2).add (hg3.mul_left (48 * Real.exp 7))
  have hb1 := (summable_nat_add_iff 1).mpr hb
  refine Summable.of_nonneg_of_le (fun j => (lh_series_le k (j+1) (by omega) (hk _ (by omega))).1) (fun j => ?_) hb1
  obtain ⟨p1, p2⟩ := lh_series_le k (j+1) (by omega) (hk _ (by omega))
  have q3 := mul_nonneg (show 0 ≤ 48 * Real.exp 7 by positivity) (hg30 (j+1))
  have q2 : 0 ≤ 4 * (1 / ((j+1:ℕ):ℝ)^2) := by positivity
  by_cases hj : j + 1 < 131072
  · have e : g1 (j+1) = 1 := if_pos hj
    have : (1/2:ℝ)^(k (j+1)) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [e]; linarith
  · have e : g1 (j+1) = 0 := if_neg hj
    have e3 : g3 (j+1) = drawLaw.real (lhD (H (j+1)) (k (j+1)) (previousDate k (j+1)) (j+1)) := if_pos (by omega)
    rw [e]
    rcases hH2 (j+1) (by omega) with h | h
    · linarith
    · rw [← e3] at h; linarith

end Prove2MeErdosReveszLongestHeadRuns.Proof_longest_head_run_ties

open Prove2MeErdosReveszLongestHeadRuns.Proof_longest_head_run_ties

theorem Prove2MeErdosReveszLongestHeadRuns.longest_head_run_ties
    (k : ℕ → ℕ) (hk : ∀ n : ℕ, 0 < n → 0 < k n) :
    drawLaw {ω | ∀ N : ℕ, ∃ n : ℕ, N < n ∧ k n ≤ longestMultiplicity ω n} =
      if Summable (fun j : ℕ => seriesTerm k (j + 1)) then 0 else 1 := by
  split_ifs with hs
  · have h1 := lh_conv k hk hs
    have h2 : drawLaw (Filter.limsup (fun h => lhE k (h + 1) 0) Filter.atTop) = 0 := by
      apply MeasureTheory.measure_limsup_atTop_eq_zero
      have h3 := h1.tsum_ofReal_ne_top
      simpa [MeasureTheory.ofReal_measureReal] using h3
    have h4 : ∀ᵐ ω ∂drawLaw, ω ∉ Filter.limsup (fun h => lhE k (h + 1) 0) Filter.atTop :=
      MeasureTheory.measure_eq_zero_iff_ae_notMem.mp h2
    rw [MeasureTheory.measure_eq_zero_iff_ae_notMem]
    filter_upwards [h4, lh_unbdd] with ω hω hu hcon
    rw [Filter.limsup_eq_iInf_iSup_of_nat] at hω
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion, not_forall,
      not_exists] at hω
    obtain ⟨H, hH⟩ := hω
    obtain ⟨n0, hn0⟩ := hu (H + 1)
    have hn0' : 0 < n0 := by
      have := lhS_le 0 ω n0
      omega
    obtain ⟨n, hn, hkn⟩ := hcon n0
    obtain ⟨h, h1, hok, hc⟩ := (lh_mult ω n (k n) (hk n (by omega))).mp hkn
    have := hok n0 hn0' hn.le
    have hk1 := hk n (by omega)
    apply hH (h - 1) (by omega)
    rw [Nat.sub_add_cancel h1]
    exact ⟨n, hok, by omega, hc⟩
  · have h1 := lh_div k hk hs
    obtain ⟨C, hC⟩ := lh_pair k
    have h2 := lh_bc2 drawLaw (fun h => lhE k (h + 1) 0) (fun h => lhE_meas k (h + 1) 0) C hC h1
    suffices h3 : ∀ᵐ ω ∂drawLaw, ω ∈ {ω : Draw | ∀ N : ℕ, ∃ n : ℕ, N < n ∧ k n ≤ longestMultiplicity ω n} by
      exact (MeasureTheory.measure_congr (Filter.eventuallyEq_univ.mpr h3)).trans MeasureTheory.measure_univ
    filter_upwards [h2] with ω hω N
    obtain ⟨h, hh, m, hok, hc1, hc⟩ := hω N
    have hm : N < m := by
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < lhC (h+1) 0 ω m by omega)
      simp only [Finset.mem_filter, Finset.mem_Icc] at hj
      have := lhS_le 0 ω j
      omega
    exact ⟨m, hm, (lh_mult ω m (k m) (hk m (by omega))).mpr ⟨h + 1, by omega, hok, hc⟩⟩
