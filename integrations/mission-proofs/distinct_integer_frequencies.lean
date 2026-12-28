-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeDvoretzkyErdosSeries.Proof_distinct_integer_frequencies.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeDvoretzkyErdosSeries

open Filter Topology Prove2MeDvoretzkyErdosSeries

namespace Prove2MeDvoretzkyErdosSeries.Proof_distinct_integer_frequencies

noncomputable def sg (ω : ℕ → Bool) (k : ℕ) : ℝ := if ω k = true then 1 else -1
def Pred {X : Type*} (n : ℕ) (F : (ℕ → Bool) → X) : Prop :=
  ∀ ω ω' : ℕ → Bool, (∀ k < n, ω k = ω' k) → F ω = F ω'
def flipAt (n : ℕ) (ω : ℕ → Bool) : ℕ → Bool := fun k => if k = n then !(ω k) else ω k

instance fairBits_prob : MeasureTheory.IsProbabilityMeasure fairBits := by
  unfold fairBits; infer_instance

lemma sg_abs (ω k) : |sg ω k| = 1 := by unfold sg; split_ifs <;> simp
lemma sg_cases (ω k) : sg ω k = 1 ∨ sg ω k = -1 := by unfold sg; split_ifs <;> simp
lemma sg_meas (k) : Measurable (fun ω => sg ω k) := by
  unfold sg
  exact Measurable.ite (measurableSet_eq_fun (measurable_pi_apply k) measurable_const) measurable_const measurable_const

lemma flip_mp (n : ℕ) : MeasureTheory.MeasurePreserving (flipAt n) fairBits fairBits := by
  have hm : ∀ i : ℕ, Measurable (fun b : Bool => if i = n then !b else b) := fun i => measurable_of_countable _
  refine ⟨measurable_pi_lambda _ fun i => (hm i).comp (measurable_pi_apply i), ?_⟩
  have := MeasureTheory.Measure.infinitePi_map_pi (X := fun _ : ℕ => Bool) (Y := fun _ : ℕ => Bool)
    (fun _ : ℕ => (PMF.uniformOfFintype Bool).toMeasure) (f := fun i b => if i = n then !b else b) hm
  unfold fairBits
  refine this.trans ?_
  congr 1
  funext i
  by_cases h : i = n
  · simp only [h, if_true]
    refine MeasureTheory.Measure.ext_of_singleton fun b => ?_
    rw [MeasureTheory.Measure.map_apply (measurable_of_countable _) (MeasurableSet.singleton b)]
    have : (fun b : Bool => !b) ⁻¹' {b} = {!b} := by ext x; cases x <;> cases b <;> simp
    rw [this, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _), PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
    simp
  · simp only [h, if_false]
    exact MeasureTheory.Measure.map_id

lemma sg_flip (n ω) : sg (flipAt n ω) n = - sg ω n := by
  unfold sg flipAt; cases h : ω n <;> simp

lemma flip_int (n : ℕ) (F : (ℕ → Bool) → ℝ) (hF : Pred n F) : ∫ ω, sg ω n * F ω ∂fairBits = 0 := by
  have hinv : Function.Involutive (flipAt n) := by
    intro ω; funext k; unfold flipAt; by_cases h : k = n <;> simp [h]
  let e : (ℕ → Bool) ≃ᵐ (ℕ → Bool) :=
    { toEquiv := hinv.toPerm, measurable_toFun := (flip_mp n).measurable, measurable_invFun := (flip_mp n).measurable }
  have h1 := (flip_mp n).integral_comp e.measurableEmbedding (fun ω => sg ω n * F ω)
  have h2 : ∀ ω, sg (flipAt n ω) n * F (flipAt n ω) = - (sg ω n * F ω) := by
    intro ω
    rw [sg_flip, hF (flipAt n ω) ω (fun k hk => by simp [flipAt, hk.ne])]; ring
  simp only [h2] at h1
  rw [MeasureTheory.integral_neg] at h1
  linarith

lemma Pred.mono {X : Type*} {m n : ℕ} {F : (ℕ → Bool) → X} (h : Pred m F) (hmn : m ≤ n) : Pred n F :=
  fun ω ω' hh => h ω ω' fun k hk => hh k (hk.trans_le hmn)

lemma int_bdd {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α} [MeasureTheory.IsFiniteMeasure μ]
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f : α → E} (hf : Measurable f) (C : ℝ) (h : ∀ x, ‖f x‖ ≤ C) :
    MeasureTheory.Integrable f μ :=
  MeasureTheory.Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall h)

lemma orth (m : ℕ) (X : ℕ → (ℕ → Bool) → ℂ) (hX : ∀ k, m ≤ k → Pred k (X k)) (hm : ∀ k, Measurable (X k))
    (C : ℕ → ℝ) (hC : ∀ k ω, ‖X k ω‖ ≤ C k) (n : ℕ) (hn : m ≤ n) :
    ∫ ω, ‖∑ k ∈ Finset.Ico m n, (sg ω k : ℂ) * X k ω‖ ^ 2 ∂fairBits
      = ∑ k ∈ Finset.Ico m n, ∫ ω, ‖X k ω‖ ^ 2 ∂fairBits := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn, ← ih]
    simp only [Finset.sum_Ico_succ_top hn]
    set S : (ℕ → Bool) → ℂ := fun ω => ∑ k ∈ Finset.Ico m n, (sg ω k : ℂ) * X k ω with hS
    have hSm : Measurable S := Finset.measurable_sum _ fun k _ =>
      (Complex.measurable_ofReal.comp (sg_meas k)).mul (hm k)
    have hSb : ∀ ω, ‖S ω‖ ≤ ∑ k ∈ Finset.Ico m n, C k := fun ω =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, sg_abs, one_mul]; exact hC k ω)
    have hSp : Pred n S := by
      intro ω ω' h
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Ico] at hk
      rw [hX k hk.1 ω ω' fun i hi => h i (hi.trans hk.2)]
      unfold sg; rw [h k hk.2]
    have key : ∀ ω, ‖S ω + (sg ω n : ℂ) * X n ω‖ ^ 2 =
        ‖S ω‖ ^ 2 + sg ω n * (2 * (S ω * (starRingEnd ℂ) (X n ω)).re) + ‖X n ω‖ ^ 2 := by
      intro ω
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      rcases sg_cases ω n with h | h <;> rw [h] <;> simp [Complex.normSq_apply] <;> ring
    have hmid : Measurable fun ω => 2 * (S ω * (starRingEnd ℂ) (X n ω)).re :=
      (Complex.measurable_re.comp (hSm.mul (Complex.continuous_conj.measurable.comp (hm n)))).const_mul 2
    have i1 : MeasureTheory.Integrable (fun ω => ‖S ω‖ ^ 2) fairBits :=
      int_bdd (hSm.norm.pow_const 2) ((∑ k ∈ Finset.Ico m n, C k)^2) fun ω => by
        rw [norm_pow, norm_norm]; exact pow_le_pow_left₀ (norm_nonneg _) (hSb ω) 2
    have i3 : MeasureTheory.Integrable (fun ω => ‖X n ω‖ ^ 2) fairBits :=
      int_bdd ((hm n).norm.pow_const 2) ((C n)^2) fun ω => by
        rw [norm_pow, norm_norm]; exact pow_le_pow_left₀ (norm_nonneg _) (hC n ω) 2
    have i2 : MeasureTheory.Integrable (fun ω => sg ω n * (2 * (S ω * (starRingEnd ℂ) (X n ω)).re)) fairBits :=
      int_bdd ((sg_meas n).mul hmid) (2 * ((∑ k ∈ Finset.Ico m n, C k) * C n)) fun ω => by
        rw [norm_mul, Real.norm_eq_abs, sg_abs, one_mul, norm_mul, Real.norm_two]
        gcongr
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, RCLike.norm_conj]
        exact mul_le_mul (hSb ω) (hC n ω) (norm_nonneg _) ((norm_nonneg _).trans (hSb ω))
    refine (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall key)).trans ?_
    have i12 : MeasureTheory.Integrable (fun ω => ‖S ω‖ ^ 2 + sg ω n * (2 * (S ω * (starRingEnd ℂ) (X n ω)).re)) fairBits := i1.add i2
    rw [MeasureTheory.integral_add i12 i3, MeasureTheory.integral_add i1 i2, flip_int n _ ?_, add_zero]
    intro ω ω' h
    simp only [hSp ω ω' h, hX n hn ω ω' h]

noncomputable def ex (freq : ℕ → ℤ) (k : ℕ) (t : ℝ) : ℂ := Complex.exp ((freq k : ℂ) * t * Complex.I)
noncomputable def mT : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Icc 0 (2 * Real.pi))
instance mT_fin : MeasureTheory.IsFiniteMeasure mT := by unfold mT; infer_instance
lemma ex_norm (freq k t) : ‖ex freq k t‖ = 1 := by
  unfold ex
  have : ((freq k : ℂ) * t * Complex.I) = ((freq k * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]
lemma ex_cont (freq k) : Continuous (ex freq k) := by unfold ex; fun_prop

lemma mT_vol : mT.real Set.univ = 2 * Real.pi := by
  unfold mT; simp [MeasureTheory.measureReal_def, Real.pi_pos.le]

lemma int_char (m : ℤ) : ∫ t, Complex.exp ((m : ℂ) * t * Complex.I) ∂mT = if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  unfold mT
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by positivity)]
  split_ifs with h
  · simp [h]
  · have h2 : ((m : ℂ) * Complex.I) ≠ 0 := mul_ne_zero (by exact_mod_cast h) Complex.I_ne_zero
    have := @integral_exp_mul_complex 0 (2 * Real.pi) ((m : ℂ) * Complex.I) h2
    have e : ∀ t : ℝ, (m : ℂ) * t * Complex.I = (m : ℂ) * Complex.I * t := fun t => by ring
    simp only [e, this]
    have : (m : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) = m * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I]; simp

lemma ex_mul_conj (freq : ℕ → ℤ) (j k t) : ex freq j t * (starRingEnd ℂ) (ex freq k t) = Complex.exp (((freq j - freq k : ℤ) : ℂ) * t * Complex.I) := by
  unfold ex
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp; ring

lemma ortho_ex (freq : ℕ → ℤ) (hinj : Function.Injective freq) (j k) :
    ∫ t, ex freq j t * (starRingEnd ℂ) (ex freq k t) ∂mT = if j = k then (2 * Real.pi : ℂ) else 0 := by
  simp only [ex_mul_conj, int_char, sub_eq_zero, hinj.eq_iff]

lemma parseval (freq : ℕ → ℤ) (hinj : Function.Injective freq) (s : Finset ℕ) (c : ℕ → ℂ) :
    ∫ t, ‖∑ k ∈ s, c k * ex freq k t‖ ^ 2 ∂mT = 2 * Real.pi * ∑ k ∈ s, ‖c k‖ ^ 2 := by
  have h : (∫ t, ((∑ k ∈ s, c k * ex freq k t) * (starRingEnd ℂ) (∑ k ∈ s, c k * ex freq k t)) ∂mT) = ((2 * Real.pi * ∑ k ∈ s, ‖c k‖ ^ 2 : ℝ) : ℂ) := by
    have e : ∀ t, ((∑ k ∈ s, c k * ex freq k t) * (starRingEnd ℂ) (∑ k ∈ s, c k * ex freq k t)) = ∑ j ∈ s, ∑ k ∈ s, (c j * (starRingEnd ℂ) (c k)) * (ex freq j t * (starRingEnd ℂ) (ex freq k t)) := by
      intro t
      rw [map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul]; ring
    have ic : ∀ j k, MeasureTheory.Integrable (fun t => (c j * (starRingEnd ℂ) (c k)) * (ex freq j t * (starRingEnd ℂ) (ex freq k t))) mT := by
      intro j k
      have : Continuous (fun t => (c j * (starRingEnd ℂ) (c k)) * (ex freq j t * (starRingEnd ℂ) (ex freq k t))) := by
        have := ex_cont freq j; have := ex_cont freq k; fun_prop
      exact this.continuousOn.integrableOn_compact isCompact_Icc
    simp only [e]
    rw [MeasureTheory.integral_finsetSum _ fun j _ => MeasureTheory.integrable_finsetSum _ fun k _ => ic j k]
    simp only [MeasureTheory.integral_finsetSum s fun k _ => ic _ k, MeasureTheory.integral_const_mul, ortho_ex freq hinj]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, hj, if_true]
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  have h2 : ∀ t, ((∑ k ∈ s, c k * ex freq k t) * (starRingEnd ℂ) (∑ k ∈ s, c k * ex freq k t)) = ((‖∑ k ∈ s, c k * ex freq k t‖ ^ 2 : ℝ) : ℂ) := by
    intro t; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [h2] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

lemma bessel (freq : ℕ → ℤ) (hinj : Function.Injective freq) (s : Finset ℕ) (K : ℝ → ℂ) (hK : Measurable K)
    (C : ℝ) (hC : ∀ t, ‖K t‖ ≤ C) :
    ∑ k ∈ s, ‖∫ t, K t * ex freq k t ∂mT‖ ^ 2 ≤ (2 * Real.pi * C) ^ 2 := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set d : ℕ → ℂ := fun k => ∫ t, K t * ex freq k t ∂mT with hd
  set A := ∑ k ∈ s, ‖d k‖ ^ 2 with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => by positivity
  set p : ℝ → ℂ := fun t => ∑ k ∈ s, (starRingEnd ℂ) (d k) * ex freq k t with hp
  have hpc : Continuous p := continuous_finsetSum _ fun k _ => continuous_const.mul (ex_cont freq k)
  have hpb : ∀ t, ‖p t‖ ≤ ∑ k ∈ s, ‖d k‖ := fun t => (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by
    rw [norm_mul, ex_norm, mul_one, RCLike.norm_conj])
  have h1 : ∫ t, K t * p t ∂mT = (A : ℂ) := by
    simp only [hp, Finset.mul_sum]
    rw [MeasureTheory.integral_finsetSum]
    · rw [hA]; push_cast
      refine Finset.sum_congr rfl fun k _ => ?_
      have : ∀ t, K t * ((starRingEnd ℂ) (d k) * ex freq k t) = (starRingEnd ℂ) (d k) * (K t * ex freq k t) := fun t => by ring
      simp only [this, MeasureTheory.integral_const_mul]
      change (starRingEnd ℂ) (d k) * d k = _
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    · intro k _
      refine int_bdd (hK.mul (measurable_const.mul (ex_cont freq k).measurable)) (C * ‖d k‖) fun t => ?_
      rw [norm_mul, norm_mul, ex_norm, mul_one, RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_right (hC t) (norm_nonneg _)
  have h2 : ∫ t, ‖p t‖ ^ 2 ∂mT = 2 * Real.pi * A := by
    rw [hp, parseval freq hinj s]; simp only [RCLike.norm_conj, hA]
  have h3 : A ≤ ∫ t, (Real.pi * C ^ 2 + ‖p t‖ ^ 2 / (4 * Real.pi)) ∂mT := by
    have : A = ‖∫ t, K t * p t ∂mT‖ := by rw [h1, Complex.norm_real, Real.norm_of_nonneg hA0]
    rw [this]
    refine MeasureTheory.norm_integral_le_of_norm_le ?_ (Filter.Eventually.of_forall fun t => ?_)
    · refine (MeasureTheory.integrable_const _).add ((int_bdd (hpc.measurable.norm.pow_const 2) ((∑ k ∈ s, ‖d k‖)^2) fun t => ?_).div_const _)
      rw [norm_pow, norm_norm]; exact pow_le_pow_left₀ (norm_nonneg _) (hpb t) 2
    · rw [norm_mul]
      have a1 : ‖K t‖ * ‖p t‖ ≤ C * ‖p t‖ := mul_le_mul_of_nonneg_right (hC t) (norm_nonneg _)
      have a2 : C * ‖p t‖ ≤ Real.pi * C ^ 2 + ‖p t‖ ^ 2 / (4 * Real.pi) := by
        have hpi := Real.pi_pos
        have : Real.pi * C ^ 2 + ‖p t‖ ^ 2 / (4 * Real.pi) - C * ‖p t‖ = (2 * Real.pi * C - ‖p t‖) ^ 2 / (4 * Real.pi) := by field_simp; ring
        have : 0 ≤ (2 * Real.pi * C - ‖p t‖) ^ 2 / (4 * Real.pi) := by positivity
        linarith
      linarith
  rw [MeasureTheory.integral_add (MeasureTheory.integrable_const _) ((int_bdd (hpc.measurable.norm.pow_const 2) ((∑ k ∈ s, ‖d k‖)^2) fun t => by
      rw [norm_pow, norm_norm]; exact pow_le_pow_left₀ (norm_nonneg _) (hpb t) 2).div_const _), MeasureTheory.integral_const, MeasureTheory.integral_div, h2, mT_vol, smul_eq_mul] at h3
  have : 2 * Real.pi * A / (4 * Real.pi) = A / 2 := by field_simp; ring
  rw [this] at h3
  change A ≤ _
  nlinarith

lemma checkpoints (v : ℕ → ℝ) (hv : ∀ k, 0 ≤ v k) (m n : ℕ) (δ V : ℝ) (hδ : 0 < δ)
    (hV : ∑ k ∈ Finset.Ico m n, v k ≤ V) :
    ∃ g : ℕ → ℕ, (∀ k ∈ Finset.Ico m n, m ≤ g k ∧ g k ≤ k ∧ ∑ i ∈ Finset.Ico (g k) k, v i ≤ δ) ∧
      (((Finset.Ico m n).image g).card : ℝ) ≤ V / δ + 1 := by
  classical
  set S : ℕ → ℝ := fun k => ∑ i ∈ Finset.Ico m k, v i with hS
  have hS0 : ∀ k, 0 ≤ S k := fun k => Finset.sum_nonneg fun _ _ => hv _
  have hSm : Monotone S := fun a b hab => Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hab) fun _ _ _ => hv _
  let q : ℕ → ℕ := fun k => ⌊S k / δ⌋₊
  have hex : ∀ k, m ≤ k → ∃ j, m ≤ j ∧ q j = q k := fun k hk => ⟨k, hk, rfl⟩
  let G : ℕ → ℕ := fun c => if h : ∃ j, m ≤ j ∧ q j = c then Nat.find h else 0
  refine ⟨fun k => G (q k), ?_, ?_⟩
  · intro k hk
    rw [Finset.mem_Ico] at hk
    have h := hex k hk.1
    have hG : G (q k) = Nat.find h := by simp only [G]; rw [dif_pos h]
    have hs := Nat.find_spec h
    have hle : Nat.find h ≤ k := Nat.find_min' h ⟨hk.1, rfl⟩
    change m ≤ G (q k) ∧ G (q k) ≤ k ∧ ∑ i ∈ Finset.Ico (G (q k)) k, v i ≤ δ
    rw [hG]
    refine ⟨hs.1, hle, ?_⟩
    have e : S (Nat.find h) + ∑ i ∈ Finset.Ico (Nat.find h) k, v i = S k := Finset.sum_Ico_consecutive _ hs.1 hle
    have h1 : (q k : ℝ) ≤ S (Nat.find h) / δ := by
      have h5 : (q (Nat.find h) : ℝ) = q k := by exact_mod_cast hs.2
      have h6 := Nat.floor_le (div_nonneg (hS0 (Nat.find h)) hδ.le)
      change (q (Nat.find h) : ℝ) ≤ _ at h6
      linarith
    have h2 : S k / δ < q k + 1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hδ] at h2
    rw [le_div_iff₀ hδ] at h1
    nlinarith
  · have hsub : (Finset.Ico m n).image (fun k => G (q k)) ⊆ (Finset.range (⌊V / δ⌋₊ + 1)).image G := by
      intro x hx
      rw [Finset.mem_image] at hx ⊢
      obtain ⟨k, hk, rfl⟩ := hx
      rw [Finset.mem_Ico] at hk
      refine ⟨q k, ?_, rfl⟩
      rw [Finset.mem_range]
      refine Nat.lt_succ_of_le (Nat.floor_le_floor ?_)
      gcongr
      exact (hSm hk.2.le).trans hV
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_range _).le)
    have hV0 : 0 ≤ V := (Finset.sum_nonneg fun _ _ => hv _).trans hV
    calc (((Finset.Ico m n).image (fun k => G (q k))).card : ℝ) ≤ ((⌊V / δ⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast h1
      _ ≤ V / δ + 1 := by push_cast; linarith [Nat.floor_le (div_nonneg hV0 hδ.le)]

noncomputable def gam (M β : ℝ) : ℝ :=
  if |β| < M then (3 * M ^ 2 * β + β ^ 3) / (M ^ 3 + 3 * M * β ^ 2) else SignType.sign β

lemma gam_step (M β W : ℝ) (hM : 0 < M) (hW0 : 0 ≤ W) (hW : W ≤ M ^ 3) (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    0 ≤ W * (1 + ε * gam M β) ∧ (0 < W * (1 + ε * gam M β) → 0 < M + ε * β) ∧
    (0 < W * (1 + ε * gam M β) → W * (1 + ε * gam M β) ≤ (M + ε * β) ^ 3) := by
  by_cases h : |β| < M
  · have hd : 0 < M ^ 3 + 3 * M * β ^ 2 := by positivity
    have hpos : 0 < M + ε * β := by
      rw [abs_lt] at h
      rcases hε with rfl | rfl <;> linarith
    have e : W * (1 + ε * gam M β) = W * (M + ε * β) ^ 3 / (M ^ 3 + 3 * M * β ^ 2) := by
      unfold gam; rw [if_pos h]
      rcases hε with rfl | rfl <;> field_simp <;> ring
    rw [e]
    refine ⟨by positivity, fun _ => hpos, fun _ => ?_⟩
    rw [div_le_iff₀ hd]
    have : W ≤ M ^ 3 + 3 * M * β ^ 2 := by nlinarith [mul_nonneg hM.le (sq_nonneg β)]
    nlinarith [pow_pos hpos 3]
  · unfold gam; rw [if_neg h]
    push Not at h
    have hβ : β ≠ 0 := by rintro rfl; simp at h; linarith
    rcases lt_or_gt_of_ne hβ with hb | hb
    · rw [sign_neg hb]
      rw [abs_of_neg hb] at h
      rcases hε with rfl | rfl
      · simp
      · have hx : M ≤ -β := h
        simp only [SignType.coe_neg_one]
        have h8 : (2 * M) ^ 3 ≤ (M + -1 * β) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
        refine ⟨by norm_num; linarith, fun _ => by linarith, fun _ => ?_⟩
        nlinarith [pow_pos hM 3]
    · rw [sign_pos hb]
      rw [abs_of_pos hb] at h
      rcases hε with rfl | rfl
      · have h8 : (2 * M) ^ 3 ≤ (M + 1 * β) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
        simp only [SignType.coe_one]
        refine ⟨by norm_num; linarith, fun _ => by linarith, fun _ => ?_⟩
        nlinarith [pow_pos hM 3]
      · simp

lemma gam_L (M β W : ℝ) (hM : 0 < M) (hW0 : 0 ≤ W) (hW : W ≤ M ^ 3) :
    |(W * (1 + gam M β) / (M + β) - W * (1 - gam M β) / (M - β)) / 2| ≤ 2 * M * |β| ∧
    |(W * (1 + gam M β) / (M + β) + W * (1 - gam M β) / (M - β)) / 2 - W / M| ≤ 3 * β ^ 2 ∧
    |W * gam M β - 3 * (W / M) * β| ≤ 8 * M * β ^ 2 ∧ W / M ≤ M ^ 2 := by
  have hL : W / M ≤ M ^ 2 := by rw [div_le_iff₀ hM]; nlinarith
  have hL0 : 0 ≤ W / M := by positivity
  by_cases h : |β| < M
  · have h' := abs_lt.1 h
    have hp : 0 < M + β := by linarith
    have hq : 0 < M - β := by linarith
    have hd : 0 < M ^ 2 + 3 * β ^ 2 := by positivity
    have hd3 : 0 < M ^ 3 + 3 * M * β ^ 2 := by positivity
    have hWM : W = (W / M) * M := by field_simp
    set L := W / M with hLd
    have hr : L / (M ^ 2 + 3 * β ^ 2) ≤ 1 := by rw [div_le_one hd]; nlinarith [sq_nonneg β]
    have hr0 : 0 ≤ L / (M ^ 2 + 3 * β ^ 2) := by positivity
    set ρ := L / (M ^ 2 + 3 * β ^ 2) with hρ
    have hLρ : L = ρ * (M ^ 2 + 3 * β ^ 2) := by rw [hρ]; field_simp
    have e1 : W * (1 + gam M β) / (M + β) = ρ * (M + β) ^ 2 := by
      unfold gam; rw [if_pos h, hWM, hLρ]; field_simp; ring
    have e2 : W * (1 - gam M β) / (M - β) = ρ * (M - β) ^ 2 := by
      unfold gam; rw [if_pos h, hWM, hLρ]; field_simp; ring
    have e3 : W * gam M β - 3 * L * β = - (8 * ρ * β ^ 3) := by
      unfold gam; rw [if_pos h, hWM, hLρ]; field_simp; ring
    rw [e1, e2, e3]
    refine ⟨?_, ?_, ?_, hL⟩
    · have : (ρ * (M + β) ^ 2 - ρ * (M - β) ^ 2) / 2 = ρ * (2 * M * β) := by ring
      rw [this, abs_mul, abs_of_nonneg hr0, abs_mul, abs_of_pos (by linarith : 0 < 2 * M)]
      exact mul_le_of_le_one_left (by positivity) hr
    · have : (ρ * (M + β) ^ 2 + ρ * (M - β) ^ 2) / 2 - L = - (ρ * (2 * β ^ 2)) := by rw [hLρ]; ring
      rw [this, abs_neg, abs_of_nonneg (by positivity)]
      nlinarith [sq_nonneg β, mul_nonneg (sub_nonneg.2 hr) (sq_nonneg β)]
    · rw [abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 8 * ρ), abs_pow]
      have : |β| ^ 3 ≤ M * β ^ 2 := by rw [← sq_abs β]; nlinarith [sq_nonneg |β|]
      have h3 : 0 ≤ |β| ^ 3 := by positivity
      nlinarith
  · have hg : |gam M β| ≤ 1 := by
      unfold gam; rw [if_neg h]
      rcases lt_trichotomy β 0 with hb | hb | hb
      · simp [hb]
      · simp [hb]
      · simp [hb]
    push Not at h
    have hβ : β ≠ 0 := by rintro rfl; simp at h; linarith
    have hMb : M ^ 2 ≤ β ^ 2 := by rw [← sq_abs β]; exact pow_le_pow_left₀ hM.le h 2
    have hM2 : M ^ 2 ≤ M * |β| := by nlinarith
    have last : |W * gam M β - 3 * (W / M) * β| ≤ 8 * M * β ^ 2 := by
      have a1 : |W * gam M β| ≤ M * β ^ 2 := by
        rw [abs_mul, abs_of_nonneg hW0]
        nlinarith [abs_nonneg (gam M β)]
      have a2 : |3 * (W / M) * β| ≤ 3 * M * β ^ 2 := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        have : M ^ 2 * |β| ≤ M * β ^ 2 := by rw [← sq_abs β]; nlinarith [abs_nonneg β, mul_nonneg hM.le (abs_nonneg β)]
        nlinarith [abs_nonneg β, mul_le_mul_of_nonneg_right hL (abs_nonneg β)]
      have := abs_sub (W * gam M β) (3 * (W / M) * β)
      nlinarith [mul_nonneg hM.le (sq_nonneg β)]
    have main : ∃ X, 0 ≤ X ∧ X ≤ 2 * M ^ 2 ∧
        ((W * (1 + gam M β) / (M + β) = X ∧ W * (1 - gam M β) / (M - β) = 0) ∨
         (W * (1 + gam M β) / (M + β) = 0 ∧ W * (1 - gam M β) / (M - β) = X)) := by
      have hbig : ∀ c, M ≤ c → 0 ≤ W * 2 / (M + c) ∧ W * 2 / (M + c) ≤ 2 * M ^ 2 := by
        intro c hc
        have : 0 < M + c := by linarith
        refine ⟨by positivity, ?_⟩
        rw [div_le_iff₀ this]; nlinarith [sq_nonneg M, mul_nonneg (sq_nonneg M) (by linarith : 0 ≤ c)]
      unfold gam; rw [if_neg (not_lt.2 h)]
      rcases lt_or_gt_of_ne hβ with hb | hb
      · rw [sign_neg hb]
        rw [abs_of_neg hb] at h
        refine ⟨W * 2 / (M + -β), (hbig _ h).1, (hbig _ h).2, Or.inr ⟨by simp, by simp only [SignType.coe_neg_one]; norm_num; ring⟩⟩
      · rw [sign_pos hb]
        rw [abs_of_pos hb] at h
        refine ⟨W * 2 / (M + β), (hbig _ h).1, (hbig _ h).2, Or.inl ⟨by simp only [SignType.coe_one]; norm_num, by simp⟩⟩
    obtain ⟨X, hX0, hX, hh⟩ := main
    refine ⟨?_, ?_, last, hL⟩
    · rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, abs_le] <;> constructor <;> nlinarith
    · rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, abs_le] <;> constructor <;> nlinarith

lemma one_add_exp (z : ℂ) (hz : ‖z‖ ≤ 1 / 4) : ∃ e : ℂ, 1 + z = Complex.exp (z - z ^ 2 / 2 + e) ∧ ‖e‖ ≤ ‖z‖ ^ 3 := by
  have h1 : ‖z‖ < 1 := by linarith
  refine ⟨Complex.log (1 + z) - (z - z ^ 2 / 2), ?_, ?_⟩
  · rw [add_sub_cancel, Complex.exp_log]
    intro h
    have : z = -1 := by linear_combination h
    rw [this] at hz; norm_num at hz
  · have := Complex.norm_log_sub_logTaylor_le 2 h1
    have e : Complex.logTaylor (2 + 1) z = z - z ^ 2 / 2 := by
      simp [Complex.logTaylor, Finset.sum_range_succ]; ring
    rw [e] at this
    refine this.trans ?_
    have h2 : (1 - ‖z‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have h3 : 0 ≤ ‖z‖ ^ 3 := by positivity
    norm_num
    rw [div_le_iff₀ (by norm_num)]
    nlinarith

lemma orth' (m : ℕ) (X : ℕ → (ℕ → Bool) → ℂ) (hm : ∀ k, Measurable (X k))
    (C : ℕ → ℝ) (n : ℕ) (hn : m ≤ n) (hX : ∀ k ∈ Finset.Ico m n, Pred k (X k))
    (hC : ∀ k ∈ Finset.Ico m n, ∀ ω, ‖X k ω‖ ≤ C k) :
    ∫ ω, ‖∑ k ∈ Finset.Ico m n, (sg ω k : ℂ) * X k ω‖ ^ 2 ∂fairBits
      = ∑ k ∈ Finset.Ico m n, ∫ ω, ‖X k ω‖ ^ 2 ∂fairBits := by
  classical
  have := orth m (fun k ω => if k ∈ Finset.Ico m n then X k ω else 0)
    (fun k _ => by
      by_cases h : k ∈ Finset.Ico m n
      · simp only [h, if_true]; exact hX k h
      · simp only [h, if_false]; intro _ _ _; rfl)
    (fun k => by
      by_cases h : k ∈ Finset.Ico m n
      · simp only [h, if_true]; exact hm k
      · simp only [h, if_false]; exact measurable_const)
    (fun k => |C k|)
    (fun k ω => by
      by_cases h : k ∈ Finset.Ico m n
      · simp only [h, if_true]; exact (hC k h ω).trans (le_abs_self _)
      · simp only [h, if_false]; simp) n hn
  have e1 : ∀ ω, ∑ k ∈ Finset.Ico m n, (sg ω k : ℂ) * (if k ∈ Finset.Ico m n then X k ω else 0) = ∑ k ∈ Finset.Ico m n, (sg ω k : ℂ) * X k ω :=
    fun ω => Finset.sum_congr rfl fun k hk => by rw [if_pos hk]
  simp only [e1] at this
  rw [this]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [hk, if_true]

lemma cs_int (f : ℝ → ℂ) (hf : Measurable f) (C : ℝ) (hC : ∀ t, ‖f t‖ ≤ C) :
    ‖∫ t, f t ∂mT‖ ^ 2 ≤ 2 * Real.pi * ∫ t, ‖f t‖ ^ 2 ∂mT := by
  have hpi := Real.pi_pos
  set I := ∫ t, ‖f t‖ ∂mT with hI
  set J := ∫ t, ‖f t‖ ^ 2 ∂mT with hJ
  have h1 : ‖∫ t, f t ∂mT‖ ≤ I := MeasureTheory.norm_integral_le_integral_norm _
  have i1 : MeasureTheory.Integrable (fun t => ‖f t‖) mT := int_bdd hf.norm C (by simpa using hC)
  have i2 : MeasureTheory.Integrable (fun t => ‖f t‖ ^ 2) mT := int_bdd (hf.norm.pow_const 2) (C ^ 2) fun t => by
    rw [norm_pow, norm_norm]; exact pow_le_pow_left₀ (norm_nonneg _) (hC t) 2
  have h2 : 0 ≤ ∫ t, (‖f t‖ ^ 2 - (I / Real.pi) * ‖f t‖ + (I / (2 * Real.pi)) ^ 2) ∂mT := by
    refine MeasureTheory.integral_nonneg fun t => ?_
    have : ‖f t‖ ^ 2 - (I / Real.pi) * ‖f t‖ + (I / (2 * Real.pi)) ^ 2 = (‖f t‖ - I / (2 * Real.pi)) ^ 2 := by field_simp; ring
    change 0 ≤ ‖f t‖ ^ 2 - (I / Real.pi) * ‖f t‖ + (I / (2 * Real.pi)) ^ 2
    rw [this]; positivity
  have i3 : MeasureTheory.Integrable (fun t => ‖f t‖ ^ 2 - (I / Real.pi) * ‖f t‖) mT := i2.sub (i1.const_mul _)
  rw [MeasureTheory.integral_add i3 (MeasureTheory.integrable_const _), MeasureTheory.integral_sub i2 (i1.const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const, mT_vol, smul_eq_mul, ← hI, ← hJ] at h2
  have e : J - I / Real.pi * I + 2 * Real.pi * (I / (2 * Real.pi)) ^ 2 = J - I ^ 2 / (2 * Real.pi) := by field_simp; ring
  rw [e] at h2
  have h3 : I ^ 2 ≤ 2 * Real.pi * J := by
    have := (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).1 (sub_nonneg.1 h2)
    linarith
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h3

lemma sq_add_le (x y : ℂ) : ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have := norm_add_le x y
  nlinarith [norm_nonneg (x + y), norm_nonneg x, norm_nonneg y, sq_nonneg (‖x‖ - ‖y‖)]

lemma abessel (a : ℕ → ℂ) (freq : ℕ → ℤ) (hinj : Function.Injective freq) (m n : ℕ)
    (C b : ℝ) (hC0 : 0 ≤ C) (hb0 : 0 < b) (hb1 : b ≤ 1) (hab : ∀ k ∈ Finset.Ico m n, ‖a k‖ ≤ b)
    (hV : ∑ k ∈ Finset.Ico m n, ‖a k‖ ^ 2 ≤ 1)
    (F P R : ℕ → (ℕ → Bool) → ℝ → ℂ)
    (hFm : ∀ k, Measurable (Function.uncurry (F k))) (hPm : ∀ k, Measurable (Function.uncurry (P k)))
    (hFb : ∀ k ∈ Finset.Ico m n, ∀ ω t, ‖F k ω t‖ ≤ C)
    (step : ∀ k ∈ Finset.Ico m n, ∀ ω t, F (k+1) ω t = F k ω t + (sg ω k : ℂ) * P k ω t + R k ω t)
    (hPp : ∀ k ∈ Finset.Ico m n, ∀ t, Pred k (fun ω => P k ω t))
    (hPb : ∀ k ∈ Finset.Ico m n, ∀ ω t, ‖P k ω t‖ ≤ C * ‖a k‖)
    (hRb : ∀ k ∈ Finset.Ico m n, ∀ ω t, ‖R k ω t‖ ≤ C * ‖a k‖ ^ 2) :
    ∑ k ∈ Finset.Ico m n, ‖a k‖ ^ 2 * ∫ ω, ‖∫ t, F k ω t * ex freq k t ∂mT‖ ^ 2 ∂fairBits ≤ 500 * C ^ 2 * b := by
  classical
  have hpi := Real.pi_pos
  have hpi2 : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_gt_three]
  obtain ⟨g, hg, hcard⟩ := checkpoints (fun k => ‖a k‖ ^ 2) (fun k => by positivity) m n b 1 hb0 hV
  have secF : ∀ k ω, Measurable (F k ω) := fun k ω => (hFm k).comp measurable_prodMk_left
  have secFt : ∀ k t, Measurable (fun ω => F k ω t) := fun k t => (hFm k).comp measurable_prodMk_right
  have secPt : ∀ k t, Measurable (fun ω => P k ω t) := fun k t => (hPm k).comp measurable_prodMk_right
  have exm : ∀ k, Measurable (ex freq k) := fun k => (ex_cont freq k).measurable
  have gmem : ∀ k ∈ Finset.Ico m n, g k ∈ Finset.Ico m n := fun k hk => by
    have := hg k hk; rw [Finset.mem_Ico] at hk ⊢; omega
  -- inner integrals measurable and bounded
  have Im : ∀ (G : (ℕ → Bool) → ℝ → ℂ) (k : ℕ), Measurable (Function.uncurry G) → Measurable fun ω => ∫ t, G ω t * ex freq k t ∂mT := by
    intro G k hG
    have : Measurable (Function.uncurry fun ω t => G ω t * ex freq k t) := hG.mul ((exm k).comp measurable_snd)
    exact (this.stronglyMeasurable.integral_prod_right).measurable
  have Ib : ∀ (G : ℝ → ℂ) (D : ℝ) (k : ℕ), (∀ t, ‖G t‖ ≤ D) → ‖∫ t, G t * ex freq k t ∂mT‖ ≤ D * (2 * Real.pi) := by
    intro G D k hG
    have := MeasureTheory.norm_integral_le_of_norm_le_const (μ := mT) (f := fun t => G t * ex freq k t) (C := D)
      (Filter.Eventually.of_forall fun t => by rw [norm_mul, ex_norm, mul_one]; exact hG t)
    rwa [mT_vol] at this
  have Ii : ∀ (G : (ℕ → Bool) → ℝ → ℂ) (D : ℝ) (k : ℕ), Measurable (Function.uncurry G) → (∀ ω t, ‖G ω t‖ ≤ D) →
      MeasureTheory.Integrable (fun ω => ‖∫ t, G ω t * ex freq k t ∂mT‖ ^ 2) fairBits := by
    intro G D k hG hD
    refine int_bdd ((Im G k hG).norm.pow_const 2) ((D * (2 * Real.pi)) ^ 2) fun ω => ?_
    rw [norm_pow, norm_norm]; exact pow_le_pow_left₀ (norm_nonneg _) (Ib _ D k (hD ω)) 2
  -- difference
  have diff : ∀ k ∈ Finset.Ico m n, ∀ t, ∫ ω, ‖F k ω t - F (g k) ω t‖ ^ 2 ∂fairBits ≤ 4 * C ^ 2 * b := by
    intro k hk t
    obtain ⟨g1, g2, g3⟩ := hg k hk
    have hkn := (Finset.mem_Ico.1 hk).2
    have sub : ∀ i ∈ Finset.Ico (g k) k, i ∈ Finset.Ico m n := fun i hi => by
      rw [Finset.mem_Ico] at hi ⊢; omega
    have tel : ∀ ω, F k ω t - F (g k) ω t = (∑ i ∈ Finset.Ico (g k) k, (sg ω i : ℂ) * P i ω t) + ∑ i ∈ Finset.Ico (g k) k, R i ω t := by
      intro ω
      rw [← Finset.sum_Ico_sub (fun i => F i ω t) g2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [step i (sub i hi) ω t]; ring
    have hR : ∀ ω, ‖∑ i ∈ Finset.Ico (g k) k, R i ω t‖ ^ 2 ≤ C ^ 2 * b := by
      intro ω
      have h1 : ‖∑ i ∈ Finset.Ico (g k) k, R i ω t‖ ≤ C * b := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i hi => hRb i (sub i hi) ω t).trans ?_)
        rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left g3 hC0
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have : (C * b) ^ 2 ≤ C ^ 2 * b := by nlinarith [mul_nonneg (sq_nonneg C) hb0.le]
      linarith
    have o := orth' (g k) (fun i ω => P i ω t) (fun i => secPt i t) (fun i => C * ‖a i‖) k g2
      (fun i hi => hPp i (sub i hi) t) (fun i hi ω => hPb i (sub i hi) ω t)
    have iS : MeasureTheory.Integrable (fun ω => ‖∑ i ∈ Finset.Ico (g k) k, (sg ω i : ℂ) * P i ω t‖ ^ 2) fairBits := by
      refine int_bdd ((Finset.measurable_sum _ fun i _ => (Complex.measurable_ofReal.comp (sg_meas i)).mul (secPt i t)).norm.pow_const 2)
        ((∑ i ∈ Finset.Ico (g k) k, C * ‖a i‖) ^ 2) fun ω => ?_
      rw [norm_pow, norm_norm]
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)) 2
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, sg_abs, one_mul]; exact hPb i (sub i hi) ω t
    have o2 : ∑ i ∈ Finset.Ico (g k) k, ∫ ω, ‖P i ω t‖ ^ 2 ∂fairBits ≤ C ^ 2 * b := by
      calc _ ≤ ∑ i ∈ Finset.Ico (g k) k, C ^ 2 * ‖a i‖ ^ 2 := by
            refine Finset.sum_le_sum fun i hi => ?_
            have : ∫ ω, ‖P i ω t‖ ^ 2 ∂fairBits ≤ ∫ _ω, C ^ 2 * ‖a i‖ ^ 2 ∂fairBits := by
              refine MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity) (MeasureTheory.integrable_const _) (Filter.Eventually.of_forall fun ω => ?_)
              change ‖P i ω t‖ ^ 2 ≤ _
              rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hPb i (sub i hi) ω t) 2
            simpa using this
        _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left g3 (sq_nonneg C)
    calc ∫ ω, ‖F k ω t - F (g k) ω t‖ ^ 2 ∂fairBits
        ≤ ∫ ω, (2 * ‖∑ i ∈ Finset.Ico (g k) k, (sg ω i : ℂ) * P i ω t‖ ^ 2 + 2 * (C ^ 2 * b)) ∂fairBits := by
          refine MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity) ((iS.const_mul 2).add (MeasureTheory.integrable_const _)) (Filter.Eventually.of_forall fun ω => ?_)
          change ‖F k ω t - F (g k) ω t‖ ^ 2 ≤ _
          rw [tel ω]
          have := sq_add_le (∑ i ∈ Finset.Ico (g k) k, (sg ω i : ℂ) * P i ω t) (∑ i ∈ Finset.Ico (g k) k, R i ω t)
          have := hR ω
          linarith
      _ = 2 * (∑ i ∈ Finset.Ico (g k) k, ∫ ω, ‖P i ω t‖ ^ 2 ∂fairBits) + 2 * (C ^ 2 * b) := by
          rw [MeasureTheory.integral_add (iS.const_mul 2) (MeasureTheory.integrable_const _), MeasureTheory.integral_const_mul, o]; simp
      _ ≤ _ := by linarith
  have second : ∀ k ∈ Finset.Ico m n, ∫ ω, ‖∫ t, (F k ω t - F (g k) ω t) * ex freq k t ∂mT‖ ^ 2 ∂fairBits ≤ 160 * C ^ 2 * b := by
    intro k hk
    have hD : ∀ ω t, ‖F k ω t - F (g k) ω t‖ ≤ 2 * C := fun ω t => by
      have := norm_sub_le (F k ω t) (F (g k) ω t)
      have := hFb k hk ω t; have := hFb _ (gmem k hk) ω t; linarith
    have hDm : Measurable (Function.uncurry fun ω t => F k ω t - F (g k) ω t) := (hFm k).sub (hFm (g k))
    have hint : MeasureTheory.Integrable (Function.uncurry fun ω t => ‖F k ω t - F (g k) ω t‖ ^ 2) (fairBits.prod mT) := by
      refine int_bdd (hDm.norm.pow_const 2) ((2 * C) ^ 2) fun p => ?_
      change ‖‖F k p.1 p.2 - F (g k) p.1 p.2‖ ^ 2‖ ≤ _
      rw [norm_pow, norm_norm]; exact pow_le_pow_left₀ (norm_nonneg _) (hD _ _) 2
    calc _ ≤ ∫ ω, 2 * Real.pi * ∫ t, ‖F k ω t - F (g k) ω t‖ ^ 2 ∂mT ∂fairBits := by
          refine MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity) (hint.integral_prod_left.const_mul _) (Filter.Eventually.of_forall fun ω => ?_)
          have := cs_int (fun t => (F k ω t - F (g k) ω t) * ex freq k t) (((secF k ω).sub (secF (g k) ω)).mul (exm k)) (2 * C) (fun t => by
            rw [norm_mul, ex_norm, mul_one]; exact hD ω t)
          simpa only [norm_mul, ex_norm, mul_one] using this
      _ = 2 * Real.pi * ∫ t, ∫ ω, ‖F k ω t - F (g k) ω t‖ ^ 2 ∂fairBits ∂mT := by
          rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_integral_swap hint]
      _ ≤ 2 * Real.pi * ∫ _t, 4 * C ^ 2 * b ∂mT := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => MeasureTheory.integral_nonneg fun _ => by positivity) (MeasureTheory.integrable_const _) (Filter.Eventually.of_forall fun t => diff k hk t)
      _ = 16 * Real.pi ^ 2 * (C ^ 2 * b) := by rw [MeasureTheory.integral_const, mT_vol, smul_eq_mul]; ring
      _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg C) hb0.le]
  have firstI : ∀ c ∈ Finset.Ico m n, ∀ k, MeasureTheory.Integrable (fun ω => ‖∫ t, F c ω t * ex freq k t ∂mT‖ ^ 2) fairBits :=
    fun c hc k => Ii (F c) C k (hFm c) (hFb c hc)
  have first : ∑ k ∈ Finset.Ico m n, ∫ ω, ‖∫ t, F (g k) ω t * ex freq k t ∂mT‖ ^ 2 ∂fairBits ≤ (1 / b + 1) * (2 * Real.pi * C) ^ 2 := by
    calc _ ≤ ∑ c ∈ (Finset.Ico m n).image g, ∑ k ∈ Finset.Ico m n, ∫ ω, ‖∫ t, F c ω t * ex freq k t ∂mT‖ ^ 2 ∂fairBits := by
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun k hk => ?_
          exact Finset.single_le_sum (f := fun c => ∫ ω, ‖∫ t, F c ω t * ex freq k t ∂mT‖ ^ 2 ∂fairBits)
            (fun c _ => MeasureTheory.integral_nonneg fun _ => by positivity) (Finset.mem_image_of_mem g hk)
      _ ≤ ∑ c ∈ (Finset.Ico m n).image g, (2 * Real.pi * C) ^ 2 := by
          refine Finset.sum_le_sum fun c hc => ?_
          obtain ⟨k0, hk0, rfl⟩ := Finset.mem_image.1 hc
          rw [← MeasureTheory.integral_finsetSum _ fun k _ => firstI _ (gmem k0 hk0) k]
          have : ∫ ω, ∑ k ∈ Finset.Ico m n, ‖∫ t, F (g k0) ω t * ex freq k t ∂mT‖ ^ 2 ∂fairBits ≤ ∫ _ω, (2 * Real.pi * C) ^ 2 ∂fairBits := by
            refine MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => by positivity) (MeasureTheory.integrable_const _) (Filter.Eventually.of_forall fun ω => ?_)
            exact bessel freq hinj _ (F (g k0) ω) (secF _ ω) C (hFb _ (gmem k0 hk0) ω)
          simpa using this
      _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
  calc _ ≤ ∑ k ∈ Finset.Ico m n, (2 * b ^ 2 * (∫ ω, ‖∫ t, F (g k) ω t * ex freq k t ∂mT‖ ^ 2 ∂fairBits) + ‖a k‖ ^ 2 * (320 * C ^ 2 * b)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hD : ∀ ω t, ‖F k ω t - F (g k) ω t‖ ≤ 2 * C := fun ω t => by
          have := norm_sub_le (F k ω t) (F (g k) ω t)
          have := hFb k hk ω t; have := hFb _ (gmem k hk) ω t; linarith
        have j2 := Ii (fun ω t => F k ω t - F (g k) ω t) (2 * C) k ((hFm k).sub (hFm (g k))) hD
        have j1 := firstI _ (gmem k hk) k
        have h1 : ∫ ω, ‖∫ t, F k ω t * ex freq k t ∂mT‖ ^ 2 ∂fairBits ≤ 2 * (∫ ω, ‖∫ t, F (g k) ω t * ex freq k t ∂mT‖ ^ 2 ∂fairBits) + 2 * (∫ ω, ‖∫ t, (F k ω t - F (g k) ω t) * ex freq k t ∂mT‖ ^ 2 ∂fairBits) := by
          rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_add (j1.const_mul 2) (j2.const_mul 2)]
          refine MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity) ((j1.const_mul 2).add (j2.const_mul 2)) (Filter.Eventually.of_forall fun ω => ?_)
          have i1 : MeasureTheory.Integrable (fun t => F (g k) ω t * ex freq k t) mT := int_bdd ((secF _ ω).mul (exm k)) C fun t => by
            rw [norm_mul, ex_norm, mul_one]; exact hFb _ (gmem k hk) ω t
          have i2 : MeasureTheory.Integrable (fun t => (F k ω t - F (g k) ω t) * ex freq k t) mT := int_bdd (((secF k ω).sub (secF _ ω)).mul (exm k)) (2 * C) fun t => by
            rw [norm_mul, ex_norm, mul_one]; exact hD ω t
          have : ∫ t, F k ω t * ex freq k t ∂mT = (∫ t, F (g k) ω t * ex freq k t ∂mT) + ∫ t, (F k ω t - F (g k) ω t) * ex freq k t ∂mT := by
            rw [← MeasureTheory.integral_add i1 i2]; congr 1; funext t; ring
          change ‖∫ t, F k ω t * ex freq k t ∂mT‖ ^ 2 ≤ _
          rw [this]; exact sq_add_le _ _
        have h2 := second k hk
        have h3 : ‖a k‖ ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hab k hk) 2
        have h4 : 0 ≤ ∫ ω, ‖∫ t, F (g k) ω t * ex freq k t ∂mT‖ ^ 2 ∂fairBits := MeasureTheory.integral_nonneg fun _ => by positivity
        have h5 : 0 ≤ ‖a k‖ ^ 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h1 h5, mul_le_mul_of_nonneg_left h2 h5, mul_le_mul_of_nonneg_right h3 h4]
    _ ≤ 2 * b ^ 2 * ((1 / b + 1) * (2 * Real.pi * C) ^ 2) + 1 * (320 * C ^ 2 * b) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        gcongr
    _ ≤ _ := by
        have e : 2 * b ^ 2 * ((1 / b + 1) * (2 * Real.pi * C) ^ 2) = 8 * Real.pi ^ 2 * C ^ 2 * (b + b ^ 2) := by field_simp; ring
        rw [e]
        have h1 : b + b ^ 2 ≤ 2 * b := by nlinarith
        have h2 : 8 * Real.pi ^ 2 * C ^ 2 * (b + b ^ 2) ≤ 8 * 10 * C ^ 2 * (2 * b) := by gcongr
        nlinarith [mul_nonneg (sq_nonneg C) hb0.le]

noncomputable def cA (h : ℂ) (i : Fin 3) : ℂ :=
  if i = 0 then ((starRingEnd ℂ) h + 8 * Complex.I) / 2 else if i = 1 then ((starRingEnd ℂ) h + 8) / 2 else (starRingEnd ℂ) h / 2
noncomputable def cB (h : ℂ) (i : Fin 3) : ℂ :=
  if i = 0 then (h + 8 * Complex.I) / 2 else if i = 1 then (h - 8) / 2 else h / 2
noncomputable def lz (h : ℂ) (i : Fin 3) (x : ℂ) : ℂ := cA h i * x + cB h i * (starRingEnd ℂ) x
noncomputable def EE (m : ℕ) (h : ℂ) (x : ℕ → ℂ) (ω : ℕ → Bool) (i : Fin 3) (n : ℕ) : ℂ :=
  ∏ k ∈ Finset.Ico m n, (1 + (sg ω k : ℂ) * lz h i (x k))
noncomputable def MM (m : ℕ) (h : ℂ) (x : ℕ → ℂ) (ω : ℕ → Bool) (n : ℕ) : ℝ :=
  (EE m h x ω 0 n + EE m h x ω 1 n - EE m h x ω 2 n).re
noncomputable def BB (m : ℕ) (h : ℂ) (x : ℕ → ℂ) (ω : ℕ → Bool) (n : ℕ) : ℝ :=
  (EE m h x ω 0 n * lz h 0 (x n) + EE m h x ω 1 n * lz h 1 (x n) - EE m h x ω 2 n * lz h 2 (x n)).re
noncomputable def WW (m : ℕ) (h : ℂ) (x : ℕ → ℂ) (ω : ℕ → Bool) (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.Ico m n, (1 + sg ω k * gam (MM m h x ω k) (BB m h x ω k))

lemma cA_norm (h : ℂ) (hh : ‖h‖ ≤ 32) (i) : ‖cA h i‖ ≤ 20 := by
  have h1 : ‖(starRingEnd ℂ) h‖ ≤ 32 := by rwa [RCLike.norm_conj]
  unfold cA
  split_ifs
  · rw [norm_div, Complex.norm_two]
    have := norm_add_le ((starRingEnd ℂ) h) (8 * Complex.I)
    have e : ‖(8 : ℂ) * Complex.I‖ = 8 := by simp
    linarith
  · rw [norm_div, Complex.norm_two]
    have := norm_add_le ((starRingEnd ℂ) h) 8
    have e : ‖(8 : ℂ)‖ = 8 := by simp
    linarith
  · rw [norm_div, Complex.norm_two]; linarith

lemma cB_norm (h : ℂ) (hh : ‖h‖ ≤ 32) (i) : ‖cB h i‖ ≤ 20 := by
  unfold cB
  split_ifs
  · rw [norm_div, Complex.norm_two]
    have := norm_add_le h (8 * Complex.I)
    have e : ‖(8 : ℂ) * Complex.I‖ = 8 := by simp
    linarith
  · rw [norm_div, Complex.norm_two]
    have := norm_sub_le h 8
    have e : ‖(8 : ℂ)‖ = 8 := by simp
    linarith
  · rw [norm_div, Complex.norm_two]; linarith

lemma lz_norm (h : ℂ) (hh : ‖h‖ ≤ 32) (i x) : ‖lz h i x‖ ≤ 40 * ‖x‖ := by
  unfold lz
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, RCLike.norm_conj]
  nlinarith [cA_norm h hh i, cB_norm h hh i, norm_nonneg x]

lemma EE_succ (m h x ω i n) (hmn : m ≤ n) : EE m h x ω i (n+1) = EE m h x ω i n * (1 + (sg ω n : ℂ) * lz h i (x n)) := by
  unfold EE; rw [Finset.prod_Ico_succ_top hmn]
lemma WW_succ (m h x ω n) (hmn : m ≤ n) : WW m h x ω (n+1) = WW m h x ω n * (1 + sg ω n * gam (MM m h x ω n) (BB m h x ω n)) := by
  unfold WW; rw [Finset.prod_Ico_succ_top hmn]
lemma MM_succ (m h x ω n) (hmn : m ≤ n) : MM m h x ω (n+1) = MM m h x ω n + sg ω n * BB m h x ω n := by
  unfold MM BB; rw [EE_succ _ _ _ _ _ _ hmn, EE_succ _ _ _ _ _ _ hmn, EE_succ _ _ _ _ _ _ hmn, ← Complex.re_ofReal_mul]
  rw [← Complex.add_re]; congr 1; ring

lemma EE_form (m : ℕ) (h : ℂ) (hh : ‖h‖ ≤ 32) (x : ℕ → ℂ) (ω) (i) (n : ℕ) (b : ℝ) (hb : b ≤ 1 / 10 ^ 7)
    (hx : ∀ k ∈ Finset.Ico m n, ‖x k‖ ≤ b) (hv : ∑ k ∈ Finset.Ico m n, ‖x k‖ ^ 2 ≤ 1 / 15)
    (hs : ‖∑ k ∈ Finset.Ico m n, x k ^ 2‖ ≤ 1 / 10 ^ 6) :
    ∃ R : ℂ, ‖R‖ ≤ 1 / 100 ∧ EE m h x ω i n = Complex.exp (cA h i * (∑ k ∈ Finset.Ico m n, (sg ω k : ℂ) * x k)
      + cB h i * (starRingEnd ℂ) (∑ k ∈ Finset.Ico m n, (sg ω k : ℂ) * x k) - cA h i * cB h i * ((∑ k ∈ Finset.Ico m n, ‖x k‖ ^ 2 : ℝ) : ℂ) + R) := by
  classical
  have hz : ∀ k ∈ Finset.Ico m n, ‖(sg ω k : ℂ) * lz h i (x k)‖ ≤ 40 * ‖x k‖ := fun k _ => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, sg_abs, one_mul]; exact lz_norm h hh i _
  have ch : ∀ k, ∃ e : ℂ, k ∈ Finset.Ico m n → (1 + (sg ω k : ℂ) * lz h i (x k) = Complex.exp ((sg ω k : ℂ) * lz h i (x k) - ((sg ω k : ℂ) * lz h i (x k)) ^ 2 / 2 + e) ∧ ‖e‖ ≤ 64000 * b * ‖x k‖ ^ 2) := by
    intro k
    by_cases hk : k ∈ Finset.Ico m n
    · have h1 := hz k hk
      have h2 := hx k hk
      have h7 : (1:ℝ) / 10 ^ 7 ≤ 1 / 1000 := by norm_num
      obtain ⟨e, he, he2⟩ := one_add_exp ((sg ω k : ℂ) * lz h i (x k)) (by linarith)
      refine ⟨e, fun _ => ⟨he, he2.trans ((pow_le_pow_left₀ (norm_nonneg _) h1 3).trans ?_)⟩⟩
      have : (40 * ‖x k‖) ^ 3 = 64000 * ‖x k‖ * ‖x k‖ ^ 2 := by ring
      rw [this]; gcongr
    · exact ⟨0, fun h => absurd h hk⟩
  choose e he using ch
  refine ⟨∑ k ∈ Finset.Ico m n, e k - (cA h i ^ 2 * (∑ k ∈ Finset.Ico m n, x k ^ 2) + cB h i ^ 2 * (starRingEnd ℂ) (∑ k ∈ Finset.Ico m n, x k ^ 2)) / 2, ?_, ?_⟩
  · have h1 : ‖∑ k ∈ Finset.Ico m n, e k‖ ≤ 1 / 200 := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k hk => (he k hk).2).trans ?_)
      rw [← Finset.mul_sum]
      have h0 : 0 ≤ ∑ k ∈ Finset.Ico m n, ‖x k‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
      norm_num at hb
      nlinarith
    have hA := cA_norm h hh i
    have hB := cB_norm h hh i
    have hA2 : ‖cA h i‖ ^ 2 ≤ 400 := by nlinarith [norm_nonneg (cA h i)]
    have hB2 : ‖cB h i‖ ^ 2 ≤ 400 := by nlinarith [norm_nonneg (cB h i)]
    have h2 : ‖(cA h i ^ 2 * (∑ k ∈ Finset.Ico m n, x k ^ 2) + cB h i ^ 2 * (starRingEnd ℂ) (∑ k ∈ Finset.Ico m n, x k ^ 2)) / 2‖ ≤ 1 / 200 := by
      rw [norm_div, Complex.norm_two]
      have := norm_add_le (cA h i ^ 2 * (∑ k ∈ Finset.Ico m n, x k ^ 2)) (cB h i ^ 2 * (starRingEnd ℂ) (∑ k ∈ Finset.Ico m n, x k ^ 2))
      rw [norm_mul, norm_mul, RCLike.norm_conj, norm_pow, norm_pow] at this
      norm_num at hs
      nlinarith [norm_nonneg (∑ k ∈ Finset.Ico m n, x k ^ 2)]
    refine (norm_sub_le _ _).trans ?_
    linarith
  · unfold EE
    rw [Finset.prod_congr rfl fun k hk => (he k hk).1, ← Complex.exp_sum]
    congr 1
    have hsq : ∀ k, (sg ω k : ℂ) ^ 2 = 1 := fun k => by rcases sg_cases ω k with h | h <;> rw [h] <;> simp
    have t : ∀ k, (sg ω k : ℂ) * lz h i (x k) - ((sg ω k : ℂ) * lz h i (x k)) ^ 2 / 2 + e k
        = cA h i * ((sg ω k : ℂ) * x k) + cB h i * (starRingEnd ℂ) ((sg ω k : ℂ) * x k) - cA h i * cB h i * ((‖x k‖ ^ 2 : ℝ) : ℂ)
          + (e k - (cA h i ^ 2 * x k ^ 2 + cB h i ^ 2 * (starRingEnd ℂ) (x k ^ 2)) / 2) := by
      intro k
      have n1 : ((‖x k‖ ^ 2 : ℝ) : ℂ) = x k * (starRingEnd ℂ) (x k) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [mul_pow, hsq, n1, map_mul, Complex.conj_ofReal, map_pow]
      unfold lz; ring
    rw [Finset.sum_congr rfl fun k _ => t k]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div, map_sum, Complex.ofReal_sum]

/-- positivity of M forces both cosines to be not too negative -/
lemma M_cell (h Y : ℂ) (v : ℝ) (hv0 : 0 ≤ v) (hv : v ≤ 1 / 15) (R : Fin 3 → ℂ) (hR : ∀ i, ‖R i‖ ≤ 1 / 100)
    (E : Fin 3 → ℂ) (hE : ∀ i, E i = Complex.exp (cA h i * Y + cB h i * (starRingEnd ℂ) Y - cA h i * cB h i * (v : ℂ) + R i))
    (hM : 0 < (E 0 + E 1 - E 2).re) :
    -(4 / 5) < Real.cos (8 * (Y.re - h.re * v / 2)) ∧ -(4 / 5) < Real.cos (8 * (Y.im - h.im * v / 2)) := by
  set g : ℝ := h.re * Y.re + h.im * Y.im - (h.re ^ 2 + h.im ^ 2) * v / 4 with hg
  set u1 := 8 * (Y.re - h.re * v / 2) with hu1
  set u2 := 8 * (Y.im - h.im * v / 2) with hu2
  have e0 : E 0 = ((Real.exp g * Real.exp (16 * v) : ℝ) : ℂ) * (Complex.exp (u1 * Complex.I) * Complex.exp (R 0)) := by
    rw [hE 0]; push_cast; rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1
    simp only [cA, cB, if_true]
    apply Complex.ext <;> simp [hg, hu1, pow_two] <;> ring
  have e1 : E 1 = ((Real.exp g * Real.exp (16 * v) : ℝ) : ℂ) * (Complex.exp (u2 * Complex.I) * Complex.exp (R 1)) := by
    rw [hE 1]; push_cast; rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1
    simp only [cA, cB, one_ne_zero, if_false, if_true]
    apply Complex.ext <;> simp [hg, hu2, pow_two] <;> ring
  have e2 : E 2 = ((Real.exp g : ℝ) : ℂ) * Complex.exp (R 2) := by
    rw [hE 2]; push_cast; rw [← Complex.exp_add]; congr 1
    have n1 : (2 : Fin 3) ≠ 0 := by decide
    have n2 : (2 : Fin 3) ≠ 1 := by decide
    simp only [cA, cB, n1, n2, if_false]
    apply Complex.ext <;> simp [hg, pow_two] <;> ring
  have hexp : ∀ i, ‖Complex.exp (R i) - 1‖ ≤ 1 / 50 := fun i => by
    have := Complex.norm_exp_sub_one_le (x := R i) ((hR i).trans (by norm_num))
    have := hR i
    linarith
  have hc : ∀ (u : ℝ) (i), (Complex.exp (u * Complex.I) * Complex.exp (R i)).re ≤ Real.cos u + 1 / 50 := by
    intro u i
    have e : Complex.exp (u * Complex.I) * Complex.exp (R i) = Complex.exp (u * Complex.I) + Complex.exp (u * Complex.I) * (Complex.exp (R i) - 1) := by ring
    rw [e, Complex.add_re, Complex.exp_ofReal_mul_I_re]
    have := (Complex.re_le_norm (Complex.exp (u * Complex.I) * (Complex.exp (R i) - 1)))
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul] at this
    linarith [hexp i]
  have h2 : 49 / 50 ≤ (Complex.exp (R 2)).re := by
    have := (Complex.abs_re_le_norm (Complex.exp (R 2) - 1)).trans (hexp 2)
    rw [abs_le, Complex.sub_re, Complex.one_re] at this
    linarith [this.1]
  rw [e0, e1, e2, Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at hM
  have hgp := Real.exp_pos g
  have hsp := Real.exp_pos (16 * v)
  have hs3 : Real.exp (16 * v) ≤ 3 := by
    have a1 : Real.exp (16 * v) ≤ Real.exp (1 + 1 / 15) := Real.exp_le_exp.2 (by linarith)
    have a2 : Real.exp (1 + 1 / 15) = Real.exp 1 * Real.exp (1 / 15) := Real.exp_add _ _
    have a3 : Real.exp (1 / 15) ≤ 1.08 := by
      have := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 15) (by norm_num) (by norm_num)
      norm_num at this ⊢; linarith
    have := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos (1/15 : ℝ), Real.exp_pos 1]
  have key : 0 < Real.exp (16 * v) * (Real.cos u1 + Real.cos u2 + 1 / 25) - 49 / 50 := by
    by_contra hcon
    push Not at hcon
    have b1 := mul_le_mul_of_nonneg_left (hc u1 0) (mul_pos hgp hsp).le
    have b2 := mul_le_mul_of_nonneg_left (hc u2 1) (mul_pos hgp hsp).le
    have b3 := mul_le_mul_of_nonneg_left h2 hgp.le
    have b4 := mul_le_mul_of_nonneg_left hcon hgp.le
    nlinarith
  have c1 := Real.cos_le_one u1
  have c2 := Real.cos_le_one u2
  have pos : 0 < Real.cos u1 + Real.cos u2 + 1 / 25 := by
    by_contra hcon; push Not at hcon; nlinarith
  have : 49 / 50 < 3 * (Real.cos u1 + Real.cos u2 + 1 / 25) := by nlinarith
  constructor <;> linarith

lemma cos_barrier (u u' : ℝ) (hu : |u| < Real.pi) (hd : |u' - u| ≤ 1 / 10) (hc : -(4 / 5) < Real.cos u') : |u'| < Real.pi := by
  by_contra hcon
  push Not at hcon
  have h1 : |u'| ≤ |u| + 1 / 10 := by
    have := abs_add_le u (u' - u); rw [add_sub_cancel] at this; linarith
  have h2 : Real.cos u' = - Real.cos (|u'| - Real.pi) := by rw [Real.cos_sub_pi, Real.cos_abs, neg_neg]
  have h3 := Real.one_sub_sq_div_two_le_cos (x := |u'| - Real.pi)
  have h4 : (|u'| - Real.pi) ^ 2 ≤ (1 / 10) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  rw [h2] at hc; linarith

lemma cell_norm (z : ℂ) (h1 : |8 * z.re| < Real.pi) (h2 : |8 * z.im| < Real.pi) : ‖z‖ ≤ 14 / 25 := by
  have hp := Real.pi_lt_d2
  have a1 : |z.re| ≤ 0.394 := by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 8)] at h1; norm_num at hp ⊢; linarith
  have a2 : |z.im| ≤ 0.394 := by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 8)] at h2; norm_num at hp ⊢; linarith
  have : ‖z‖ ^ 2 ≤ (14 / 25) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have := pow_le_pow_left₀ (abs_nonneg _) a1 2
    have := pow_le_pow_left₀ (abs_nonneg _) a2 2
    rw [sq_abs] at *
    norm_num at *; nlinarith
  exact le_of_sq_le_sq this (by norm_num)

lemma path_inv (m N : ℕ) (h : ℂ) (hh : ‖h‖ ≤ 32) (x : ℕ → ℂ) (ω) (b : ℝ) (hb0 : 0 ≤ b) (hb : b ≤ 1 / 10 ^ 7)
    (hx : ∀ k ∈ Finset.Ico m N, ‖x k‖ ≤ b) (hv : ∑ k ∈ Finset.Ico m N, ‖x k‖ ^ 2 ≤ 1 / 15)
    (hs : ∀ n, m ≤ n → n ≤ N → ‖∑ k ∈ Finset.Ico m n, x k ^ 2‖ ≤ 1 / 10 ^ 6) (n : ℕ) (hmn : m ≤ n) :
    n ≤ N → 0 ≤ WW m h x ω n ∧ (0 < WW m h x ω n → 0 < MM m h x ω n ∧ WW m h x ω n ≤ MM m h x ω n ^ 3 ∧
      ‖(∑ k ∈ Finset.Ico m n, (sg ω k : ℂ) * x k) - h * ((∑ k ∈ Finset.Ico m n, ‖x k‖ ^ 2 : ℝ) : ℂ) / 2‖ ≤ 14 / 25 ∧
      (|8 * ((∑ k ∈ Finset.Ico m n, (sg ω k : ℂ) * x k).re - h.re * (∑ k ∈ Finset.Ico m n, ‖x k‖ ^ 2) / 2)| < Real.pi ∧
       |8 * ((∑ k ∈ Finset.Ico m n, (sg ω k : ℂ) * x k).im - h.im * (∑ k ∈ Finset.Ico m n, ‖x k‖ ^ 2) / 2)| < Real.pi)) := by
  induction n, hmn using Nat.le_induction with
  | base =>
    intro _
    have := Real.pi_pos
    simp [WW, MM, EE, this]
    norm_num
  | succ n hmn ih =>
    intro hnN
    obtain ⟨i1, i2⟩ := ih (by omega)
    rw [WW_succ _ _ _ _ _ hmn]
    rcases i1.eq_or_lt with h0 | h0
    · rw [← h0]; simp
    obtain ⟨j1, j2, j3, j4, j5⟩ := i2 h0
    obtain ⟨g1, g2, g3⟩ := gam_step (MM m h x ω n) (BB m h x ω n) _ j1 i1 j2 (sg ω n) (sg_cases ω n)
    refine ⟨g1, fun hp => ?_⟩
    have hsub : Finset.Ico m (n+1) ⊆ Finset.Ico m N := Finset.Ico_subset_Ico_right hnN
    have hv' : ∑ k ∈ Finset.Ico m (n+1), ‖x k‖ ^ 2 ≤ 1 / 15 :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans hv
    have M1 := g2 hp
    rw [← MM_succ _ _ _ _ _ hmn] at M1
    have g3' := g3 hp
    rw [← MM_succ _ _ _ _ _ hmn] at g3'
    choose R hR hE using fun i => EE_form m h hh x ω i (n+1) b hb (fun k hk => hx k (hsub hk)) hv' (hs (n+1) (by omega) hnN)
    have cell := M_cell h _ _ (Finset.sum_nonneg fun _ _ => by positivity) hv' R hR (fun i => EE m h x ω i (n+1)) hE M1
    have hxn : ‖x n‖ ≤ b := hx n (Finset.mem_Ico.2 ⟨hmn, by omega⟩)
    have hsg := sg_abs ω n
    have hr1 := Complex.abs_re_le_norm h
    have hr2 := Complex.abs_im_le_norm h
    have hq1 := Complex.abs_re_le_norm (x n)
    have hq2 := Complex.abs_im_le_norm (x n)
    have hxn0 := norm_nonneg (x n)
    norm_num at hb
    have hx2 : ‖x n‖ ^ 2 ≤ 1 / 10000000 := by nlinarith
    have small : ∀ p q : ℝ, |p| ≤ ‖h‖ → |q| ≤ ‖x n‖ → |8 * (sg ω n * q - p * ‖x n‖ ^ 2 / 2)| ≤ 1 / 10 := by
      intro p q hp hq
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 8)]
      have := abs_sub (sg ω n * q) (p * ‖x n‖ ^ 2 / 2)
      have e1 : |sg ω n * q| = |q| := by rw [abs_mul, hsg, one_mul]
      have e2 : |p * ‖x n‖ ^ 2 / 2| ≤ 32 * (1 / 10000000) / 2 := by
        rw [abs_div, abs_mul, abs_two, abs_of_nonneg (by positivity : 0 ≤ ‖x n‖ ^ 2)]
        gcongr; exact hp.trans hh
      norm_num at e2 ⊢
      linarith
    have k1 : |8 * ((∑ k ∈ Finset.Ico m (n+1), (sg ω k : ℂ) * x k).re - h.re * (∑ k ∈ Finset.Ico m (n+1), ‖x k‖ ^ 2) / 2)| < Real.pi := by
      refine cos_barrier _ _ j4 ?_ cell.1
      rw [Finset.sum_Ico_succ_top hmn, Finset.sum_Ico_succ_top hmn, Complex.add_re, Complex.re_ofReal_mul]
      convert small h.re (x n).re hr1 hq1 using 2; ring
    have k2 : |8 * ((∑ k ∈ Finset.Ico m (n+1), (sg ω k : ℂ) * x k).im - h.im * (∑ k ∈ Finset.Ico m (n+1), ‖x k‖ ^ 2) / 2)| < Real.pi := by
      refine cos_barrier _ _ j5 ?_ cell.2
      rw [Finset.sum_Ico_succ_top hmn, Finset.sum_Ico_succ_top hmn, Complex.add_im, Complex.im_ofReal_mul]
      convert small h.im (x n).im hr2 hq2 using 2; ring
    refine ⟨M1, g3', cell_norm _ ?_ ?_, k1, k2⟩
    · convert k1 using 3
      rw [Complex.sub_re]; congr 1
      have : h * ((∑ k ∈ Finset.Ico m (n+1), ‖x k‖ ^ 2 : ℝ) : ℂ) / 2 = ((((∑ k ∈ Finset.Ico m (n+1), ‖x k‖ ^ 2) / 2 : ℝ)) : ℂ) * h := by push_cast; ring
      rw [this, Complex.re_ofReal_mul]; ring
    · convert k2 using 3
      rw [Complex.sub_im]; congr 1
      have : h * ((∑ k ∈ Finset.Ico m (n+1), ‖x k‖ ^ 2 : ℝ) : ℂ) / 2 = ((((∑ k ∈ Finset.Ico m (n+1), ‖x k‖ ^ 2) / 2 : ℝ)) : ℂ) * h := by push_cast; ring
      rw [this, Complex.im_ofReal_mul]; ring

lemma EE_bound (m N : ℕ) (h : ℂ) (hh : ‖h‖ ≤ 32) (x : ℕ → ℂ) (ω) (b : ℝ) (hb0 : 0 ≤ b) (hb : b ≤ 1 / 10 ^ 7)
    (hx : ∀ k ∈ Finset.Ico m N, ‖x k‖ ≤ b) (hv : ∑ k ∈ Finset.Ico m N, ‖x k‖ ^ 2 ≤ 1 / 15)
    (hs : ∀ n, m ≤ n → n ≤ N → ‖∑ k ∈ Finset.Ico m n, x k ^ 2‖ ≤ 1 / 10 ^ 6) (n : ℕ) (hmn : m ≤ n) (hnN : n ≤ N)
    (hW : 0 < WW m h x ω n) (i) : ‖EE m h x ω i n‖ ≤ Real.exp 200 ∧ ‖∑ k ∈ Finset.Ico m n, (sg ω k : ℂ) * x k‖ ≤ 2 := by
  obtain ⟨_, _, j3, _⟩ := (path_inv m N h hh x ω b hb0 hb hx hv hs n hmn hnN).2 hW
  have hsub : Finset.Ico m n ⊆ Finset.Ico m N := Finset.Ico_subset_Ico_right hnN
  have hv' : ∑ k ∈ Finset.Ico m n, ‖x k‖ ^ 2 ≤ 1 / 15 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans hv
  have hv0 : 0 ≤ ∑ k ∈ Finset.Ico m n, ‖x k‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  obtain ⟨R, hR, hE⟩ := EE_form m h hh x ω i n b hb (fun k hk => hx k (hsub hk)) hv' (hs n hmn hnN)
  set Y := ∑ k ∈ Finset.Ico m n, (sg ω k : ℂ) * x k
  set v := ∑ k ∈ Finset.Ico m n, ‖x k‖ ^ 2
  have hvn : ‖(v : ℂ)‖ ≤ 1 / 15 := by rw [Complex.norm_real, Real.norm_of_nonneg hv0]; exact hv'
  have hY : ‖Y‖ ≤ 2 := by
    have e : Y = (Y - h * (v : ℂ) / 2) + h * (v : ℂ) / 2 := by ring
    have h2 : ‖h * (v : ℂ) / 2‖ ≤ 32 * (1 / 15) / 2 := by
      rw [norm_div, norm_mul, Complex.norm_two]; gcongr
    rw [e]; refine (norm_add_le _ _).trans ?_
    linarith
  refine ⟨?_, hY⟩
  rw [hE]
  refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
  have hA := cA_norm h hh i
  have hB := cB_norm h hh i
  have t1 : ‖cA h i * Y‖ ≤ 20 * 2 := by rw [norm_mul]; gcongr
  have t2 : ‖cB h i * (starRingEnd ℂ) Y‖ ≤ 20 * 2 := by rw [norm_mul, RCLike.norm_conj]; gcongr
  have t3 : ‖cA h i * cB h i * (v : ℂ)‖ ≤ 20 * 20 * (1 / 15) := by rw [norm_mul, norm_mul]; gcongr
  have n1 := norm_add_le (cA h i * Y + cB h i * (starRingEnd ℂ) Y - cA h i * cB h i * (v : ℂ)) R
  have n2 := norm_sub_le (cA h i * Y + cB h i * (starRingEnd ℂ) Y) (cA h i * cB h i * (v : ℂ))
  have n3 := norm_add_le (cA h i * Y) (cB h i * (starRingEnd ℂ) Y)
  linarith

lemma gam_abs (M β : ℝ) (hM : 0 < M) : |gam M β| ≤ 1 := by
  have h1 := (gam_step M β (M ^ 3) hM (by positivity) le_rfl 1 (Or.inl rfl)).1
  have h2 := (gam_step M β (M ^ 3) hM (by positivity) le_rfl (-1) (Or.inr rfl)).1
  have h3 : 0 < M ^ 3 := by positivity
  rw [abs_le]
  constructor
  · have := nonneg_of_mul_nonneg_right h1 h3; linarith
  · have := nonneg_of_mul_nonneg_right h2 h3; linarith

lemma gam_eq (M β : ℝ) : gam M β = if |β| < M then (3 * M ^ 2 * β + β ^ 3) / (M ^ 3 + 3 * M * β ^ 2) else if 0 < β then 1 else if β < 0 then -1 else 0 := by
  unfold gam
  split_ifs with h1 h2 h3
  · rfl
  · rw [sign_pos h2]; simp
  · rw [sign_neg h3]; simp
  · have : β = 0 := by linarith
    simp [this]

lemma gam_meas {α : Type*} [MeasurableSpace α] (M β : α → ℝ) (hM : Measurable M) (hβ : Measurable β) :
    Measurable fun p => gam (M p) (β p) := by
  simp only [gam_eq]
  refine Measurable.ite (measurableSet_lt (by simpa [Real.norm_eq_abs] using hβ.norm) hM) (by fun_prop) ?_
  refine Measurable.ite (measurableSet_lt measurable_const hβ) measurable_const ?_
  exact Measurable.ite (measurableSet_lt hβ measurable_const) measurable_const measurable_const

lemma conj_meas {α : Type*} [MeasurableSpace α] (f : α → ℂ) (hf : Measurable f) : Measurable fun p => (starRingEnd ℂ) (f p) :=
  Complex.continuous_conj.measurable.comp hf

lemma cA_meas {α : Type*} [MeasurableSpace α] (h : α → ℂ) (hh : Measurable h) (i) : Measurable fun p => cA (h p) i := by
  have := conj_meas h hh
  unfold cA; split_ifs <;> fun_prop
lemma cB_meas {α : Type*} [MeasurableSpace α] (h : α → ℂ) (hh : Measurable h) (i) : Measurable fun p => cB (h p) i := by
  unfold cB; split_ifs <;> fun_prop
lemma lz_meas {α : Type*} [MeasurableSpace α] (h x : α → ℂ) (hh : Measurable h) (hx : Measurable x) (i) : Measurable fun p => lz (h p) i (x p) := by
  unfold lz; exact ((cA_meas h hh i).mul hx).add ((cB_meas h hh i).mul (conj_meas x hx))

lemma EE_meas {α : Type*} [MeasurableSpace α] (m) (h : α → ℂ) (x : α → ℕ → ℂ) (s : α → ℕ → Bool) (hh : Measurable h)
    (hx : ∀ k, Measurable fun p => x p k) (hs : Measurable s) (i n) : Measurable fun p => EE m (h p) (x p) (s p) i n := by
  unfold EE
  refine Finset.measurable_prod _ fun k _ => ?_
  exact measurable_const.add ((Complex.measurable_ofReal.comp ((sg_meas k).comp hs)).mul (lz_meas h _ hh (hx k) i))
lemma MM_meas {α : Type*} [MeasurableSpace α] (m) (h : α → ℂ) (x : α → ℕ → ℂ) (s : α → ℕ → Bool) (hh : Measurable h)
    (hx : ∀ k, Measurable fun p => x p k) (hs : Measurable s) (n) : Measurable fun p => MM m (h p) (x p) (s p) n := by
  have := EE_meas m h x s hh hx hs
  exact Complex.measurable_re.comp (((this 0 n).add (this 1 n)).sub (this 2 n))
lemma BB_meas {α : Type*} [MeasurableSpace α] (m) (h : α → ℂ) (x : α → ℕ → ℂ) (s : α → ℕ → Bool) (hh : Measurable h)
    (hx : ∀ k, Measurable fun p => x p k) (hs : Measurable s) (n) : Measurable fun p => BB m (h p) (x p) (s p) n := by
  have := EE_meas m h x s hh hx hs
  have l := fun i => lz_meas h _ hh (hx n) i
  exact Complex.measurable_re.comp ((((this 0 n).mul (l 0)).add ((this 1 n).mul (l 1))).sub ((this 2 n).mul (l 2)))
lemma WW_meas {α : Type*} [MeasurableSpace α] (m) (h : α → ℂ) (x : α → ℕ → ℂ) (s : α → ℕ → Bool) (hh : Measurable h)
    (hx : ∀ k, Measurable fun p => x p k) (hs : Measurable s) (n) : Measurable fun p => WW m (h p) (x p) (s p) n := by
  unfold WW
  refine Finset.measurable_prod _ fun k _ => ?_
  exact measurable_const.add (((sg_meas k).comp hs).mul (gam_meas _ _ (MM_meas m h x s hh hx hs k) (BB_meas m h x s hh hx hs k)))

lemma sg_congr {ω ω' : ℕ → Bool} {k : ℕ} (h : ω k = ω' k) : sg ω k = sg ω' k := by unfold sg; rw [h]
lemma EE_pred (m h x i n) : Pred n (fun ω => EE m h x ω i n) := fun ω ω' H =>
  Finset.prod_congr rfl fun k hk => by rw [sg_congr (H k (Finset.mem_Ico.1 hk).2)]
lemma MM_pred (m h x n) : Pred n (fun ω => MM m h x ω n) := fun ω ω' H => by
  have := fun i => EE_pred m h x i n ω ω' H
  simp only at this; simp only [MM, this]
lemma BB_pred (m h x n) : Pred n (fun ω => BB m h x ω n) := fun ω ω' H => by
  have := fun i => EE_pred m h x i n ω ω' H
  simp only at this; simp only [BB, this]
lemma WW_pred (m h x n) : Pred n (fun ω => WW m h x ω n) := fun ω ω' H =>
  Finset.prod_congr rfl fun k hk => by
    have hk' := (Finset.mem_Ico.1 hk).2
    have a1 := MM_pred m h x k ω ω' fun j hj => H j (hj.trans hk')
    have a2 := BB_pred m h x k ω ω' fun j hj => H j (hj.trans hk')
    simp only at a1 a2
    rw [sg_congr (H k hk'), a1, a2]

noncomputable def PS (a : ℕ → ℂ) (freq : ℕ → ℤ) (n : ℕ) (ω : ℕ → Bool) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range n, (sg ω k : ℂ) * (a k * ex freq k t)
lemma PS_pred (a freq n t) : Pred n (fun ω => PS a freq n ω t) := fun ω ω' H =>
  Finset.sum_congr rfl fun k hk => by rw [sg_congr (H k (Finset.mem_range.1 hk))]
lemma PS_meas (a freq n) : Measurable (Function.uncurry (PS a freq n)) := by
  change Measurable (fun p : (ℕ → Bool) × ℝ => ∑ k ∈ Finset.range n, (sg p.1 k : ℂ) * (a k * ex freq k p.2))
  refine Finset.measurable_sum _ fun k _ => ?_
  exact (Complex.measurable_ofReal.comp ((sg_meas k).comp measurable_fst)).mul (measurable_const.mul ((ex_cont freq k).measurable.comp measurable_snd))

/-- one-sided updated K -/
noncomputable def Kst (m : ℕ) (h : ℂ) (x : ℕ → ℂ) (ω : ℕ → Bool) (i : Fin 3) (n : ℕ) (e : ℝ) : ℂ :=
  ((WW m h x ω n * (1 + e * gam (MM m h x ω n) (BB m h x ω n)) / (MM m h x ω n + e * BB m h x ω n) : ℝ) : ℂ) *
    (EE m h x ω i n * (1 + (e : ℂ) * lz h i (x n)))
noncomputable def KK (m : ℕ) (h : ℂ) (x : ℕ → ℂ) (ω : ℕ → Bool) (i : Fin 3) (n : ℕ) : ℂ :=
  ((WW m h x ω n / MM m h x ω n : ℝ) : ℂ) * EE m h x ω i n

lemma KK_succ (m h x ω i n) (hmn : m ≤ n) : KK m h x ω i (n+1) = Kst m h x ω i n (sg ω n) := by
  unfold KK Kst; rw [WW_succ _ _ _ _ _ hmn, MM_succ _ _ _ _ _ hmn, EE_succ _ _ _ _ _ _ hmn]
lemma KK_step (m h x ω i n) (hmn : m ≤ n) : KK m h x ω i (n+1) = KK m h x ω i n
    + (sg ω n : ℂ) * ((Kst m h x ω i n 1 - Kst m h x ω i n (-1)) / 2) + ((Kst m h x ω i n 1 + Kst m h x ω i n (-1)) / 2 - KK m h x ω i n) := by
  rw [KK_succ _ _ _ _ _ _ hmn]
  rcases sg_cases ω n with h | h <;> rw [h] <;> push_cast <;> ring

set_option maxHeartbeats 2000000 in
/-- bounds for K, its increments, and the linearisation, at a fixed point. -/
lemma K_bounds (m N : ℕ) (h : ℂ) (hh : ‖h‖ ≤ 32) (x : ℕ → ℂ) (ω) (b : ℝ) (hb0 : 0 ≤ b) (hb : b ≤ 1 / 10 ^ 7)
    (hx : ∀ k ∈ Finset.Ico m N, ‖x k‖ ≤ b) (hv : ∑ k ∈ Finset.Ico m N, ‖x k‖ ^ 2 ≤ 1 / 15)
    (hs : ∀ n, m ≤ n → n ≤ N → ‖∑ k ∈ Finset.Ico m n, x k ^ 2‖ ≤ 1 / 10 ^ 6) (n : ℕ) (hn : n ∈ Finset.Ico m N) (K : ℝ) (hK1 : 1 ≤ K) (hK : Real.exp 200 ≤ K) :
    |WW m h x ω n| ≤ 27 * K ^ 3 ∧ |WW m h x ω n * gam (MM m h x ω n) (BB m h x ω n)| ≤ 27 * K ^ 3 ∧
    (∀ i, ‖KK m h x ω i n‖ ≤ 10 ^ 7 * K ^ 3) ∧
    (∀ i, ‖(Kst m h x ω i n 1 - Kst m h x ω i n (-1)) / 2‖ ≤ 10 ^ 7 * K ^ 3 * ‖x n‖) ∧
    (∀ i, ‖(Kst m h x ω i n 1 + Kst m h x ω i n (-1)) / 2 - KK m h x ω i n‖ ≤ 10 ^ 7 * K ^ 3 * ‖x n‖ ^ 2) ∧
    |WW m h x ω n * gam (MM m h x ω n) (BB m h x ω n) - 3 * (KK m h x ω 0 n * lz h 0 (x n) + KK m h x ω 1 n * lz h 1 (x n) - KK m h x ω 2 n * lz h 2 (x n)).re|
      ≤ 10 ^ 7 * K ^ 3 * ‖x n‖ ^ 2 := by
  have hn' := Finset.mem_Ico.1 hn
  obtain ⟨p1, p2⟩ := path_inv m N h hh x ω b hb0 hb hx hv hs n hn'.1 hn'.2.le
  have hK3 : 0 < K ^ 3 := by positivity
  have hxn0 := norm_nonneg (x n)
  rcases p1.eq_or_lt with h0 | h0
  · have hW : WW m h x ω n = 0 := h0.symm
    simp only [KK, Kst, hW, zero_mul, zero_div, Complex.ofReal_zero, sub_self, add_zero, norm_zero, abs_zero, mul_zero, Complex.zero_re, sub_zero]
    exact ⟨by positivity, by positivity, fun _ => by positivity, fun _ => by positivity, fun _ => by positivity, by positivity⟩
  obtain ⟨hM, hW3, _⟩ := p2 h0
  have hE : ∀ i, ‖EE m h x ω i n‖ ≤ K := fun i => (EE_bound m N h hh x ω b hb0 hb hx hv hs n hn'.1 hn'.2.le h0 i).1.trans hK
  have hx1 : ‖x n‖ ≤ 1 := (hx n hn).trans (hb.trans (by norm_num))
  have hl : ∀ i, ‖lz h i (x n)‖ ≤ 40 * ‖x n‖ := fun i => lz_norm h hh i _
  have hMK : MM m h x ω n ≤ 3 * K := by
    unfold MM
    refine (Complex.re_le_norm _).trans ((norm_sub_le _ _).trans ?_)
    have := norm_add_le (EE m h x ω 0 n) (EE m h x ω 1 n)
    linarith [hE 0, hE 1, hE 2]
  have hβ : |BB m h x ω n| ≤ 120 * K * ‖x n‖ := by
    unfold BB
    refine (Complex.abs_re_le_norm _).trans ((norm_sub_le _ _).trans ?_)
    have h1 := norm_add_le (EE m h x ω 0 n * lz h 0 (x n)) (EE m h x ω 1 n * lz h 1 (x n))
    have h2 : ∀ i, ‖EE m h x ω i n * lz h i (x n)‖ ≤ K * (40 * ‖x n‖) := fun i => by
      rw [norm_mul]; exact mul_le_mul (hE i) (hl i) (norm_nonneg _) (by linarith)
    linarith [h2 0, h2 1, h2 2]
  obtain ⟨g1, g2, g3, g4⟩ := gam_L (MM m h x ω n) (BB m h x ω n) (WW m h x ω n) hM p1 hW3
  have hga := gam_abs (MM m h x ω n) (BB m h x ω n) hM
  have hBeq : 3 * (KK m h x ω 0 n * lz h 0 (x n) + KK m h x ω 1 n * lz h 1 (x n) - KK m h x ω 2 n * lz h 2 (x n)).re = 3 * (WW m h x ω n / MM m h x ω n) * BB m h x ω n := by
    have : KK m h x ω 0 n * lz h 0 (x n) + KK m h x ω 1 n * lz h 1 (x n) - KK m h x ω 2 n * lz h 2 (x n)
      = ((WW m h x ω n / MM m h x ω n : ℝ) : ℂ) * (EE m h x ω 0 n * lz h 0 (x n) + EE m h x ω 1 n * lz h 1 (x n) - EE m h x ω 2 n * lz h 2 (x n)) := by
      unfold KK; ring
    rw [this, Complex.re_ofReal_mul]; unfold BB; ring
  rw [hBeq]
  have hKst : ∀ i, Kst m h x ω i n 1 = ((WW m h x ω n * (1 + gam (MM m h x ω n) (BB m h x ω n)) / (MM m h x ω n + BB m h x ω n) : ℝ) : ℂ) * (EE m h x ω i n * (1 + lz h i (x n))) := fun i => by
    unfold Kst; simp only [one_mul, Complex.ofReal_one]
  have hKst' : ∀ i, Kst m h x ω i n (-1) = ((WW m h x ω n * (1 - gam (MM m h x ω n) (BB m h x ω n)) / (MM m h x ω n - BB m h x ω n) : ℝ) : ℂ) * (EE m h x ω i n * (1 - lz h i (x n))) := fun i => by
    unfold Kst; rw [neg_one_mul, neg_one_mul, ← sub_eq_add_neg, ← sub_eq_add_neg, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, ← sub_eq_add_neg]
  simp only [hKst, hKst', KK]
  generalize WW m h x ω n * (1 + gam (MM m h x ω n) (BB m h x ω n)) / (MM m h x ω n + BB m h x ω n) = Lp at *
  generalize WW m h x ω n * (1 - gam (MM m h x ω n) (BB m h x ω n)) / (MM m h x ω n - BB m h x ω n) = Lm at *
  have hL0 : 0 ≤ WW m h x ω n / MM m h x ω n := by positivity
  generalize WW m h x ω n / MM m h x ω n = L at *
  generalize BB m h x ω n = β at *
  generalize MM m h x ω n = M at *
  generalize WW m h x ω n = W at *
  set X := ‖x n‖ with hX
  have hKp : 0 < K := by linarith
  have hM2 : M ^ 2 ≤ 9 * K ^ 2 := by nlinarith
  have hW27 : W ≤ 27 * K ^ 3 := hW3.trans ((pow_le_pow_left₀ hM.le hMK 3).trans (by ring_nf; rfl))
  have hβ2 : β ^ 2 ≤ 14400 * K ^ 2 * X ^ 2 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hβ 2).trans (by ring_nf; rfl)
  have hp : |(Lp - Lm) / 2| ≤ 720 * K ^ 2 * X := by
    refine g1.trans ?_
    calc 2 * M * |β| ≤ 2 * (3 * K) * (120 * K * X) := by gcongr
      _ = _ := by ring
  have hq : |(Lp + Lm) / 2 - L| ≤ 43200 * K ^ 2 * X ^ 2 := by linarith
  have hX2 : X ^ 2 ≤ X := by nlinarith
  have hK2 : 0 < K ^ 2 := by positivity
  have hq' : |(Lp + Lm) / 2 - L| ≤ 43200 * K ^ 2 * X := hq.trans (by gcongr)
  have hq1 : |(Lp + Lm) / 2| ≤ 43209 * K ^ 2 := by
    have := abs_add_le ((Lp + Lm) / 2 - L) L
    rw [sub_add_cancel, abs_of_nonneg hL0] at this
    have : 43200 * K ^ 2 * X ≤ 43200 * K ^ 2 * 1 := by gcongr
    linarith
  refine ⟨by rwa [abs_of_nonneg p1], ?_, fun i => ?_, fun i => ?_, fun i => ?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg p1]
    calc W * |gam M β| ≤ W * 1 := by gcongr
      _ ≤ _ := by linarith
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hL0]
    calc L * ‖EE m h x ω i n‖ ≤ (9 * K ^ 2) * K := mul_le_mul (g4.trans hM2) (hE i) (norm_nonneg _) (by positivity)
      _ ≤ _ := by nlinarith
  · have e : ((Lp : ℂ) * (EE m h x ω i n * (1 + lz h i (x n))) - (Lm : ℂ) * (EE m h x ω i n * (1 - lz h i (x n)))) / 2
        = EE m h x ω i n * ((((Lp - Lm) / 2 : ℝ) : ℂ) + lz h i (x n) * (((Lp + Lm) / 2 : ℝ) : ℂ)) := by push_cast; ring
    rw [e, norm_mul]
    have b1 : ‖(((Lp - Lm) / 2 : ℝ) : ℂ) + lz h i (x n) * (((Lp + Lm) / 2 : ℝ) : ℂ)‖ ≤ 720 * K ^ 2 * X + 40 * X * (43209 * K ^ 2) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      exact add_le_add hp (mul_le_mul (hl i) hq1 (abs_nonneg _) (by positivity))
    calc _ ≤ K * (720 * K ^ 2 * X + 40 * X * (43209 * K ^ 2)) := mul_le_mul (hE i) b1 (norm_nonneg _) hKp.le
      _ = 1729080 * (K ^ 3 * X) := by ring
      _ ≤ _ := by nlinarith [mul_nonneg hK3.le hxn0]
  · have e : ((Lp : ℂ) * (EE m h x ω i n * (1 + lz h i (x n))) + (Lm : ℂ) * (EE m h x ω i n * (1 - lz h i (x n)))) / 2 - (L : ℂ) * EE m h x ω i n
        = EE m h x ω i n * ((((Lp + Lm) / 2 - L : ℝ) : ℂ) + lz h i (x n) * (((Lp - Lm) / 2 : ℝ) : ℂ)) := by push_cast; ring
    rw [e, norm_mul]
    have b1 : ‖(((Lp + Lm) / 2 - L : ℝ) : ℂ) + lz h i (x n) * (((Lp - Lm) / 2 : ℝ) : ℂ)‖ ≤ 43200 * K ^ 2 * X ^ 2 + 40 * X * (720 * K ^ 2 * X) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      exact add_le_add hq (mul_le_mul (hl i) hp (abs_nonneg _) (by positivity))
    calc _ ≤ K * (43200 * K ^ 2 * X ^ 2 + 40 * X * (720 * K ^ 2 * X)) := mul_le_mul (hE i) b1 (norm_nonneg _) hKp.le
      _ = 72000 * (K ^ 3 * X ^ 2) := by ring
      _ ≤ _ := by nlinarith [mul_nonneg hK3.le (sq_nonneg X)]
  · refine g3.trans ?_
    calc 8 * M * β ^ 2 ≤ 8 * (3 * K) * (14400 * K ^ 2 * X ^ 2) := by gcongr
      _ = 345600 * (K ^ 3 * X ^ 2) := by ring
      _ ≤ _ := by nlinarith [mul_nonneg hK3.le (sq_nonneg X)]

lemma fam_bound (a : ℕ → ℂ) (freq : ℕ → ℤ) (hinj : Function.Injective freq) (m N : ℕ)
    (b : ℝ) (hb0 : 0 < b) (hb : b ≤ 1 / 10 ^ 7) (hab : ∀ k ∈ Finset.Ico m N, ‖a k‖ ≤ b)
    (hV2 : ∑ k ∈ Finset.Ico m N, ‖a k‖ ^ 2 ≤ 1 / 15) (K : ℝ) (hK1 : 1 ≤ K) (hK : Real.exp 200 ≤ K)
    (h : (ℕ → Bool) → ℝ → ℂ) (hhm : Measurable (Function.uncurry h)) (hhp : ∀ t, Pred m fun ω => h ω t)
    (G : (ℕ → Bool) → ℝ → ℝ) (hGm : Measurable (Function.uncurry G)) (hGp : ∀ t, Pred m fun ω => G ω t)
    (Λ : ℝ) (hΛ : 0 ≤ Λ) (hGb : ∀ ω t, |G ω t| ≤ Λ)
    (supp : ∀ ω t, G ω t ≠ 0 → ‖h ω t‖ ≤ 32 ∧ ∀ n, m ≤ n → n ≤ N → ‖∑ k ∈ Finset.Ico m n, (a k * ex freq k t) ^ 2‖ ≤ 1 / 10 ^ 6)
    (c : ℂ → ℂ) (hcm : Measurable c) (hcb : ∀ z, ‖z‖ ≤ 32 → ‖c z‖ ≤ 20) (T : ℂ ≃ₗᵢ[ℝ] ℂ) (i : Fin 3) :
    ∑ k ∈ Finset.Ico m N, ‖a k‖ ^ 2 * ∫ ω, ‖∫ t, T ((G ω t : ℂ) * (c (h ω t) * KK m (h ω t) (fun k => a k * ex freq k t) ω i k)) * ex freq k t ∂mT‖ ^ 2 ∂fairBits
      ≤ 2 * 10 ^ 19 * K ^ 6 * Λ ^ 2 * b := by
  have xm : ∀ k, Measurable fun p : (ℕ → Bool) × ℝ => a k * ex freq k p.2 := fun k =>
    measurable_const.mul ((ex_cont freq k).measurable.comp measurable_snd)
  have hEm := fun i n => EE_meas m (fun p : (ℕ → Bool) × ℝ => h p.1 p.2) (fun p k => a k * ex freq k p.2) (fun p => p.1) hhm xm measurable_fst i n
  have hMm := fun n => MM_meas m (fun p : (ℕ → Bool) × ℝ => h p.1 p.2) (fun p k => a k * ex freq k p.2) (fun p => p.1) hhm xm measurable_fst n
  have hBm := fun n => BB_meas m (fun p : (ℕ → Bool) × ℝ => h p.1 p.2) (fun p k => a k * ex freq k p.2) (fun p => p.1) hhm xm measurable_fst n
  have hWm := fun n => WW_meas m (fun p : (ℕ → Bool) × ℝ => h p.1 p.2) (fun p k => a k * ex freq k p.2) (fun p => p.1) hhm xm measurable_fst n
  have hlm := fun i k => lz_meas (fun p : (ℕ → Bool) × ℝ => h p.1 p.2) _ hhm (xm k) i
  have hKm : ∀ k, Measurable fun p : (ℕ → Bool) × ℝ => KK m (h p.1 p.2) (fun k => a k * ex freq k p.2) p.1 i k := fun k =>
    (Complex.measurable_ofReal.comp ((hWm k).div (hMm k))).mul (hEm i k)
  have hKsm : ∀ k (e : ℝ), Measurable fun p : (ℕ → Bool) × ℝ => Kst m (h p.1 p.2) (fun k => a k * ex freq k p.2) p.1 i k e := fun k e =>
    (Complex.measurable_ofReal.comp (((hWm k).mul (measurable_const.add ((gam_meas _ _ (hMm k) (hBm k)).const_mul e))).div ((hMm k).add ((hBm k).const_mul e)))).mul
      ((hEm i k).mul (measurable_const.add ((hlm i k).const_mul _)))
  have hGc : Measurable fun p : (ℕ → Bool) × ℝ => ((G p.1 p.2 : ℝ) : ℂ) := Complex.measurable_ofReal.comp hGm
  have hcc : Measurable fun p : (ℕ → Bool) × ℝ => c (h p.1 p.2) := hcm.comp hhm
  have xn : ∀ k t, ‖a k * ex freq k t‖ = ‖a k‖ := fun k t => by rw [norm_mul, ex_norm, mul_one]
  have bd : ∀ ω t, G ω t ≠ 0 → ∀ k ∈ Finset.Ico m N, _ := fun ω t hG k hk =>
    K_bounds m N (h ω t) (supp ω t hG).1 (fun k => a k * ex freq k t) ω b hb0.le hb (fun k hk => by rw [xn]; exact hab k hk)
      (by simp only [xn]; exact hV2) (supp ω t hG).2 k hk K hK1 hK
  have hK3 : 0 < K ^ 3 := by positivity
  have gen : ∀ ω t (z : ℂ) (B : ℝ), 0 ≤ B → (G ω t ≠ 0 → ‖z‖ ≤ B) → ‖T ((G ω t : ℂ) * (c (h ω t) * z))‖ ≤ Λ * (20 * B) := by
    intro ω t z B hB hz
    rw [LinearIsometryEquiv.norm_map, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases hG : G ω t = 0
    · rw [hG]; simp; positivity
    · rw [norm_mul]
      exact mul_le_mul (hGb ω t) (mul_le_mul (hcb _ (supp ω t hG).1) (hz hG) (norm_nonneg _) (by norm_num)) (by positivity) hΛ
  have := abessel a freq hinj m N (Λ * (20 * (10 ^ 7 * K ^ 3))) b (by positivity) hb0 (hb.trans (by norm_num)) hab (hV2.trans (by norm_num))
    (fun k ω t => T ((G ω t : ℂ) * (c (h ω t) * KK m (h ω t) (fun k => a k * ex freq k t) ω i k)))
    (fun k ω t => T ((G ω t : ℂ) * (c (h ω t) * ((Kst m (h ω t) (fun k => a k * ex freq k t) ω i k 1 - Kst m (h ω t) (fun k => a k * ex freq k t) ω i k (-1)) / 2))))
    (fun k ω t => T ((G ω t : ℂ) * (c (h ω t) * ((Kst m (h ω t) (fun k => a k * ex freq k t) ω i k 1 + Kst m (h ω t) (fun k => a k * ex freq k t) ω i k (-1)) / 2 - KK m (h ω t) (fun k => a k * ex freq k t) ω i k))))
    (fun k => T.continuous.measurable.comp (hGc.mul (hcc.mul (hKm k))))
    (fun k => T.continuous.measurable.comp (hGc.mul (hcc.mul (((hKsm k 1).sub (hKsm k (-1))).div_const 2))))
    (fun k hk ω t => gen ω t _ _ (by positivity) fun hG => (bd ω t hG k hk).2.2.1 i)
    (fun k hk ω t => by
      rw [KK_step _ _ _ _ _ _ (Finset.mem_Ico.1 hk).1, show ∀ z, (sg ω k : ℂ) * T z = T ((sg ω k : ℂ) * z) from fun z => by rw [← Complex.real_smul, ← map_smul, Complex.real_smul], ← map_add, ← map_add]
      congr 1
      ring)
    (fun k hk t ω ω' H => by
      have hk' := (Finset.mem_Ico.1 hk).1
      have e1 := hhp t ω ω' fun j hj => H j (hj.trans_le hk')
      have e2 := hGp t ω ω' fun j hj => H j (hj.trans_le hk')
      simp only at e1 e2
      have f1 := WW_pred m (h ω' t) (fun k => a k * ex freq k t) k ω ω' H
      have f2 := MM_pred m (h ω' t) (fun k => a k * ex freq k t) k ω ω' H
      have f3 := BB_pred m (h ω' t) (fun k => a k * ex freq k t) k ω ω' H
      have f4 := EE_pred m (h ω' t) (fun k => a k * ex freq k t) i k ω ω' H
      simp only at f1 f2 f3 f4
      simp only [Kst, e1, e2, f1, f2, f3, f4])
    (fun k hk ω t => (gen ω t _ _ (by positivity) fun hG => (bd ω t hG k hk).2.2.2.1 i).trans (by simp only [xn]; apply le_of_eq; ring))
    (fun k hk ω t => (gen ω t _ _ (by positivity) fun hG => (bd ω t hG k hk).2.2.2.2.1 i).trans (by simp only [xn]; apply le_of_eq; ring))
  refine this.trans (le_of_eq ?_)
  ring

lemma sq7 (x1 x2 x3 x4 x5 x6 x7 : ℝ) : (x1+x2+x3+x4+x5+x6+x7)^2 ≤ 7*(x1^2+x2^2+x3^2+x4^2+x5^2+x6^2+x7^2) := by
  nlinarith [sq_nonneg (x1-x2), sq_nonneg (x1-x3), sq_nonneg (x1-x4), sq_nonneg (x1-x5), sq_nonneg (x1-x6), sq_nonneg (x1-x7), sq_nonneg (x2-x3), sq_nonneg (x2-x4), sq_nonneg (x2-x5), sq_nonneg (x2-x6), sq_nonneg (x2-x7), sq_nonneg (x3-x4), sq_nonneg (x3-x5), sq_nonneg (x3-x6), sq_nonneg (x3-x7), sq_nonneg (x4-x5), sq_nonneg (x4-x6), sq_nonneg (x4-x7), sq_nonneg (x5-x6), sq_nonneg (x5-x7), sq_nonneg (x6-x7)]

set_option maxHeartbeats 1000000 in
lemma core_stage (a : ℕ → ℂ) (freq : ℕ → ℤ) (hinj : Function.Injective freq) (m N : ℕ) (hmN : m ≤ N)
    (b : ℝ) (hb0 : 0 < b) (hb : b ≤ 1 / 10 ^ 7) (hab : ∀ k ∈ Finset.Ico m N, ‖a k‖ ≤ b)
    (hV1 : 1 / 16 ≤ ∑ k ∈ Finset.Ico m N, ‖a k‖ ^ 2)
    (hV2 : ∑ k ∈ Finset.Ico m N, ‖a k‖ ^ 2 ≤ 1 / 16 + 1 / 1000) (K : ℝ) (hK1 : 1 ≤ K) (hK : Real.exp 200 ≤ K)
    (w : ℂ) (f : (ℕ → Bool) → ℝ → ℝ) (hfm : Measurable (Function.uncurry f)) (hfp : ∀ t, Pred m fun ω => f ω t)
    (Λ : ℝ) (hΛ : 0 ≤ Λ) (hf0 : ∀ ω t, 0 ≤ f ω t) (hfb : ∀ ω t, f ω t ≤ Λ)
    (supp : ∀ ω t, 0 < f ω t → ‖PS a freq m ω t - w‖ ≤ 1 ∧ ∀ n, m ≤ n → n ≤ N → ‖∑ k ∈ Finset.Ico m n, (a k * ex freq k t) ^ 2‖ ≤ 1 / 10 ^ 6) :
    ∃ f' : (ℕ → Bool) → ℝ → ℝ, Measurable (Function.uncurry f') ∧ (∀ t, Pred N fun ω => f' ω t) ∧ (∀ ω t, 0 ≤ f' ω t) ∧
      (∀ ω t, f' ω t ≤ 27 * K ^ 3 * Λ) ∧
      (∀ ω t, 0 < f' ω t → 0 < f ω t ∧ (∀ n, m ≤ n → n ≤ N → ‖PS a freq n ω t - w‖ ≤ 3) ∧ ‖PS a freq N ω t - w‖ ≤ 3 / 5) ∧
      ∀ H : Set ℝ, MeasurableSet H → ∫ ω, (∫ t, H.indicator (fun t => f' ω t - f ω t) t ∂mT) ^ 2 ∂fairBits ≤ 10 ^ 23 * K ^ 6 * Λ ^ 2 * b := by
  have hV3 : ∑ k ∈ Finset.Ico m N, ‖a k‖ ^ 2 ≤ 1 / 15 := hV2.trans (by norm_num)
  have hK3 : 0 < K ^ 3 := by positivity
  set h : (ℕ → Bool) → ℝ → ℂ := fun ω t => 32 * (w - PS a freq m ω t) with hh
  have hhm : Measurable (Function.uncurry h) := (measurable_const.sub (PS_meas a freq m)).const_mul 32
  have hhp : ∀ t, Pred m fun ω => h ω t := fun t ω ω' H => by
    have := PS_pred a freq m t ω ω' H
    simp only at this; simp only [hh, this]
  have hhb : ∀ ω t, 0 < f ω t → ‖h ω t‖ ≤ 32 := fun ω t hf => by
    simp only [hh]; rw [norm_mul, norm_sub_rev]
    have := (supp ω t hf).1
    have e : ‖(32 : ℂ)‖ = 32 := by simp
    rw [e]; linarith
  have xm : ∀ k, Measurable fun p : (ℕ → Bool) × ℝ => a k * ex freq k p.2 := fun k =>
    measurable_const.mul ((ex_cont freq k).measurable.comp measurable_snd)
  have hMm := fun n => MM_meas m (fun p : (ℕ → Bool) × ℝ => h p.1 p.2) (fun p k => a k * ex freq k p.2) (fun p => p.1) hhm xm measurable_fst n
  have hBm := fun n => BB_meas m (fun p : (ℕ → Bool) × ℝ => h p.1 p.2) (fun p k => a k * ex freq k p.2) (fun p => p.1) hhm xm measurable_fst n
  have hWm := fun n => WW_meas m (fun p : (ℕ → Bool) × ℝ => h p.1 p.2) (fun p k => a k * ex freq k p.2) (fun p => p.1) hhm xm measurable_fst n
  have xn : ∀ k t, ‖a k * ex freq k t‖ = ‖a k‖ := fun k t => by rw [norm_mul, ex_norm, mul_one]
  have pth : ∀ ω t, 0 < f ω t → ∀ n, m ≤ n → n ≤ N → _ := fun ω t hf n h1 h2 =>
    path_inv m N (h ω t) (hhb ω t hf) (fun k => a k * ex freq k t) ω b hb0.le hb (fun k hk => by rw [xn]; exact hab k hk)
      (by simp only [xn]; exact hV3) (supp ω t hf).2 n h1 h2
  have pthY : ∀ ω t, 0 < f ω t → ∀ n, m ≤ n → n ≤ N → 0 < WW m (h ω t) (fun k => a k * ex freq k t) ω n → _ := fun ω t hf n h1 h2 hW =>
    (EE_bound m N (h ω t) (hhb ω t hf) (fun k => a k * ex freq k t) ω b hb0.le hb (fun k hk => by rw [xn]; exact hab k hk)
      (by simp only [xn]; exact hV3) (supp ω t hf).2 n h1 h2 hW 0)
  have PSadd : ∀ ω t n, m ≤ n → PS a freq n ω t = PS a freq m ω t + ∑ k ∈ Finset.Ico m n, (sg ω k : ℂ) * (a k * ex freq k t) := fun ω t n hn => by
    unfold PS; rw [Finset.sum_range_add_sum_Ico _ hn]
  refine ⟨fun ω t => f ω t * WW m (h ω t) (fun k => a k * ex freq k t) ω N, hfm.mul (hWm N), ?_, ?_, ?_, ?_, ?_⟩
  · intro t ω ω' H
    have e1 := hhp t ω ω' fun j hj => H j (hj.trans_le hmN)
    have e2 := hfp t ω ω' fun j hj => H j (hj.trans_le hmN)
    have f1 := WW_pred m (h ω' t) (fun k => a k * ex freq k t) N ω ω' H
    simp only at e1 e2 f1
    simp only [e1, e2, f1]
  · intro ω t
    rcases (hf0 ω t).eq_or_lt with h0 | h0
    · simp only [← h0]; simp
    · exact mul_nonneg h0.le (pth ω t h0 N hmN le_rfl).1
  · intro ω t
    rcases (hf0 ω t).eq_or_lt with h0 | h0
    · simp only [← h0, zero_mul]; positivity
    · obtain ⟨p1, p2⟩ := pth ω t h0 N hmN le_rfl
      have : WW m (h ω t) (fun k => a k * ex freq k t) ω N ≤ 27 * K ^ 3 := by
        rcases p1.eq_or_lt with q | q
        · rw [← q]; positivity
        · obtain ⟨r1, r2, _⟩ := p2 q
          have hE := fun i => (EE_bound m N (h ω t) (hhb ω t h0) (fun k => a k * ex freq k t) ω b hb0.le hb (fun k hk => by rw [xn]; exact hab k hk)
            (by simp only [xn]; exact hV3) (supp ω t h0).2 N hmN le_rfl q i).1.trans hK
          have hM : MM m (h ω t) (fun k => a k * ex freq k t) ω N ≤ 3 * K := by
            unfold MM
            refine (Complex.re_le_norm _).trans ((norm_sub_le _ _).trans ?_)
            have := norm_add_le (EE m (h ω t) (fun k => a k * ex freq k t) ω 0 N) (EE m (h ω t) (fun k => a k * ex freq k t) ω 1 N)
            linarith [hE 0, hE 1, hE 2]
          exact r2.trans ((pow_le_pow_left₀ r1.le hM 3).trans (le_of_eq (by ring)))
      calc f ω t * _ ≤ Λ * (27 * K ^ 3) := mul_le_mul (hfb ω t) this p1 hΛ
        _ = _ := by ring
  · intro ω t hpos
    have h0 : 0 < f ω t := by
      rcases (hf0 ω t).eq_or_lt with h0 | h0
      · simp only [← h0, zero_mul] at hpos; exact absurd hpos (lt_irrefl _)
      · exact h0
    have hWN : 0 < WW m (h ω t) (fun k => a k * ex freq k t) ω N := (mul_pos_iff_of_pos_left h0).1 hpos
    have back : ∀ n, m ≤ n → n ≤ N → 0 < WW m (h ω t) (fun k => a k * ex freq k t) ω n := by
      intro n h1 h2
      refine lt_of_le_of_ne (pth ω t h0 n h1 h2).1 fun hz => ?_
      have : WW m (h ω t) (fun k => a k * ex freq k t) ω N = 0 := by
        unfold WW at hz ⊢; rw [← Finset.prod_Ico_consecutive _ h1 h2, ← hz, zero_mul]
      linarith
    have s1 := (supp ω t h0).1
    refine ⟨h0, fun n h1 h2 => ?_, ?_⟩
    · have := (pthY ω t h0 n h1 h2 (back n h1 h2)).2
      rw [PSadd ω t n h1, show PS a freq m ω t + ∑ k ∈ Finset.Ico m n, (sg ω k : ℂ) * (a k * ex freq k t) - w = (PS a freq m ω t - w) + ∑ k ∈ Finset.Ico m n, (sg ω k : ℂ) * (a k * ex freq k t) by ring]
      exact (norm_add_le _ _).trans (by linarith)
    · have := ((pth ω t h0 N hmN le_rfl).2 hWN).2.2.1
      simp only [xn] at this
      set V := ∑ k ∈ Finset.Ico m N, ‖a k‖ ^ 2
      rw [PSadd ω t N hmN, show PS a freq m ω t + ∑ k ∈ Finset.Ico m N, (sg ω k : ℂ) * (a k * ex freq k t) - w
        = (∑ k ∈ Finset.Ico m N, (sg ω k : ℂ) * (a k * ex freq k t) - h ω t * (V : ℂ) / 2) + ((16 * (1 / 16 - V) : ℝ) : ℂ) * (PS a freq m ω t - w) by simp only [hh]; push_cast; ring]
      refine (norm_add_le _ _).trans ?_
      have e : ‖((16 * (1 / 16 - V) : ℝ) : ℂ) * (PS a freq m ω t - w)‖ ≤ (16 / 1000) * 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul ?_ s1 (norm_nonneg _) (by norm_num)
        rw [abs_le]; constructor <;> linarith
      linarith
  · intro H hH
    set G : (ℕ → Bool) → ℝ → ℝ := fun ω t => H.indicator (fun _ => (1:ℝ)) t * f ω t with hG
    have hi : ∀ t, H.indicator (fun _ => (1:ℝ)) t = 0 ∨ H.indicator (fun _ => (1:ℝ)) t = 1 := fun t => by
      by_cases ht : t ∈ H <;> simp [ht]
    have hGm : Measurable (Function.uncurry G) := ((measurable_const.indicator hH).comp measurable_snd).mul hfm
    have hGp : ∀ t, Pred m fun ω => G ω t := fun t ω ω' HH => by
      have := hfp t ω ω' HH
      simp only at this; simp only [hG, this]
    have hGb : ∀ ω t, |G ω t| ≤ Λ := fun ω t => by
      simp only [hG]
      rcases hi t with q | q <;> rw [q]
      · simpa using hΛ
      · rw [one_mul, abs_of_nonneg (hf0 ω t)]; exact hfb ω t
    have hGs : ∀ ω t, G ω t ≠ 0 → 0 < f ω t := fun ω t hg => lt_of_le_of_ne (hf0 ω t) fun h0 => hg (by simp only [hG, ← h0, mul_zero])
    have bd : ∀ ω t, G ω t ≠ 0 → ∀ k ∈ Finset.Ico m N, _ := fun ω t hG k hk =>
      K_bounds m N (h ω t) (hhb ω t (hGs ω t hG)) (fun k => a k * ex freq k t) ω b hb0.le hb (fun k hk => by rw [xn]; exact hab k hk)
        (by simp only [xn]; exact hV3) (supp ω t (hGs ω t hG)).2 k hk K hK1 hK
    set Q : ℕ → (ℕ → Bool) → ℝ → ℝ := fun k ω t => G ω t * (WW m (h ω t) (fun k => a k * ex freq k t) ω k * gam (MM m (h ω t) (fun k => a k * ex freq k t) ω k) (BB m (h ω t) (fun k => a k * ex freq k t) ω k)) with hQ
    have hQm : ∀ k, Measurable (Function.uncurry (Q k)) := fun k => hGm.mul ((hWm k).mul (gam_meas _ _ (hMm k) (hBm k)))
    have hQb : ∀ k ∈ Finset.Ico m N, ∀ ω t, |Q k ω t| ≤ Λ * (27 * K ^ 3) := fun k hk ω t => by
      simp only [hQ]; rw [abs_mul]
      by_cases hg : G ω t = 0
      · rw [hg, abs_zero, zero_mul]; positivity
      · exact mul_le_mul (hGb ω t) (bd ω t hg k hk).2.1 (abs_nonneg _) hΛ
    have hQi : ∀ k ∈ Finset.Ico m N, ∀ ω, MeasureTheory.Integrable (Q k ω) mT := fun k hk ω =>
      int_bdd ((hQm k).comp measurable_prodMk_left) _ (hQb k hk ω)
    have tele : ∀ ω t, H.indicator (fun t => f ω t * WW m (h ω t) (fun k => a k * ex freq k t) ω N - f ω t) t = ∑ k ∈ Finset.Ico m N, sg ω k * Q k ω t := by
      intro ω t
      have e1 : H.indicator (fun t => f ω t * WW m (h ω t) (fun k => a k * ex freq k t) ω N - f ω t) t = G ω t * (WW m (h ω t) (fun k => a k * ex freq k t) ω N - WW m (h ω t) (fun k => a k * ex freq k t) ω m) := by
        have : WW m (h ω t) (fun k => a k * ex freq k t) ω m = 1 := by simp [WW]
        rw [this]; simp only [hG]
        by_cases ht : t ∈ H <;> simp [ht]; ring
      rw [e1, ← Finset.sum_Ico_sub (fun n => WW m (h ω t) (fun k => a k * ex freq k t) ω n) hmN, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [WW_succ _ _ _ _ _ (Finset.mem_Ico.1 hk).1]; simp only [hQ]; ring
    have e2 : ∀ ω, (∫ t, H.indicator (fun t => f ω t * WW m (h ω t) (fun k => a k * ex freq k t) ω N - f ω t) t ∂mT) ^ 2 = ‖∑ k ∈ Finset.Ico m N, (sg ω k : ℂ) * ((∫ t, Q k ω t ∂mT : ℝ) : ℂ)‖ ^ 2 := by
      intro ω
      simp only [tele]
      rw [MeasureTheory.integral_finsetSum _ fun k hk => (hQi k hk ω).const_mul _]
      simp only [MeasureTheory.integral_const_mul]
      rw [← sq_abs, ← Real.norm_eq_abs, ← Complex.norm_real]; push_cast; rfl
    have DQm : ∀ k, Measurable fun ω => ∫ t, Q k ω t ∂mT := fun k => ((hQm k).stronglyMeasurable.integral_prod_right).measurable
    simp only [e2]
    rw [orth' m (fun k ω => ((∫ t, Q k ω t ∂mT : ℝ) : ℂ)) (fun k => Complex.measurable_ofReal.comp (DQm k)) (fun _ => Λ * (27 * K ^ 3) * (2 * Real.pi)) N hmN
      (fun k hk ω ω' HH => by
        have : Q k ω = Q k ω' := by
          funext t
          have hk' := (Finset.mem_Ico.1 hk).1
          have e1 := hhp t ω ω' fun j hj => HH j (hj.trans_le hk')
          have e2 := hGp t ω ω' fun j hj => HH j (hj.trans_le hk')
          have f1 := WW_pred m (h ω' t) (fun k => a k * ex freq k t) k ω ω' HH
          have f2 := MM_pred m (h ω' t) (fun k => a k * ex freq k t) k ω ω' HH
          have f3 := BB_pred m (h ω' t) (fun k => a k * ex freq k t) k ω ω' HH
          simp only at e1 e2 f1 f2 f3
          simp only [hQ, e1, e2, f1, f2, f3]
        simp only [this])
      (fun k hk ω => by
        rw [Complex.norm_real]
        have := MeasureTheory.norm_integral_le_of_norm_le_const (μ := mT) (f := Q k ω) (Filter.Eventually.of_forall (hQb k hk ω))
        rwa [mT_vol] at this)]
    -- linearisation
    set FA : Fin 3 → ℕ → (ℕ → Bool) → ℝ → ℂ := fun i k ω t => (G ω t : ℂ) * (cA (h ω t) i * KK m (h ω t) (fun k => a k * ex freq k t) ω i k) with hFA
    set FB : Fin 3 → ℕ → (ℕ → Bool) → ℝ → ℂ := fun i k ω t => (starRingEnd ℂ) ((G ω t : ℂ) * (cB (h ω t) i * KK m (h ω t) (fun k => a k * ex freq k t) ω i k)) with hFB
    have sG : ∀ ω t, G ω t ≠ 0 → ‖h ω t‖ ≤ 32 ∧ ∀ n, m ≤ n → n ≤ N → ‖∑ k ∈ Finset.Ico m n, (a k * ex freq k t) ^ 2‖ ≤ 1 / 10 ^ 6 :=
      fun ω t hg => ⟨hhb ω t (hGs ω t hg), (supp ω t (hGs ω t hg)).2⟩
    have bA := fun i => fam_bound a freq hinj m N b hb0 hb hab hV3 K hK1 hK h hhm hhp G hGm hGp Λ hΛ hGb sG (fun z => cA z i) (cA_meas _ measurable_id i) (fun z hz => cA_norm z hz i) (LinearIsometryEquiv.refl ℝ ℂ) i
    have bB := fun i => fam_bound a freq hinj m N b hb0 hb hab hV3 K hK1 hK h hhm hhp G hGm hGp Λ hΛ hGb sG (fun z => cB z i) (cB_meas _ measurable_id i) (fun z hz => cB_norm z hz i) Complex.conjLIE i
    have hEm := fun i n => EE_meas m (fun p : (ℕ → Bool) × ℝ => h p.1 p.2) (fun p k => a k * ex freq k p.2) (fun p => p.1) hhm xm measurable_fst i n
    have hKm : ∀ i k, Measurable fun p : (ℕ → Bool) × ℝ => KK m (h p.1 p.2) (fun k => a k * ex freq k p.2) p.1 i k := fun i k =>
      (Complex.measurable_ofReal.comp ((hWm k).div (hMm k))).mul (hEm i k)
    have FAm : ∀ i k, Measurable (Function.uncurry (FA i k)) := fun i k => (Complex.measurable_ofReal.comp hGm).mul ((cA_meas _ hhm i).mul (hKm i k))
    have FBm : ∀ i k, Measurable (Function.uncurry (FB i k)) := fun i k => conj_meas _ ((Complex.measurable_ofReal.comp hGm).mul ((cB_meas _ hhm i).mul (hKm i k)))
    have FAb : ∀ i, ∀ k ∈ Finset.Ico m N, ∀ ω t, ‖FA i k ω t‖ ≤ Λ * (20 * (10 ^ 7 * K ^ 3)) := fun i k hk ω t => by
      simp only [hFA]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      by_cases hg : G ω t = 0
      · rw [hg, abs_zero, zero_mul]; positivity
      · rw [norm_mul]; exact mul_le_mul (hGb ω t) (mul_le_mul (cA_norm _ (sG ω t hg).1 i) ((bd ω t hg k hk).2.2.1 i) (norm_nonneg _) (by norm_num)) (by positivity) hΛ
    have FBb : ∀ i, ∀ k ∈ Finset.Ico m N, ∀ ω t, ‖FB i k ω t‖ ≤ Λ * (20 * (10 ^ 7 * K ^ 3)) := fun i k hk ω t => by
      simp only [hFB]; rw [RCLike.norm_conj, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      by_cases hg : G ω t = 0
      · rw [hg, abs_zero, zero_mul]; positivity
      · rw [norm_mul]; exact mul_le_mul (hGb ω t) (mul_le_mul (cB_norm _ (sG ω t hg).1 i) ((bd ω t hg k hk).2.2.1 i) (norm_nonneg _) (by norm_num)) (by positivity) hΛ
    set IA : Fin 3 → ℕ → (ℕ → Bool) → ℂ := fun i k ω => ∫ t, FA i k ω t * ex freq k t ∂mT with hIA
    set IB : Fin 3 → ℕ → (ℕ → Bool) → ℂ := fun i k ω => ∫ t, FB i k ω t * ex freq k t ∂mT with hIB
    have bA' : ∀ i, ∑ k ∈ Finset.Ico m N, ‖a k‖ ^ 2 * ∫ ω, ‖IA i k ω‖ ^ 2 ∂fairBits ≤ 2 * 10 ^ 19 * K ^ 6 * Λ ^ 2 * b := fun i => bA i
    have bB' : ∀ i, ∑ k ∈ Finset.Ico m N, ‖a k‖ ^ 2 * ∫ ω, ‖IB i k ω‖ ^ 2 ∂fairBits ≤ 2 * 10 ^ 19 * K ^ 6 * Λ ^ 2 * b := fun i => bB i
    have iA : ∀ i, ∀ k ∈ Finset.Ico m N, ∀ ω, MeasureTheory.Integrable (fun t => FA i k ω t * ex freq k t) mT := fun i k hk ω =>
      int_bdd (((FAm i k).comp measurable_prodMk_left).mul (ex_cont freq k).measurable) (Λ * (20 * (10 ^ 7 * K ^ 3))) fun t => by rw [norm_mul, ex_norm, mul_one]; exact FAb i k hk ω t
    have iB : ∀ i, ∀ k ∈ Finset.Ico m N, ∀ ω, MeasureTheory.Integrable (fun t => FB i k ω t * ex freq k t) mT := fun i k hk ω =>
      int_bdd (((FBm i k).comp measurable_prodMk_left).mul (ex_cont freq k).measurable) (Λ * (20 * (10 ^ 7 * K ^ 3))) fun t => by rw [norm_mul, ex_norm, mul_one]; exact FBb i k hk ω t
    have lin : ∀ k ∈ Finset.Ico m N, ∀ ω, |∫ t, Q k ω t ∂mT| ≤ 3 * ‖a k‖ * ‖IA 0 k ω‖ + 3 * ‖a k‖ * ‖IA 1 k ω‖ + 3 * ‖a k‖ * ‖IA 2 k ω‖
        + 3 * ‖a k‖ * ‖IB 0 k ω‖ + 3 * ‖a k‖ * ‖IB 1 k ω‖ + 3 * ‖a k‖ * ‖IB 2 k ω‖ + 7 * 10 ^ 7 * K ^ 3 * Λ * ‖a k‖ ^ 2 := by
      intro k hk ω
      set ZA : ℝ → ℂ := fun t => a k * (FA 0 k ω t * ex freq k t) + a k * (FA 1 k ω t * ex freq k t) - a k * (FA 2 k ω t * ex freq k t)
        + (a k * (FB 0 k ω t * ex freq k t) + a k * (FB 1 k ω t * ex freq k t) - a k * (FB 2 k ω t * ex freq k t)) with hZA
      have jA := fun i => (iA i k hk ω).const_mul (a k)
      have jB := fun i => (iB i k hk ω).const_mul (a k)
      have j1 := (jA 0).add (jA 1)
      have j2 := j1.sub (jA 2)
      have j3 := (jB 0).add (jB 1)
      have j4 := j3.sub (jB 2)
      have jZ : MeasureTheory.Integrable ZA mT := j2.add j4
      have vZ : ∫ t, ZA t ∂mT = a k * IA 0 k ω + a k * IA 1 k ω - a k * IA 2 k ω + (a k * IB 0 k ω + a k * IB 1 k ω - a k * IB 2 k ω) := by
        refine (MeasureTheory.integral_add j2 j4).trans ?_
        congr 1
        · refine (MeasureTheory.integral_sub j1 (jA 2)).trans ?_
          congr 1
          · refine (MeasureTheory.integral_add (jA 0) (jA 1)).trans ?_
            simp only [MeasureTheory.integral_const_mul, hIA]
          · simp only [MeasureTheory.integral_const_mul, hIA]
        · refine (MeasureTheory.integral_sub j3 (jB 2)).trans ?_
          congr 1
          · refine (MeasureTheory.integral_add (jB 0) (jB 1)).trans ?_
            simp only [MeasureTheory.integral_const_mul, hIB]
          · simp only [MeasureTheory.integral_const_mul, hIB]
      have reZ : ∀ t, (ZA t).re = G ω t * (KK m (h ω t) (fun k => a k * ex freq k t) ω 0 k * lz (h ω t) 0 (a k * ex freq k t) + KK m (h ω t) (fun k => a k * ex freq k t) ω 1 k * lz (h ω t) 1 (a k * ex freq k t) - KK m (h ω t) (fun k => a k * ex freq k t) ω 2 k * lz (h ω t) 2 (a k * ex freq k t)).re := by
        intro t
        have cr : ∀ z : ℂ, z.re = ((starRingEnd ℂ) z).re := fun z => (Complex.conj_re z).symm
        have e : (a k * (FB 0 k ω t * ex freq k t) + a k * (FB 1 k ω t * ex freq k t) - a k * (FB 2 k ω t * ex freq k t)).re = ((starRingEnd ℂ) (a k * (FB 0 k ω t * ex freq k t) + a k * (FB 1 k ω t * ex freq k t) - a k * (FB 2 k ω t * ex freq k t))).re := cr _
        simp only [hZA]
        rw [Complex.add_re, e, ← Complex.add_re, ← Complex.re_ofReal_mul]
        congr 1
        simp only [hFA, hFB, map_add, map_sub, map_mul, Complex.conj_conj, Complex.conj_ofReal, lz]
        ring
      have err : ∀ t, ‖Q k ω t - 3 * (ZA t).re‖ ≤ Λ * (10 ^ 7 * K ^ 3 * ‖a k‖ ^ 2) := by
        intro t
        rw [reZ]; simp only [hQ]
        by_cases hg : G ω t = 0
        · rw [hg]; simp; positivity
        · have := (bd ω t hg k hk).2.2.2.2.2
          simp only [xn] at this
          rw [mul_left_comm (3:ℝ) (G ω t), ← mul_sub, norm_mul]
          exact mul_le_mul (hGb ω t) this (norm_nonneg _) hΛ
      have jr : MeasureTheory.Integrable (fun t => 3 * (ZA t).re) mT := jZ.re.const_mul 3
      have s1 := MeasureTheory.norm_integral_le_of_norm_le_const (μ := mT) (Filter.Eventually.of_forall err)
      have re' : ∫ t, (ZA t).re ∂mT = (∫ t, ZA t ∂mT).re := integral_re jZ
      rw [MeasureTheory.integral_sub (hQi k hk ω) jr, MeasureTheory.integral_const_mul, re', mT_vol, Real.norm_eq_abs] at s1
      have s2 : |(∫ t, ZA t ∂mT).re| ≤ ‖a k‖ * ‖IA 0 k ω‖ + ‖a k‖ * ‖IA 1 k ω‖ + ‖a k‖ * ‖IA 2 k ω‖ + (‖a k‖ * ‖IB 0 k ω‖ + ‖a k‖ * ‖IB 1 k ω‖ + ‖a k‖ * ‖IB 2 k ω‖) := by
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [vZ]; simp only [← norm_mul]
        refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) ((norm_sub_le _ _).trans ?_))
        · linarith [norm_add_le (a k * IA 0 k ω) (a k * IA 1 k ω)]
        · linarith [norm_add_le (a k * IB 0 k ω) (a k * IB 1 k ω)]
      have s3 := abs_add_le (∫ t, Q k ω t ∂mT - 3 * (∫ t, ZA t ∂mT).re) (3 * (∫ t, ZA t ∂mT).re)
      rw [sub_add_cancel, abs_mul 3, abs_of_pos (by norm_num : (0:ℝ) < 3)] at s3
      have s4 : Λ * (10 ^ 7 * K ^ 3 * ‖a k‖ ^ 2) * (2 * Real.pi) ≤ Λ * (10 ^ 7 * K ^ 3 * ‖a k‖ ^ 2) * 7 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity); have := Real.pi_lt_d2; norm_num at this; linarith
      linarith
    have IAi : ∀ i, ∀ k ∈ Finset.Ico m N, MeasureTheory.Integrable (fun ω => ‖IA i k ω‖ ^ 2) fairBits := fun i k hk => by
      have me : Measurable (IA i k) := (((FAm i k).mul ((ex_cont freq k).measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right).measurable
      refine int_bdd (me.norm.pow_const 2) ((Λ * (20 * (10 ^ 7 * K ^ 3)) * (2 * Real.pi)) ^ 2) fun ω => ?_
      rw [norm_pow, norm_norm]; refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      have := MeasureTheory.norm_integral_le_of_norm_le_const (μ := mT) (f := fun t => FA i k ω t * ex freq k t) (C := Λ * (20 * (10 ^ 7 * K ^ 3))) (Filter.Eventually.of_forall fun t => by rw [norm_mul, ex_norm, mul_one]; exact FAb i k hk ω t)
      rwa [mT_vol] at this
    have IBi : ∀ i, ∀ k ∈ Finset.Ico m N, MeasureTheory.Integrable (fun ω => ‖IB i k ω‖ ^ 2) fairBits := fun i k hk => by
      have me : Measurable (IB i k) := (((FBm i k).mul ((ex_cont freq k).measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right).measurable
      refine int_bdd (me.norm.pow_const 2) ((Λ * (20 * (10 ^ 7 * K ^ 3)) * (2 * Real.pi)) ^ 2) fun ω => ?_
      rw [norm_pow, norm_norm]; refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      have := MeasureTheory.norm_integral_le_of_norm_le_const (μ := mT) (f := fun t => FB i k ω t * ex freq k t) (C := Λ * (20 * (10 ^ 7 * K ^ 3))) (Filter.Eventually.of_forall fun t => by rw [norm_mul, ex_norm, mul_one]; exact FBb i k hk ω t)
      rwa [mT_vol] at this
    have each : ∀ k ∈ Finset.Ico m N, ∫ ω, ‖((∫ t, Q k ω t ∂mT : ℝ) : ℂ)‖ ^ 2 ∂fairBits ≤ 63 * (‖a k‖ ^ 2 * ∫ ω, ‖IA 0 k ω‖ ^ 2 ∂fairBits) + 63 * (‖a k‖ ^ 2 * ∫ ω, ‖IA 1 k ω‖ ^ 2 ∂fairBits) + 63 * (‖a k‖ ^ 2 * ∫ ω, ‖IA 2 k ω‖ ^ 2 ∂fairBits)
        + 63 * (‖a k‖ ^ 2 * ∫ ω, ‖IB 0 k ω‖ ^ 2 ∂fairBits) + 63 * (‖a k‖ ^ 2 * ∫ ω, ‖IB 1 k ω‖ ^ 2 ∂fairBits) + 63 * (‖a k‖ ^ 2 * ∫ ω, ‖IB 2 k ω‖ ^ 2 ∂fairBits) + 7 * (49 * 10 ^ 14 * K ^ 6 * Λ ^ 2) * (b * ‖a k‖ ^ 2) := by
      intro k hk
      have u1 := ((IAi 0 k hk).const_mul (‖a k‖ ^ 2)).const_mul 63
      have u2 := u1.add (((IAi 1 k hk).const_mul (‖a k‖ ^ 2)).const_mul 63)
      have u3 := u2.add (((IAi 2 k hk).const_mul (‖a k‖ ^ 2)).const_mul 63)
      have u4 := u3.add (((IBi 0 k hk).const_mul (‖a k‖ ^ 2)).const_mul 63)
      have u5 := u4.add (((IBi 1 k hk).const_mul (‖a k‖ ^ 2)).const_mul 63)
      have u6 := u5.add (((IBi 2 k hk).const_mul (‖a k‖ ^ 2)).const_mul 63)
      have u7 := u6.add (MeasureTheory.integrable_const (μ := fairBits) (7 * (49 * 10 ^ 14 * K ^ 6 * Λ ^ 2) * (b * ‖a k‖ ^ 2)))
      refine (MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity) u7 (Filter.Eventually.of_forall fun ω => ?_)).trans (le_of_eq ?_)
      · change ‖((∫ t, Q k ω t ∂mT : ℝ) : ℂ)‖ ^ 2 ≤ _
        rw [Complex.norm_real, Real.norm_eq_abs]
        refine (pow_le_pow_left₀ (abs_nonneg _) (lin k hk ω) 2).trans ((sq7 _ _ _ _ _ _ _).trans ?_)
        have h4 : ‖a k‖ ^ 2 * ‖a k‖ ^ 2 ≤ b * ‖a k‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have := hab k hk; have hb1 : b ≤ 1 := hb.trans (by norm_num)
          nlinarith [norm_nonneg (a k)]
        have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 7 * (49 * 10 ^ 14 * K ^ 6 * Λ ^ 2))
        simp only [Pi.add_apply]
        refine le_trans (le_of_eq ?_) (add_le_add_right h5 (63 * (‖a k‖ ^ 2 * ‖IA 0 k ω‖ ^ 2) + 63 * (‖a k‖ ^ 2 * ‖IA 1 k ω‖ ^ 2) + 63 * (‖a k‖ ^ 2 * ‖IA 2 k ω‖ ^ 2) + 63 * (‖a k‖ ^ 2 * ‖IB 0 k ω‖ ^ 2) + 63 * (‖a k‖ ^ 2 * ‖IB 1 k ω‖ ^ 2) + 63 * (‖a k‖ ^ 2 * ‖IB 2 k ω‖ ^ 2)))
        ring
      · rw [MeasureTheory.integral_add' u6 (MeasureTheory.integrable_const _), MeasureTheory.integral_add' u5 (((IBi 2 k hk).const_mul (‖a k‖ ^ 2)).const_mul 63),
          MeasureTheory.integral_add' u4 (((IBi 1 k hk).const_mul (‖a k‖ ^ 2)).const_mul 63), MeasureTheory.integral_add' u3 (((IBi 0 k hk).const_mul (‖a k‖ ^ 2)).const_mul 63),
          MeasureTheory.integral_add' u2 (((IAi 2 k hk).const_mul (‖a k‖ ^ 2)).const_mul 63), MeasureTheory.integral_add' u1 (((IAi 1 k hk).const_mul (‖a k‖ ^ 2)).const_mul 63)]
        simp only [MeasureTheory.integral_const_mul, MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
    refine (Finset.sum_le_sum each).trans ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have l1 : 7 * (49 * 10 ^ 14 * K ^ 6 * Λ ^ 2) * (b * ∑ k ∈ Finset.Ico m N, ‖a k‖ ^ 2) ≤ 7 * (49 * 10 ^ 14 * K ^ 6 * Λ ^ 2) * (b * 1) := by
      gcongr; linarith
    have l2 : 0 ≤ K ^ 6 * Λ ^ 2 * b := by positivity
    linarith [bA' 0, bA' 1, bA' 2, bB' 0, bB' 1, bB' 2]

lemma stage_r (a : ℕ → ℂ) (freq : ℕ → ℤ) (hinj : Function.Injective freq) (m N : ℕ) (hmN : m ≤ N)
    (r : ℝ) (hr : 0 < r) (b : ℝ) (hb0 : 0 < b) (hb : b / r ≤ 1 / 10 ^ 7) (hab : ∀ k ∈ Finset.Ico m N, ‖a k‖ ≤ b)
    (hV1 : r ^ 2 * (1 / 16) ≤ ∑ k ∈ Finset.Ico m N, ‖a k‖ ^ 2)
    (hV2 : ∑ k ∈ Finset.Ico m N, ‖a k‖ ^ 2 ≤ r ^ 2 * (1 / 16 + 1 / 1000)) (K : ℝ) (hK1 : 1 ≤ K) (hK : Real.exp 200 ≤ K)
    (w : ℂ) (f : (ℕ → Bool) → ℝ → ℝ) (hfm : Measurable (Function.uncurry f)) (hfp : ∀ t, Pred m fun ω => f ω t)
    (Λ : ℝ) (hΛ : 0 ≤ Λ) (hf0 : ∀ ω t, 0 ≤ f ω t) (hfb : ∀ ω t, f ω t ≤ Λ)
    (supp : ∀ ω t, 0 < f ω t → ‖PS a freq m ω t - w‖ ≤ r ∧ ∀ n, m ≤ n → n ≤ N → ‖∑ k ∈ Finset.Ico m n, (a k * ex freq k t) ^ 2‖ ≤ r ^ 2 * (1 / 10 ^ 6)) :
    ∃ f' : (ℕ → Bool) → ℝ → ℝ, Measurable (Function.uncurry f') ∧ (∀ t, Pred N fun ω => f' ω t) ∧ (∀ ω t, 0 ≤ f' ω t) ∧
      (∀ ω t, f' ω t ≤ 27 * K ^ 3 * Λ) ∧
      (∀ ω t, 0 < f' ω t → 0 < f ω t ∧ (∀ n, m ≤ n → n ≤ N → ‖PS a freq n ω t - w‖ ≤ 3 * r) ∧ ‖PS a freq N ω t - w‖ ≤ 3 / 5 * r) ∧
      ∀ H : Set ℝ, MeasurableSet H → ∫ ω, (∫ t, H.indicator (fun t => f' ω t - f ω t) t ∂mT) ^ 2 ∂fairBits ≤ 10 ^ 23 * K ^ 6 * Λ ^ 2 * (b / r) := by
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have nr : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
  have nd : ∀ z : ℂ, ‖z / r‖ = ‖z‖ / r := fun z => by rw [norm_div, nr]
  have PSr : ∀ n ω t, PS (fun k => a k / r) freq n ω t = PS a freq n ω t / r := fun n ω t => by
    unfold PS; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by ring
  have PSd : ∀ n ω t, ‖PS (fun k => a k / r) freq n ω t - w / r‖ = ‖PS a freq n ω t - w‖ / r := fun n ω t => by
    rw [PSr, ← sub_div, nd]
  have hsum : ∑ k ∈ Finset.Ico m N, ‖a k / r‖ ^ 2 = (∑ k ∈ Finset.Ico m N, ‖a k‖ ^ 2) / r ^ 2 := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by rw [nd, div_pow]
  obtain ⟨f', h1, h2, h3, h4, h5, h6⟩ := core_stage (fun k => a k / r) freq hinj m N hmN (b / r) (by positivity) hb
    (fun k hk => by rw [nd]; exact div_le_div_of_nonneg_right (hab k hk) hr.le)
    (by rw [hsum, le_div_iff₀ (by positivity)]; linarith) (by rw [hsum, div_le_iff₀ (by positivity)]; linarith) K hK1 hK (w / r) f hfm hfp Λ hΛ hf0 hfb
    (fun ω t hf => by
      obtain ⟨s1, s2⟩ := supp ω t hf
      refine ⟨by rw [PSd, div_le_one hr]; exact s1, fun n hn hn' => ?_⟩
      have : ∑ k ∈ Finset.Ico m n, (a k / r * ex freq k t) ^ 2 = (∑ k ∈ Finset.Ico m n, (a k * ex freq k t) ^ 2) / ((r : ℂ) ^ 2) := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by field_simp
      rw [this, norm_div, norm_pow, nr, div_le_iff₀ (by positivity)]
      linarith [s2 n hn hn'])
  refine ⟨f', h1, h2, h3, h4, fun ω t hf => ?_, h6⟩
  obtain ⟨q1, q2, q3⟩ := h5 ω t hf
  refine ⟨q1, fun n hn hn' => ?_, ?_⟩
  · have := q2 n hn hn'; rwa [PSd, div_le_iff₀ hr] at this
  · rwa [PSd, div_le_iff₀ hr] at q3

def GoodS (a : ℕ → ℂ) (freq : ℕ → ℤ) (m N : ℕ) (r : ℝ) : Set ℝ :=
  {t | ∀ n, m ≤ n → n ≤ N → ‖∑ k ∈ Finset.Ico m n, (a k * ex freq k t) ^ 2‖ ≤ r ^ 2 * (1 / 10 ^ 6)}

lemma good_closed (a freq m N r) : IsClosed (GoodS a freq m N r) := by
  unfold GoodS
  simp only [Set.setOf_forall]
  refine isClosed_iInter fun n => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
  refine isClosed_le ?_ continuous_const
  exact (continuous_finsetSum _ fun k _ => (continuous_const.mul (ex_cont freq k)).pow 2).norm

lemma good_meas (a : ℕ → ℂ) (freq : ℕ → ℤ) (hinj : Function.Injective freq) (m N : ℕ)
    (r : ℝ) (hr : 0 < r) (b : ℝ) (hb0 : 0 < b) (hab : ∀ k ∈ Finset.Ico m N, ‖a k‖ ≤ b)
    (hV2 : ∑ k ∈ Finset.Ico m N, ‖a k‖ ^ 2 ≤ r ^ 2 * (1 / 16 + 1 / 1000)) :
    mT.real (GoodS a freq m N r)ᶜ ≤ 10 ^ 19 * (b / r) ^ 2 := by
  classical
  set v : ℕ → ℝ := fun k => if k ∈ Finset.Ico m N then ‖a k‖ ^ 2 else 0 with hv
  have hv0 : ∀ k, 0 ≤ v k := fun k => by simp only [hv]; split_ifs <;> positivity
  have sv : ∀ n ≤ N, ∀ c, m ≤ c → ∑ k ∈ Finset.Ico c n, v k = ∑ k ∈ Finset.Ico c n, ‖a k‖ ^ 2 := fun n hn c hc =>
    Finset.sum_congr rfl fun k hk => by
      rw [Finset.mem_Ico] at hk
      simp only [hv]; rw [if_pos (Finset.mem_Ico.2 ⟨by omega, by omega⟩)]
  have hr2 : 0 < r ^ 2 := by positivity
  have sV : ∑ k ∈ Finset.Ico m (N+1), v k ≤ r ^ 2 * (1 / 8) := by
    by_cases hmN : m ≤ N
    · rw [Finset.sum_Ico_succ_top hmN, sv N le_rfl m le_rfl]
      have : v N = 0 := by simp [hv]
      rw [this]; nlinarith
    · rw [Finset.Ico_eq_empty (by omega)]; simp; positivity
  obtain ⟨g, hg, hc⟩ := checkpoints v hv0 m (N+1) (r ^ 2 * (1 / (2 * 10 ^ 6))) _ (by positivity) sV
  have hc' : (((Finset.Ico m (N+1)).image g).card : ℝ) ≤ 250001 := by
    refine hc.trans (le_of_eq ?_); field_simp; norm_num
  set A : ℕ → ℝ → ℂ := fun n t => ∑ k ∈ Finset.Ico m n, (a k * ex freq k t) ^ 2 with hA
  set δ := r ^ 2 * (1 / (2 * 10 ^ 6)) with hδ
  have hδ0 : 0 < δ := by positivity
  have sub : (GoodS a freq m N r)ᶜ ⊆ ⋃ c ∈ (Finset.Ico m (N+1)).image g, {t | δ ^ 2 ≤ ‖A c t‖ ^ 2} := by
    intro t ht
    simp only [GoodS, Set.mem_compl_iff, Set.mem_setOf_eq, not_forall, not_le] at ht
    obtain ⟨n, h1, h2, h3⟩ := ht
    have hn : n ∈ Finset.Ico m (N+1) := Finset.mem_Ico.2 ⟨h1, by omega⟩
    obtain ⟨g1, g2, g3⟩ := hg n hn
    simp only [Set.mem_iUnion]
    refine ⟨g n, Finset.mem_image_of_mem g hn, ?_⟩
    have e : ∑ k ∈ Finset.Ico m n, (a k * ex freq k t) ^ 2 = A (g n) t + ∑ k ∈ Finset.Ico (g n) n, (a k * ex freq k t) ^ 2 := (Finset.sum_Ico_consecutive _ g1 g2).symm
    have e2 : ‖∑ k ∈ Finset.Ico (g n) n, (a k * ex freq k t) ^ 2‖ ≤ δ := by
      rw [sv n h2 _ g1] at g3
      refine (norm_sum_le _ _).trans (le_trans (le_of_eq ?_) g3)
      exact Finset.sum_congr rfl fun k _ => by rw [norm_pow, norm_mul, ex_norm, mul_one]
    rw [e] at h3
    have := norm_add_le (A (g n) t) (∑ k ∈ Finset.Ico (g n) n, (a k * ex freq k t) ^ 2)
    have h2δ : r ^ 2 * (1 / 10 ^ 6) = 2 * δ := by rw [hδ]; ring
    exact pow_le_pow_left₀ hδ0.le (by linarith) 2
  have each : ∀ c ∈ (Finset.Ico m (N+1)).image g, mT.real {t | δ ^ 2 ≤ ‖A c t‖ ^ 2} ≤ 4 * 10 ^ 12 * (b / r) ^ 2 := by
    intro c hc
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hc
    have gn := hg n hn
    have hn' := Finset.mem_Ico.1 hn
    have hinj2 : Function.Injective fun k => 2 * freq k := fun x y h => hinj (by simpa using h)
    have e : ∀ t, A (g n) t = ∑ k ∈ Finset.Ico m (g n), a k ^ 2 * ex (fun k => 2 * freq k) k t := fun t =>
      Finset.sum_congr rfl fun k _ => by
        rw [mul_pow]; congr 1; unfold ex; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have P := parseval (fun k => 2 * freq k) hinj2 (Finset.Ico m (g n)) (fun k => a k ^ 2)
    simp only [← e] at P
    have hcont : Continuous (A (g n)) := continuous_finsetSum _ fun k _ => (continuous_const.mul (ex_cont freq k)).pow 2
    have M := MeasureTheory.mul_meas_ge_le_integral_of_nonneg (μ := mT) (f := fun t => ‖A (g n) t‖ ^ 2) (Filter.Eventually.of_forall fun _ => by positivity)
      ((hcont.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc) (δ ^ 2)
    rw [P] at M
    have b1 : ∑ k ∈ Finset.Ico m (g n), ‖a k ^ 2‖ ^ 2 ≤ b ^ 2 * (r ^ 2 * (1 / 8)) := by
      have hsub : Finset.Ico m (g n) ⊆ Finset.Ico m N := Finset.Ico_subset_Ico_right (by omega)
      calc _ ≤ ∑ k ∈ Finset.Ico m (g n), b ^ 2 * ‖a k‖ ^ 2 := Finset.sum_le_sum fun k hk => by
            rw [norm_pow]
            have := pow_le_pow_left₀ (norm_nonneg _) (hab k (hsub hk)) 2
            nlinarith [sq_nonneg ‖a k‖]
        _ ≤ ∑ k ∈ Finset.Ico m N, b ^ 2 * ‖a k‖ ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ _ := by rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ (by positivity); nlinarith
    have b2 : δ ^ 2 * mT.real {t | δ ^ 2 ≤ ‖A (g n) t‖ ^ 2} ≤ 7 * (b ^ 2 * (r ^ 2 * (1 / 8))) := by
      refine M.trans (mul_le_mul (by have := Real.pi_lt_d2; norm_num at this; linarith) b1 (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num))
    have e3 : 4 * 10 ^ 12 * (b / r) ^ 2 = b ^ 2 * r ^ 2 / δ ^ 2 := by rw [hδ]; field_simp; norm_num
    rw [e3, le_div_iff₀ (by positivity)]
    nlinarith [mul_pos (pow_pos hb0 2) hr2]
  calc _ ≤ mT.real (⋃ c ∈ (Finset.Ico m (N+1)).image g, {t | δ ^ 2 ≤ ‖A c t‖ ^ 2}) := MeasureTheory.measureReal_mono sub (MeasureTheory.measure_ne_top _ _)
    _ ≤ ∑ c ∈ (Finset.Ico m (N+1)).image g, mT.real {t | δ ^ 2 ≤ ‖A c t‖ ^ 2} := MeasureTheory.measureReal_biUnion_finset_le _ _
    _ ≤ ∑ c ∈ (Finset.Ico m (N+1)).image g, 4 * 10 ^ 12 * (b / r) ^ 2 := Finset.sum_le_sum each
    _ ≤ 250001 * (4 * 10 ^ 12 * (b / r) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hc' (by positivity)
    _ ≤ _ := by nlinarith [sq_nonneg (b / r)]

lemma decay (a : ℕ → ℂ) (hsmall : sublogEnergy (fun k => ‖a k‖)) (Γ : ℝ) (hΓ : 0 < Γ) :
    ∃ N0 : ℕ, ∀ n, N0 ≤ n → ∀ k, n ≤ k → ‖a k‖ ≤ Real.exp (-(Γ * ∑ i ∈ Finset.range n, ‖a i‖ ^ 2)) := by
  obtain ⟨N0, h⟩ := hsmall (1 / Γ) (by positivity)
  refine ⟨N0, fun n hn k hk => ?_⟩
  by_cases h0 : ‖a k‖ = 0
  · rw [h0]; exact (Real.exp_pos _).le
  · have h1 := h k (hn.trans hk) h0
    have hp : 0 < ‖a k‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    unfold prefixEnergy at h1
    have h2 : ∑ i ∈ Finset.range n, ‖a i‖ ^ 2 ≤ ∑ i ∈ Finset.range (k+1), ‖a i‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => by positivity
    rw [one_div ‖a k‖, Real.log_inv] at h1
    have h3 : Γ * ∑ i ∈ Finset.range n, ‖a i‖ ^ 2 ≤ -Real.log ‖a k‖ := by
      calc _ ≤ Γ * (1 / Γ * -Real.log ‖a k‖) := mul_le_mul_of_nonneg_left (h2.trans h1) hΓ.le
        _ = _ := by field_simp
    rw [← Real.log_le_iff_le_exp hp]; linarith

lemma schedule (a : ℕ → ℂ) (hdiv : Tendsto (prefixEnergy (fun k => ‖a k‖)) atTop atTop)
    (hsmall : sublogEnergy (fun k => ‖a k‖)) (A0 κ R : ℝ) (hA0 : 1 ≤ A0) (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 10) (hR : 0 ≤ R) :
    ∃ (n : ℕ → ℕ) (r q : ℕ → ℝ), StrictMono n ∧ (∀ j, 0 < r j) ∧ (∀ j, 0 < q j) ∧ (∀ j k, n j ≤ k → ‖a k‖ ≤ q j ^ 16) ∧
      (∀ j, q j ^ 8 ≤ r j) ∧ (∀ j, A0 ^ (j+1) * q j ≤ κ) ∧ (∀ A : ℝ, 1 ≤ A → ∀ᶠ j in atTop, A ^ (j+1) * q j ≤ 1) ∧ Antitone q ∧
      (∀ j, 4 / 5 * r j ≤ r (j+1)) ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ j, r j ^ 2 * (1 / 16) ≤ ∑ k ∈ Finset.Ico (n j) (n (j+1)), ‖a k‖ ^ 2 ∧ ∑ k ∈ Finset.Ico (n j) (n (j+1)), ‖a k‖ ^ 2 ≤ r j ^ 2 * (1 / 16 + 1 / 1000)) ∧
      10 * (R + ∑ k ∈ Finset.range (n 0), ‖a k‖) ≤ r 0 := by
  classical
  set S : ℕ → ℝ := fun n => ∑ i ∈ Finset.range n, ‖a i‖ ^ 2 with hS
  have hSm : Monotone S := fun x y h => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun _ _ _ => by positivity
  have hSt : Tendsto S atTop atTop := (tendsto_add_atTop_iff_nat 1).1 hdiv
  have hA1 : 0 < A0 := by linarith
  have hlogA : 0 ≤ Real.log A0 := Real.log_nonneg hA0
  set B : ℝ := 512 * (Real.log A0 + 1) with hB
  have hB1 : 512 ≤ B := by rw [hB]; linarith
  set Γ : ℕ → ℝ := fun i => B * (i + 1) * (25 / 16) ^ i with hΓ
  have hΓ0 : ∀ i, 0 < Γ i := fun i => by simp only [hΓ]; positivity
  have hp1 : ∀ i : ℕ, (1:ℝ) ≤ (25 / 16) ^ i := fun i => one_le_pow₀ (by norm_num)
  have hΓB : ∀ i : ℕ, B * (i + 1) ≤ Γ i := fun i => by
    simp only [hΓ]; exact le_mul_of_one_le_right (by positivity) (hp1 i)
  have hΓm : Monotone Γ := fun x y h => by
    simp only [hΓ]
    have : (x:ℝ) ≤ y := by exact_mod_cast h
    have h2 : ((25:ℝ) / 16) ^ x ≤ (25 / 16) ^ y := pow_le_pow_right₀ (by norm_num) h
    gcongr
  choose M hM using fun i => decay a hsmall (Γ i) (hΓ0 i)
  obtain ⟨n0, hn0⟩ := (((hSt.eventually_ge_atTop (1 + |Real.log (A0 / κ)|)).and (eventually_ge_atTop (M 0)))).exists
  set D : ℝ := 1 + 10 * (R + ∑ k ∈ Finset.range n0, ‖a k‖) with hD
  have hD1 : 1 ≤ D := by
    have : 0 ≤ ∑ k ∈ Finset.range n0, ‖a k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    rw [hD]; linarith
  set ρ : ℕ → ℝ := fun i => D * (4 / 5) ^ i with hρ
  have hρ0 : ∀ i, 0 < ρ i := fun i => by simp only [hρ]; positivity
  have nex : ∀ n i, ∃ N, n < N ∧ ρ i ^ 2 * (1 / 16) ≤ ∑ k ∈ Finset.Ico n N, ‖a k‖ ^ 2 ∧ ∑ k ∈ Finset.Ico n (N-1), ‖a k‖ ^ 2 ≤ ρ i ^ 2 * (1 / 16) := by
    intro n i
    have hex : ∃ N, ρ i ^ 2 * (1 / 16) ≤ ∑ k ∈ Finset.Ico n N, ‖a k‖ ^ 2 := by
      obtain ⟨N, h1, h2⟩ := ((hSt.eventually_ge_atTop (S n + ρ i ^ 2 * (1 / 16))).and (eventually_ge_atTop n)).exists
      exact ⟨N, by rw [Finset.sum_Ico_eq_sub _ h2]; simp only [hS] at h1; linarith⟩
    have h1 := Nat.find_spec hex
    have hlt : n < Nat.find hex := by
      by_contra hcon
      rw [Finset.Ico_eq_empty (by omega)] at h1
      have := hρ0 i
      have : 0 < ρ i ^ 2 * (1 / 16) := by positivity
      simp at h1; linarith
    exact ⟨Nat.find hex, hlt, h1, (not_le.1 (Nat.find_min hex (by omega : Nat.find hex - 1 < Nat.find hex))).le⟩
  choose nx hx1 hx2 hx3 using nex
  let st : ℕ → ℕ × ℕ := fun j => Nat.rec (n0, 0) (fun _ p => (nx p.1 p.2, if M (p.2 + 1) ≤ nx p.1 p.2 then p.2 + 1 else p.2)) j
  set n : ℕ → ℕ := fun j => (st j).1 with hn
  set i : ℕ → ℕ := fun j => (st j).2 with hi
  have ns : ∀ j, n (j+1) = nx (n j) (i j) := fun j => rfl
  have is : ∀ j, i (j+1) = if M (i j + 1) ≤ n (j+1) then i j + 1 else i j := fun j => rfl
  have nm : StrictMono n := strictMono_nat_of_lt_succ fun j => by rw [ns]; exact hx1 _ _
  have im : Monotone i := monotone_nat_of_le_succ fun j => by rw [is]; split_ifs <;> omega
  have iM : ∀ j, M (i j) ≤ n j := by
    intro j
    induction j with
    | zero => exact hn0.2
    | succ j ih =>
      rw [is]; split_ifs with h
      · exact h
      · exact ih.trans (nm.monotone (Nat.le_succ j))
  have iu : ∀ c, ∃ j, c ≤ i j := by
    intro c
    induction c with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ c ih =>
      obtain ⟨j, hj⟩ := ih
      by_contra hcon
      push Not at hcon
      have hc : ∀ j', j ≤ j' → i j' = c := fun j' h => le_antisymm (Nat.lt_succ_iff.1 (hcon j')) (hj.trans (im h))
      set j' := max j (M (c+1))
      have h1 := is j'
      rw [hc j' (le_max_left _ _), if_pos] at h1
      · have := hcon (j'+1); omega
      · exact (le_max_right _ _).trans ((Nat.le_succ _).trans (nm.id_le _))
  have it : Tendsto i atTop atTop := tendsto_atTop_atTop_of_monotone im iu
  have Sn1 : ∀ j, 1 + |Real.log (A0 / κ)| ≤ S (n j) := fun j => hn0.1.trans (hSm (nm.monotone (Nat.zero_le j)))
  have Sn1' : ∀ j, 1 ≤ S (n j) := fun j => by have := Sn1 j; have := abs_nonneg (Real.log (A0 / κ)); linarith
  have ρm : Antitone ρ := fun x y h => by
    simp only [hρ]
    have : ((4:ℝ) / 5) ^ y ≤ (4 / 5) ^ x := pow_le_pow_of_le_one (by norm_num) (by norm_num) h
    gcongr
  have Sj : ∀ j : ℕ, (j : ℝ) * (ρ (i j) ^ 2 * (1 / 16)) ≤ S (n j) := by
    intro j
    induction j with
    | zero => have := Sn1' 0; simp; linarith
    | succ j ih =>
      have h1 := hx2 (n j) (i j)
      rw [← ns, Finset.sum_Ico_eq_sub _ (nm (Nat.lt_succ_self j)).le] at h1
      have h2 : ρ (i (j+1)) ^ 2 ≤ ρ (i j) ^ 2 := pow_le_pow_left₀ (hρ0 _).le (ρm (im (Nat.le_succ j))) 2
      push_cast
      have h3 : (j:ℝ) * (ρ (i (j+1)) ^ 2 * (1 / 16)) ≤ j * (ρ (i j) ^ 2 * (1 / 16)) := by gcongr
      change (j + 1 : ℝ) * _ ≤ S (n (j+1))
      change _ ≤ S (n (j+1)) - S (n j) at h1
      nlinarith
  have key : ∀ j : ℕ, B * (i j + 1) * j / 16 ≤ Γ (i j) * S (n j) := by
    intro j
    have e : ((25:ℝ) / 16) ^ (i j) * ρ (i j) ^ 2 = D ^ 2 := by
      simp only [hρ]
      rw [mul_pow, ← pow_mul, mul_comm (i j) 2, pow_mul, mul_left_comm, ← mul_pow]; norm_num
    have h1 := mul_le_mul_of_nonneg_left (Sj j) (hΓ0 (i j)).le
    have e2 : Γ (i j) * ((j:ℝ) * (ρ (i j) ^ 2 * (1 / 16))) = B * (i j + 1) * j / 16 * D ^ 2 := by rw [← e]; simp only [hΓ]; ring
    rw [e2] at h1
    refine le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hD1)) h1
  set q : ℕ → ℝ := fun j => Real.exp (-(Γ (i j) * S (n j) / 16)) with hq
  have qle : ∀ j, A0 ^ (j+1) * q j ≤ κ := by
    intro j
    have h1 := key j
    have h2 : B * S (n j) ≤ Γ (i j) * S (n j) := by
      refine mul_le_mul_of_nonneg_right ?_ (by linarith [Sn1' j])
      have := hΓB (i j); have : 0 ≤ B * (i j : ℝ) := by positivity
      linarith
    have h3 := Sn1 j
    have h4 := le_abs_self (Real.log (A0 / κ))
    have e1 : A0 ^ (j+1) = Real.exp ((j+1 : ℝ) * Real.log A0) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log hA1]; exact_mod_cast (Real.rpow_natCast A0 (j+1)).symm
    have e2 : κ = Real.exp (Real.log κ) := (Real.exp_log hκ).symm
    rw [e1, e2]; simp only [hq]; rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [Real.log_div hA1.ne' hκ.ne'] at h4
    have h5 : B * (i j + 1) * j / 16 ≥ B * j / 16 := by
      have : 0 ≤ B * (i j : ℝ) * j := by positivity
      linarith
    have h6 : B * j = 512 * (Real.log A0 * j) + 512 * j := by rw [hB]; ring
    have h7 : 512 * S (n j) ≤ B * S (n j) := mul_le_mul_of_nonneg_right hB1 (by linarith [Sn1' j])
    have h8 : 0 ≤ |Real.log A0 - Real.log κ| := abs_nonneg _
    rw [Real.log_div hA1.ne' hκ.ne'] at h3
    have h9 : (0:ℝ) ≤ j := Nat.cast_nonneg j
    have h10 : 0 ≤ Real.log A0 * j := by positivity
    linarith
  have q01 : ∀ j, 0 < q j := fun j => Real.exp_pos _
  have qκ : ∀ j, q j ≤ 1 / 10 := fun j => (le_mul_of_one_le_left (q01 j).le (one_le_pow₀ hA0)).trans ((qle j).trans hκ1)
  have q16 : ∀ j k, n j ≤ k → ‖a k‖ ≤ q j ^ 16 := fun j k hk => by
    refine (hM (i j) (n j) (iM j) k hk).trans (le_of_eq ?_)
    simp only [hq]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have q8 : ∀ j, q j ^ 8 ≤ ρ (i j) := by
    intro j
    have h1 : B * (i j + 1) ≤ Γ (i j) * S (n j) := (hΓB _).trans (le_mul_of_one_le_right (hΓ0 _).le (Sn1' j))
    have h2 : (Real.exp (-1/4)) ^ (i j) ≤ (4 / 5 : ℝ) ^ (i j) := by
      refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ _
      have : (5:ℝ)/4 ≤ Real.exp (1/4) := by have := Real.add_one_le_exp (1/4 : ℝ); linarith
      rw [show (-1/4:ℝ) = -(1/4) by ring, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      norm_num at this ⊢; linarith
    have h3 : q j ^ 8 ≤ (Real.exp (-1/4)) ^ (i j) := by
      simp only [hq]; rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      push_cast
      have : (0:ℝ) ≤ i j := Nat.cast_nonneg _
      nlinarith
    refine (h3.trans h2).trans ?_
    simp only [hρ]; exact le_mul_of_one_le_left (by positivity) hD1
  refine ⟨n, fun j => ρ (i j), q, nm, fun j => hρ0 _, q01, q16, q8, qle, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A hA
    have hA' : 0 < A := by linarith
    obtain ⟨c, hc⟩ := exists_nat_ge (Real.log A)
    filter_upwards [it.eventually_ge_atTop c, eventually_ge_atTop 1] with j hj hj1
    have e1 : A ^ (j+1) = Real.exp ((j+1 : ℝ) * Real.log A) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log hA']; exact_mod_cast (Real.rpow_natCast A (j+1)).symm
    rw [e1]; simp only [hq]; rw [← Real.exp_add, Real.exp_le_one_iff]
    have h1 := key j
    have h2 : Real.log A ≤ i j := hc.trans (by exact_mod_cast hj)
    have h3 : (1:ℝ) ≤ j := by exact_mod_cast hj1
    have h4 : 512 * ((i j : ℝ) + 1) * j ≤ B * (i j + 1) * j := by gcongr
    have h5 : (j + 1 : ℝ) * Real.log A ≤ (j + 1) * (i j) := by gcongr
    have h6 : (0:ℝ) ≤ i j := Nat.cast_nonneg _
    nlinarith [mul_nonneg h6 (by linarith : (0:ℝ) ≤ j - 1)]
  · intro x y h
    simp only [hq]
    refine Real.exp_le_exp.2 ?_
    have : Γ (i x) * S (n x) ≤ Γ (i y) * S (n y) := mul_le_mul (hΓm (im h)) (hSm (nm.monotone h)) (by linarith [Sn1' x]) (hΓ0 _).le
    linarith
  · intro j
    have : i (j+1) ≤ i j + 1 := by rw [is]; split_ifs <;> omega
    refine le_trans (le_of_eq ?_) (ρm this)
    simp only [hρ]; ring
  · have : Tendsto ρ atTop (𝓝 (D * 0)) := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul D
    rw [mul_zero] at this
    exact this.comp it
  · intro j
    refine ⟨by rw [ns]; exact hx2 _ _, ?_⟩
    have h1 := hx3 (n j) (i j)
    have hlt := hx1 (n j) (i j)
    rw [← ns] at h1 hlt
    obtain ⟨p, hp⟩ : ∃ p, n (j+1) = p + 1 := ⟨n (j+1) - 1, by omega⟩
    rw [hp] at h1 hlt ⊢
    rw [Finset.sum_Ico_succ_top (by omega)]
    rw [Nat.add_sub_cancel] at h1
    have h2 := q16 j p (by omega)
    have h3 : ‖a p‖ ^ 2 ≤ (q j ^ 16) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    have h4 : (q j ^ 8) ^ 2 ≤ ρ (i j) ^ 2 := pow_le_pow_left₀ (by have := q01 j; positivity) (q8 j) 2
    have h5 : q j ^ 16 ≤ (1 / 10) ^ 16 := pow_le_pow_left₀ (q01 j).le (qκ j) 16
    have h6 : (q j ^ 16) ^ 2 = (q j ^ 8) ^ 2 * q j ^ 16 := by ring
    have h7 : (q j ^ 8) ^ 2 * q j ^ 16 ≤ ρ (i j) ^ 2 * (1 / 1000) := mul_le_mul h4 (h5.trans (by norm_num)) (by have := q01 j; positivity) (by positivity)
    change _ ≤ ρ (i j) ^ 2 * (1 / 16 + 1 / 1000)
    linarith
  · change 10 * (R + ∑ k ∈ Finset.range n0, ‖a k‖) ≤ D * (4 / 5) ^ 0
    rw [pow_zero, mul_one, hD]; linarith

lemma indic_int (g : ℝ → ℝ) (hgm : Measurable g) (hg0 : ∀ t, 0 ≤ g t) (C : ℝ) (hC : ∀ t, g t ≤ C) (H : Set ℝ) (hH : MeasurableSet H) :
    MeasureTheory.Integrable (H.indicator g) mT := by
  refine int_bdd (hgm.indicator hH) C fun t => ?_
  by_cases ht : t ∈ H
  · rw [Set.indicator_of_mem ht, Real.norm_of_nonneg (hg0 t)]; exact hC t
  · rw [Set.indicator_of_notMem ht, norm_zero]; exact (hg0 t).trans (hC t)

lemma F_diff (g : ℝ → ℝ) (hgm : Measurable g) (hg0 : ∀ t, 0 ≤ g t) (C : ℝ) (hC : ∀ t, g t ≤ C) (x y : ℝ) (hxy : x ≤ y) :
    ∫ t, (Set.Iic y).indicator g t ∂mT - ∫ t, (Set.Iic x).indicator g t ∂mT = ∫ t, (Set.Ioc x y).indicator g t ∂mT := by
  rw [← MeasureTheory.integral_sub (indic_int g hgm hg0 C hC _ measurableSet_Iic) (indic_int g hgm hg0 C hC _ measurableSet_Iic)]
  congr 1; funext t
  by_cases h1 : t ≤ x
  · simp [Set.indicator, h1, h1.trans hxy, not_lt.2 h1]
  · by_cases h2 : t ≤ y <;> simp [Set.indicator, h1, h2, not_le.1 h1]

lemma F_lip (g : ℝ → ℝ) (hgm : Measurable g) (hg0 : ∀ t, 0 ≤ g t) (C : ℝ) (hC : ∀ t, g t ≤ C) (x y : ℝ) (hxy : x ≤ y) :
    0 ≤ ∫ t, (Set.Ioc x y).indicator g t ∂mT ∧ ∫ t, (Set.Ioc x y).indicator g t ∂mT ≤ C * (y - x) := by
  have hC0 : 0 ≤ C := (hg0 0).trans (hC 0)
  refine ⟨MeasureTheory.integral_nonneg fun t => Set.indicator_nonneg (fun t _ => hg0 t) t, ?_⟩
  have h1 : ∫ t, (Set.Ioc x y).indicator g t ∂mT ≤ ∫ t, (Set.Ioc x y).indicator (fun _ => C) t ∂mT :=
    MeasureTheory.integral_mono (indic_int g hgm hg0 C hC _ measurableSet_Ioc) ((MeasureTheory.integrable_const C).indicator measurableSet_Ioc)
      fun t => Set.indicator_le_indicator (hC t)
  refine h1.trans ?_
  rw [MeasureTheory.integral_indicator_const _ measurableSet_Ioc, smul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ hC0
  have : mT.real (Set.Ioc x y) ≤ MeasureTheory.volume.real (Set.Ioc x y) := by
    refine ENNReal.toReal_mono (by simp) ?_
    unfold mT; exact MeasureTheory.Measure.restrict_apply_le _ _
  rwa [Real.volume_real_Ioc_of_le hxy] at this

lemma limit_dim (g : ℕ → ℝ → ℝ) (hgm : ∀ j, Measurable (g j)) (hg0 : ∀ j t, 0 ≤ g j t) (C : ℝ) (hC1 : 1 ≤ C)
    (hgC : ∀ j t, g j t ≤ C ^ j) (q : ℕ → ℝ) (hq0 : ∀ j, 0 < q j) (hqa : Antitone q) (A : ℝ) (hA1 : 1 ≤ A)
    (hdev : ∀ j x, |∫ t, (Set.Iic x).indicator (g (j+1)) t ∂mT - ∫ t, (Set.Iic x).indicator (g j) t ∂mT| ≤ A ^ (j+1) * q j)
    (hqA : ∀ B : ℝ, 1 ≤ B → ∀ᶠ j in atTop, B ^ (j+1) * q j ≤ 1) (η : ℝ) (hη : 0 < η)
    (mass : ∀ j, η ≤ ∫ t, (Set.Iic (2 * Real.pi)).indicator (g j) t ∂mT)
    (Z : ℕ → Set ℝ) (hZ : ∀ j, IsClosed (Z j)) (hgZ : ∀ j m, j < m → ∀ t, t ∉ Z j → g m t = 0) (hZI : Z 0 ⊆ Set.Icc 0 (2 * Real.pi)) :
    1 ≤ dimH {t | ∀ j, t ∈ Z j} := by
  set F : ℕ → ℝ → ℝ := fun j x => ∫ t, (Set.Iic x).indicator (g j) t ∂mT with hF
  have hC0 : 0 < C := by linarith
  have hA0 : 0 < A := by linarith
  have Fd : ∀ j x y, x ≤ y → 0 ≤ F j y - F j x ∧ F j y - F j x ≤ C ^ j * (y - x) := fun j x y hxy => by
    simp only [hF]; rw [F_diff (g j) (hgm j) (hg0 j) _ (hgC j) x y hxy]; exact F_lip (g j) (hgm j) (hg0 j) _ (hgC j) x y hxy
  set d : ℕ → ℝ := fun j => A ^ (j+1) * q j with hd
  have d0 : ∀ j, 0 ≤ d j := fun j => by have := hq0 j; simp only [hd]; positivity
  obtain ⟨J0, hJ0⟩ := eventually_atTop.1 (hqA ((2 * A) ^ 2) (one_le_pow₀ (by linarith)))
  have dj : ∀ j, J0 ≤ j → d j ≤ (1 / 2) ^ (j+1) * √(q j) := by
    intro j hj
    have h1 := hJ0 j hj
    have h2 : (2 * A) ^ (j+1) * √(q j) ≤ 1 := by
      have : ((2 * A) ^ (j+1) * √(q j)) ^ 2 ≤ 1 := by
        rw [mul_pow, Real.sq_sqrt (hq0 j).le, ← pow_mul, mul_comm (j+1) 2, pow_mul]; exact h1
      exact (pow_le_one_iff_of_nonneg (by positivity) (by norm_num)).1 this
    have h3 : d j = (1 / 2) ^ (j+1) * √(q j) * ((2 * A) ^ (j+1) * √(q j)) := by
      simp only [hd]
      have : √(q j) * √(q j) = q j := Real.mul_self_sqrt (hq0 j).le
      calc A ^ (j+1) * q j = ((1/2) * (2 * A)) ^ (j+1) * (√(q j) * √(q j)) := by rw [this]; congr 2; ring
        _ = _ := by rw [mul_pow]; ring
    rw [h3]; exact mul_le_of_le_one_right (by positivity) h2
  have sqm : ∀ i j, i ≤ j → √(q j) ≤ √(q i) := fun i j h => Real.sqrt_le_sqrt (hqa h)
  have dsum : Summable d := by
    refine Summable.of_norm_bounded_eventually_nat (g := fun j => (1 / 2) ^ j * √(q 0)) ((summable_geometric_two).mul_right _) ?_
    filter_upwards [eventually_ge_atTop J0] with j hj
    rw [Real.norm_of_nonneg (d0 j)]
    refine (dj j hj).trans (mul_le_mul ?_ (sqm 0 j (Nat.zero_le j)) (Real.sqrt_nonneg _) (by positivity))
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ j)
  have distF : ∀ x j, dist (F j x) (F (j+1) x) ≤ d j := fun x j => by
    rw [dist_comm, Real.dist_eq]; exact hdev j x
  choose L hL using fun x => cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable d (distF x) dsum)
  have tail : ∀ x j, J0 ≤ j → |F j x - L x| ≤ √(q j) := by
    intro x j hj
    have h1 := dist_le_tsum_of_dist_le_of_tendsto d (distF x) dsum (hL x) j
    rw [Real.dist_eq] at h1
    refine h1.trans ?_
    have hs : Summable fun m => (1 / 2 : ℝ) ^ m * (1 / 2 * √(q j)) := summable_geometric_two.mul_right _
    refine (Summable.tsum_le_tsum (fun m => ?_) ((summable_nat_add_iff j).2 dsum |>.congr fun m => by rw [add_comm]) hs).trans ?_
    · refine (dj (j+m) (by omega)).trans ?_
      have : (1 / 2 : ℝ) ^ (j+m+1) ≤ (1 / 2) ^ (m+1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      calc _ ≤ (1 / 2 : ℝ) ^ (m+1) * √(q j) := mul_le_mul this (sqm _ _ (by omega)) (Real.sqrt_nonneg _) (by positivity)
        _ = _ := by rw [pow_succ]; ring
    · rw [tsum_mul_right, tsum_geometric_two]; linarith
  have Lm : Monotone L := fun x y hxy => le_of_tendsto_of_tendsto' (hL x) (hL y) fun j => by linarith [(Fd j x y hxy).1]
  have q0 : Tendsto (fun j => √(q j)) atTop (𝓝 0) := by
    have hq : Tendsto q atTop (𝓝 0) := by
      obtain h := hqA 2 (by norm_num)
      refine squeeze_zero' (Eventually.of_forall fun j => (hq0 j).le) (h.mono fun j hj => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num))
      have : (2:ℝ) ^ j * q j ≤ 1 := le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)) (hq0 j).le) hj
      rw [one_div, inv_pow, ← one_div, le_div_iff₀ (by positivity)]; linarith
    have h := (Real.continuous_sqrt.tendsto 0).comp hq
    rw [Real.sqrt_zero] at h
    exact h
  -- Hoelder
  have hold : ∀ s : ℝ, 0 ≤ s → s < 1 → ∃ c0 > 0, ∀ x y, x < y → y - x < c0 → L y - L x ≤ 3 * (y - x) ^ s := by
    intro s hs0 hs1
    obtain ⟨p, hp⟩ := exists_nat_gt (1 / (1 - s))
    have hs' : 0 < 1 - s := by linarith
    have hp0 : (0:ℝ) < p := lt_trans (by positivity) hp
    have hpn : p ≠ 0 := by rintro rfl; simp at hp0
    have hps : 1 / (p:ℝ) ≤ 1 - s := by
      rw [div_le_iff₀ hp0]; rw [div_lt_iff₀ hs'] at hp; linarith
    obtain ⟨J1, hJ1⟩ := eventually_atTop.1 (hqA (C ^ (2 * p)) (one_le_pow₀ hC1))
    set J := max J0 J1
    refine ⟨min 1 (√(q J)), lt_min one_pos (Real.sqrt_pos.2 (hq0 J)), fun x y hxy hlt => ?_⟩
    set δ := y - x with hδ
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    have hδ1 : δ ≤ 1 := hlt.le.trans (min_le_left _ _)
    have hex : ∃ j, J ≤ j ∧ √(q j) ≤ δ := by
      obtain ⟨j, h1, h2⟩ := ((q0.eventually (ge_mem_nhds hδ0)).and (eventually_ge_atTop J)).exists
      exact ⟨j, h2, h1⟩
    classical
    obtain ⟨j1, j2⟩ := Nat.find_spec hex
    have hmin := fun i => Nat.find_min hex (m := i)
    set j := Nat.find hex
    have hjJ : J ≠ j := by intro h; rw [← h] at j2; linarith [hlt.trans_le (min_le_right 1 _)]
    obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have h3 : δ < √(q i) := by
      have := hmin i (by omega)
      push Not at this; exact this (by omega)
    have h4 := hJ1 i (by have := le_max_right J0 J1; omega)
    have h5 : C ^ j * δ ^ (1 / (p:ℝ)) ≤ 1 := by
      refine (pow_le_one_iff_of_nonneg (by positivity) hpn).1 ?_
      rw [mul_pow, ← Real.rpow_natCast (δ ^ (1 / (p:ℝ))), ← Real.rpow_mul hδ0.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
      have h6 : ((C ^ j) ^ p * √(q i)) ^ 2 ≤ 1 := by
        rw [mul_pow, Real.sq_sqrt (hq0 i).le, hi]
        refine le_trans (le_of_eq ?_) h4
        congr 1; rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
      have h7 := (pow_le_one_iff_of_nonneg (by positivity) (by norm_num : (2:ℕ) ≠ 0)).1 h6
      exact (mul_le_mul_of_nonneg_left h3.le (by positivity)).trans h7
    have h8 : C ^ j * δ ≤ δ ^ s := by
      have e : δ = δ ^ (1 / (p:ℝ)) * δ ^ (1 - 1 / (p:ℝ)) := by rw [← Real.rpow_add hδ0]; simp
      calc C ^ j * δ = (C ^ j * δ ^ (1 / (p:ℝ))) * δ ^ (1 - 1 / (p:ℝ)) := by rw [mul_assoc, ← e]
        _ ≤ 1 * δ ^ (1 - 1 / (p:ℝ)) := by gcongr
        _ ≤ δ ^ s := by rw [one_mul]; exact Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 (by linarith)
    have h9 : δ ≤ δ ^ s := by
      conv_lhs => rw [← Real.rpow_one δ]
      exact Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 hs1.le
    have t1 := abs_le.1 (tail x j ((le_max_left J0 J1).trans j1))
    have t2 := abs_le.1 (tail y j ((le_max_left J0 J1).trans j1))
    have := (Fd j x y hxy.le).2
    linarith [t1.1, t1.2, t2.1, t2.2]
  have Lc : Continuous L := by
    have hu : TendstoUniformly F L atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      filter_upwards [q0.eventually (gt_mem_nhds hε), eventually_ge_atTop J0] with j h1 h2 x
      rw [dist_comm, Real.dist_eq]; exact (tail x j h2).trans_lt h1
    refine hu.continuous (Eventually.of_forall fun j => ?_).frequently
    refine (LipschitzWith.of_dist_le_mul (K := (C ^ j).toNNReal) fun x y => ?_).continuous
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq]
    rcases le_total x y with h | h
    · have := Fd j x y h; rw [abs_sub_comm, abs_of_nonneg this.1, abs_sub_comm, abs_of_nonneg (by linarith)]; exact this.2
    · have := Fd j y x h; rw [abs_of_nonneg this.1, abs_of_nonneg (by linarith)]; exact this.2
  let St : StieltjesFunction ℝ := ⟨L, Lm, fun x => Lc.continuousWithinAt⟩
  have StI : ∀ x y, St.measure (Set.Ioc x y) = ENNReal.ofReal (L y - L x) := fun x y => St.measure_Ioc x y
  have StC : ∀ x y, St.measure (Set.Icc x y) = ENNReal.ofReal (L y - L x) := fun x y => by
    rw [St.measure_Icc]; congr 2
    exact Lc.continuousAt.continuousWithinAt.leftLim_eq
  have nullZ : ∀ j, St.measure (Z j)ᶜ = 0 := by
    intro j
    refine MeasureTheory.measure_null_of_locally_null _ fun t ht => ?_
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hZ j).isOpen_compl t ht
    refine ⟨Set.Ioc (t - ε / 2) (t + ε / 2), mem_nhdsWithin_of_mem_nhds (Ioc_mem_nhds (by linarith) (by linarith)), ?_⟩
    rw [StI]
    have : L (t + ε / 2) = L (t - ε / 2) := by
      refine tendsto_nhds_unique_of_eventuallyEq (hL _) (hL _) ?_
      filter_upwards [eventually_gt_atTop j] with m hm
      have h1 := F_diff (g m) (hgm m) (hg0 m) _ (hgC m) (t - ε/2) (t + ε/2) (by linarith)
      have h2 : (Set.Ioc (t - ε/2) (t + ε/2)).indicator (g m) = fun _ => 0 := by
        funext u
        by_cases hu : u ∈ Set.Ioc (t - ε/2) (t + ε/2)
        · rw [Set.indicator_of_mem hu]
          refine hgZ j m hm u (hball ?_)
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2]
        · rw [Set.indicator_of_notMem hu]
      rw [h2, MeasureTheory.integral_zero] at h1
      exact sub_eq_zero.1 h1
    rw [this, sub_self, ENNReal.ofReal_zero]
  have nullS : St.measure {t | ∀ j, t ∈ Z j}ᶜ = 0 := by
    have : {t | ∀ j, t ∈ Z j}ᶜ = ⋃ j, (Z j)ᶜ := by ext t; simp
    rw [this]; exact MeasureTheory.measure_iUnion_null nullZ
  have posS : St.measure {t | ∀ j, t ∈ Z j} ≠ 0 := by
    intro h0
    have h1 : St.measure (Set.Ioc (-1) (2 * Real.pi)) = 0 := by
      refine le_antisymm ?_ bot_le
      refine (MeasureTheory.measure_mono (Set.subset_univ _)).trans ?_
      rw [← Set.union_compl_self {t | ∀ j, t ∈ Z j}]
      exact (MeasureTheory.measure_union_le _ _).trans (by rw [h0, nullS, add_zero])
    rw [StI, ENNReal.ofReal_eq_zero] at h1
    have h2 : η ≤ L (2 * Real.pi) := ge_of_tendsto' (hL _) mass
    have h3 : L (-1) = 0 := by
      refine tendsto_nhds_unique (hL (-1)) (tendsto_const_nhds.congr fun j => ?_)
      simp only [hF]; symm
      unfold mT
      rw [← MeasureTheory.integral_indicator measurableSet_Icc]
      convert MeasureTheory.integral_zero ℝ ℝ using 2
      funext u
      by_cases hu : u ∈ Set.Icc 0 (2 * Real.pi)
      · rw [Set.indicator_of_mem hu, Set.indicator_of_notMem]
        intro h; have := hu.1; rw [Set.mem_Iic] at h; linarith
      · rw [Set.indicator_of_notMem hu]
    linarith
  refine ENNReal.le_of_forall_nnreal_lt fun s hs => ?_
  have hs1 : (s:ℝ) < 1 := by exact_mod_cast hs
  rcases eq_or_ne s 0 with rfl | hsne
  · simp
  have hs0 : (0:ℝ) < s := by exact_mod_cast pos_iff_ne_zero.2 hsne
  refine le_dimH_of_hausdorffMeasure_ne_zero fun h0 => posS ?_
  obtain ⟨c0, hc0, hh⟩ := hold s hs0.le hs1
  have cmp : (6 : ENNReal)⁻¹ • St.measure ≤ MeasureTheory.Measure.hausdorffMeasure (s:ℝ) := by
    refine MeasureTheory.Measure.le_hausdorffMeasure _ _ (ENNReal.ofReal (c0 / 4)) (by simpa using hc0) fun E hE => ?_
    rcases E.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
    · simp
    have hfin : Metric.ediam E ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE
    set δ := (Metric.ediam E).toReal with hδ
    have eδ : Metric.ediam E = ENNReal.ofReal δ := (ENNReal.ofReal_toReal hfin).symm
    have hδ0 : 0 ≤ δ := ENNReal.toReal_nonneg
    have hδc : δ ≤ c0 / 4 := by rw [eδ] at hE; exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 hE
    have sub : E ⊆ Set.Icc (x0 - δ) (x0 + δ) := fun x hx => by
      have h1 : edist x x0 ≤ ENNReal.ofReal δ := eδ ▸ Metric.edist_le_ediam_of_mem hx hx0
      rw [edist_dist, ENNReal.ofReal_le_ofReal_iff hδ0, Real.dist_eq, abs_le] at h1
      constructor <;> linarith [h1.1, h1.2]
    have b1 : L (x0 + δ) - L (x0 - δ) ≤ 6 * δ ^ (s:ℝ) := by
      rcases hδ0.eq_or_lt with h | h
      · rw [← h]; simp [Real.zero_rpow hs0.ne']
      · have := hh (x0 - δ) (x0 + δ) (by linarith) (by linarith)
        rw [show x0 + δ - (x0 - δ) = 2 * δ by ring, Real.mul_rpow (by norm_num) h.le] at this
        have h2 : (2:ℝ) ^ (s:ℝ) ≤ 2 := by
          conv_rhs => rw [← Real.rpow_one 2]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1.le
        have h3 : 0 ≤ δ ^ (s:ℝ) := by positivity
        nlinarith
    rw [MeasureTheory.Measure.smul_apply, smul_eq_mul, eδ, ENNReal.ofReal_rpow_of_nonneg hδ0 hs0.le]
    calc (6 : ENNReal)⁻¹ * St.measure E ≤ 6⁻¹ * ENNReal.ofReal (6 * δ ^ (s:ℝ)) := by
          gcongr
          exact (MeasureTheory.measure_mono sub).trans (by rw [StC]; exact ENNReal.ofReal_le_ofReal b1)
      _ = _ := by
          rw [ENNReal.ofReal_mul (by norm_num), ← mul_assoc]
          norm_num
          rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  have h2 := cmp {t | ∀ j, t ∈ Z j}
  rw [h0, MeasureTheory.Measure.smul_apply, smul_eq_mul] at h2
  have h3 := le_antisymm h2 bot_le
  rcases mul_eq_zero.1 h3 with h | h
  · simp at h
  · exact h

noncomputable def cen (r : ℕ → ℝ) : List ℂ → ℂ
  | [] => 0
  | o :: l => cen r l + (r l.length : ℂ) * o

noncomputable def LLs (O : Finset ℂ) : ℕ → Finset (List ℂ)
  | 0 => {[]}
  | j+1 => by classical exact (O ×ˢ LLs O j).image (fun p => p.1 :: p.2)

lemma LLs_card (O : Finset ℂ) (j : ℕ) : (LLs O j).card ≤ O.card ^ j := by
  induction j with
  | zero => simp [LLs]
  | succ j ih =>
    rw [LLs, pow_succ, mul_comm]
    exact Finset.card_image_le.trans (by rw [Finset.card_product]; exact Nat.mul_le_mul_left _ ih)

lemma LLs_mem (O : Finset ℂ) (j : ℕ) : ∀ l ∈ LLs O j, l.length = j ∧ ∀ o ∈ l, o ∈ O := by
  induction j with
  | zero => intro l hl; simp [LLs] at hl; subst hl; simp
  | succ j ih =>
    intro l hl
    rw [LLs, Finset.mem_image] at hl
    obtain ⟨p, hp, rfl⟩ := hl
    rw [Finset.mem_product] at hp
    obtain ⟨h1, h2⟩ := ih _ hp.2
    refine ⟨by simp [h1], fun o ho => ?_⟩
    rcases List.mem_cons.1 ho with h | h
    · rw [h]; exact hp.1
    · exact h2 o h

/-- passing from grid points to all x -/
lemma grid_dev (g g' : ℝ → ℝ) (hgm : Measurable g) (hg0 : ∀ t, 0 ≤ g t) (hgm' : Measurable g') (hg0' : ∀ t, 0 ≤ g' t)
    (C C' : ℝ) (hC : ∀ t, g t ≤ C) (hC' : ∀ t, g' t ≤ C') (q : ℝ) (hq : 0 < q) (M : ℕ) (hM : 1 / q ≤ M)
    (H : ∀ i ∈ Finset.range (M+1), |∫ t, (Set.Iic (2 * Real.pi * i / M)).indicator g' t ∂mT - ∫ t, (Set.Iic (2 * Real.pi * i / M)).indicator g t ∂mT| ≤ q) (x : ℝ) :
    |∫ t, (Set.Iic x).indicator g' t ∂mT - ∫ t, (Set.Iic x).indicator g t ∂mT| ≤ (7 * C + 1) * q := by
  have hpi := Real.pi_pos
  have hC0 : 0 ≤ C := (hg0 0).trans (hC 0)
  have hM0 : (0:ℝ) < M := lt_of_lt_of_le (by positivity) hM
  have hMn : 0 < M := by exact_mod_cast hM0
  have hqM : 1 / (M:ℝ) ≤ q := by rw [div_le_iff₀ hM0]; rw [div_le_iff₀ hq] at hM; linarith
  have D := fun x y h => F_diff g hgm hg0 C hC x y h
  have D' := fun x y h => F_diff g' hgm' hg0' C' hC' x y h
  have B := fun x y h => F_lip g hgm hg0 C hC x y h
  have B' := fun x y h => F_lip g' hgm' hg0' C' hC' x y h
  rcases lt_or_ge x 0 with hx | hx
  · have z : ∀ u : ℝ → ℝ, ∫ t, (Set.Iic x).indicator u t ∂mT = 0 := fun u => by
      unfold mT
      rw [← MeasureTheory.integral_indicator measurableSet_Icc]
      convert MeasureTheory.integral_zero ℝ ℝ using 2
      funext s
      by_cases hs : s ∈ Set.Icc 0 (2 * Real.pi)
      · rw [Set.indicator_of_mem hs, Set.indicator_of_notMem]
        intro h; have := hs.1; rw [Set.mem_Iic] at h; linarith
      · rw [Set.indicator_of_notMem hs]
    rw [z, z]; simp; positivity
  rcases le_or_gt (2 * Real.pi) x with hx2 | hx2
  · have z : ∀ u : ℝ → ℝ, ∫ t, (Set.Iic x).indicator u t ∂mT = ∫ t, (Set.Iic (2 * Real.pi)).indicator u t ∂mT := fun u => by
      unfold mT
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
      simp only [Set.indicator, Set.mem_Iic, hs.2, hs.2.trans hx2, if_true]
    have := H M (by simp)
    rw [mul_div_assoc, div_self hM0.ne', mul_one] at this
    rw [z, z]; refine this.trans ?_; nlinarith
  · set i := ⌊x * M / (2 * Real.pi)⌋₊ with hi
    have h1 : (i:ℝ) ≤ x * M / (2 * Real.pi) := Nat.floor_le (by positivity)
    have h2 : x * M / (2 * Real.pi) < i + 1 := Nat.lt_floor_add_one _
    have hiM : i < M := by
      have : (i:ℝ) < M := lt_of_le_of_lt h1 (by rw [div_lt_iff₀ (by positivity)]; nlinarith)
      exact_mod_cast this
    have e1 := H i (Finset.mem_range.2 (by omega))
    have e2 := H (i+1) (Finset.mem_range.2 (by omega))
    push_cast at e2
    set x1 := 2 * Real.pi * i / M with hx1
    set x2 := 2 * Real.pi * (i+1) / M with hx2'
    have l1 : x1 ≤ x := by rw [hx1, div_le_iff₀ hM0]; rw [le_div_iff₀ (by positivity)] at h1; linarith
    have l2 : x ≤ x2 := by rw [hx2', le_div_iff₀ hM0]; rw [div_lt_iff₀ (by positivity)] at h2; linarith
    have l3 : x2 - x1 ≤ 7 * q := by
      have : x2 - x1 = 2 * Real.pi * (1 / M) := by rw [hx1, hx2']; field_simp; ring
      rw [this]
      have h7 : 2 * Real.pi ≤ 7 := by have := Real.pi_lt_d2; norm_num at this; linarith
      exact mul_le_mul h7 hqM (by positivity) (by norm_num)
    have d1 := D x1 x l1; have d2 := D x x2 l2; have d1' := D' x1 x l1; have d2' := D' x x2 l2
    have b1 := B x1 x l1; have b2 := B x x2 l2; have b1' := B' x1 x l1; have b2' := B' x x2 l2
    have c1 : C * (x - x1) ≤ C * (7 * q) := mul_le_mul_of_nonneg_left (by linarith) hC0
    have c2 : C * (x2 - x) ≤ C * (7 * q) := mul_le_mul_of_nonneg_left (by linarith) hC0
    rw [abs_le] at e1 e2 ⊢
    constructor <;> nlinarith [b1.1, b1.2, b2.1, b2.2, b1'.1, b2'.1, e1.1, e1.2, e2.1, e2.2]

lemma cheb (X : (ℕ → Bool) → ℝ) (hX : Measurable X) (B V q : ℝ) (hB : ∀ ω, |X ω| ≤ B) (hq : 0 < q)
    (hV : ∫ ω, X ω ^ 2 ∂fairBits ≤ V) : fairBits {ω | q < |X ω|} ≤ ENNReal.ofReal (V / q ^ 2) := by
  have M := MeasureTheory.mul_meas_ge_le_integral_of_nonneg (μ := fairBits) (f := fun ω => X ω ^ 2) (Filter.Eventually.of_forall fun _ => by positivity)
    (int_bdd (hX.pow_const 2) (B ^ 2) fun ω => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hB ω) 2) (q ^ 2)
  have h1 : fairBits.real {ω | q ^ 2 ≤ X ω ^ 2} ≤ V / q ^ 2 := by
    rw [le_div_iff₀ (by positivity), mul_comm]; exact M.trans hV
  have h2 : {ω | q < |X ω|} ⊆ {ω | q ^ 2 ≤ X ω ^ 2} := fun ω hω => by
    change q ^ 2 ≤ X ω ^ 2; rw [← sq_abs (X ω)]; exact pow_le_pow_left₀ hq.le (le_of_lt hω) 2
  refine (MeasureTheory.measure_mono h2).trans ?_
  rw [← MeasureTheory.ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal h1

lemma ind_sub (H : Set ℝ) (g g' : ℝ → ℝ) :
    (fun t => H.indicator g' t - H.indicator g t) = fun t => H.indicator (fun t => g' t - g t) t := by
  funext t
  by_cases ht : t ∈ H <;> simp [ht]

lemma count_arith (K C Oc A q M Lc : ℝ) (j : ℕ) (hK : 1 ≤ K) (hC : 1 ≤ C) (hO : 0 ≤ Oc)
    (hA : A = 10 ^ 25 * K ^ 6 * C ^ 2 * (Oc + 1)) (hq : 0 < q) (hq1 : q ≤ 1) (hM0 : 0 ≤ M) (hM : M < 1 / q + 1)
    (hL : Lc ≤ (Oc + 1) ^ j) : Lc * ((M + 1) * (10 ^ 23 * K ^ 6 * (C ^ j) ^ 2 * q ^ 6)) ≤ A ^ (j+1) * q := by
  have hKp : 1 ≤ K ^ 6 := one_le_pow₀ hK
  have hCp : 1 ≤ C ^ 2 := one_le_pow₀ hC
  have hK0 : 0 < K := by linarith
  have hC0 : 0 < C := by linarith
  have c2 : (M + 1) * q ≤ 3 := by
    have h2 := mul_le_mul_of_nonneg_right hM.le hq.le
    rw [add_mul, one_div_mul_cancel hq.ne'] at h2
    linarith
  have c3 : q ^ 5 ≤ q := pow_le_of_le_one hq.le hq1 (by norm_num)
  obtain ⟨T, hT, hT1⟩ : ∃ T : ℝ, T = 10 ^ 23 * K ^ 6 ∧ 1 ≤ T := ⟨_, rfl, by nlinarith⟩
  have hA' : A = 100 * T * (C ^ 2 * (Oc + 1)) := by rw [hA, hT]; ring
  have hY1 : 1 ≤ C ^ 2 * (Oc + 1) := by nlinarith
  have hT0 : 0 < T := by linarith
  have d1 : 100 * T ≤ A := by rw [hA']; exact le_mul_of_one_le_right (by linarith) hY1
  have d2 : C ^ 2 * (Oc + 1) ≤ A := by rw [hA']; exact le_mul_of_one_le_left (by linarith) (by linarith)
  have hP : 0 ≤ (Oc + 1) ^ j := by positivity
  have hQ : 0 ≤ T * (C ^ j) ^ 2 := by positivity
  rw [← hT]
  have e1 : Lc * ((M + 1) * (T * (C ^ j) ^ 2 * q ^ 6)) = Lc * (((M + 1) * q) * (T * (C ^ j) ^ 2 * q ^ 5)) := by ring
  have s1 : ((M + 1) * q) * (T * (C ^ j) ^ 2 * q ^ 5) ≤ 3 * (T * (C ^ j) ^ 2 * q) :=
    mul_le_mul c2 (mul_le_mul_of_nonneg_left c3 hQ) (by positivity) (by norm_num)
  have s2 : Lc * (((M + 1) * q) * (T * (C ^ j) ^ 2 * q ^ 5)) ≤ (Oc + 1) ^ j * (3 * (T * (C ^ j) ^ 2 * q)) :=
    mul_le_mul hL s1 (by positivity) hP
  have e2 : (Oc + 1) ^ j * (3 * (T * (C ^ j) ^ 2 * q)) = 3 * T * (C ^ 2 * (Oc + 1)) ^ j * q := by
    rw [mul_pow (C ^ 2) (Oc + 1) j, ← pow_mul C, ← pow_mul C, mul_comm 2 j]; ring
  rw [e1]
  refine s2.trans ?_
  rw [e2, pow_succ A j, mul_comm (A ^ j)]
  refine mul_le_mul_of_nonneg_right ?_ hq.le
  exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by linarith) d2 j) (by positivity) (by linarith)

set_option maxHeartbeats 4000000 in
lemma main_event (a : ℕ → ℂ) (freq : ℕ → ℤ) (hinj : Function.Injective freq)
    (hdiv : Tendsto (prefixEnergy (fun k => ‖a k‖)) atTop atTop) (hsmall : sublogEnergy (fun k => ‖a k‖))
    (p0 p1 : ℝ) (hp0 : 0 ≤ p0) (hp01 : p0 < p1) (hp1 : p1 ≤ 2 * Real.pi) (Rw : ℝ) (hRw : 0 ≤ Rw) (ε : ℝ) (hε : 0 < ε) :
    ∃ Bad : Set (ℕ → Bool), fairBits Bad ≤ ENNReal.ofReal ε ∧ ∀ ω, ω ∉ Bad → ∀ w : ℂ, ‖w‖ ≤ Rw →
      1 ≤ dimH {t : ℝ | t ∈ Set.Icc p0 p1 ∧ Tendsto (fun n => PS a freq n ω t) atTop (𝓝 w)} := by
  classical
  set K := Real.exp 200 with hK
  have hK1 : 1 ≤ K := Real.one_le_exp (by norm_num)
  set C := 27 * K ^ 3 with hC
  have hC1 : 1 ≤ C := by have := one_le_pow₀ (n := 3) hK1; rw [hC]; linarith
  have hC0 : 0 < C := by linarith
  obtain ⟨O', hO1, hO2, hO3⟩ := (isCompact_closedBall (0:ℂ) (1/10)).finite_cover_balls (by norm_num : (0:ℝ) < 1/20)
  set O : Finset ℂ := hO2.toFinset with hO
  have Osm : ∀ o ∈ O, ‖o‖ ≤ 1/10 := fun o ho => by
    have := hO1 (hO2.mem_toFinset.1 ho); simpa using this
  have Onet : ∀ z : ℂ, ∃ o, ‖z‖ ≤ 1/10 → o ∈ O ∧ ‖z - o‖ ≤ 1/20 := fun z => by
    by_cases hz : ‖z‖ ≤ 1/10
    · have := hO3 (by simpa using hz : z ∈ Metric.closedBall (0:ℂ) (1/10))
      simp only [Set.mem_iUnion] at this
      obtain ⟨o, ho, h⟩ := this
      exact ⟨o, fun _ => ⟨hO2.mem_toFinset.2 ho, by rw [Metric.mem_ball, dist_eq_norm] at h; exact h.le⟩⟩
    · exact ⟨0, fun h => absurd h hz⟩
  set A : ℝ := 10 ^ 25 * K ^ 6 * C ^ 2 * (O.card + 1) with hA
  have hKp := one_le_pow₀ (n := 6) hK1
  have hCp := one_le_pow₀ (n := 2) hC1
  have hOc : (0:ℝ) ≤ O.card := Nat.cast_nonneg _
  have hAbig : 10 ^ 25 * C ^ 2 * (O.card + 1) ≤ A := by
    rw [hA]; have : 10 ^ 25 * C ^ 2 * ((O.card:ℝ) + 1) * 1 ≤ 10 ^ 25 * C ^ 2 * ((O.card:ℝ) + 1) * K ^ 6 := by gcongr
    linarith
  have hAC : 10 ^ 25 * C ^ 2 ≤ A := le_trans (le_mul_of_one_le_right (by positivity) (by linarith)) hAbig
  have hA25 : 10 ^ 25 ≤ A := le_trans (le_mul_of_one_le_right (by positivity) hCp) hAC
  have hA8 : 8 * C ≤ A := by nlinarith
  have hA1 : 1 ≤ A := le_trans (by norm_num) hA25
  have hA0 : 0 < A := by linarith
  set κ := min (1/10) (min ε ((p1 - p0) / 8)) with hκ
  have hκ0 : 0 < κ := lt_min (by norm_num) (lt_min hε (by linarith))
  have hκε : κ ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have hκℓ : κ ≤ (p1 - p0) / 8 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨n, r, q, nm, r0, q0, q16, q8, qA, qev, qanti, rr, rt, hV, hR0⟩ := schedule a hdiv hsmall (2 * A) κ Rw (by linarith) hκ0 (min_le_left _ _) hRw
  have qb : ∀ j, A ^ (j+1) * q j ≤ κ * (1/2) ^ (j+1) := fun j => by
    have := qA j
    rw [mul_pow] at this
    rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith
  have q1 : ∀ j, q j ≤ 1/10 := fun j => (le_mul_of_one_le_left (q0 j).le (one_le_pow₀ (by linarith))).trans ((qA j).trans (min_le_left _ _))
  have qr : ∀ j, q j ^ 16 / r j ≤ q j ^ 8 := fun j => by
    rw [div_le_iff₀ (r0 j)]
    calc q j ^ 16 = q j ^ 8 * q j ^ 8 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (q8 j) (by have := q0 j; positivity)
  have hbsum : ∑' j : ℕ, κ * (1/2 : ℝ) ^ (j+1) = κ := by
    have : ∀ j : ℕ, κ * (1/2 : ℝ) ^ (j+1) = (1/2) ^ j * (κ / 2) := fun j => by rw [pow_succ]; ring
    simp only [this]; rw [tsum_mul_right, tsum_geometric_two]; ring
  have hbS : Summable fun j : ℕ => κ * (1/2 : ℝ) ^ (j+1) := by
    have : ∀ j : ℕ, κ * (1/2 : ℝ) ^ (j+1) = (1/2) ^ j * (κ / 2) := fun j => by rw [pow_succ]; ring
    simp only [this]; exact summable_geometric_two.mul_right _
  have hbE : ∑' j : ℕ, ENNReal.ofReal (κ * (1/2 : ℝ) ^ (j+1)) = ENNReal.ofReal κ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hbS, hbsum]
  -- good angles
  set K0 : Set ℝ := Set.Icc p0 p1 ∩ ⋂ j, GoodS a freq (n j) (n (j+1)) (r j) with hK0
  have K0c : IsClosed K0 := isClosed_Icc.inter (isClosed_iInter fun j => good_closed _ _ _ _ _)
  have stabs : ∀ j, ∀ k ∈ Finset.Ico (n j) (n (j+1)), ‖a k‖ ≤ q j ^ 16 := fun j k hk => q16 j k (Finset.mem_Ico.1 hk).1
  have K0m : (p1 - p0) - κ ≤ mT.real K0 := by
    have b1 : mT (⋃ j, (GoodS a freq (n j) (n (j+1)) (r j))ᶜ) ≤ ENNReal.ofReal κ := by
      refine (MeasureTheory.measure_iUnion_le _).trans ?_
      rw [← hbE]
      refine ENNReal.tsum_le_tsum fun j => ?_
      rw [← MeasureTheory.ofReal_measureReal]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ (qb j))
      refine (good_meas a freq hinj (n j) (n (j+1)) (r j) (r0 j) (q j ^ 16) (by have := q0 j; positivity) (stabs j) (hV j).2).trans ?_
      have h1 : (q j ^ 16 / r j) ^ 2 ≤ q j := by
        have h0 : 0 ≤ q j ^ 16 / r j := by have := q0 j; have := r0 j; positivity
        have h2 : (q j ^ 16 / r j) ^ 2 ≤ (q j ^ 8) ^ 2 := pow_le_pow_left₀ h0 (qr j) 2
        rw [← pow_mul] at h2
        exact h2.trans (pow_le_of_le_one (q0 j).le ((q1 j).trans (by norm_num)) (by norm_num))
      have h3 : (10:ℝ) ^ 19 ≤ A ^ (j+1) := le_trans (le_trans (by norm_num) hA25) (le_self_pow₀ hA1 (by omega))
      exact mul_le_mul h3 h1 (by positivity) (by positivity)
    have b2 : mT.real (⋃ j, (GoodS a freq (n j) (n (j+1)) (r j))ᶜ) ≤ κ := ENNReal.toReal_le_of_le_ofReal hκ0.le b1
    have b3 : mT.real (Set.Icc p0 p1) = p1 - p0 := by
      unfold mT
      rw [MeasureTheory.measureReal_restrict_apply measurableSet_Icc, Set.inter_eq_left.2 (Set.Icc_subset_Icc hp0 hp1), Real.volume_real_Icc_of_le hp01.le]
    have b4 : Set.Icc p0 p1 ⊆ K0 ∪ ⋃ j, (GoodS a freq (n j) (n (j+1)) (r j))ᶜ := fun t ht => by
      by_cases h : ∀ j, t ∈ GoodS a freq (n j) (n (j+1)) (r j)
      · exact Or.inl ⟨ht, Set.mem_iInter.2 h⟩
      · push Not at h; exact Or.inr (Set.mem_iUnion.2 h)
    have b5 := (MeasureTheory.measureReal_mono b4 (MeasureTheory.measure_ne_top mT _)).trans (MeasureTheory.measureReal_union_le _ _)
    linarith
  -- node densities
  let Inv : List ℂ → ((ℕ → Bool) → ℝ → ℝ) → Prop := fun l f => Measurable (Function.uncurry f) ∧ (∀ t, Pred (n l.length) fun ω => f ω t) ∧
    (∀ ω t, 0 ≤ f ω t) ∧ (∀ ω t, f ω t ≤ C ^ l.length) ∧ (∀ ω t, 0 < f ω t → t ∈ K0 ∧ ‖PS a freq (n l.length) ω t - cen r l‖ ≤ r l.length)
  let Q : List ℂ → ((ℕ → Bool) → ℝ → ℝ) → ((ℕ → Bool) → ℝ → ℝ) → Prop := fun l f f' =>
    (∀ o, ‖o‖ ≤ 1/10 → Inv (o :: l) f') ∧
    (∀ ω t, 0 < f' ω t → 0 < f ω t ∧ ∀ m, n l.length ≤ m → m ≤ n (l.length+1) → ‖PS a freq m ω t - cen r l‖ ≤ 3 * r l.length) ∧
    ∀ H : Set ℝ, MeasurableSet H → ∫ ω, (∫ t, H.indicator (fun t => f' ω t - f ω t) t ∂mT) ^ 2 ∂fairBits ≤ 10 ^ 23 * K ^ 6 * (C ^ l.length) ^ 2 * q l.length ^ 8
  have stp : ∀ l f, ∃ f', Inv l f → Q l f f' := by
    intro l f
    by_cases hf : Inv l f
    · obtain ⟨i1, i2, i3, i4, i5⟩ := hf
      set j := l.length with hj
      have hq8 : q j ^ 16 / r j ≤ 1 / 10 ^ 7 := (qr j).trans ((pow_le_pow_left₀ (q0 j).le (q1 j) 8).trans (by norm_num))
      obtain ⟨f', s1, s2, s3, s4, s5, s6⟩ := stage_r a freq hinj (n j) (n (j+1)) (nm (Nat.lt_succ_self j)).le (r j) (r0 j) (q j ^ 16) (by have := q0 j; positivity)
        hq8 (stabs j) (hV j).1 (hV j).2 K hK1 le_rfl (cen r l) f i1 i2 (C ^ j) (by positivity) i3 i4
        (fun ω t h => ⟨(i5 ω t h).2, Set.mem_iInter.1 (i5 ω t h).1.2 j⟩)
      refine ⟨f', fun _ => ⟨fun o ho => ⟨s1, s2, s3, fun ω t => (s4 ω t).trans (le_of_eq ?_), fun ω t h => ?_⟩, fun ω t h => ⟨(s5 ω t h).1, (s5 ω t h).2.1⟩, fun H hH => (s6 H hH).trans ?_⟩⟩
      · rw [List.length_cons, pow_succ C, ← hC, mul_comm]
      · refine ⟨(i5 ω t (s5 ω t h).1).1, ?_⟩
        have h1 := (s5 ω t h).2.2
        rw [List.length_cons]
        change ‖PS a freq (n (j+1)) ω t - (cen r l + (r j : ℂ) * o)‖ ≤ r (j+1)
        have e : PS a freq (n (j+1)) ω t - (cen r l + (r j : ℂ) * o) = (PS a freq (n (j+1)) ω t - cen r l) - (r j : ℂ) * o := by ring
        rw [e]
        have h2 : ‖(r j : ℂ) * o‖ ≤ r j * (1/10) := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (r0 j).le]; exact mul_le_mul_of_nonneg_left ho (r0 j).le
        have := norm_sub_le (PS a freq (n (j+1)) ω t - cen r l) ((r j : ℂ) * o)
        have := rr j; have := r0 j
        linarith
      · exact mul_le_mul_of_nonneg_left (qr j) (by positivity)
    · exact ⟨f, fun h => absurd h hf⟩
  choose T hT using stp
  let D : List ℂ → (ℕ → Bool) → ℝ → ℝ := fun l => List.rec (fun _ t => K0.indicator (fun _ => (1:ℝ)) t) (fun _ l f => T l f) l
  have DI : ∀ l : List ℂ, (∀ o ∈ l, o ∈ O) → Inv l (D l) := by
    intro l
    induction l with
    | nil =>
      intro _
      refine ⟨(measurable_const.indicator K0c.measurableSet).comp measurable_snd, fun t ω ω' _ => rfl, fun ω t => Set.indicator_nonneg (fun _ _ => zero_le_one) t, fun ω t => ?_, fun ω t h => ?_⟩
      · change K0.indicator (fun _ => (1:ℝ)) t ≤ C ^ 0
        rw [pow_zero]; exact Set.indicator_le_self' (fun _ _ => zero_le_one) t
      · have ht : t ∈ K0 := by
          by_contra hcon
          change 0 < K0.indicator (fun _ => (1:ℝ)) t at h
          rw [Set.indicator_of_notMem hcon] at h; exact lt_irrefl _ h
        refine ⟨ht, ?_⟩
        change ‖PS a freq (n 0) ω t - 0‖ ≤ r 0
        rw [sub_zero]
        have h1 : ‖PS a freq (n 0) ω t‖ ≤ ∑ k ∈ Finset.range (n 0), ‖a k‖ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, sg_abs, one_mul, norm_mul, ex_norm, mul_one])
        have h2 : 0 ≤ ∑ k ∈ Finset.range (n 0), ‖a k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
        linarith
    | cons o l ih =>
      intro h
      exact (hT l (D l) (ih fun o ho => h o (List.mem_cons_of_mem _ ho))).1 o (Osm o (h o List.mem_cons_self))
  have DQ : ∀ l : List ℂ, (∀ o ∈ l, o ∈ O) → Q l (D l) (T l (D l)) := fun l h => hT l (D l) (DI l h)
  -- bad events
  let M : ℕ → ℕ := fun j => ⌈1 / q j⌉₊
  let X : List ℂ → ℝ → (ℕ → Bool) → ℝ := fun l x ω => ∫ t, (Set.Iic x).indicator (fun t => T l (D l) ω t - D l ω t) t ∂mT
  let Bad : Set (ℕ → Bool) := ⋃ j, ⋃ l ∈ LLs O j, ⋃ i ∈ Finset.range (M j + 1), {ω | q j < |X l (2 * Real.pi * i / M j) ω|}
  have Tb : ∀ l : List ℂ, (∀ o ∈ l, o ∈ O) → Measurable (Function.uncurry (T l (D l))) ∧ (∀ ω t, 0 ≤ T l (D l) ω t) ∧ ∀ ω t, T l (D l) ω t ≤ C ^ (l.length+1) := fun l h => by
    have := (DQ l h).1 0 (by simp)
    exact ⟨this.1, this.2.2.1, this.2.2.2.1⟩
  refine ⟨Bad, ?_, ?_⟩
  · refine le_trans ?_ (ENNReal.ofReal_le_ofReal hκε)
    refine (MeasureTheory.measure_iUnion_le _).trans ?_
    rw [← hbE]
    refine ENNReal.tsum_le_tsum fun j => ?_
    have each : ∀ l ∈ LLs O j, ∀ i ∈ Finset.range (M j + 1), fairBits {ω | q j < |X l (2 * Real.pi * i / M j) ω|} ≤ ENNReal.ofReal (10 ^ 23 * K ^ 6 * (C ^ j) ^ 2 * q j ^ 6) := by
      intro l hl i _
      obtain ⟨hlen, hlO⟩ := LLs_mem O j l hl
      have V := (DQ l hlO).2.2 (Set.Iic (2 * Real.pi * i / M j)) measurableSet_Iic
      obtain ⟨t1, t2, t3⟩ := Tb l hlO
      obtain ⟨d1, _, d2, d3, _⟩ := DI l hlO
      have me : Measurable (Function.uncurry fun ω t => (Set.Iic (2 * Real.pi * i / M j)).indicator (fun t => T l (D l) ω t - D l ω t) t) :=
        (t1.sub d1).indicator (measurable_snd measurableSet_Iic)
      have bdd : ∀ ω, |X l (2 * Real.pi * i / M j) ω| ≤ (C ^ (l.length+1) + C ^ l.length) * (2 * Real.pi) := fun ω => by
        have := MeasureTheory.norm_integral_le_of_norm_le_const (μ := mT) (f := fun t => (Set.Iic (2 * Real.pi * i / M j)).indicator (fun t => T l (D l) ω t - D l ω t) t) (C := C ^ (l.length+1) + C ^ l.length)
          (Filter.Eventually.of_forall fun t => by
            refine (norm_indicator_le_norm_self _ _).trans ?_
            rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [t2 ω t, t3 ω t, d2 ω t, d3 ω t, pow_pos hC0 l.length, pow_pos hC0 (l.length+1)])
        rwa [mT_vol] at this
      refine (cheb _ me.stronglyMeasurable.integral_prod_right.measurable _ _ (q j) bdd (q0 j) V).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      rw [hlen]; have := (q0 j).ne'; field_simp
    calc fairBits (⋃ l ∈ LLs O j, ⋃ i ∈ Finset.range (M j + 1), {ω | q j < |X l (2 * Real.pi * i / M j) ω|})
        ≤ ∑ l ∈ LLs O j, ∑ i ∈ Finset.range (M j + 1), ENNReal.ofReal (10 ^ 23 * K ^ 6 * (C ^ j) ^ 2 * q j ^ 6) :=
          (MeasureTheory.measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun l hl => (MeasureTheory.measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun i hi => each l hl i hi))
      _ = ENNReal.ofReal ((LLs O j).card * ((M j + 1) * (10 ^ 23 * K ^ 6 * (C ^ j) ^ 2 * q j ^ 6))) := by
          simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
          have hz : 0 ≤ 10 ^ 23 * K ^ 6 * (C ^ j) ^ 2 * q j ^ 6 := by have := q0 j; positivity
          have ez : ∀ (c : ℕ) (z : ℝ), 0 ≤ z → (c : ENNReal) * (((M j + 1 : ℕ) : ENNReal) * ENNReal.ofReal z) = ENNReal.ofReal (c * ((M j + 1) * z)) := by
            intro c z _
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg c), ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ (M j : ℝ) + 1), ENNReal.ofReal_natCast,
              show (M j : ℝ) + 1 = ((M j + 1 : ℕ) : ℝ) by push_cast; rfl, ENNReal.ofReal_natCast]
          exact ez _ _ hz
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal (le_trans ?_ (qb j))
          have c1 : ((LLs O j).card : ℝ) ≤ (O.card + 1) ^ j := le_trans (by exact_mod_cast LLs_card O j) (pow_le_pow_left₀ hOc (by linarith) j)
          exact count_arith K C O.card A (q j) (M j) _ j hK1 hC1 hOc hA (q0 j) ((q1 j).trans (by norm_num)) (Nat.cast_nonneg _)
            (Nat.ceil_lt_add_one (one_div_nonneg.2 (q0 j).le)) c1
  · intro ω hω w hw
    choose pk hpk using Onet
    let L : ℕ → List ℂ := fun j => Nat.rec [] (fun j l => pk ((w - cen r l) / (r j : ℂ)) :: l) j
    have Ls : ∀ j, L (j+1) = pk ((w - cen r (L j)) / (r j : ℂ)) :: L j := fun j => rfl
    have LP : ∀ j, L j ∈ LLs O j ∧ ‖w - cen r (L j)‖ ≤ r j / 10 := by
      intro j
      induction j with
      | zero =>
        refine ⟨by simp [L, LLs], ?_⟩
        change ‖w - 0‖ ≤ r 0 / 10
        have h2 : 0 ≤ ∑ k ∈ Finset.range (n 0), ‖a k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
        rw [sub_zero]; linarith
      | succ j ih =>
        have rj := r0 j
        have rc : (r j : ℂ) ≠ 0 := by exact_mod_cast rj.ne'
        have nz : ‖(w - cen r (L j)) / (r j : ℂ)‖ ≤ 1/10 := by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg rj.le, div_le_iff₀ rj]; linarith [ih.2]
        obtain ⟨o1, o2⟩ := hpk _ nz
        refine ⟨?_, ?_⟩
        · rw [Ls, LLs, Finset.mem_image]; exact ⟨(_, _), Finset.mem_product.2 ⟨o1, ih.1⟩, rfl⟩
        · rw [Ls]
          change ‖w - (cen r (L j) + (r (L j).length : ℂ) * _)‖ ≤ _
          rw [(LLs_mem O j _ ih.1).1]
          set o := pk ((w - cen r (L j)) / (r j : ℂ))
          have e : w - (cen r (L j) + (r j : ℂ) * o) = (r j : ℂ) * ((w - cen r (L j)) / (r j : ℂ) - o) := by field_simp; ring
          rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg rj.le]
          have := rr j
          have h5 := mul_le_mul_of_nonneg_left o2 rj.le
          linarith
    have Ll : ∀ j, (L j).length = j := fun j => (LLs_mem O j _ (LP j).1).1
    have LO : ∀ j, ∀ o ∈ L j, o ∈ O := fun j => (LLs_mem O j _ (LP j).1).2
    have DS : ∀ j, D (L (j+1)) = T (L j) (D (L j)) := fun j => rfl
    set g : ℕ → ℝ → ℝ := fun j => D (L j) ω with hg
    have gI := fun j => DI (L j) (LO j)
    have gm : ∀ j, Measurable (g j) := fun j => (gI j).1.comp measurable_prodMk_left
    have g0 : ∀ j t, 0 ≤ g j t := fun j t => (gI j).2.2.1 ω t
    have gC : ∀ j t, g j t ≤ C ^ j := fun j t => by have := (gI j).2.2.2.1 ω t; rwa [Ll] at this
    have dev : ∀ j x, |∫ t, (Set.Iic x).indicator (g (j+1)) t ∂mT - ∫ t, (Set.Iic x).indicator (g j) t ∂mT| ≤ A ^ (j+1) * q j := by
      intro j x
      refine (grid_dev (g j) (g (j+1)) (gm j) (g0 j) (gm (j+1)) (g0 (j+1)) (C ^ j) (C ^ (j+1)) (gC j) (gC (j+1)) (q j) (q0 j) (M j) (Nat.le_ceil _) (fun i hi => ?_) x).trans ?_
      · by_contra hcon
        push Not at hcon
        refine hω (Set.mem_iUnion.2 ⟨j, Set.mem_iUnion₂.2 ⟨L j, (LP j).1, Set.mem_iUnion₂.2 ⟨i, hi, ?_⟩⟩⟩)
        have eq1 : ∫ t, (Set.Iic (2 * Real.pi * i / M j)).indicator (fun t => g (j+1) t - g j t) t ∂mT
            = ∫ t, (Set.Iic (2 * Real.pi * i / M j)).indicator (g (j+1)) t ∂mT - ∫ t, (Set.Iic (2 * Real.pi * i / M j)).indicator (g j) t ∂mT := by
          rw [← MeasureTheory.integral_sub (indic_int _ (gm (j+1)) (g0 (j+1)) _ (gC (j+1)) _ measurableSet_Iic) (indic_int _ (gm j) (g0 j) _ (gC j) _ measurableSet_Iic)]
          exact congrArg (fun f : ℝ → ℝ => ∫ t, f t ∂mT) (ind_sub _ (g j) (g (j+1))).symm
        change q j < |∫ t, (Set.Iic (2 * Real.pi * i / M j)).indicator (fun t => g (j+1) t - g j t) t ∂mT|
        rw [eq1]; exact hcon
      · refine mul_le_mul_of_nonneg_right ?_ (q0 j).le
        have h1 : 1 ≤ C ^ j := one_le_pow₀ hC1
        have h2 : C ^ j ≤ A ^ j := pow_le_pow_left₀ hC0.le (by linarith) j
        calc 7 * C ^ j + 1 ≤ 8 * C ^ j := by linarith
          _ ≤ A * A ^ j := mul_le_mul (by linarith) h2 (by positivity) hA0.le
          _ = _ := by rw [pow_succ]; ring
    have m0 : ∫ t, (Set.Iic (2 * Real.pi)).indicator (g 0) t ∂mT = mT.real K0 := by
      have : (Set.Iic (2 * Real.pi)).indicator (g 0) = K0.indicator (fun _ => (1:ℝ)) := by
        funext t
        by_cases ht : t ∈ Set.Iic (2 * Real.pi)
        · rw [Set.indicator_of_mem ht]; rfl
        · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem]
          exact fun h => ht (h.1.2.trans hp1)
      rw [this, MeasureTheory.integral_indicator_const _ K0c.measurableSet]; simp
    have mass : ∀ j, mT.real K0 - κ * (1 - (1/2) ^ j) ≤ ∫ t, (Set.Iic (2 * Real.pi)).indicator (g j) t ∂mT := by
      intro j
      induction j with
      | zero => rw [m0]; simp
      | succ j ih =>
        have h1 := (abs_le.1 (dev j (2 * Real.pi))).1
        have h2 := qb j
        have h3 : κ * (1/2 : ℝ) ^ (j+1) = κ * (1/2) ^ j - κ * (1/2) ^ (j+1) := by rw [pow_succ]; ring
        linarith
    let Z : ℕ → Set ℝ := fun j => K0 ∩ ⋂ m, ⋂ (_ : n j ≤ m), ⋂ (_ : m ≤ n (j+1)), {t | ‖PS a freq m ω t - cen r (L j)‖ ≤ 3 * r j}
    have PSc : ∀ m, Continuous (PS a freq m ω) := fun m => continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_const.mul (ex_cont freq k))
    have Zc : ∀ j, IsClosed (Z j) := fun j => K0c.inter (isClosed_iInter fun m => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le ((PSc m).sub continuous_const).norm continuous_const)
    have nest : ∀ j m, j ≤ m → ∀ t, 0 < g m t → 0 < g j t := by
      intro j m hjm t
      induction m, hjm using Nat.le_induction with
      | base => exact id
      | succ m _ ih => exact fun h => ih (((DQ (L m) (LO m)).2.1 ω t h).1)
    have gZ : ∀ j m, j < m → ∀ t, t ∉ Z j → g m t = 0 := by
      intro j m hjm t ht
      by_contra hcon
      have hpos : 0 < g m t := lt_of_le_of_ne (g0 m t) (Ne.symm hcon)
      have h1 := nest (j+1) m hjm t hpos
      have h2 := (DQ (L j) (LO j)).2.1 ω t h1
      rw [Ll] at h2
      refine ht ⟨((gI j).2.2.2.2 ω t h2.1).1, ?_⟩
      simp only [Set.mem_iInter]
      exact fun m h3 h4 => h2.2 m h3 h4
    have fin := limit_dim g gm g0 C hC1 gC q q0 qanti A hA1 dev qev ((p1 - p0) / 2) (by linarith)
      (fun j => le_trans (by
        have : 0 ≤ κ * (1/2 : ℝ) ^ j := by positivity
        linarith) (mass j)) Z Zc gZ (fun t ht => ⟨hp0.trans ht.1.1.1, ht.1.1.2.trans hp1⟩)
    refine fin.trans (dimH_mono fun t ht => ⟨(ht 0).1.1, ?_⟩)
    rw [Metric.tendsto_atTop]
    intro e he
    obtain ⟨J, hJ⟩ := eventually_atTop.1 (rt.eventually (gt_mem_nhds (by positivity : 0 < e / 4)))
    refine ⟨n J, fun m hm => ?_⟩
    have hex : ∃ j, m < n (j+1) := ⟨m, lt_of_le_of_lt (nm.id_le m) (nm (Nat.lt_succ_self m))⟩
    have h1 := Nat.find_spec hex
    have hmin := fun i => Nat.find_min hex (m := i)
    set j := Nat.find hex
    have hjJ : J ≤ j := by
      by_contra hcon
      push Not at hcon
      have := nm.monotone (show j + 1 ≤ J from hcon); omega
    have h2 : n j ≤ m := by
      rcases Nat.eq_zero_or_pos j with h | h
      · rw [h]; exact (nm.monotone (Nat.zero_le J)).trans hm
      · have := hmin (j-1) (by omega)
        rw [Nat.sub_add_cancel h] at this; omega
    have h3 : ‖PS a freq m ω t - cen r (L j)‖ ≤ 3 * r j := by
      have := (ht j).2; simp only [Set.mem_iInter] at this; exact this m h2 h1.le
    have h4 := (LP j).2
    have h5 := hJ j hjJ
    have h6 := r0 j
    rw [dist_eq_norm, show PS a freq m ω t - w = (PS a freq m ω t - cen r (L j)) - (w - cen r (L j)) by ring]
    have := norm_sub_le (PS a freq m ω t - cen r (L j)) (w - cen r (L j))
    linarith

lemma ex_antilip (t t' : ℝ) (h : |t - t'| ≤ 1) :
    |t - t'| ≤ 2 * ‖Complex.exp (t * Complex.I) - Complex.exp (t' * Complex.I)‖ := by
  have e : Complex.exp (t * Complex.I) - Complex.exp (t' * Complex.I) = Complex.exp (t' * Complex.I) * (Complex.exp (Complex.I * ((t - t' : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_lt_four
  have h1 := Real.mul_abs_le_abs_sin (x := (t - t') / 2) (by rw [abs_div, abs_two]; linarith)
  rw [abs_div, abs_two] at h1
  have h2 : (1:ℝ) / 2 ≤ 2 / Real.pi := by rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  have h3 : 1 / 2 * (|t - t'| / 2) ≤ 2 / Real.pi * (|t - t'| / 2) := mul_le_mul_of_nonneg_right h2 (by positivity)
  linarith

lemma dim_image (S : Set ℝ) (p0 p1 : ℝ) (hS : S ⊆ Set.Icc p0 p1) (h : p1 - p0 ≤ 1) :
    dimH S ≤ dimH ((fun t : ℝ => Complex.exp (t * Complex.I)) '' S) := by
  set E : ℝ → ℂ := fun t => Complex.exp (t * Complex.I) with hE
  have cl : ∀ x ∈ S, ∀ y ∈ S, |x - y| ≤ 2 * ‖E x - E y‖ := fun x hx y hy => ex_antilip x y (by
    have := hS hx; have := hS hy; rw [Set.mem_Icc] at *; rw [abs_le]; constructor <;> linarith [(hS hx).1, (hS hx).2, (hS hy).1, (hS hy).2])
  have inj : Set.InjOn E S := fun x hx y hy hxy => by
    have := cl x hx y hy; rw [hxy, sub_self, norm_zero, mul_zero] at this
    exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
  have im : (Function.invFunOn E S) '' (E '' S) = S := by
    ext x; constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact Function.invFunOn_mem ⟨y, hy, rfl⟩
    · intro hx; exact ⟨E x, ⟨x, hx, rfl⟩, inj.leftInvOn_invFunOn hx⟩
  have lip : LipschitzOnWith 2 (Function.invFunOn E S) (E '' S) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [inj.leftInvOn_invFunOn hx, inj.leftInvOn_invFunOn hy, Real.dist_eq, dist_eq_norm]
    exact cl x hx y hy
  calc dimH S = dimH ((Function.invFunOn E S) '' (E '' S)) := by rw [im]
    _ ≤ _ := lip.dimH_image_le

lemma circle_dim (S : Set ℂ) (h : ∀ u ∈ S, ‖u‖ = 1) : dimH S ≤ 1 := by
  have hc : ContDiff ℝ 1 (fun t : ℝ => Complex.exp (t * Complex.I)) := by
    have : ContDiff ℝ 1 (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
    exact (this.mul contDiff_const).cexp
  have h1 := hc.dimH_range_le
  simp only [Module.finrank_self, Nat.cast_one] at h1
  refine (dimH_mono fun u hu => ?_).trans h1
  refine ⟨Complex.arg u, ?_⟩
  have := Complex.norm_mul_exp_arg_mul_I u
  rw [h u hu] at this; simpa using this

end Prove2MeDvoretzkyErdosSeries.Proof_distinct_integer_frequencies

open Prove2MeDvoretzkyErdosSeries.Proof_distinct_integer_frequencies

theorem Prove2MeDvoretzkyErdosSeries.distinct_integer_frequencies
    (a : ℕ → ℂ) (freq : ℕ → ℤ) (hinj : Function.Injective freq)
    (hzero : Tendsto a atTop (𝓝 0))
    (hdiv : Tendsto (prefixEnergy (fun k => ‖a k‖)) atTop atTop)
    (hsmall : sublogEnergy (fun k => ‖a k‖)) :
    ∀ᵐ ω ∂fairBits, fullFibers a freq ω := by
  have key : ∀ (p0 p1 : ℚ) (R : ℕ), ∀ᵐ ω ∂fairBits, (0:ℝ) ≤ p0 → (p0:ℝ) < p1 → (p1:ℝ) ≤ 2 * Real.pi → ∀ w : ℂ, ‖w‖ ≤ R →
      1 ≤ dimH {t : ℝ | t ∈ Set.Icc (p0:ℝ) p1 ∧ Tendsto (fun n => PS a freq n ω t) atTop (𝓝 w)} := by
    intro p0 p1 R
    by_cases h : (0:ℝ) ≤ p0 ∧ (p0:ℝ) < p1 ∧ (p1:ℝ) ≤ 2 * Real.pi
    · rw [MeasureTheory.ae_iff]
      refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
      obtain ⟨Bad, h1, h2⟩ := main_event a freq hinj hdiv hsmall p0 p1 h.1 h.2.1 h.2.2 R (Nat.cast_nonneg R) ε (by exact_mod_cast hε)
      rw [ENNReal.ofReal_coe_nnreal] at h1
      rw [zero_add]
      refine (MeasureTheory.measure_mono fun ω hω => ?_).trans h1
      by_contra hcon
      exact hω fun _ _ _ w hw => h2 ω hcon w hw
    · exact Filter.Eventually.of_forall fun ω h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h
  have key2 := MeasureTheory.ae_all_iff.2 fun p0 => MeasureTheory.ae_all_iff.2 fun p1 => MeasureTheory.ae_all_iff.2 fun R => key p0 p1 R
  filter_upwards [key2] with ω hω
  intro w z hz r hr
  set E : ℝ → ℂ := fun t => Complex.exp (t * Complex.I) with hE
  have hEc : Continuous E := by rw [hE]; fun_prop
  have hpi := Real.pi_pos
  obtain ⟨t0, ht0, ht1, ht2⟩ : ∃ t0 : ℝ, 0 ≤ t0 ∧ t0 < 2 * Real.pi ∧ E t0 = z := by
    have hz1 : Complex.exp (Complex.arg z * Complex.I) = z := by
      have := Complex.norm_mul_exp_arg_mul_I z
      rw [hz] at this; simpa using this
    rcases le_or_gt 0 (Complex.arg z) with h | h
    · exact ⟨Complex.arg z, h, by linarith [Complex.arg_le_pi z], hz1⟩
    · refine ⟨Complex.arg z + 2 * Real.pi, by linarith [Complex.neg_pi_lt_arg z], by linarith, ?_⟩
      simp only [hE]; push_cast
      rw [add_mul, Complex.exp_add, hz1, Complex.exp_two_pi_mul_I, mul_one]
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.1 hEc t0 r hr
  set hi := min (t0 + δ) (min (2 * Real.pi) (t0 + 1)) with hhi
  have hlt : t0 < hi := lt_min (by linarith) (lt_min ht1 (by linarith))
  obtain ⟨p0, hp0, hp0'⟩ := exists_rat_btwn hlt
  obtain ⟨p1, hp1, hp1'⟩ := exists_rat_btwn hp0'
  have b1 : hi ≤ t0 + δ := min_le_left _ _
  have b2 : hi ≤ 2 * Real.pi := (min_le_right _ _).trans (min_le_left _ _)
  have b3 : hi ≤ t0 + 1 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨R, hR⟩ := exists_nat_ge ‖w‖
  have h1 := hω p0 p1 R (by linarith) hp1 (by linarith) w hR
  refine le_antisymm (circle_dim _ fun u hu => hu.1) ?_
  refine h1.trans ((dim_image _ p0 p1 (fun t ht => ht.1) (by linarith)).trans (dimH_mono ?_))
  rintro _ ⟨t, ⟨ht, hT⟩, rfl⟩
  refine ⟨Complex.norm_exp_ofReal_mul_I t, ?_, ?_⟩
  · rw [← ht2]
    refine hball t ?_
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]
  · refine hT.congr fun n => ?_
    unfold PS
    refine Finset.sum_congr rfl fun k _ => ?_
    have e1 : ((sg ω k : ℝ) : ℂ) = if ω k = true then (1:ℂ) else -1 := by unfold sg; split_ifs <;> simp
    have e2 : ex freq k t = Complex.exp (t * Complex.I) ^ (freq k) := by
      unfold ex; rw [← Complex.exp_int_mul]; congr 1; ring
    rw [e1, e2]; ring
