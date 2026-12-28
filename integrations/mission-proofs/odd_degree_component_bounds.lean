-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeErdosLemniscateComponentDeficit.Proof_odd_degree_component_bounds.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeErdosLemniscateComponentDeficit

open Prove2MeErdosLemniscateComponentDeficit

namespace Prove2MeErdosLemniscateComponentDeficit.Proof_odd_degree_component_bounds

lemma ovals_norm_le {w : ℂ} (hw : w ∈ twoOvals) : ‖w‖ ≤ 11 := by
  have h : ‖w ^ 2 - 100‖ = 1 := hw
  have h1 : ‖w ^ 2‖ ≤ 101 := by
    calc ‖w^2‖ = ‖(w^2 - 100) + 100‖ := by ring_nf
      _ ≤ ‖w^2 - 100‖ + ‖(100:ℂ)‖ := norm_add_le _ _
      _ = 101 := by rw [h]; norm_num
  rw [norm_pow] at h1
  nlinarith [norm_nonneg w]

lemma ovals_compact : IsCompact twoOvals := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact isClosed_eq (by fun_prop) continuous_const
  · exact (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨11, fun w hw => by
      simpa using ovals_norm_le hw⟩

lemma exists_ovals_ge {m : ℕ} (x : Fin m → ℂ) : ∃ w ∈ twoOvals, 1 ≤ ∏ i, ‖w - x i‖ := by
  have hd : Differentiable ℂ (fun t : ℂ => ∏ i, (1 - ((x i)^2 - 100) * t)) := by fun_prop
  obtain ⟨t, ht, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    (f := fun t : ℂ => ∏ i, (1 - ((x i)^2 - 100) * t)) (U := Metric.ball (0:ℂ) 1)
    Metric.isBounded_ball ⟨0, by simp⟩ hd.diffContOnCl
  rw [frontier_ball _ one_ne_zero] at ht
  have ht1 : ‖t‖ = 1 := by simpa using ht
  have h1 := hmax (subset_closure (Metric.mem_ball_self one_pos))
  simp only [Function.comp, Set.mem_setOf_eq, mul_zero, sub_zero, Finset.prod_const_one, norm_one] at h1
  have ht0 : t ≠ 0 := by intro h; simp [h] at ht1
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (100 + t⁻¹) (n := 2) (by norm_num)
  have hT : ∀ y : ℂ, y^2 = w^2 → y ∈ twoOvals := by
    intro y hy
    change ‖y^2 - 100‖ = 1
    rw [hy, hw]; simp [ht1]
  have h2 : ‖∏ i, (1 - ((x i)^2 - 100) * t)‖ = (∏ i, ‖w - x i‖) * ∏ i, ‖-w - x i‖ := by
    rw [norm_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have : 1 - ((x i)^2 - 100) * t = - ((w - x i) * (-w - x i)) * t := by
      have : (w - x i) * (-w - x i) = (x i)^2 - w^2 := by ring
      rw [this, hw]; field_simp; ring
    rw [this, norm_mul, norm_neg, norm_mul, ht1, mul_one]
  rw [h2] at h1
  by_cases h3 : 1 ≤ ∏ i, ‖w - x i‖
  · exact ⟨w, hT w rfl, h3⟩
  · refine ⟨-w, hT _ (by ring), ?_⟩
    push Not at h3
    have h4 : 0 ≤ ∏ i, ‖w - x i‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
    have h5 : 0 ≤ ∏ i, ‖-w - x i‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
    nlinarith

lemma exists_fekete_ge (m : ℕ) : ∃ x : Fin m → ℂ, (∀ i, x i ∈ twoOvals) ∧
    1 ≤ ∏ i : Fin m, ∏ j : Fin m, if i < j then ‖x i - x j‖ else 1 := by
  induction m with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, by simp⟩
  | succ m ih =>
    obtain ⟨x, hx, h⟩ := ih
    obtain ⟨w, hw, hw1⟩ := exists_ovals_ge x
    refine ⟨Fin.snoc x w, fun i => ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using hw
      · simpa using hx i
    · rw [Fin.prod_univ_castSucc]
      have h1 : ∀ i : Fin m, (∏ j : Fin (m+1), if i.castSucc < j then
          ‖(Fin.snoc x w : Fin (m+1) → ℂ) i.castSucc - (Fin.snoc x w : Fin (m+1) → ℂ) j‖ else 1)
          = (∏ j : Fin m, if i < j then ‖x i - x j‖ else 1) * ‖w - x i‖ := by
        intro i
        rw [Fin.prod_univ_castSucc]
        simp [Fin.castSucc_lt_last, norm_sub_rev]
      have h2 : (∏ j : Fin (m+1), if Fin.last m < j then
          ‖(Fin.snoc x w : Fin (m+1) → ℂ) (Fin.last m) - (Fin.snoc x w : Fin (m+1) → ℂ) j‖ else 1) = 1 := by
        refine Finset.prod_eq_one fun j _ => ?_
        rw [if_neg (not_lt.mpr (Fin.le_last j))]
      rw [h2, mul_one, Finset.prod_congr rfl (fun i _ => h1 i), Finset.prod_mul_distrib]
      nlinarith

lemma fekete_le {m : ℕ} (x : Fin m → ℂ) (hx : ∀ i, x i ∈ twoOvals) :
    (∏ i : Fin m, ∏ j : Fin m, if i < j then ‖x i - x j‖ else 1) ≤ (m.factorial : ℝ) * 11 ^ m := by
  have hmq : (Polynomial.X ^ 2 - Polynomial.C 100 : Polynomial ℂ).Monic :=
    Polynomial.monic_X_pow_sub_C _ (by norm_num)
  have hdq : (Polynomial.X ^ 2 - Polynomial.C 100 : Polynomial ℂ).natDegree = 2 :=
    Polynomial.natDegree_X_pow_sub_C
  have h1 := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde x
    (fun j => Polynomial.X ^ (j.1 % 2) * (Polynomial.X ^ 2 - Polynomial.C 100) ^ (j.1 / 2))
    (fun j => by
      rw [Polynomial.Monic.natDegree_mul (Polynomial.monic_X_pow _) (hmq.pow _),
        hmq.natDegree_pow, hdq, Polynomial.natDegree_X_pow]
      omega)
    (fun j => (Polynomial.monic_X_pow _).mul (hmq.pow _))
  have h2 := Matrix.det_le (A := Matrix.of fun i j : Fin m => Polynomial.eval (x i)
      (Polynomial.X ^ (j.1 % 2) * (Polynomial.X ^ 2 - Polynomial.C 100) ^ (j.1 / 2) : Polynomial ℂ))
      (abv := NormedField.toAbsoluteValue ℂ) (x := (11:ℝ)) (by
      intro i j
      have hh : ‖(x i)^2 - 100‖ = 1 := hx i
      change ‖Polynomial.eval (x i) _‖ ≤ 11
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
        Polynomial.eval_C, norm_mul, norm_pow, hh, one_pow, mul_one]
      have h3 := ovals_norm_le (hx i)
      rcases Nat.mod_two_eq_zero_or_one j.1 with h | h <;> rw [h]
      · norm_num
      · simpa using h3)
  rw [← h1, Matrix.det_vandermonde] at h2
  change ‖(_ : ℂ)‖ ≤ _ at h2
  rw [Fintype.card_fin, nsmul_eq_mul, norm_prod] at h2
  refine le_trans (le_of_eq ?_) h2
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [norm_prod, ← Finset.prod_filter]
  refine Finset.prod_congr (by ext j; simp) fun j _ => norm_sub_rev _ _

lemma fekete_tendsto :
    Filter.Tendsto (fun k : ℕ => feketeDiameter twoOvals (k + 2)) Filter.atTop (nhds (1 : ℝ)) := by
  have hlim : Filter.Tendsto (fun k : ℕ => ((11 * ((k:ℝ) + 2)) ^ ((2:ℝ) / ((1/11) * (11 * ((k:ℝ) + 2)) + (-1)))))
      Filter.atTop (nhds 1) := by
    have h1 := tendsto_rpow_div_mul_add 2 (1/11) (-1) (by norm_num)
    refine h1.comp ?_
    refine Filter.Tendsto.const_mul_atTop (by norm_num) ?_
    exact Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hub : ∀ k : ℕ, ∀ r ∈ {r : ℝ | ∃ x : Fin (k+2) → ℂ, (∀ i, x i ∈ twoOvals) ∧
    r = Real.rpow (∏ i : Fin (k+2), ∏ j : Fin (k+2), if i < j then ‖x i - x j‖ else 1)
      (2 / (((k+2 : ℕ) : ℝ) * (((k+2 : ℕ) : ℝ) - 1)))},
      r ≤ ((11 * ((k:ℝ) + 2)) ^ ((2:ℝ) / ((1/11) * (11 * ((k:ℝ) + 2)) + (-1)))) := by
    rintro k r ⟨x, hx, rfl⟩
    have h1 := fekete_le x hx
    have h0 : 0 ≤ ∏ i : Fin (k+2), ∏ j : Fin (k+2), if i < j then ‖x i - x j‖ else 1 :=
      Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by split_ifs <;> positivity
    have h2 : ((k+2).factorial : ℝ) * 11 ^ (k+2) ≤ (11 * ((k:ℝ) + 2)) ^ (((k+2 : ℕ)) : ℝ) := by
      rw [Real.rpow_natCast, mul_pow, mul_comm]
      gcongr
      have := Nat.factorial_le_pow (k+2)
      exact_mod_cast this
    have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
    calc _ ≤ Real.rpow ((11 * ((k:ℝ) + 2)) ^ (((k+2 : ℕ)) : ℝ)) (2 / (((k+2 : ℕ) : ℝ) * (((k+2 : ℕ) : ℝ) - 1))) := by
          apply Real.rpow_le_rpow h0 (h1.trans h2)
          push_cast
          apply div_nonneg (by norm_num)
          apply mul_nonneg <;> linarith
      _ = _ := by
          rw [Real.rpow_eq_pow, ← Real.rpow_mul (by positivity)]
          congr 1
          push_cast
          have : (k:ℝ) + 1 ≠ 0 := by positivity
          have h5 : (k:ℝ) + 2 - 1 = k + 1 := by ring
          have h6 : (1/11) * (11 * ((k:ℝ) + 2)) + (-1) = k + 1 := by ring
          rw [h5, h6]
          field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim ?_ ?_
  · intro k
    obtain ⟨x, hx, h⟩ := exists_fekete_ge (k+2)
    refine le_trans ?_ (le_csSup ⟨_, hub k⟩ ⟨x, hx, rfl⟩)
    apply Real.one_le_rpow h
    push_cast
    have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
    apply div_nonneg (by norm_num)
    apply mul_nonneg <;> linarith
  · intro k
    obtain ⟨x, hx, h⟩ := exists_fekete_ge (k+2)
    exact csSup_le ⟨_, x, hx, rfl⟩ (hub k)

lemma no_int_min {F : ℂ → ℂ} {p : ℂ} (hF : AnalyticAt ℂ F p) (h0 : F p ≠ 0)
    (hmin : ∀ᶠ w in nhds p, ‖F p‖ ≤ ‖F w‖ ∧ (‖F w‖ = ‖F p‖ → ‖w‖ ≤ ‖p‖)) : False := by
  have hG : AnalyticAt ℂ (fun w => (F w)⁻¹) p := hF.inv h0
  have hd : ∀ᶠ w in nhds p, DifferentiableAt ℂ (fun w => (F w)⁻¹) w :=
    hG.eventually_analyticAt.mono fun w hw => hw.differentiableAt
  have hlm : IsLocalMax (norm ∘ (fun w => (F w)⁻¹)) p := by
    filter_upwards [hmin] with w hw
    simp only [Function.comp, norm_inv]
    exact inv_anti₀ (norm_pos_iff.mpr h0) hw.1
  have hc := Complex.eventually_eq_of_isLocalMax_norm hd hlm
  have hle : ∀ᶠ w in nhds p, ‖w‖ ≤ ‖p‖ := by
    filter_upwards [hc, hmin] with w h1 h2
    exact h2.2 (by rw [inv_injective h1])
  by_cases hp : p = 0
  · subst hp
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp hle
    have := @h ((ε/2 : ℝ) : ℂ) (by simp [abs_of_pos hε]; linarith)
    simp [abs_of_pos hε] at this
    linarith
  · have hct : Filter.Tendsto (fun t : ℝ => (t : ℂ) * p) (nhds 1) (nhds p) := by
      have : Continuous (fun t : ℝ => (t : ℂ) * p) := by fun_prop
      simpa using this.tendsto 1
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp (hct.eventually hle)
    have := @h (1 + ε/2) (by simp [abs_of_pos hε]; linarith)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at this
    have hp' : 0 < ‖p‖ := norm_pos_iff.mpr hp
    nlinarith

lemma exists_min_pt {F : ℂ → ℂ} {S : Set ℂ} (hS : IsCompact S) (hne : S.Nonempty)
    (hF : ContinuousOn F S) : ∃ p ∈ S, (∀ w ∈ S, ‖F p‖ ≤ ‖F w‖) ∧
      (∀ w ∈ S, ‖F w‖ = ‖F p‖ → ‖w‖ ≤ ‖p‖) := by
  obtain ⟨a, haS, ha⟩ := hS.exists_isMinOn hne hF.norm
  have hT : IsCompact (S ∩ {w | ‖F w‖ = ‖F a‖}) := by
    have hc : IsClosed (S ∩ (fun w => ‖F w‖) ⁻¹' {‖F a‖}) :=
      hF.norm.preimage_isClosed_of_isClosed hS.isClosed isClosed_singleton
    exact hS.of_isClosed_subset hc Set.inter_subset_left
  obtain ⟨p, hp, hpm⟩ := hT.exists_isMaxOn ⟨a, haS, rfl⟩ continuous_norm.continuousOn
  refine ⟨p, hp.1, fun w hw => ?_, fun w hw h => ?_⟩
  · have := hp.2
    simp only [Set.mem_setOf_eq] at this
    rw [this]; exact ha hw
  · exact hpm ⟨hw, by simpa using h.trans hp.2⟩

lemma clopen_has_zero {n : ℕ} (z : Fin n → ℂ) (S : Set ℂ) (hS : IsCompact S) (hne : S.Nonempty)
    (hSK : ∀ w ∈ S, ‖∏ i, (w - z i)‖ ≤ 1)
    (hop : ∀ p ∈ S, ∀ᶠ w in nhds p, ‖∏ i, (w - z i)‖ ≤ 1 → w ∈ S) : ∃ i, z i ∈ S := by
  have hdiff : Differentiable ℂ (fun w => ∏ i, (w - z i)) := by fun_prop
  obtain ⟨p, hpS, h1, h2⟩ := exists_min_pt hS hne hdiff.continuous.continuousOn
  by_cases h0 : ∏ i, (p - z i) = 0
  · obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp h0
    exact ⟨i, by rwa [← sub_eq_zero.mp hi]⟩
  · exfalso
    refine no_int_min (hdiff.analyticAt p) h0 ?_
    filter_upwards [hop p hpS] with w hw
    by_cases hw1 : ‖∏ i, (w - z i)‖ ≤ 1
    · exact ⟨h1 w (hw hw1), h2 w (hw hw1)⟩
    · have := hSK p hpS
      push Not at hw1
      exact ⟨by linarith, fun h => by linarith⟩

lemma sub_compact {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ) :
    IsCompact {w : ℂ | ‖∏ i : Fin n, (w - z i)‖ ≤ 1} := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact isClosed_le (by fun_prop) continuous_const
  · refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨(∑ i, ‖z i‖) + 1, fun w hw => ?_⟩
    simp only [Set.mem_setOf_eq, norm_prod] at hw
    simp only [Metric.mem_closedBall, dist_zero_right]
    by_contra hcon
    push Not at hcon
    have h1 : ∀ i, 1 < ‖w - z i‖ := fun i => by
      have h2 : ‖z i‖ ≤ ∑ i, ‖z i‖ :=
        Finset.single_le_sum (f := fun i => ‖z i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
      have := norm_sub_norm_le w (z i)
      linarith
    have : (1:ℝ) < ∏ i, ‖w - z i‖ := by
      have h3 := Finset.prod_lt_prod_of_nonempty (s := (Finset.univ : Finset (Fin n)))
        (f := fun _ => (1:ℝ)) (g := fun i => ‖w - z i‖) (fun _ _ => one_pos) (fun i _ => h1 i)
        ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      simpa using h3
    linarith

lemma zero_mem {n : ℕ} (z : Fin n → ℂ) (i : Fin n) : ‖∏ j : Fin n, (z i - z j)‖ ≤ 1 := by
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)]; simp

/-- component of the i-th zero -/
noncomputable def zcomp {n : ℕ} (z : Fin n → ℂ) (i : Fin n) : ClosedComponents z :=
  ConnectedComponents.mk (⟨z i, zero_mem z i⟩ : {w : ℂ // ‖∏ i : Fin n, (w - z i)‖ ≤ 1})

lemma exists_clopen {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ) (x : ℂ) (hx : ‖∏ i, (x - z i)‖ ≤ 1) :
    ∃ S : Set ℂ, x ∈ S ∧ IsCompact S ∧ (∀ w ∈ S, ‖∏ i, (w - z i)‖ ≤ 1) ∧
      (∀ p ∈ S, ∀ᶠ w in nhds p, ‖∏ i, (w - z i)‖ ≤ 1 → w ∈ S) ∧
      (∀ i, z i ∈ S → zcomp z i = ConnectedComponents.mk
        (⟨x, hx⟩ : {w : ℂ // ‖∏ i : Fin n, (w - z i)‖ ≤ 1})) := by
  classical
  have : CompactSpace {w : ℂ // ‖∏ i : Fin n, (w - z i)‖ ≤ 1} :=
    isCompact_iff_compactSpace.mp (sub_compact hn z)
  set x' : {w : ℂ // ‖∏ i : Fin n, (w - z i)‖ ≤ 1} := ⟨x, hx⟩ with hx'
  have key : ∀ i, ∃ T : Set {w : ℂ // ‖∏ i : Fin n, (w - z i)‖ ≤ 1}, IsClopen T ∧ x' ∈ T ∧
      ((⟨z i, zero_mem z i⟩ : {w : ℂ // ‖∏ i : Fin n, (w - z i)‖ ≤ 1}) ∈ T →
        zcomp z i = ConnectedComponents.mk x') := by
    intro i
    by_cases h : zcomp z i = ConnectedComponents.mk x'
    · exact ⟨Set.univ, isClopen_univ, trivial, fun _ => h⟩
    · have h2 : (⟨z i, zero_mem z i⟩ : {w : ℂ // ‖∏ i : Fin n, (w - z i)‖ ≤ 1}) ∉
          connectedComponent x' := by
        intro h3
        apply h
        exact ConnectedComponents.coe_eq_coe'.mpr h3
      rw [connectedComponent_eq_iInter_isClopen] at h2
      simp only [Set.mem_iInter, not_forall] at h2
      obtain ⟨T, hT⟩ := h2
      exact ⟨T.1, T.2.1, T.2.2, fun h4 => absurd h4 hT⟩
  choose T hT1 hT2 hT3 using key
  have hTc : IsClopen (⋂ i, T i) := isClopen_iInter_of_finite hT1
  refine ⟨Subtype.val '' (⋂ i, T i), ⟨x', Set.mem_iInter.mpr hT2, rfl⟩,
    hTc.1.isCompact.image continuous_subtype_val, ?_, ?_, ?_⟩
  · rintro w ⟨y, _, rfl⟩; exact y.2
  · rintro p ⟨y, hy, rfl⟩
    obtain ⟨U, hU, hUT⟩ := isOpen_induced_iff.mp hTc.2
    have hyU : y.1 ∈ U := by
      have : y ∈ Subtype.val ⁻¹' U := by rw [hUT]; exact hy
      exact this
    filter_upwards [hU.mem_nhds hyU] with w hw hw1
    refine ⟨⟨w, hw1⟩, ?_, rfl⟩
    rw [← hUT]; exact hw
  · rintro i ⟨y, hy, hyi⟩
    apply hT3 i
    have : y = ⟨z i, zero_mem z i⟩ := Subtype.ext hyi
    rw [← this]
    exact Set.mem_iInter.mp hy i

lemma zcomp_surj {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ) : Function.Surjective (zcomp z) := by
  intro c
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨S, h1, h2, h3, h4, h5⟩ := exists_clopen hn z x.1 x.2
  obtain ⟨i, hi⟩ := clopen_has_zero z S h2 ⟨_, h1⟩ h3 h4
  exact ⟨i, h5 i hi⟩

lemma comp_finite {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ) : Finite (ClosedComponents z) :=
  Finite.of_surjective _ (zcomp_surj hn z)

lemma comp_card_le {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ) (s : Finset (Fin n)) (c : ClosedComponents z)
    (hs : ∀ i ∈ s, zcomp z i = c) : Nat.card (ClosedComponents z) + s.card ≤ n + 1 := by
  classical
  have := comp_finite hn z
  have := Fintype.ofFinite (ClosedComponents z)
  have h1 : (Finset.univ : Finset (ClosedComponents z)) ⊆ insert c (sᶜ.image (zcomp z)) := by
    intro d _
    obtain ⟨i, rfl⟩ := zcomp_surj hn z d
    by_cases hi : i ∈ s
    · simp [hs i hi]
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (by simpa using hi))
  have h2 := Finset.card_le_card h1
  have h3 := Finset.card_insert_le c (sᶜ.image (zcomp z))
  have h4 : (sᶜ.image (zcomp z)).card ≤ sᶜ.card := Finset.card_image_le
  have h5 := Finset.card_compl_add_card s
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  rw [Fintype.card_fin] at h5
  omega

/-- lower bound on number of components via separating open sets -/
lemma comp_card_ge {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ) (s : Finset (Fin n)) (O : Fin n → Set ℂ)
    (hO : ∀ i ∈ s, IsOpen (O i)) (hz : ∀ i ∈ s, z i ∈ O i)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → z j ∉ O i)
    (hb : ∀ i ∈ s, ∀ w ∈ frontier (O i), 1 < ‖∏ j, (w - z j)‖) :
    s.card ≤ Nat.card (ClosedComponents z) := by
  classical
  have := comp_finite hn z
  have := Fintype.ofFinite (ClosedComponents z)
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (zcomp z) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
  intro i hi j hj hij
  by_contra hne
  have hcl : IsClopen (Subtype.val ⁻¹' (O i) : Set {w : ℂ // ‖∏ i : Fin n, (w - z i)‖ ≤ 1}) := by
    refine ⟨?_, (hO i hi).preimage continuous_subtype_val⟩
    have : (Subtype.val ⁻¹' (O i) : Set {w : ℂ // ‖∏ i : Fin n, (w - z i)‖ ≤ 1}) =
        Subtype.val ⁻¹' (closure (O i)) := by
      ext w
      refine ⟨fun h => subset_closure h, fun h => ?_⟩
      by_contra h2
      have h3 : w.1 ∈ frontier (O i) := by
        rw [(hO i hi).frontier_eq]; exact ⟨h, h2⟩
      have := hb i hi _ h3
      linarith [w.2]
    rw [this]
    exact isClosed_closure.preimage continuous_subtype_val
  have h1 := ConnectedComponents.coe_eq_coe'.mp hij.symm
  have h2 := hcl.connectedComponent_subset (x := ⟨z i, zero_mem z i⟩) (hz i hi) h1
  exact hd i hi j hj hne h2

/-- analytic completion of `|Σ e_i u^{k_i}|²` -/
noncomputable def PhiP {ι : Type} (s : Finset ι) (e : ι → ℝ) (k : ι → ℕ) : Polynomial ℂ :=
  ∑ i ∈ s, ∑ j ∈ s, Polynomial.C ((e i * e j : ℝ) : ℂ) * Polynomial.X ^ ((k i - k j) + (k j - k i))

lemma PhiP_eval {ι : Type} (s : Finset ι) (e : ι → ℝ) (k : ι → ℕ) (u : ℂ) :
    (PhiP s e k).eval u = ∑ i ∈ s, ∑ j ∈ s, ((e i * e j : ℝ) : ℂ) * u ^ ((k i - k j) + (k j - k i)) := by
  simp [PhiP, Polynomial.eval_finset_sum]

lemma re_pow_aux {u : ℂ} (hu : ‖u‖ = 1) (a b : ℕ) :
    (u ^ a * (starRingEnd ℂ) (u ^ b)).re = (u ^ ((a - b) + (b - a))).re := by
  have h1 : u * (starRingEnd ℂ) u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; simp
  rcases le_total b a with h | h
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
    have : u ^ (b + c) * (starRingEnd ℂ) (u ^ b) = u ^ c := by
      rw [map_pow, pow_add, mul_right_comm, ← mul_pow, h1]; simp
    rw [this]; congr 2; omega
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
    have : u ^ a * (starRingEnd ℂ) (u ^ (a + c)) = (starRingEnd ℂ) (u ^ c) := by
      rw [map_pow, map_pow, pow_add, ← mul_assoc, ← mul_pow, h1]; simp
    rw [this, Complex.conj_re]; congr 2; omega

lemma PhiP_re {ι : Type} (s : Finset ι) (e : ι → ℝ) (k : ι → ℕ) {u : ℂ} (hu : ‖u‖ = 1) :
    ((PhiP s e k).eval u).re = ‖∑ i ∈ s, (e i : ℂ) * u ^ k i‖ ^ 2 := by
  have h : ((‖∑ i ∈ s, (e i : ℂ) * u ^ k i‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, ((e i * e j : ℝ) : ℂ) * (u ^ k i * (starRingEnd ℂ) (u ^ k j)) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, Complex.conj_ofReal]; push_cast; ring
  have h2 := congrArg Complex.re h
  rw [Complex.ofReal_re] at h2
  rw [h2, PhiP_eval, Complex.re_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul, re_pow_aux hu]

lemma PhiP_conj {ι : Type} (s : Finset ι) (e : ι → ℝ) (k : ι → ℕ) (u : ℂ) :
    (PhiP s e k).eval ((starRingEnd ℂ) u) = (starRingEnd ℂ) ((PhiP s e k).eval u) := by
  simp only [PhiP_eval, map_sum, map_mul, Complex.conj_ofReal, map_pow]

lemma PhiP_zero {ι : Type} (s : Finset ι) (e : ι → ℝ) (k : ι → ℕ) :
    (PhiP s e k).eval 0 = ((∑ i ∈ s, ∑ j ∈ s, if k i = k j then e i * e j else 0 : ℝ) : ℂ) := by
  rw [PhiP_eval]
  push_cast
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : k i = k j
  · simp [h]
  · rw [if_neg h, zero_pow (by omega)]; simp

lemma PhiP_deg {ι : Type} (s : Finset ι) (e : ι → ℝ) (k : ι → ℕ) (D : ℕ) (hk : ∀ i ∈ s, k i ≤ D) :
    (PhiP s e k).natDegree ≤ D := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
  have := hk i hi
  have := hk j hj
  omega

lemma PhiP_bound {ι : Type} (s : Finset ι) (e : ι → ℝ) (k : ι → ℕ) (D : ℕ) (hk : ∀ i ∈ s, k i ≤ D)
    (he : ∀ i, |e i| ≤ 1) (B : ℝ) (u : ℂ) (hB : ∀ l ≤ D, ‖u‖ ^ l ≤ B) :
    ‖(PhiP s e k).eval u‖ ≤ (s.card : ℝ) ^ 2 * B ∧
    ‖(PhiP s e k).derivative.eval u‖ ≤ (s.card : ℝ) ^ 2 * (D * B) := by
  have hB0 : 0 ≤ B := le_trans (by positivity) (hB 0 (Nat.zero_le _))
  have hee : ∀ i j, ‖((e i * e j : ℝ) : ℂ)‖ ≤ 1 := fun i j => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    exact mul_le_one₀ (he i) (abs_nonneg _) (he j)
  constructor
  · rw [PhiP_eval]
    calc _ ≤ ∑ i ∈ s, ∑ j ∈ s, B := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
          rw [norm_mul, norm_pow]
          have h1 := hB ((k i - k j) + (k j - k i)) (by have := hk i hi; have := hk j hj; omega)
          calc _ ≤ 1 * B := mul_le_mul (hee i j) h1 (by positivity) zero_le_one
            _ = B := one_mul _
      _ = _ := by simp; ring
  · have : (PhiP s e k).derivative.eval u = ∑ i ∈ s, ∑ j ∈ s, ((e i * e j : ℝ) : ℂ) *
        ((((k i - k j) + (k j - k i) : ℕ) : ℂ) * u ^ ((k i - k j) + (k j - k i) - 1)) := by
      simp only [PhiP, Polynomial.derivative_sum, Polynomial.eval_finset_sum, Polynomial.derivative_C_mul,
        Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [this]
    calc _ ≤ ∑ i ∈ s, ∑ j ∈ s, (D * B) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
          have h0 : (k i - k j) + (k j - k i) ≤ D := by have := hk i hi; have := hk j hj; omega
          rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
          have h1 := hB ((k i - k j) + (k j - k i) - 1) (by omega)
          have h2 : (((k i - k j) + (k j - k i) : ℕ) : ℝ) ≤ D := by exact_mod_cast h0
          have h3 : (((k i - k j) + (k j - k i) : ℕ) : ℝ) * ‖u‖ ^ ((k i - k j) + (k j - k i) - 1) ≤ D * B :=
            mul_le_mul h2 h1 (by positivity) (by positivity)
          calc _ ≤ 1 * (D * B) := mul_le_mul (hee i j) h3 (by positivity) zero_le_one
            _ = _ := one_mul _
      _ = _ := by simp; ring

lemma count_lower (d : ℕ) : (d:ℝ) ^ 4 ≤ 2 * d * ∑ i ∈ Finset.range d ×ˢ Finset.range d,
    ∑ j ∈ Finset.range d ×ˢ Finset.range d,
      if (i.1 + i.2 = j.1 + j.2) then (1:ℝ) * 1 else 0 := by
  classical
  set s := Finset.range d ×ˢ Finset.range d
  have h1 : ∑ t ∈ Finset.range (2*d), ∑ i ∈ s, (if i.1 + i.2 = t then (1:ℝ) else 0) = (d:ℝ)^2 := by
    rw [Finset.sum_comm]
    have : ∀ i ∈ s, ∑ t ∈ Finset.range (2*d), (if i.1 + i.2 = t then (1:ℝ) else 0) = 1 := by
      intro i hi
      simp only [s, Finset.mem_product, Finset.mem_range] at hi
      rw [Finset.sum_ite_eq, if_pos (by simp; omega)]
    rw [Finset.sum_congr rfl this]
    simp [s]; ring
  have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.range (2*d))
    (f := fun t => ∑ i ∈ s, (if i.1 + i.2 = t then (1:ℝ) else 0))
  rw [h1] at h2
  have h3 : ∑ t ∈ Finset.range (2*d), (∑ i ∈ s, (if i.1 + i.2 = t then (1:ℝ) else 0))^2 =
      ∑ i ∈ s, ∑ j ∈ s, if (i.1 + i.2 = j.1 + j.2) then (1:ℝ) * 1 else 0 := by
    simp_rw [sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [s, Finset.mem_product, Finset.mem_range] at hi
    simp only [ite_mul, zero_mul, one_mul]
    rw [Finset.sum_ite_eq, if_pos (by simp; omega)]
    simp only [mul_one, eq_comm]
  rw [h3] at h2
  simp only [Finset.card_range] at h2
  push_cast at h2
  calc (d:ℝ)^4 = ((d:ℝ)^2)^2 := by ring
    _ ≤ _ := h2

lemma exists_psi (d : ℕ) (hd : 1 ≤ d) : ∃ ψ : Polynomial ℂ, ψ.natDegree ≤ 2 * d ∧ ψ.eval 0 = 0 ∧
    (∀ u, ψ.eval ((starRingEnd ℂ) u) = (starRingEnd ℂ) (ψ.eval u)) ∧
    (∀ u : ℂ, ‖u‖ ≤ 1 + 1 / d → ‖ψ.eval u‖ ≤ 55 * d ∧ ‖ψ.derivative.eval u‖ ≤ 108 * d ^ 2) ∧
    (∀ u : ℂ, ‖u‖ = 1 → 3 / d ≤ ‖u - 1‖ → (ψ.eval u).re ≤ -1) := by
  classical
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by linarith
  set P1 := PhiP (Finset.range d ×ˢ Finset.range d) (fun _ => (1:ℝ)) (fun i => i.1 + i.2) with hP1
  set P2 := PhiP (Finset.range (2*d)) (fun i => if i < d then (1:ℝ) else -1) (fun i => i) with hP2
  set S : ℝ := ∑ i ∈ Finset.range d ×ˢ Finset.range d,
    ∑ j ∈ Finset.range d ×ˢ Finset.range d,
      if (i.1 + i.2 = j.1 + j.2) then (1:ℝ) * 1 else 0 with hS
  have hSl : (d:ℝ)^3 ≤ 2 * S := by
    have := count_lower d
    rw [← hS] at this
    have h2 : (d:ℝ) * d^3 ≤ d * (2 * S) := by nlinarith
    exact le_of_mul_le_mul_left h2 hd0
  have h10 : P1.eval 0 = (S : ℂ) := by rw [hP1, PhiP_zero]
  have h20 : P2.eval 0 = ((2 * d : ℝ) : ℂ) := by
    rw [hP2, PhiP_zero]
    congr 1
    have : ∀ i ∈ Finset.range (2*d), (∑ j ∈ Finset.range (2*d), if i = j then
        (if i < d then (1:ℝ) else -1) * (if j < d then (1:ℝ) else -1) else 0) = 1 := by
      intro i hi
      rw [Finset.sum_ite_eq, if_pos hi]; split_ifs <;> norm_num
    rw [Finset.sum_congr rfl this]; simp
  set M : ℝ := 4 / d^2 * S - d with hM
  have hMd : (d:ℝ) ≤ M := by
    have : 2 * (d:ℝ) ≤ 4 / d^2 * S := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; nlinarith
    linarith
  have hM0 : 0 < M := by linarith
  set φ : Polynomial ℂ := Polynomial.C ((4 / d^2 : ℝ) : ℂ) * P1 - Polynomial.C ((1/2 : ℝ) : ℂ) * P2 with hφ
  have hev : ∀ u, φ.eval u = ((4 / d^2 : ℝ) : ℂ) * P1.eval u - ((1/2 : ℝ) : ℂ) * P2.eval u := by
    intro u; simp only [hφ, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
  have hφ0 : φ.eval 0 = (M : ℂ) := by
    rw [hev, h10, h20, hM]; push_cast; ring
  refine ⟨Polynomial.C ((M⁻¹ : ℝ) : ℂ) * φ - 1, ?_, ?_, ?_, ?_, ?_⟩
  · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_C_mul_le _ _).trans (PhiP_deg _ _ _ _ fun i hi => ?_)
      simp only [Finset.mem_product, Finset.mem_range] at hi; omega
    · refine (Polynomial.natDegree_C_mul_le _ _).trans (PhiP_deg _ _ _ _ fun i hi => ?_)
      simp only [Finset.mem_range] at hi; omega
  · simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one, hφ0]
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hM0.ne']; simp
  · intro u
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one, hev,
      map_sub, map_mul, Complex.conj_ofReal, map_one, hP1, hP2, PhiP_conj]
  · intro u hu
    have hpow : ∀ l ≤ 2*d, ‖u‖ ^ l ≤ 9 := by
      intro l hl
      have h1 : 1 + 1/(d:ℝ) ≤ Real.exp (1/d) := by linarith [Real.add_one_le_exp (1/(d:ℝ))]
      calc ‖u‖^l ≤ (1 + 1/(d:ℝ))^l := by gcongr
        _ ≤ (1 + 1/(d:ℝ))^(2*d) := pow_le_pow_right₀ (by simp) hl
        _ ≤ (Real.exp (1/d))^(2*d) := by gcongr
        _ = Real.exp 1 ^ 2 := by
            rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; field_simp
        _ ≤ 9 := by nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    have b1 := PhiP_bound (Finset.range d ×ˢ Finset.range d) (fun _ => (1:ℝ)) (fun i => i.1 + i.2) (2*d)
      (fun i hi => by simp only [Finset.mem_product, Finset.mem_range] at hi; omega) (by simp) 9 u hpow
    have b2 := PhiP_bound (Finset.range (2*d)) (fun i => if i < d then (1:ℝ) else -1) (fun i => i) (2*d)
      (fun i hi => by simp only [Finset.mem_range] at hi; omega) (by intro i; split_ifs <;> simp) 9 u hpow
    rw [← hP1] at b1
    rw [← hP2] at b2
    simp only [Finset.card_product, Finset.card_range] at b1 b2
    push_cast at b1 b2
    have n1 : ‖((4 / d^2 : ℝ) : ℂ)‖ = 4/d^2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have n2 : ‖((1/2 : ℝ) : ℂ)‖ = 1/2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have n3 : ‖((M⁻¹ : ℝ) : ℂ)‖ = M⁻¹ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hMi : M⁻¹ ≤ (d:ℝ)⁻¹ := inv_anti₀ hd0 hMd
    constructor
    · have h1 : ‖φ.eval u‖ ≤ 54 * d^2 := by
        rw [hev]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul, n1, n2]
        calc _ ≤ 4/(d:ℝ)^2 * ((d*d)^2*9) + 1/2 * ((2*d)^2*9) := by
              gcongr
              · exact b1.1
              · exact b2.1
          _ = _ := by field_simp; ring
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, n3, norm_one]
      calc _ ≤ (d:ℝ)⁻¹ * (54 * d^2) + 1 := by gcongr
        _ = 54 * d + 1 := by field_simp
        _ ≤ _ := by linarith
    · have h1 : ‖φ.derivative.eval u‖ ≤ 108 * d^3 := by
        have : φ.derivative.eval u = ((4 / d^2 : ℝ) : ℂ) * P1.derivative.eval u
            - ((1/2 : ℝ) : ℂ) * P2.derivative.eval u := by
          simp only [hφ, Polynomial.derivative_sub, Polynomial.derivative_C_mul, Polynomial.eval_sub,
            Polynomial.eval_mul, Polynomial.eval_C]
        rw [this]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul, n1, n2]
        calc _ ≤ 4/(d:ℝ)^2 * ((d*d)^2*(2*d*9)) + 1/2 * ((2*d)^2*(2*d*9)) := by
              gcongr
              · exact b1.2
              · exact b2.2
          _ = _ := by field_simp; ring
      simp only [Polynomial.derivative_sub, Polynomial.derivative_C_mul, Polynomial.derivative_one, sub_zero,
        Polynomial.eval_mul, Polynomial.eval_C]
      rw [norm_mul, n3]
      calc _ ≤ (d:ℝ)⁻¹ * (108 * d^3) := by gcongr
        _ = _ := by field_simp
  · intro u hu h3
    have r1 := PhiP_re (Finset.range d ×ˢ Finset.range d) (fun _ => (1:ℝ)) (fun i => i.1 + i.2) hu
    have r2 := PhiP_re (Finset.range (2*d)) (fun i => if i < d then (1:ℝ) else -1) (fun i => i) hu
    rw [← hP1] at r1
    rw [← hP2] at r2
    set D := ∑ i ∈ Finset.range d, u^i with hD
    have e1 : ∑ i ∈ Finset.range d ×ˢ Finset.range d, ((1:ℝ):ℂ) * u ^ (i.1 + i.2) = D * D := by
      rw [Finset.sum_product, hD, Finset.sum_mul_sum]; simp [pow_add]
    have e2 : ∑ i ∈ Finset.range (2*d), (((if i < d then (1:ℝ) else -1) : ℝ) : ℂ) * u ^ i = (1 - u) * (D * D) := by
      have g1 : (1 - u) * D = 1 - u^d := by rw [hD, mul_comm]; exact geom_sum_mul_neg u d
      rw [← mul_assoc, g1, two_mul, Finset.sum_range_add]
      have a1 : ∑ i ∈ Finset.range d, (((if i < d then (1:ℝ) else -1) : ℝ) : ℂ) * u ^ i = D := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [if_pos (Finset.mem_range.mp hi)]; simp
      have a2 : ∑ i ∈ Finset.range d, (((if d + i < d then (1:ℝ) else -1) : ℝ) : ℂ) * u ^ (d + i) = - (u^d * D) := by
        rw [hD, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [if_neg (by omega), pow_add]; simp
      rw [a1, a2]; ring
    rw [e1] at r1
    rw [e2, norm_mul, mul_pow] at r2
    have hneg : (φ.eval u).re ≤ 0 := by
      rw [hev, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, r1, r2]
      have h4 : 9 / (d:ℝ)^2 ≤ ‖1 - u‖^2 := by
        rw [norm_sub_rev]
        calc 9/(d:ℝ)^2 = (3/d)^2 := by ring
          _ ≤ _ := by gcongr
      have h5 : 4 / (d:ℝ)^2 ≤ 1/2 * ‖1-u‖^2 := by
        have : 8 / (d:ℝ)^2 ≤ 9 / (d:ℝ)^2 := by gcongr; norm_num
        have : 4 / (d:ℝ)^2 = 1/2 * (8/(d:ℝ)^2) := by ring
        linarith
      nlinarith [mul_le_mul_of_nonneg_right h5 (sq_nonneg ‖D * D‖)]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one,
      Complex.sub_re, Complex.re_ofReal_mul, Complex.one_re]
    have : M⁻¹ * (φ.eval u).re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
    linarith

lemma geom_facts (d : ℕ) (hd : 3 ≤ d) (u : ℂ) :
    let s : Polynomial ℂ := ∑ k ∈ Finset.range d, Polynomial.C (((1 - 2/d : ℝ) : ℂ) ^ k) * Polynomial.X ^ k
    (‖u‖ ≤ 1 + 1/d → s.eval u ≠ 0 ∧ ‖s.derivative.eval u‖ ≤ 3 * d * ‖s.eval u‖) ∧
    (‖u‖ = 1 → 3/d ≤ ‖u - 1‖ → 1/4 ≤ ‖s.eval u‖ * ‖u - 1‖) := by
  intro s
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by linarith
  set r : ℝ := 1 - 2/d with hr
  have hinv : 1/(d:ℝ) ≤ 1/3 := by gcongr
  have hinv0 : 0 < 1/(d:ℝ) := by positivity
  have hr2 : r = 1 - 2 * (1/d) := by rw [hr]; ring
  have hr0 : 0 < r := by rw [hr2]; linarith
  have hid : s * (1 - Polynomial.C (r:ℂ) * Polynomial.X) = 1 - (Polynomial.C (r:ℂ) * Polynomial.X)^d := by
    have : s = ∑ k ∈ Finset.range d, (Polynomial.C (r:ℂ) * Polynomial.X)^k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow, ← Polynomial.C_pow]
    rw [this]; exact geom_sum_mul_neg _ d
  have hidu : ∀ u : ℂ, s.eval u * (1 - r * u) = 1 - (r * u)^d := by
    intro u
    have := congrArg (Polynomial.eval u) hid
    simpa using this
  have hidd : s.derivative.eval u * (1 - r * u) = s.eval u * r - d * (r * u)^(d-1) * r := by
    have := congrArg (fun p => Polynomial.eval u (Polynomial.derivative p)) hid
    simp [Polynomial.derivative_pow] at this
    linear_combination this
  have hbase : ‖u‖ ≤ 1 + 1/d → ‖(r:ℂ) * u‖ ≤ 1 - 1/d := by
    intro hu
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    calc r * ‖u‖ ≤ r * (1 + 1/d) := by gcongr
      _ ≤ _ := by rw [hr2]; nlinarith
  have hhalf : ‖u‖ ≤ 1 + 1/d → 1/2 ≤ ‖s.eval u‖ * ‖1 - r * u‖ := by
    intro hu
    have h1 := hbase hu
    have h2 : ‖((r:ℂ) * u)^d‖ ≤ 1/2 := by
      rw [norm_pow]
      calc _ ≤ (1 - 1/(d:ℝ))^d := by gcongr
        _ ≤ (Real.exp (-(1/d)))^d := by
            gcongr
            · linarith
            · linarith [Real.add_one_le_exp (-(1/(d:ℝ)))]
        _ = Real.exp (-1) := by rw [← Real.exp_nat_mul]; congr 1; field_simp
        _ ≤ 1/2 := by
            rw [Real.exp_neg, one_div]
            apply inv_anti₀ (by norm_num)
            linarith [Real.add_one_le_exp (1:ℝ)]
    rw [← norm_mul, hidu]
    have := norm_sub_norm_le (1:ℂ) (((r:ℂ) * u)^d)
    rw [norm_one] at this
    linarith
  constructor
  · intro hu
    have h1 := hhalf hu
    have h2 := hbase hu
    have h3 : 1/(d:ℝ) ≤ ‖1 - r * u‖ := by
      have := norm_sub_norm_le (1:ℂ) ((r:ℂ) * u)
      rw [norm_one] at this
      linarith
    have hs0 : s.eval u ≠ 0 := by
      intro h; rw [h] at h1; norm_num at h1
    refine ⟨hs0, ?_⟩
    have h4 : ‖s.derivative.eval u‖ * ‖1 - r * u‖ ≤ ‖s.eval u‖ + d := by
      rw [← norm_mul, hidd]
      refine (norm_sub_le _ _).trans ?_
      have hr1 : ‖(r:ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg hr0.le, hr2]; linarith
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
      have h5 : ‖(r:ℂ) * u‖^(d-1) ≤ 1 := pow_le_one₀ (norm_nonneg _) (by linarith)
      have h6 : ‖s.eval u‖ * ‖(r:ℂ)‖ ≤ ‖s.eval u‖ := mul_le_of_le_one_right (norm_nonneg _) hr1
      have h7 : (d:ℝ) * ‖(r:ℂ) * u‖^(d-1) * ‖(r:ℂ)‖ ≤ d :=
        (mul_le_of_le_one_right (by positivity) hr1).trans (mul_le_of_le_one_right hd0.le h5)
      linarith
    have h8 : 0 < ‖1 - r * u‖ := lt_of_lt_of_le hinv0 h3
    have h9 : ‖s.eval u‖ ≤ d * ‖s.eval u‖ * ‖1 - r * u‖ := by
      have : 1 ≤ d * ‖1 - r * u‖ := by
        rw [div_le_iff₀ hd0] at h3; linarith
      nlinarith [norm_nonneg (s.eval u)]
    refine le_of_mul_le_mul_right ?_ h8
    nlinarith
  · intro hu h3
    have h1 := hhalf (by rw [hu]; linarith)
    have h2 : ‖1 - r * u‖ ≤ 2 * ‖u - 1‖ := by
      have : 1 - (r:ℂ) * u = (1 - u) + ((1 - r : ℝ) : ℂ) * u := by push_cast; ring
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, hu, Complex.norm_real, Real.norm_of_nonneg (by rw [hr2]; linarith), norm_sub_rev, hr2]
      have : 3/(d:ℝ) = 3 * (1/d) := by ring
      linarith
    nlinarith [norm_nonneg (s.eval u)]

lemma exists_g (d m : ℕ) (hd : 3 ≤ d) (hm : 10^8 * d^2 ≤ m) : ∃ g : Polynomial ℂ, g.natDegree < m ∧
    g.eval 0 = 1 ∧ (∀ u, g.eval ((starRingEnd ℂ) u) = (starRingEnd ℂ) (g.eval u)) ∧
    (∀ u : ℂ, ‖u‖ ≤ 1 + 1/d → g.eval u ≠ 0 ∧ ‖g.derivative.eval u‖ ≤ m/16 * ‖g.eval u‖) ∧
    (∀ u : ℂ, ‖u‖ = 1 → 3/d ≤ ‖u - 1‖ → 3000 ≤ ‖g.eval u‖ * ‖u - 1‖) := by
  obtain ⟨ψ, p1, p2, p3, p4, p5⟩ := exists_psi d (by omega)
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by linarith
  set s : Polynomial ℂ := ∑ k ∈ Finset.range d, Polynomial.C (((1 - 2/d : ℝ) : ℂ) ^ k) * Polynomial.X ^ k with hs
  have hsf := geom_facts d hd
  simp only [← hs] at hsf
  set ε : ℝ := 1/(110 * d) with hε
  have hε0 : 0 < ε := by positivity
  set N : ℕ := 1320000 * d with hN
  set f : Polynomial ℂ := 1 - Polynomial.C (ε : ℂ) * ψ with hf
  have hfe : ∀ u, f.eval u = 1 - ε * ψ.eval u := by intro u; simp [hf]
  have hfde : ∀ u, f.derivative.eval u = - (ε * ψ.derivative.eval u) := by intro u; simp [hf]
  have hεn : ‖(ε:ℂ)‖ = ε := by rw [Complex.norm_real, Real.norm_of_nonneg hε0.le]
  refine ⟨f ^ N * s, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : f.natDegree ≤ 2 * d := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans p1
    have h2 : s.natDegree ≤ d := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
      refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Finset.mem_range.mp hi).le
    have h3 : (f^N * s).natDegree ≤ N * (2*d) + d := by
      refine Polynomial.natDegree_mul_le.trans (add_le_add ?_ h2)
      exact Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ h1)
    refine lt_of_le_of_lt h3 (lt_of_lt_of_le ?_ hm)
    rw [hN]; nlinarith
  · have : s.eval 0 = 1 := by
      rw [hs, Polynomial.eval_finset_sum, Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    simp [hfe, p2, this]
  · intro u
    have : s.eval ((starRingEnd ℂ) u) = (starRingEnd ℂ) (s.eval u) := by
      simp only [hs, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, map_sum, map_mul, map_pow, Complex.conj_ofReal]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, hfe, this, p3, map_mul, map_pow, map_sub, map_one,
      Complex.conj_ofReal]
  · intro u hu
    obtain ⟨q1, q2⟩ := p4 u hu
    obtain ⟨t1, t2⟩ := (hsf u).1 hu
    have h1 : 1/2 ≤ ‖f.eval u‖ := by
      have h2 : ‖(ε:ℂ) * ψ.eval u‖ ≤ 1/2 := by
        rw [norm_mul, hεn]
        calc _ ≤ ε * (55 * d) := by gcongr
          _ = _ := by rw [hε]; field_simp; norm_num
      have := norm_sub_norm_le (1:ℂ) ((ε:ℂ) * ψ.eval u)
      rw [norm_one] at this
      rw [hfe]; linarith
    have hf0 : f.eval u ≠ 0 := by intro h; rw [h] at h1; norm_num at h1
    have h3 : ‖f.derivative.eval u‖ ≤ 2 * d * ‖f.eval u‖ := by
      rw [hfde, norm_neg, norm_mul, hεn]
      calc _ ≤ ε * (108 * d^2) := by gcongr
        _ ≤ d := by rw [hε, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
        _ ≤ _ := by nlinarith
    refine ⟨by simp [hf0, t1], ?_⟩
    have hN1 : N = (N - 1) + 1 := by omega
    have h4 : (f^N * s).derivative.eval u = f.eval u ^ (N-1) * (N * f.derivative.eval u * s.eval u
        + f.eval u * s.derivative.eval u) := by
      simp only [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_C]
      have : f.eval u ^ N = f.eval u ^ (N-1) * f.eval u := by rw [← pow_succ, ← hN1]
      rw [this]; ring
    have h5 : (f^N * s).eval u = f.eval u ^ (N-1) * (f.eval u * s.eval u) := by
      rw [Polynomial.eval_mul, Polynomial.eval_pow]
      have : f.eval u ^ N = f.eval u ^ (N-1) * f.eval u := by rw [← pow_succ, ← hN1]
      rw [this]; ring
    have hmr : (10:ℝ)^8 * d^2 ≤ m := by exact_mod_cast hm
    have hNr : (N:ℝ) = 1320000 * d := by rw [hN]; push_cast; ring
    rw [h4, h5, norm_mul, norm_mul (f.eval u ^ (N-1)), mul_left_comm]
    gcongr
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_natCast, hNr]
    calc _ ≤ 1320000 * d * (2 * d * ‖f.eval u‖) * ‖s.eval u‖ + ‖f.eval u‖ * (3 * d * ‖s.eval u‖) := by gcongr
      _ = (2640000 * d^2 + 3 * d) * (‖f.eval u‖ * ‖s.eval u‖) := by ring
      _ ≤ _ := by gcongr; nlinarith
  · intro u hu h3
    have h1 := (hsf u).2 hu h3
    have h2 := p5 u hu h3
    have h4 : 1 + ε ≤ ‖f.eval u‖ := by
      refine le_trans ?_ (Complex.re_le_norm _)
      rw [hfe, Complex.sub_re, Complex.re_ofReal_mul, Complex.one_re]
      nlinarith
    have h5 : 12000 ≤ ‖f.eval u‖^N := by
      calc (12000:ℝ) ≤ 1 + N * ε := by
            rw [hN, hε]; push_cast
            have : 1320000 * (d:ℝ) * (1/(110*d)) = 12000 := by field_simp; norm_num
            rw [this]; norm_num
        _ ≤ (1 + ε)^N := one_add_mul_le_pow (by linarith) N
        _ ≤ _ := by gcongr
    rw [Polynomial.eval_mul, Polynomial.eval_pow, norm_mul, norm_pow, mul_assoc]
    nlinarith

lemma gron {H H' : ℂ → ℂ} {v : ℂ} {δ W : ℝ} (hδ : 0 < δ) (hW : 0 < W)
    (hH : ∀ w ∈ Metric.closedBall v δ, HasDerivAt H (H' w) w ∧ ‖H' w‖ ≤ W * ‖H w‖)
    {u : ℂ} (hu : u ∈ Metric.closedBall v δ) : ‖H u - H v‖ ≤ ‖H v‖ * (Real.exp (W * δ) - 1) := by
  have hmem : ∀ t ∈ Set.Icc (0:ℝ) 1, v + (t:ℂ) * (u - v) ∈ Metric.closedBall v δ := by
    intro t ht
    rw [Metric.mem_closedBall, dist_eq_norm] at hu ⊢
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    nlinarith [norm_nonneg (u - v), ht.1, ht.2]
  have hd : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt (fun t : ℝ => H (v + (t:ℂ) * (u - v)) - H v)
      (H' (v + (t:ℂ) * (u - v)) * (u - v)) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℂ => v + t * (u - v)) (u - v) (t:ℂ) := by
      simpa using ((hasDerivAt_id (t:ℂ)).mul_const (u - v)).const_add v
    have h2 := (hH _ (hmem t ht)).1
    exact ((h2.comp (t:ℂ) h1).comp_ofReal).sub_const _
  have hK : 0 < W * δ := by positivity
  have := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun t : ℝ => H (v + (t:ℂ) * (u - v)) - H v)
    (f' := fun t : ℝ => H' (v + (t:ℂ) * (u - v)) * (u - v)) (δ := 0) (K := W * δ) (ε := W * δ * ‖H v‖)
    (a := 0) (b := 1) (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) (by simp) (by
      intro t ht
      have h1 := (hH _ (hmem t ⟨ht.1, ht.2.le⟩)).2
      rw [norm_mul]
      have h2 : ‖u - v‖ ≤ δ := by rwa [Metric.mem_closedBall, dist_eq_norm] at hu
      have h3 := norm_sub_norm_le (H (v + (t:ℂ) * (u - v))) (H v)
      calc _ ≤ (W * ‖H (v + (t:ℂ) * (u - v))‖) * δ := by gcongr
        _ = W * δ * ‖H (v + (t:ℂ) * (u - v))‖ := by ring
        _ ≤ W * δ * (‖H (v + (t:ℂ) * (u - v)) - H v‖ + ‖H v‖) := by gcongr; linarith
        _ = _ := by ring) 1 (by simp)
  rw [gronwallBound_of_K_ne_0 hK.ne'] at this
  have e : v + ((1:ℝ):ℂ) * (u - v) = u := by push_cast; ring
  simp only [e] at this
  calc _ ≤ _ := this
    _ = _ := by field_simp; ring_nf

lemma local_B (d m : ℕ) (hd : 3 ≤ d) (hm : 10^8 * d^2 ≤ m) (g : Polynomial ℂ)
    (h4 : ∀ u : ℂ, ‖u‖ ≤ 1 + 1/d → g.eval u ≠ 0 ∧ ‖g.derivative.eval u‖ ≤ m/16 * ‖g.eval u‖)
    (v : ℂ) (hv : ‖v‖ = 1) (hR : g.eval v + v^m * g.eval v⁻¹ = 0) (u : ℂ) (hu : ‖u - v‖ ≤ 1/(16*m)) :
    ‖g.eval u‖ * (m/2 * ‖u - v‖) ≤ ‖g.eval u + u^m * g.eval u⁻¹‖ ∧ 9/10 * ‖g.eval v‖ ≤ ‖g.eval u‖ := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by linarith
  have hmr : (10:ℝ)^8 * d^2 ≤ m := by exact_mod_cast hm
  have hmd : (d:ℝ) ≤ m := by nlinarith
  have hm0 : (0:ℝ) < m := by linarith
  set δ : ℝ := 1/(16*m) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδm : m * δ = 1/16 := by rw [hδ]; field_simp
  have hδd : 16 * δ ≤ 1/d := by
    have : 16 * δ = 1/m := by rw [hδ]; field_simp
    rw [this]; gcongr
  have hδ1 : δ ≤ 1/16 := by nlinarith
  have hball : ∀ w ∈ Metric.closedBall v δ, w ≠ 0 ∧ ‖w‖ ≤ 1 + 1/d ∧ ‖w⁻¹‖ ≤ 1 + 1/d ∧ ‖w‖ ≤ 17/16 ∧
      ‖w⁻¹‖ ≤ 16/15 ∧ ‖w - v‖ ≤ δ := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    have a1 : ‖w‖ ≤ 1 + δ := by
      have := norm_sub_norm_le w v; linarith
    have a2 : 1 - δ ≤ ‖w‖ := by
      have := norm_sub_norm_le v w; rw [norm_sub_rev] at this; linarith
    have a3 : 0 < ‖w‖ := by linarith
    have a4 : ‖w⁻¹‖ ≤ 1 + 2*δ := by
      rw [norm_inv, inv_le_iff_one_le_mul₀ a3]; nlinarith
    refine ⟨norm_pos_iff.mp a3, by linarith, by linarith, by linarith, ?_, hw⟩
    rw [norm_inv, inv_le_iff_one_le_mul₀ a3]; nlinarith
  have hvb : v ∈ Metric.closedBall v δ := Metric.mem_closedBall_self hδ0.le
  have hub : u ∈ Metric.closedBall v δ := by rwa [Metric.mem_closedBall, dist_eq_norm]
  have hgu : ‖g.eval u - g.eval v‖ ≤ ‖g.eval v‖ * (Real.exp (m/16 * δ) - 1) :=
    gron (H := fun w => g.eval w) (H' := fun w => g.derivative.eval w) hδ0 (by positivity)
      (fun w hw => ⟨g.hasDerivAt w, (h4 w (hball w hw).2.1).2⟩) hub
  have hexp : ∀ x : ℝ, x < 1 → Real.exp x ≤ 1/(1-x) := by
    intro x hx
    rw [le_div_iff₀ (by linarith)]
    have h1 := Real.add_one_le_exp (-x)
    have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos x]
  have hgu2 : 9/10 * ‖g.eval v‖ ≤ ‖g.eval u‖ := by
    have h1 : Real.exp (m/16 * δ) - 1 ≤ 1/10 := by
      have : (m:ℝ)/16 * δ = 1/256 := by linear_combination hδm/16
      rw [this]; have := hexp (1/256) (by norm_num); norm_num at this ⊢; linarith
    have h2 := norm_sub_norm_le (g.eval v) (g.eval u)
    rw [norm_sub_rev] at h2
    nlinarith [norm_nonneg (g.eval v)]
  refine ⟨?_, hgu2⟩
  set B : ℂ → ℂ := fun w => w^m * g.eval w⁻¹ / g.eval w with hB
  set lam : ℂ → ℂ := fun w => w⁻¹ * (g.derivative.eval w⁻¹ / g.eval w⁻¹) + w * (g.derivative.eval w / g.eval w) with hlam
  have hBd : ∀ w ∈ Metric.closedBall v δ, HasDerivAt B (B w * (m - lam w) * w⁻¹) w := by
    intro w hw
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hball w hw
    have g1 := (h4 w b2).1
    have g2 := (h4 _ b3).1
    have c1 : HasDerivAt (fun w : ℂ => g.eval w⁻¹) (g.derivative.eval w⁻¹ * (-(w^2)⁻¹)) w :=
      (g.hasDerivAt w⁻¹).comp w (hasDerivAt_inv b1)
    have c2 := ((hasDerivAt_pow m w).mul c1).div (g.hasDerivAt w) g1
    refine c2.congr_deriv ?_
    have hm1 : m = (m-1) + 1 := by
      have : 0 < m := by exact_mod_cast hm0
      omega
    have hp : w^m = w^(m-1) * w := by rw [← pow_succ, ← hm1]
    simp only [hB, hlam, Pi.mul_apply, hp]
    generalize g.eval w⁻¹ = G2 at *
    generalize g.derivative.eval w⁻¹ = G3 at *
    generalize g.derivative.eval w = G4 at *
    generalize g.eval w = G5 at *
    field_simp
    ring
  have hlamb : ∀ w ∈ Metric.closedBall v δ, ‖lam w‖ ≤ m/7 := by
    intro w hw
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hball w hw
    have g1 := h4 w b2
    have g2 := h4 _ b3
    have k1 : ‖g.derivative.eval w / g.eval w‖ ≤ m/16 := by
      rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr g1.1)]; exact g1.2
    have k2 : ‖g.derivative.eval w⁻¹ / g.eval w⁻¹‖ ≤ m/16 := by
      rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr g2.1)]; exact g2.2
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    calc _ ≤ 16/15 * ((m:ℝ)/16) + 17/16 * ((m:ℝ)/16) := by gcongr
      _ ≤ _ := by linarith
  have hBv : B v = -1 := by
    have g1 := (h4 v (hball v hvb).2.1).1
    simp only [hB]
    rw [div_eq_iff g1]; linear_combination hR
  have hB1 : ∀ w ∈ Metric.closedBall v δ, ‖B w + 1‖ ≤ 1/7 := by
    intro w hw
    have := gron (H := B) (H' := fun w => B w * (m - lam w) * w⁻¹) hδ0 (W := 2*m) (by positivity)
      (fun w hw => ⟨hBd w hw, by
        have l1 := hlamb w hw
        have l2 := (hball w hw).2.2.2.2.1
        have l3 : ‖(m:ℂ) - lam w‖ ≤ m + m/7 := by
          refine (norm_sub_le _ _).trans ?_
          rw [Complex.norm_natCast]; linarith
        rw [norm_mul, norm_mul]
        calc _ ≤ ‖B w‖ * (m + m/7) * (16/15) := by gcongr
          _ ≤ _ := by nlinarith [norm_nonneg (B w), mul_nonneg (norm_nonneg (B w)) hm0.le]⟩) hw
    rw [hBv, sub_neg_eq_add, norm_neg, norm_one, one_mul] at this
    have e : 2 * (m:ℝ) * δ = 1/8 := by linear_combination 2*hδm
    rw [e] at this
    have h8 := hexp (1/8) (by norm_num)
    norm_num at h8 this ⊢; linarith
  have hJ := (convex_closedBall v δ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun w => B w + m * v⁻¹ * w) (f' := fun w => B w * (m - lam w) * w⁻¹ + m * v⁻¹) (C := m/2)
    (fun w hw => ((hBd w hw).add (by simpa using (hasDerivAt_id w).const_mul ((m:ℂ) * v⁻¹))).hasDerivWithinAt)
    (by
      intro w hw
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hball w hw
      have hv0 : v ≠ 0 := (hball v hvb).1
      have e : B w * (m - lam w) * w⁻¹ + m * v⁻¹ = m * (B w + 1) * w⁻¹ + m * (w - v) * (v⁻¹ * w⁻¹)
          - B w * lam w * w⁻¹ := by field_simp; ring
      have hBn : ‖B w‖ ≤ 8/7 := by
        have := norm_sub_norm_le (B w) (-1); rw [sub_neg_eq_add, norm_neg, norm_one] at this
        linarith [hB1 w hw]
      have l1 := hlamb w hw
      have l4 := hB1 w hw
      rw [e]
      refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
      simp only [norm_mul, Complex.norm_natCast]
      have hvi : ‖v⁻¹‖ = 1 := by rw [norm_inv, hv, inv_one]
      rw [hvi]
      calc _ ≤ m * (1/7) * (16/15) + m * δ * (1 * (16/15)) + 8/7 * (m/7) * (16/15) := by gcongr
        _ ≤ _ := by rw [hδm]; nlinarith)
    hvb hub
  have hfin : (m:ℝ)/2 * ‖u - v‖ ≤ ‖B u + 1‖ := by
    have e : (m:ℂ) * v⁻¹ * (u - v) = (B u + m * v⁻¹ * u - (B v + m * v⁻¹ * v)) - (B u + 1) := by
      rw [hBv]; ring
    have h1 := norm_sub_le (B u + m * v⁻¹ * u - (B v + m * v⁻¹ * v)) (B u + 1)
    rw [← e, norm_mul, norm_mul, Complex.norm_natCast, norm_inv, hv] at h1
    linarith
  have hgn := (h4 u (hball u hub).2.1).1
  have e : g.eval u + u^m * g.eval u⁻¹ = g.eval u * (B u + 1) := by
    simp only [hB]; field_simp; ring
  rw [e, norm_mul]
  gcongr

lemma exists_V (d m : ℕ) (hd : 3 ≤ d) (hm : 10^8 * d^2 ≤ m) : ∃ V : Finset ℂ, V.card = m ∧
    (∀ v ∈ V, ‖v‖ = 1) ∧ (1 ∉ V) ∧ (∀ v ∈ V, ∀ v' ∈ V, v ≠ v' → 1/(16*m) < ‖v' - v‖) ∧
    (∀ v ∈ V, 3/d ≤ ‖v - 1‖ → ∀ u, ‖u - v‖ = 1/(16*m) → 40 < ‖∏ x ∈ V, (u - x)‖ * ‖u - 1‖) := by
  classical
  obtain ⟨g, h1, h2, h3, h4, h5⟩ := exists_g d m hd hm
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by linarith
  have hinv0 : 0 < 1/(d:ℝ) := by positivity
  have hmr : (10:ℝ)^8 * d^2 ≤ m := by exact_mod_cast hm
  have hmd : (d:ℝ) ≤ m := by nlinarith
  have hm0 : (0:ℝ) < m := by linarith
  have hmn : 0 < m := by exact_mod_cast hm0
  have hrefl : ∀ N, g.natDegree ≤ N → ∀ u : ℂ, u ≠ 0 → (g.reflect N).eval u = u^N * g.eval u⁻¹ := by
    intro N hN u hu
    letI : Invertible (u⁻¹) := invertibleOfNonzero (inv_ne_zero hu)
    have := Polynomial.eval₂_reflect_mul_pow (RingHom.id ℂ) (u⁻¹) N g hN
    rw [invOf_eq_inv, inv_inv] at this
    simp only [Polynomial.eval₂_id] at this
    rw [← this, inv_pow]
    field_simp
  set R : Polynomial ℂ := g + g.reflect m with hRdef
  have hRe : ∀ u : ℂ, u ≠ 0 → R.eval u = g.eval u + u^m * g.eval u⁻¹ := by
    intro u hu; rw [hRdef, Polynomial.eval_add, hrefl m h1.le u hu]
  have hR0 : R.eval 0 = 1 := by
    rw [hRdef, Polynomial.eval_add, h2, ← Polynomial.coeff_zero_eq_eval_zero (g.reflect m),
      Polynomial.coeff_reflect, Polynomial.revAt_le (Nat.zero_le _), Nat.sub_zero,
      Polynomial.coeff_eq_zero_of_natDegree_lt h1, add_zero]
  have hRdeg : R.natDegree ≤ m := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [hRdef, Polynomial.coeff_add, Polynomial.coeff_eq_zero_of_natDegree_lt (h1.trans hk),
      Polynomial.coeff_reflect, Polynomial.revAt_eq_self_of_lt hk,
      Polynomial.coeff_eq_zero_of_natDegree_lt (h1.trans hk), add_zero]
  have hRc : R.coeff m = 1 := by
    rw [hRdef, Polynomial.coeff_add, Polynomial.coeff_eq_zero_of_natDegree_lt h1,
      Polynomial.coeff_reflect, Polynomial.revAt_le le_rfl, Nat.sub_self,
      Polynomial.coeff_zero_eq_eval_zero, h2, zero_add]
  have hRm : R.Monic := Polynomial.monic_of_natDegree_le_of_coeff_eq_one m hRdeg hRc
  have hRd : R.natDegree = m := le_antisymm hRdeg
    (Polynomial.le_natDegree_of_ne_zero (by rw [hRc]; exact one_ne_zero))
  have hlt : ∀ u : ℂ, ‖u‖ < 1 → R.eval u ≠ 0 := by
    intro u hu h0
    have hu0 : u ≠ 0 := by intro h; rw [h, hR0] at h0; exact one_ne_zero h0
    have hN : g.natDegree ≤ m - 1 := by omega
    have hdc : DiffContOnCl ℂ (fun w => (g.reflect (m-1)).eval w / g.eval w) (Metric.ball 0 1) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ one_ne_zero]
      intro w hw
      have : ‖w‖ ≤ 1 := by simpa using hw
      exact ((g.reflect (m-1)).differentiable w).div (g.differentiable w) (h4 w (by linarith)).1
        |>.differentiableWithinAt
    have hb := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdc (C := 1) (by
      intro w hw
      rw [frontier_ball _ one_ne_zero] at hw
      have hw1 : ‖w‖ = 1 := by simpa using hw
      have hw0 : w ≠ 0 := by intro h; simp [h] at hw1
      have hwi : w⁻¹ = (starRingEnd ℂ) w := Complex.inv_eq_conj hw1
      rw [norm_div, hrefl _ hN w hw0, norm_mul, norm_pow, hw1, one_pow, one_mul, hwi, h3, Complex.norm_conj]
      exact div_self_le_one _) (z := u) (subset_closure (by simpa using hu))
    have hgn := (h4 u (by linarith)).1
    rw [norm_div, div_le_one (norm_pos_iff.mpr hgn), hrefl _ hN u hu0] at hb
    rw [hRe u hu0] at h0
    have hp : u^m = u * u^(m-1) := by rw [← pow_succ']; congr 1; omega
    have e : g.eval u = - (u * (u^(m-1) * g.eval u⁻¹)) := by
      rw [hp] at h0; linear_combination h0
    have e2 := congrArg norm e
    rw [norm_neg, norm_mul] at e2
    have := norm_pos_iff.mpr hgn
    nlinarith [norm_nonneg u]
  have hunit : ∀ u : ℂ, R.eval u = 0 → ‖u‖ = 1 := by
    intro u h0
    rcases lt_trichotomy ‖u‖ 1 with h | h | h
    · exact absurd h0 (hlt u h)
    · exact h
    · exfalso
      have hu0 : u ≠ 0 := by intro h'; simp [h'] at h; linarith
      refine hlt u⁻¹ (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h) ?_
      rw [hRe u hu0] at h0
      rw [hRe _ (inv_ne_zero hu0), inv_inv, inv_pow]
      have : u^m ≠ 0 := pow_ne_zero _ hu0
      have e : g.eval u⁻¹ + (u^m)⁻¹ * g.eval u = (u^m)⁻¹ * (g.eval u + u^m * g.eval u⁻¹) := by
        generalize g.eval u⁻¹ = G
        field_simp
        ring
      rw [e, h0, mul_zero]
  have hloc : ∀ v : ℂ, R.eval v = 0 → ∀ u : ℂ, ‖u - v‖ ≤ 1/(16*m) →
      ‖g.eval u‖ * (m/2 * ‖u - v‖) ≤ ‖R.eval u‖ ∧ 9/10 * ‖g.eval v‖ ≤ ‖g.eval u‖ := by
    intro v hv u hu
    have hv1 := hunit v hv
    have hv0 : v ≠ 0 := by intro h; simp [h] at hv1
    have hu0 : u ≠ 0 := by
      intro h
      rw [h, zero_sub, norm_neg, hv1, le_div_iff₀ (by positivity)] at hu
      nlinarith
    rw [hRe u hu0]
    exact local_B d m hd hm g h4 v hv1 (by rw [← hRe v hv0]; exact hv) u hu
  have hgv : ∀ v : ℂ, R.eval v = 0 → 0 < ‖g.eval v‖ := fun v hv =>
    norm_pos_iff.mpr (h4 v (by rw [hunit v hv]; linarith)).1
  have hnodup : R.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro v
    rw [Polynomial.count_roots]
    by_contra hcon
    push Not at hcon
    obtain ⟨q2, q1⟩ := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hRm.ne_zero).mp hcon
    have q2' : R.derivative.eval v = 0 := q1
    have q1' : R.eval v = 0 := q2
    have hder := R.hasDerivAt v
    rw [q2', hasDerivAt_iff_isLittleO] at hder
    have hpos := hgv v q1'
    have hev := hder.def (c := 9/10 * ‖g.eval v‖ * (m/4)) (by positivity)
    obtain ⟨ε, hε, hev⟩ := Metric.eventually_nhds_iff.mp hev
    set t : ℝ := min (ε/2) (1/(16*m)) with ht
    have ht0 : 0 < t := lt_min (by linarith) (by positivity)
    have htn : ‖(v + (t:ℂ)) - v‖ = t := by
      rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    have a1 := @hev (v + t) (by rw [dist_eq_norm, htn]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
    rw [q1', smul_zero, sub_zero, sub_zero, htn] at a1
    obtain ⟨a2, a3⟩ := hloc v q1' (v + t) (by rw [htn]; exact min_le_right _ _)
    rw [htn] at a2
    have a4 : 9/10 * ‖g.eval v‖ * (m/2 * t) ≤ ‖g.eval (v + t)‖ * (m/2 * t) := by gcongr
    have a5 : 0 < 9/10 * ‖g.eval v‖ * (m * t) := by positivity
    nlinarith
  have hroot : ∀ v, v ∈ R.roots.toFinset ↔ R.eval v = 0 := by
    intro v; rw [Multiset.mem_toFinset, Polynomial.mem_roots hRm.ne_zero, Polynomial.IsRoot.def]
  have hprod : ∀ u, R.eval u = ∏ x ∈ R.roots.toFinset, (u - x) := by
    intro u
    rw [(IsAlgClosed.splits R).eval_eq_prod_roots_of_monic hRm, Finset.prod, Multiset.toFinset_val,
      hnodup.dedup]
  refine ⟨R.roots.toFinset, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Multiset.toFinset_card_of_nodup hnodup, IsAlgClosed.card_roots_eq_natDegree, hRd]
  · intro v hv; exact hunit v ((hroot v).mp hv)
  · rw [hroot, hRe 1 one_ne_zero]
    have := (h4 1 (by rw [norm_one]; linarith)).1
    simp [this]
  · intro v hv v' hv' hne
    by_contra hcon
    push Not at hcon
    rw [hroot] at hv hv'
    obtain ⟨a1, a2⟩ := hloc v hv v' hcon
    rw [hv', norm_zero] at a1
    have b1 := hgv v hv
    have b2 : 0 < ‖v' - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
    have : 0 < ‖g.eval v'‖ * (m/2 * ‖v' - v‖) := by
      have : 0 < ‖g.eval v'‖ := by linarith
      positivity
    linarith
  · intro v hv h3d u hu
    rw [hroot] at hv
    obtain ⟨a1, a2⟩ := hloc v hv u hu.le
    rw [← hprod]
    have b1 := h5 v (hunit v hv) h3d
    have e1 : (m:ℝ)/2 * ‖u - v‖ = 1/32 := by rw [hu]; field_simp; norm_num
    rw [e1] at a1
    have e2 : 9/10 * ‖v - 1‖ ≤ ‖u - 1‖ := by
      have c1 := norm_sub_norm_le (v - 1) (v - u)
      have c2 : v - 1 - (v - u) = u - 1 := by ring
      rw [c2, norm_sub_rev v u, hu] at c1
      have c3 : 1/(16*(m:ℝ)) ≤ 1/10 * (3/d) := by
        rw [show 1/10 * (3/(d:ℝ)) = 3/(10*d) by field_simp, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    have c4 : 9/10 * ‖g.eval v‖ * (9/10 * ‖v-1‖) ≤ ‖g.eval u‖ * ‖u - 1‖ := by gcongr
    have c5 : ‖g.eval u‖ * (1/32) * ‖u - 1‖ ≤ ‖R.eval u‖ * ‖u - 1‖ := by gcongr
    nlinarith

lemma exists_sqrt_pos (v : ℂ) : ∃ q : ℂ, q^2 = 100 + v ∧ (‖v‖ ≤ 2 → 0 < q.re) := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (100 + v) (n := 2) (by norm_num)
  rcases lt_trichotomy r.re 0 with h | h | h
  · exact ⟨-r, by rw [neg_sq, hr], fun _ => by simpa using h⟩
  · refine ⟨r, hr, fun hv => ?_⟩
    exfalso
    have h1 := congrArg Complex.re hr
    have h2 := Complex.abs_re_le_norm v
    have h3 := (abs_le.mp h2).1
    simp [sq, h] at h1
    nlinarith [mul_self_nonneg r.im]
  · exact ⟨r, hr, fun _ => h⟩

lemma exists_Z (V : Finset ℂ) (hV : ∀ v ∈ V, ‖v‖ = 1) (h1 : 1 ∉ V) : ∃ (q : ℂ → ℂ) (Z : Finset ℂ),
    (∀ v, q v ^ 2 = 100 + v) ∧ Z.card = 2 * V.card + 1 ∧ (∀ x ∈ Z, x ∈ twoOvals) ∧
    (∀ x ∈ Z, x = q 1 ∨ ∃ v ∈ V, x = q v ∨ x = - q v) ∧
    (∀ w, ∏ x ∈ Z, (w - x) = (w - q 1) * ∏ v ∈ V, (w^2 - 100 - v)) := by
  classical
  choose q hq hq2 using exists_sqrt_pos
  have hinj : Function.Injective q := by
    intro a b hab
    have := hq a; rw [hab, hq b] at this
    exact (add_left_cancel this).symm
  have hdis : Disjoint (V.image q) (V.image (fun v => - q v)) := by
    rw [Finset.disjoint_left]
    intro x hx hx2
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, hb2⟩ := Finset.mem_image.mp hx2
    have p1 := hq2 a (by rw [hV a ha]; norm_num)
    have p2 := hq2 b (by rw [hV b hb]; norm_num)
    have := congrArg Complex.re hb2
    simp at this; linarith
  have hnot : q 1 ∉ V.image q ∪ V.image (fun v => - q v) := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨a, ha, h⟩ := Finset.mem_image.mp h
      exact h1 (hinj h ▸ ha)
    · obtain ⟨a, ha, h⟩ := Finset.mem_image.mp h
      have h2 := hq a
      rw [← neg_sq, h, hq 1] at h2
      exact h1 (add_left_cancel h2 ▸ ha)
  have hinj2 : Function.Injective (fun v => - q v) := fun a b h => hinj (neg_injective h)
  refine ⟨q, insert (q 1) (V.image q ∪ V.image (fun v => - q v)), hq, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint hdis,
      Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ hinj2]; ring
  · intro x hx
    change ‖x^2 - 100‖ = 1
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hx
    rcases hx with rfl | ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · rw [hq]; simp
    · rw [hq]; simpa using hV v hv
    · rw [neg_sq, hq]; simpa using hV v hv
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hx
    rcases hx with rfl | ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨v, hv, Or.inl rfl⟩
    · exact Or.inr ⟨v, hv, Or.inr rfl⟩
  · intro w
    rw [Finset.prod_insert hnot, Finset.prod_union hdis, Finset.prod_image (fun a _ b _ h => hinj h),
      Finset.prod_image (fun a _ b _ h => hinj2 h), ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun v _ => ?_
    linear_combination - hq v

lemma packing (V : Finset ℂ) (hV : ∀ v ∈ V, ‖v‖ = 1) (η ρ : ℝ) (hη : 0 < η) (hρ : ρ ≤ 1/2) (hρ' : 0 ≤ ρ)
    (hc : ∀ v ∈ V, ‖v - 1‖ < ρ) (hs : ∀ v ∈ V, ∀ v' ∈ V, v ≠ v' → η < ‖v' - v‖) :
    (V.card : ℝ) ≤ 4 * ρ / η + 3 := by
  set K : ℤ := ⌈2 * ρ / η⌉ with hK
  have him : ∀ v ∈ V, |v.im| < ρ ∧ 1/2 ≤ v.re := by
    intro v hv
    have h1 := hc v hv
    have h2 := Complex.abs_im_le_norm (v - 1)
    have h3 := Complex.abs_re_le_norm (v - 1)
    simp at h2 h3
    have := (abs_le.mp h3).1
    exact ⟨by linarith, by linarith⟩
  have hcard : V.card ≤ (Finset.Icc (-K) K).card := by
    apply Finset.card_le_card_of_injOn (fun v => ⌊v.im * (2/η)⌋)
    · intro v hv
      have h := abs_lt.mp (him v hv).1
      have e : 2 * ρ / η = ρ * (2/η) := by ring
      have h2 : 0 < 2/η := by positivity
      have hk := Int.le_ceil (2 * ρ / η)
      rw [← hK, e] at hk
      simp only [Finset.coe_Icc, Set.mem_Icc]
      constructor
      · rw [Int.le_floor]; push_cast; nlinarith
      · have h3 : (⌊v.im * (2/η)⌋ : ℝ) ≤ K := (Int.floor_le _).trans (by nlinarith)
        exact_mod_cast h3
    · intro v hv v' hv' h
      by_contra hne
      have h1 := hs v hv v' hv' hne
      have h2 : |v'.im * (2/η) - v.im * (2/η)| < 1 := Int.abs_sub_lt_one_of_floor_eq_floor h.symm
      rw [← sub_mul, abs_mul, abs_of_pos (show 0 < 2/η by positivity), mul_div_assoc', div_lt_one hη] at h2
      have r1 := (him v hv).2
      have r2 := (him v' hv').2
      have n1 := hV v hv
      have n2 := hV v' hv'
      have i1 := (him v hv).1
      have i2 := (him v' hv').1
      have s1 : v.re^2 + v.im^2 = 1 := by
        have := Complex.sq_norm v; rw [n1, Complex.normSq_apply] at this; linarith
      have s2 : v'.re^2 + v'.im^2 = 1 := by
        have := Complex.sq_norm v'; rw [n2, Complex.normSq_apply] at this; linarith
      have key : |v'.re - v.re| ≤ |v'.im - v.im| := by
        have e : |v'.re - v.re| * (v'.re + v.re) = |v'.im - v.im| * |v'.im + v.im| := by
          rw [← abs_of_pos (show 0 < v'.re + v.re by linarith), ← abs_mul, ← abs_mul,
            ← abs_neg]
          congr 1; linear_combination s1 - s2
        have h4 : |v'.im + v.im| ≤ 1 := (abs_add_le _ _).trans (by linarith)
        have : |v'.re - v.re| * 1 ≤ |v'.re - v.re| * (v'.re + v.re) := by gcongr; linarith
        have : |v'.im - v.im| * |v'.im + v.im| ≤ |v'.im - v.im| * 1 := by gcongr
        linarith
      have := Complex.norm_le_abs_re_add_abs_im (v' - v)
      simp only [Complex.sub_re, Complex.sub_im] at this
      linarith
  have h3 : ((Finset.Icc (-K) K).card : ℤ) ≤ max 0 (2*K+1) := by
    rw [Int.card_Icc, Int.toNat_eq_max]; apply le_of_eq; rw [max_comm]; congr 1; ring
  by_cases hVe : V = ∅
  · rw [hVe]; simp only [Finset.card_empty, Nat.cast_zero]; positivity
  · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hVe
    have hρ0 : 0 < ρ := lt_of_le_of_lt (norm_nonneg _) (hc v hv)
    have hk := Int.ceil_lt_add_one (2 * ρ / η)
    rw [← hK] at hk
    have hK0 : 0 ≤ K := Int.ceil_nonneg (by positivity)
    rw [max_eq_right (by omega)] at h3
    have h4 : (V.card : ℤ) ≤ 2*K+1 := le_trans (by exact_mod_cast hcard) h3
    have h5 : (V.card : ℝ) ≤ 2*K+1 := by exact_mod_cast h4
    have : 4 * ρ / η = 2 * (2 * ρ / η) := by ring
    linarith

lemma ovals_re_ne {x : ℂ} {η : ℝ} (hη : η ≤ 2) (hx : ‖x^2 - 100‖ ≤ η) : x.re ≠ 0 := by
  intro h
  have h1 := (abs_le.mp ((Complex.abs_re_le_norm _).trans (hx.trans hη))).1
  simp [sq, h] at h1
  nlinarith [mul_self_nonneg x.im]

lemma opn (a : ℂ) (η c : ℝ) : IsOpen {w : ℂ | ‖w^2 - 100 - a‖ < η ∧ 0 < c * w.re} := by
  have h1 : IsOpen {w : ℂ | ‖w^2 - 100 - a‖ < η} := isOpen_lt (by fun_prop) (by fun_prop)
  have h2 : IsOpen {w : ℂ | 0 < c * w.re} := isOpen_lt (by fun_prop) (by fun_prop)
  exact h1.inter h2

lemma cls (a : ℂ) (η c : ℝ) : IsClosed {w : ℂ | ‖w^2 - 100 - a‖ ≤ η ∧ 0 ≤ c * w.re} := by
  have h1 : IsClosed {w : ℂ | ‖w^2 - 100 - a‖ ≤ η} := isClosed_le (by fun_prop) (by fun_prop)
  have h2 : IsClosed {w : ℂ | 0 ≤ c * w.re} := isClosed_le (by fun_prop) (by fun_prop)
  exact h1.inter h2

lemma big_case (d m : ℕ) (hd : 6 ≤ d) (hm : 10^8 * d^2 ≤ m) :
    ∃ z : Fin (2*m+1) → ℂ, (∀ i, z i ∈ twoOvals) ∧ Function.Injective z ∧
      (2*m+1 : ℝ) - (384 * (m/d) + 7) ≤ (Nat.card (ClosedComponents z) : ℝ) := by
  classical
  obtain ⟨V, v1, v2, v3, v4, v5⟩ := exists_V d m (by omega) hm
  obtain ⟨q, Z, z1, z2, z3, z4, z5⟩ := exists_Z V v2 v3
  have hd' : (6:ℝ) ≤ d := by exact_mod_cast hd
  have hmr : (10:ℝ)^8 * d^2 ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by nlinarith
  rw [v1] at z2
  set η : ℝ := 1/(16*m) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := by rw [hη, div_le_one (by positivity)]; nlinarith
  let e : Fin (2*m+1) ≃ Z := (Fintype.equivFinOfCardEq (by simp [z2])).symm
  set z : Fin (2*m+1) → ℂ := fun i => (e i : ℂ) with hz
  have hzZ : ∀ i, z i ∈ Z := fun i => (e i).2
  have hzinj : Function.Injective z := fun a b h => e.injective (Subtype.ext h)
  have hprod : ∀ w, ∏ i, (w - z i) = (w - q 1) * ∏ v ∈ V, (w^2 - 100 - v) := by
    intro w
    rw [← z5 w, ← Finset.prod_coe_sort Z (fun x => w - x)]
    exact Equiv.prod_comp e (fun x : Z => w - (x:ℂ))
  refine ⟨z, fun i => z3 _ (hzZ i), hzinj, ?_⟩
  set s : Finset (Fin (2*m+1)) := Finset.univ.filter
    (fun i => z i ≠ q 1 ∧ 3/(d:ℝ) ≤ ‖(z i)^2 - 100 - 1‖) with hs
  have hsV : ∀ i ∈ s, (z i)^2 - 100 ∈ V := by
    intro i hi
    rcases z4 _ (hzZ i) with h | ⟨v, hv, h | h⟩
    · exact absurd h (Finset.mem_filter.mp hi).2.1
    · rw [h, z1]; simpa using hv
    · rw [h, neg_sq, z1]; simpa using hv
  have hre : ∀ i, (z i).re ≠ 0 := fun i => ovals_re_ne (η := 1) (by norm_num) (le_of_eq (z3 _ (hzZ i)))
  have hge := comp_card_ge (by omega) z s
    (fun i => {w | ‖w^2 - 100 - ((z i)^2 - 100)‖ < η ∧ 0 < (z i).re * w.re})
    (fun i _ => opn _ _ _)
    (fun i _ => ⟨by simpa using hη0, mul_self_pos.mpr (hre i)⟩)
    (by
      intro i hi j hj hij hmem
      obtain ⟨a1, a2⟩ := hmem
      have hv : (z i)^2 - 100 = (z j)^2 - 100 := by
        by_contra hne
        have := v4 _ (hsV i hi) _ (hsV j hj) hne
        linarith
      have hsq : (z j)^2 = (z i)^2 := by linear_combination -hv
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · exact hij (hzinj h.symm)
      · rw [h, Complex.neg_re] at a2
        nlinarith [mul_self_nonneg (z i).re])
    (by
      intro i hi w hw
      have hop : IsOpen {w : ℂ | ‖w^2 - 100 - ((z i)^2 - 100)‖ < η ∧ 0 < (z i).re * w.re} := opn _ _ _
      rw [hop.frontier_eq] at hw
      obtain ⟨hw1, hw2⟩ := hw
      have hcl : IsClosed {w : ℂ | ‖w^2 - 100 - ((z i)^2 - 100)‖ ≤ η ∧ 0 ≤ (z i).re * w.re} := cls _ _ _
      have hw3 : w ∈ {w : ℂ | ‖w^2 - 100 - ((z i)^2 - 100)‖ ≤ η ∧ 0 ≤ (z i).re * w.re} :=
        by
          refine closure_minimal ?_ hcl hw1
          intro w h
          exact ⟨le_of_lt h.1, le_of_lt h.2⟩
      obtain ⟨b1, b2⟩ := hw3
      have hvn : ‖(z i)^2 - 100‖ = 1 := z3 _ (hzZ i)
      have hwn : ‖w^2 - 100‖ ≤ 2 := by
        have := norm_sub_norm_le (w^2 - 100) ((z i)^2 - 100)
        linarith
      have hwre := ovals_re_ne le_rfl hwn
      have b3 : 0 < (z i).re * w.re := lt_of_le_of_ne b2 (mul_ne_zero (hre i) hwre).symm
      have b4 : ‖w^2 - 100 - ((z i)^2 - 100)‖ = η := by
        refine le_antisymm b1 (not_lt.mp fun h => hw2 ⟨h, b3⟩)
      have key := v5 _ (hsV i hi) (Finset.mem_filter.mp hi).2.2 (w^2 - 100) b4
      rw [hprod, norm_mul]
      have nb : ∀ y : ℂ, ‖y^2 - 100‖ ≤ 2 → ‖y‖ ≤ 11 := by
        intro y hy
        have := norm_add_le (y^2 - 100) 100
        rw [sub_add_cancel, norm_pow] at this
        have h100 : ‖(100:ℂ)‖ = 100 := by norm_num
        nlinarith [norm_nonneg y]
      have n1 := nb w hwn
      have n2 := nb (q 1) (by rw [z1]; norm_num)
      have e1 : w^2 - 100 - 1 = (w - q 1) * (w + q 1) := by linear_combination z1 1
      rw [e1, norm_mul] at key
      have n3 : ‖w + q 1‖ ≤ 22 := (norm_add_le _ _).trans (by linarith)
      have n4 : ‖∏ x ∈ V, (w^2 - 100 - x)‖ * (‖w - q 1‖ * ‖w + q 1‖) ≤
          ‖∏ x ∈ V, (w^2 - 100 - x)‖ * (‖w - q 1‖ * 22) := by gcongr
      nlinarith)
  set bad := V.filter (fun v => ‖v - 1‖ < 3/(d:ℝ)) with hbad
  have hbc : (bad.card : ℝ) ≤ 4 * (3/d) / η + 3 := by
    refine packing bad (fun v hv => v2 v (Finset.mem_filter.mp hv).1) η (3/d) hη0 ?_ (by positivity)
      (fun v hv => (Finset.mem_filter.mp hv).2)
      (fun v hv v' hv' h => v4 v (Finset.mem_filter.mp hv).1 v' (Finset.mem_filter.mp hv').1 h)
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hsc : sᶜ.card ≤ 2 * bad.card + 1 := by
    have h1 : sᶜ.image z ⊆ insert (q 1) (bad.image q ∪ bad.image (fun v => - q v)) := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have hi' : ¬ (z i ≠ q 1 ∧ 3/(d:ℝ) ≤ ‖(z i)^2 - 100 - 1‖) := by
        intro h; exact (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      by_cases ha : z i = q 1
      · rw [ha]; exact Finset.mem_insert_self _ _
      · have hlt : ‖(z i)^2 - 100 - 1‖ < 3/(d:ℝ) := by
          by_contra h; exact hi' ⟨ha, not_lt.mp h⟩
        refine Finset.mem_insert_of_mem (Finset.mem_union.mpr ?_)
        rcases z4 _ (hzZ i) with h | ⟨v, hv, h | h⟩
        · exact absurd h ha
        · left; rw [h]
          refine Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hv, ?_⟩)
          rw [h, z1, add_sub_cancel_left] at hlt; exact hlt
        · right; rw [h]
          refine Finset.mem_image.mpr ⟨v, (Finset.mem_filter.mpr ⟨hv, ?_⟩), rfl⟩
          rw [h, neg_sq, z1, add_sub_cancel_left] at hlt; exact hlt
    have h2 := Finset.card_le_card h1
    rw [Finset.card_image_of_injective _ hzinj] at h2
    have h3 := Finset.card_insert_le (q 1) (bad.image q ∪ bad.image (fun v => - q v))
    have h4 := Finset.card_union_le (bad.image q) (bad.image (fun v => - q v))
    have h5 : (bad.image q).card ≤ bad.card := Finset.card_image_le
    have h6 : (bad.image (fun v => - q v)).card ≤ bad.card := Finset.card_image_le
    omega
  have hcc := Finset.card_compl_add_card s
  rw [Fintype.card_fin] at hcc
  have h7 : (sᶜ.card : ℝ) ≤ 2 * bad.card + 1 := by exact_mod_cast hsc
  have h8 : (sᶜ.card : ℝ) + s.card = 2*m+1 := by exact_mod_cast hcc
  have h9 : (s.card : ℝ) ≤ Nat.card (ClosedComponents z) := by exact_mod_cast hge
  have h10 : 4 * (3/(d:ℝ)) / η = 192 * (m/d) := by rw [hη]; field_simp; norm_num
  rw [h10] at hbc
  linarith

lemma construction : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → Odd n →
      ∃ z : Fin n → ℂ, (∀ i, z i ∈ twoOvals) ∧ Function.Injective z ∧
        (n : ℝ) - C * Real.sqrt (n : ℝ) ≤ (Nat.card (ClosedComponents z) : ℝ) := by
  refine ⟨10^8, by norm_num, fun n hn hodd => ?_⟩
  obtain ⟨m, rfl⟩ := hodd
  by_cases hm : 10^8 * 36 ≤ m
  · set d := Nat.sqrt (m / 10^8) with hd
    have h6 : 6 ≤ d := by
      rw [hd, Nat.le_sqrt, Nat.le_div_iff_mul_le (by norm_num)]; omega
    have h1 : 10^8 * d^2 ≤ m := by
      have := Nat.sqrt_le (m / 10^8)
      rw [← hd, Nat.le_div_iff_mul_le (by norm_num)] at this
      nlinarith
    have h2 : m < 10^8 * (d+1)^2 := by
      have := Nat.lt_succ_sqrt (m / 10^8)
      rw [← hd, Nat.div_lt_iff_lt_mul (by norm_num)] at this
      simp only [Nat.succ_eq_add_one] at this
      nlinarith
    obtain ⟨z, a1, a2, a3⟩ := big_case d m h6 h1
    refine ⟨z, a1, a2, le_trans ?_ a3⟩
    have h6' : (6:ℝ) ≤ d := by exact_mod_cast h6
    have h2' : (m:ℝ) < 10^8 * (d+1)^2 := by exact_mod_cast h2
    have hm' : (1:ℝ) ≤ m := by
      have : 1 ≤ m := by omega
      exact_mod_cast this
    have hsq := Real.sq_sqrt (show (0:ℝ) ≤ m by linarith)
    have hs0 : 1 ≤ Real.sqrt m := Real.one_le_sqrt.mpr hm'
    have h3 : Real.sqrt m ≤ 2*10^4 * d := by
      apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith
    have h4 : (m:ℝ)/d ≤ 2*10^4 * Real.sqrt m := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have h5 : Real.sqrt m ≤ Real.sqrt ((2*m+1 : ℕ) : ℝ) := Real.sqrt_le_sqrt (by push_cast; linarith)
    have h7 : ((2*m+1 : ℕ) : ℝ) = 2*m+1 := by push_cast; ring
    rw [h7] at h5 ⊢
    linarith
  · obtain ⟨V, v1, v2, v3, -, -⟩ := exists_V 3 (10^8 * 36) (by norm_num) (by norm_num)
    obtain ⟨q, Z, z1, z2, z3, z4, z5⟩ := exists_Z V v2 v3
    have hc : Fintype.card (Fin (2*m+1)) ≤ Fintype.card Z := by
      rw [Fintype.card_fin, Fintype.card_coe, z2, v1]; omega
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
    refine ⟨fun i => (e i : ℂ), fun i => z3 _ (e i).2, fun a b h => e.injective (Subtype.ext h), ?_⟩
    refine le_trans ?_ (Nat.cast_nonneg _)
    have hle : ((2*m+1 : ℕ) : ℝ) ≤ (10^8)^2 := by
      have : 2*m+1 ≤ (10^8)^2 := by omega
      exact_mod_cast this
    have h0 : (0:ℝ) ≤ ((2*m+1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hsq := Real.sq_sqrt h0
    have hs : Real.sqrt ((2*m+1 : ℕ) : ℝ) ≤ 10^8 := Real.sqrt_le_iff.mpr ⟨by norm_num, hle⟩
    nlinarith [Real.sqrt_nonneg ((2*m+1 : ℕ) : ℝ)]

lemma prod_le_pow' {ι : Type} (s : Finset ι) (f : ι → ℝ) (c : ℝ) (h0 : ∀ i ∈ s, 0 ≤ f i)
    (h : ∀ i ∈ s, f i ≤ c) : ∏ i ∈ s, f i ≤ c ^ s.card :=
  (Finset.prod_le_prod h0 h).trans_eq (by simp)

/-- holomorphic square root chart -/
noncomputable def qq (u : ℂ) : ℂ := (100 + u) ^ ((2:ℂ)⁻¹)

lemma qq_sq (u : ℂ) : qq u ^ 2 = 100 + u := by
  have := Complex.cpow_nat_inv_pow (100 + u) (n := 2) (by norm_num)
  simpa [qq] using this

lemma qq_re {u : ℂ} (hu : ‖u‖ < 100) : 0 < (qq u).re := by
  have h2 := (abs_le.mp (Complex.abs_re_le_norm u)).1
  have hne : (qq u).re ≠ 0 := by
    intro h
    have h1 := congrArg Complex.re (qq_sq u)
    simp [sq, h] at h1
    nlinarith [mul_self_nonneg (qq u).im]
  have h0 : (100 + u) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this; linarith
  refine lt_of_le_of_ne ?_ hne.symm
  rw [qq, Complex.cpow_def_of_ne_zero h0, Complex.exp_re]
  refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ?_)
  have e : (Complex.log (100 + u) * (2:ℂ)⁻¹).im = (100 + u).arg / 2 := by
    have : (2:ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.im_mul_ofReal, Complex.log_im]; ring
  rw [e]
  have a1 := Complex.neg_pi_lt_arg (100 + u)
  have a2 := Complex.arg_le_pi (100 + u)
  constructor <;> linarith

lemma qq_deriv {u : ℂ} (hu : ‖u‖ < 100) : HasDerivAt qq (1 / (2 * qq u)) u := by
  have h2 := (abs_le.mp (Complex.abs_re_le_norm u)).1
  have h0 : (100 + u) ∈ Complex.slitPlane := by
    left; simp; linarith
  have h1 : HasDerivAt (fun u : ℂ => 100 + u) 1 u := by simpa using (hasDerivAt_id u).const_add 100
  have h3 := h1.cpow_const (c := (2:ℂ)⁻¹) h0
  refine h3.congr_deriv ?_
  have hne : (100 + u) ≠ 0 := Complex.slitPlane_ne_zero h0
  have hq : qq u ≠ 0 := by
    intro h; have := qq_re hu; rw [h] at this; simp at this
  rw [Complex.cpow_sub _ _ hne, Complex.cpow_one]
  change (2:ℂ)⁻¹ * (qq u / (100 + u)) * 1 = _
  rw [← qq_sq u]; field_simp

lemma qq_near {u : ℂ} (hu : ‖u‖ < 100) : ‖qq u - 10‖ ≤ ‖u‖ / 10 := by
  have h1 : (qq u - 10) * (qq u + 10) = u := by linear_combination qq_sq u
  have h2 : 10 ≤ ‖qq u + 10‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    have := qq_re hu
    simp; linarith
  have h3 := congrArg norm h1
  rw [norm_mul] at h3
  rw [le_div_iff₀ (by norm_num)]
  nlinarith [norm_nonneg (qq u - 10)]

lemma qq_add {u v : ℂ} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) : 19 ≤ ‖qq u + qq v‖ ∧ ‖qq u + qq v‖ ≤ 21 := by
  have h1 := qq_near (u := u) (by linarith)
  have h2 := qq_near (u := v) (by linarith)
  have e : qq u + qq v - 20 = (qq u - 10) + (qq v - 10) := by ring
  have h3 : ‖qq u + qq v - 20‖ ≤ 1 := by rw [e]; exact (norm_add_le _ _).trans (by linarith)
  have h4 := norm_sub_norm_le (qq u + qq v) 20
  have h5 := norm_sub_norm_le (20:ℂ) (qq u + qq v)
  rw [norm_sub_rev] at h5
  have h20 : ‖(20:ℂ)‖ = 20 := by norm_num
  constructor <;> linarith

lemma qq_add_ne {u v : ℂ} (hu : ‖u‖ < 100) (hv : ‖v‖ < 100) : qq u + qq v ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  have h1 := qq_re hu
  have h2 := qq_re hv
  simp at this; linarith

/-- factorization of each distance -/
lemma factor_same {σ u v : ℂ} (hσ : ‖σ‖ = 1) (hu : ‖u‖ < 100) (hv : ‖v‖ < 100) :
    ‖σ * qq u - σ * qq v‖ = ‖u - v‖ / ‖qq u + qq v‖ := by
  have h := norm_pos_iff.mpr (qq_add_ne hu hv)
  rw [← mul_sub, norm_mul, hσ, one_mul, eq_div_iff h.ne', ← norm_mul]
  congr 1; linear_combination qq_sq u - qq_sq v

lemma factor_opp {σ u v : ℂ} (hσ : ‖σ‖ = 1) :
    ‖σ * qq u - -σ * qq v‖ = ‖qq u + qq v‖ := by
  have : σ * qq u - -σ * qq v = σ * (qq u + qq v) := by ring
  rw [this, norm_mul, hσ, one_mul]

lemma sgn_choice {x : ℂ} (hx : x ∈ twoOvals) (σ : ℂ) (hσ : σ = 1 ∨ σ = -1) (h : ¬ x = σ * qq (x^2 - 100)) :
    x = -σ * qq (x^2-100) := by
  have h1 : x^2 = (qq (x^2-100))^2 := by rw [qq_sq]; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h2 | h2
  · rcases hσ with rfl | rfl
    · exact absurd (by rw [one_mul]; exact h2) h
    · rw [neg_neg, one_mul]; exact h2
  · rcases hσ with rfl | rfl
    · rw [neg_one_mul]; exact h2
    · exact absurd (by rw [neg_one_mul]; exact h2) h

lemma big_same {n : ℕ} (z : Fin n → ℂ) (hz : ∀ i, z i ∈ twoOvals) (σ : ℂ) (hσ : σ = 1 ∨ σ = -1)
    (T : Finset (Fin n)) (hT : ∀ i, i ∈ T ↔ z i = σ * qq ((z i)^2-100)) (hk : 2 * n ≤ 3 * T.card) :
    ∀ i ∈ T, ∀ j ∈ T, zcomp z i = zcomp z j := by
  classical
  have hσn : ‖σ‖ = 1 := by rcases hσ with rfl | rfl <;> simp
  have hv : ∀ i, ‖(z i)^2 - 100‖ = 1 := hz
  have hcont : ContinuousOn (fun u => σ * qq u) (Metric.closedBall 0 1) := by
    intro u hu
    have : ‖u‖ ≤ 1 := by simpa using hu
    exact (continuousAt_const.mul (qq_deriv (by linarith)).continuousAt).continuousWithinAt
  have hA : IsPreconnected ((fun u => σ * qq u) '' Metric.closedBall 0 1) :=
    (convex_closedBall (0:ℂ) 1).isPreconnected.image _ hcont
  have hAK : ∀ w ∈ (fun u => σ * qq u) '' Metric.closedBall 0 1, ‖∏ i, (w - z i)‖ ≤ 1 := by
    rintro w ⟨u, hu, rfl⟩
    have hu1 : ‖u‖ ≤ 1 := by simpa using hu
    rw [norm_prod, ← Finset.prod_mul_prod_compl T]
    have h1 : ∏ i ∈ T, ‖σ * qq u - z i‖ ≤ (2/19)^T.card := by
      refine prod_le_pow' _ _ _ (fun _ _ => norm_nonneg _) fun i hi => ?_
      have h5 : ‖σ * qq u - z i‖ = ‖u - ((z i)^2-100)‖ / ‖qq u + qq ((z i)^2-100)‖ := by
        conv_lhs => rw [(hT i).mp hi]
        exact factor_same hσn (by linarith) (by rw [hv i]; norm_num)
      rw [h5]
      have h2 := (qq_add hu1 (hv i).le).1
      have h3 : ‖u - ((z i)^2-100)‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [hv i]; linarith)
      gcongr
    have h2 : ∏ i ∈ Tᶜ, ‖σ * qq u - z i‖ ≤ 21^Tᶜ.card := by
      refine prod_le_pow' _ _ _ (fun _ _ => norm_nonneg _) fun i hi => ?_
      have h4 := sgn_choice (hz i) σ hσ (fun h => (Finset.mem_compl.mp hi) ((hT i).mpr h))
      have h5 : ‖σ * qq u - z i‖ = ‖qq u + qq ((z i)^2-100)‖ := by
        conv_lhs => rw [h4]
        exact factor_opp hσn
      rw [h5]; exact (qq_add hu1 (hv i).le).2
    have hc := Finset.card_compl_add_card T
    rw [Fintype.card_fin] at hc
    calc _ ≤ (2/19:ℝ)^T.card * 21^Tᶜ.card := mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
      _ ≤ (2/19:ℝ)^(2*Tᶜ.card) * 21^Tᶜ.card := by
          gcongr ?_ * _
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = (84/361:ℝ)^Tᶜ.card := by rw [pow_mul, ← mul_pow]; norm_num
      _ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hpre : IsPreconnected ((Subtype.val : {w : ℂ // ‖∏ i : Fin n, (w - z i)‖ ≤ 1} → ℂ) ⁻¹'
      ((fun u => σ * qq u) '' Metric.closedBall 0 1)) := by
    refine (Topology.IsInducing.isPreconnected_image
      (f := (Subtype.val : {w : ℂ // ‖∏ i : Fin n, (w - z i)‖ ≤ 1} → ℂ)) ⟨rfl⟩).mp ?_
    have himg : (Subtype.val : {w : ℂ // ‖∏ i : Fin n, (w - z i)‖ ≤ 1} → ℂ) '' (Subtype.val ⁻¹'
      ((fun u => σ * qq u) '' Metric.closedBall 0 1)) = (fun u => σ * qq u) '' Metric.closedBall 0 1 := by
      ext w
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro h; exact ⟨⟨w, hAK w h⟩, h, rfl⟩
    rw [himg]
    exact hA
  have hmem : ∀ i ∈ T, z i ∈ (fun u => σ * qq u) '' Metric.closedBall 0 1 := fun i hi =>
    ⟨(z i)^2-100, by simp [hv i], ((hT i).mp hi).symm⟩
  intro i hi j hj
  apply ConnectedComponents.coe_eq_coe'.mpr
  have a1 : (⟨z j, zero_mem z j⟩ : {w : ℂ // ‖∏ i : Fin n, (w - z i)‖ ≤ 1}) ∈ Subtype.val ⁻¹'
      ((fun u => σ * qq u) '' Metric.closedBall 0 1) := hmem j hj
  have a2 : (⟨z i, zero_mem z i⟩ : {w : ℂ // ‖∏ i : Fin n, (w - z i)‖ ≤ 1}) ∈ Subtype.val ⁻¹'
      ((fun u => σ * qq u) '' Metric.closedBall 0 1) := hmem i hi
  exact hpre.subset_connectedComponent a1 a2

lemma dist_shift {u v : ℂ} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ = 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    ‖u - v‖ ≤ ‖u - ((1 + δ : ℝ) : ℂ) * v‖ := by
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
  have h1 : u.re^2 + u.im^2 ≤ 1 := by
    have := Complex.sq_norm u; rw [Complex.normSq_apply] at this; nlinarith [norm_nonneg u]
  have h2 : v.re^2 + v.im^2 = 1 := by
    have := Complex.sq_norm v; rw [Complex.normSq_apply, hv] at this; linarith
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  have h3 : u.re * v.re + u.im * v.im ≤ 1 := by nlinarith [sq_nonneg (u.re - v.re), sq_nonneg (u.im - v.im)]
  nlinarith [mul_nonneg hδ (sub_nonneg.mpr h3), sq_nonneg δ]

lemma re_half {p v : ℂ} (hp : ‖p‖ = 1) (hv : ‖v‖ = 1) (hne : p ≠ v) : (p * (1/(p - v))).re = 1/2 := by
  have h1 : p.re^2 + p.im^2 = 1 := by
    have := Complex.sq_norm p; rw [Complex.normSq_apply, hp] at this; linarith
  have h2 : v.re^2 + v.im^2 = 1 := by
    have := Complex.sq_norm v; rw [Complex.normSq_apply, hv] at this; linarith
  have h3 : Complex.normSq (p - v) ≠ 0 := by
    rw [Ne, Complex.normSq_eq_zero]; exact sub_ne_zero.mpr hne
  rw [one_div, Complex.mul_re, Complex.inv_re, Complex.inv_im]
  have h4 : Complex.normSq (p - v) = 2 - 2 * (p.re * v.re + p.im * v.im) := by
    rw [Complex.normSq_apply]; simp only [Complex.sub_re, Complex.sub_im]; linear_combination h1 + h2
  field_simp
  rw [h4]; simp only [Complex.sub_re, Complex.sub_im]; linear_combination 2*h1

/-- if the logarithmic derivative points outward, the modulus decreases inward -/
lemma radial_dec {F : ℂ → ℂ} {p L : ℂ} (hF : HasDerivAt F (F p * L) p) (h0 : F p ≠ 0)
    (hL : 0 < (p * L).re) (hmin : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), ‖F p‖ ≤ ‖F ((1 - t : ℝ) * p)‖) : False := by
  have h1 : HasDerivAt (fun t : ℝ => ((1 - t : ℝ) : ℂ) * p) (-p) 0 := by
    have : HasDerivAt (fun t : ℂ => (1 - t) * p) (-p) ((0:ℝ):ℂ) := by
      simpa using ((hasDerivAt_id ((0:ℝ):ℂ)).const_sub 1).mul_const p
    simpa using this.comp_ofReal
  have h2 : HasDerivAt (fun t : ℝ => F (((1 - t : ℝ) : ℂ) * p)) (F p * L * -p) 0 := by
    have hF' : HasDerivAt F (F p * L) (((1 - (0:ℝ) : ℝ) : ℂ) * p) := by simpa using hF
    exact hF'.comp (0:ℝ) h1
  have h3 := h2.norm_sq
  have hin : 2 * inner ℝ (F (((1 - (0:ℝ) : ℝ) : ℂ) * p)) (F p * L * -p) = - (2 * (‖F p‖^2 * (p * L).re)) := by
    have e : F (((1 - (0:ℝ) : ℝ) : ℂ) * p) = F p := by simp
    rw [e, Complex.inner, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [hin] at h3
  set c := 2 * (‖F p‖^2 * (p * L).re) with hc
  have hc0 : 0 < c := by have := norm_pos_iff.mpr h0; positivity
  rw [hasDerivAt_iff_isLittleO] at h3
  have h4 := (h3.def (c := c/2) (by positivity)).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  obtain ⟨t, ⟨h5, h6⟩, h7⟩ := ((h4.and hmin).and self_mem_nhdsWithin).exists
  have h7' : 0 < t := h7
  simp only [sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_of_pos h7'] at h5
  have e : F (((1:ℝ) : ℂ) * p) = F p := by simp
  rw [e] at h5
  have h8 := (abs_le.mp h5).2
  have h9 : ‖F p‖^2 ≤ ‖F (((1 - t : ℝ) : ℂ) * p)‖^2 := by gcongr
  nlinarith [mul_pos hc0 h7']

lemma cost_factor {u v : ℂ} (hu : ‖u‖ ≤ 1/2) (hv : ‖v‖ = 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    ‖u - ((1 + δ : ℝ) : ℂ) * v‖ ≤ (1 + 2*δ) * ‖u - v‖ := by
  have h1 : 1/2 ≤ ‖u - v‖ := by
    have := norm_sub_norm_le v u; rw [norm_sub_rev] at this; linarith
  have e : u - ((1 + δ : ℝ) : ℂ) * v = (u - v) - (δ:ℂ) * v := by push_cast; ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, hv, Complex.norm_real, Real.norm_of_nonneg hδ]
  nlinarith

lemma shift {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ) (hz : ∀ i, z i ∈ twoOvals) (σ : ℂ) (hσ : σ = 1 ∨ σ = -1)
    (T : Finset (Fin n)) (hT : ∀ i, i ∈ T ↔ z i = σ * qq ((z i)^2-100)) (M : ℕ) (hM1 : 1 ≤ M)
    (hM : ∀ (S : Finset (Fin n)) c, (∀ i ∈ S, zcomp z i = c) → S.card ≤ M) (hMn : 10^4 * M^2 < n)
    (hk : n ≤ 3 * T.card) (u0 : ℂ) (hu0 : ‖u0‖ ≤ 1/2) :
    Real.exp (-(20 * M^2 / n)) ≤ ‖∏ i, (σ * qq u0 - z i)‖ := by
  classical
  have hσn : ‖σ‖ = 1 := by rcases hσ with rfl | rfl <;> simp
  have hv : ∀ i, ‖(z i)^2 - 100‖ = 1 := hz
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hM0 : (1:ℝ) ≤ M := by exact_mod_cast hM1
  have hMn' : (10:ℝ)^4 * M^2 < n := by exact_mod_cast hMn
  have hk' : (n:ℝ) ≤ 3 * T.card := by exact_mod_cast hk
  by_cases hbig : 1 ≤ ‖∏ i, (σ * qq u0 - z i)‖
  · refine le_trans ?_ hbig
    rw [← Real.exp_zero]; apply Real.exp_le_exp.mpr
    have : 0 ≤ 20 * (M:ℝ)^2 / n := by positivity
    linarith
  push Not at hbig
  obtain ⟨S, s1, s2, s3, s4, s5⟩ := exists_clopen hn z (σ * qq u0) hbig.le
  set I : Finset (Fin n) := Finset.univ.filter (fun i => z i ∈ S) with hI
  have hIc : I.card ≤ M := hM I _ (fun i hi => s5 i (Finset.mem_filter.mp hi).2)
  have hIc' : (I.card : ℝ) ≤ M := by exact_mod_cast hIc
  set δ : ℝ := 10 * M / n with hδ
  have hδ0 : 0 < δ := by positivity
  set v : Fin n → ℂ := fun i => (z i)^2 - 100 with hvdef
  set a : Fin n → ℂ := fun i => if i ∈ I then ((1 + δ : ℝ) : ℂ) * v i else v i with ha
  set f : Fin n → ℂ → ℂ := fun i u => if i ∈ T then (u - a i) / (qq u + qq (v i)) else qq u + qq (v i) with hf
  have hv1 : ∀ i, ‖v i‖ = 1 := hv
  have hzT : ∀ i ∈ T, z i = σ * qq (v i) := fun i hi => (hT i).mp hi
  have hzT' : ∀ i, i ∉ T → z i = -σ * qq (v i) := fun i hi =>
    sgn_choice (hz i) σ hσ (fun h => hi ((hT i).mpr h))
  have hsame : ∀ i ∈ T, ∀ u : ℂ, ‖u‖ ≤ 1 → ‖σ * qq u - z i‖ = ‖u - v i‖ / ‖qq u + qq (v i)‖ := by
    intro i hi u hu
    conv_lhs => rw [hzT i hi]
    exact factor_same hσn (by linarith) (by rw [hv1 i]; norm_num)
  have hopp : ∀ i, i ∉ T → ∀ u : ℂ, ‖σ * qq u - z i‖ = ‖qq u + qq (v i)‖ := by
    intro i hi u
    conv_lhs => rw [hzT' i hi]
    exact factor_opp hσn
  have hle : ∀ u : ℂ, ‖u‖ ≤ 1 → ‖∏ i, (σ * qq u - z i)‖ ≤ ‖∏ i, f i u‖ := by
    intro u hu
    rw [norm_prod, norm_prod]
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
    by_cases hi : i ∈ T
    · rw [hsame i hi u hu]
      simp only [hf, if_pos hi, norm_div]
      gcongr
      simp only [ha]
      split_ifs
      · exact dist_shift hu (hv1 i) hδ0.le
      · exact le_rfl
    · rw [hopp i hi u]; simp only [hf, if_neg hi]; exact le_rfl
  have hcost : ‖∏ i, f i u0‖ ≤ (1 + 2*δ)^M * ‖∏ i, (σ * qq u0 - z i)‖ := by
    have h1 : ‖∏ i, f i u0‖ ≤ ∏ i, ((if i ∈ I then (1 + 2*δ) else 1) * ‖σ * qq u0 - z i‖) := by
      rw [norm_prod]
      refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
      by_cases hi : i ∈ T
      · rw [hsame i hi u0 (by linarith)]
        simp only [hf, if_pos hi, norm_div]
        rw [← mul_div_assoc]
        gcongr
        simp only [ha]
        split_ifs
        · exact cost_factor hu0 (hv1 i) hδ0.le
        · rw [one_mul]
      · rw [hopp i hi u0]; simp only [hf, if_neg hi]
        have : 1 ≤ (if i ∈ I then (1 + 2*δ) else 1) := by split_ifs <;> linarith
        exact le_mul_of_one_le_left (norm_nonneg _) this
    have h9 : ∏ i, (if i ∈ I then (1 + 2*δ) else 1) = (1 + 2*δ)^I.card := by
      rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
    rw [Finset.prod_mul_distrib, ← norm_prod, h9] at h1
    refine h1.trans ?_
    gcongr
    linarith
  -- it suffices that the modified function has modulus at least one at `u0`
  suffices hF1 : 1 ≤ ‖∏ i, f i u0‖ by
    have h1 : (1 + 2*δ)^M ≤ Real.exp (20 * M^2 / n) := by
      calc (1 + 2*δ)^M ≤ (Real.exp (2*δ))^M := by
            gcongr; linarith [Real.add_one_le_exp (2*δ)]
        _ = _ := by rw [← Real.exp_nat_mul, hδ]; congr 1; ring
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    calc 1 ≤ _ := hF1.trans hcost
      _ ≤ Real.exp (20 * M^2 / n) * ‖∏ i, (σ * qq u0 - z i)‖ := by gcongr
      _ = _ := mul_comm _ _
  have hqc : ∀ u : ℂ, ‖u‖ < 100 → ContinuousAt (fun u => σ * qq u) u := fun u hu =>
    continuousAt_const.mul (qq_deriv hu).continuousAt
  set K : Set ℂ := Metric.closedBall 0 1 ∩ (fun u => σ * qq u) ⁻¹' S with hK
  have hKc : IsCompact K := by
    refine (isCompact_closedBall (0:ℂ) 1).of_isClosed_subset ?_ Set.inter_subset_left
    refine ContinuousOn.preimage_isClosed_of_isClosed ?_ Metric.isClosed_closedBall s2.isClosed
    intro u hu
    have : ‖u‖ ≤ 1 := by simpa using hu
    exact (hqc u (by linarith)).continuousWithinAt
  have hu0K : u0 ∈ K := ⟨by simp; linarith, s1⟩
  have hfd : ∀ i, ∀ u : ℂ, ‖u‖ < 100 → DifferentiableAt ℂ (f i) u := by
    intro i u hu
    have h1 : DifferentiableAt ℂ (fun u => qq u + qq (v i)) u :=
      (qq_deriv hu).differentiableAt.add_const _
    by_cases hi : i ∈ T
    · have : f i = fun u => (u - a i) / (qq u + qq (v i)) := by funext u; simp only [hf, if_pos hi]
      rw [this]
      exact (differentiableAt_id.sub_const _).div h1 (qq_add_ne hu (by rw [hv1 i]; norm_num))
    · have : f i = fun u => (qq u + qq (v i)) := by funext u; simp only [hf, if_neg hi]
      rw [this]; exact h1
  have hFd : ∀ u : ℂ, ‖u‖ < 100 → DifferentiableAt ℂ (fun u => ∏ i, f i u) u := by
    intro u hu
    exact DifferentiableAt.fun_finset_prod fun i _ => hfd i u hu
  obtain ⟨p, hpK, hmin1, hmin2⟩ := exists_min_pt (F := fun u => ∏ i, f i u) hKc ⟨u0, hu0K⟩ (by
    intro u hu
    have : ‖u‖ ≤ 1 := by simpa using hu.1
    exact (hFd u (by linarith)).continuousAt.continuousWithinAt)
  refine le_trans ?_ (hmin1 u0 hu0K)
  by_contra hlt
  push Not at hlt
  have hp1 : ‖p‖ ≤ 1 := by simpa using hpK.1
  have hp100 : ‖p‖ < 100 := by linarith
  have hPlt : ‖∏ i, (σ * qq p - z i)‖ < 1 := lt_of_le_of_lt (hle p hp1) hlt
  have hpa : ∀ i ∈ T, p - a i ≠ 0 := by
    intro i hi h
    have hpe : p = a i := sub_eq_zero.mp h
    simp only [ha] at hpe
    split_ifs at hpe with hiI
    · have := congrArg norm hpe
      rw [norm_mul, hv1 i, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at this
      linarith
    · apply hiI
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hzT i hi, ← hpe]; exact hpK.2
  have hqne : ∀ i, qq p + qq (v i) ≠ 0 := fun i => qq_add_ne hp100 (by rw [hv1 i]; norm_num)
  have hfne : ∀ i, f i p ≠ 0 := by
    intro i
    by_cases hi : i ∈ T
    · simp only [hf, if_pos hi]; exact div_ne_zero (hpa i hi) (hqne i)
    · simp only [hf, if_neg hi]; exact hqne i
  have hFp : (∏ i, f i p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hfne i
  have hnear : ∀ᶠ w in nhds p, ‖w‖ ≤ 1 → w ∈ K := by
    have h1 : ContinuousAt (fun u => ‖∏ i, (σ * qq u - z i)‖) p := by
      have h2 : ContinuousAt (fun w : ℂ => ‖∏ i, (w - z i)‖) (σ * qq p) := by fun_prop
      exact ContinuousAt.comp (f := fun u => σ * qq u) h2 (hqc p hp100)
    filter_upwards [h1.eventually_lt continuousAt_const hPlt, (hqc p hp100).eventually (s4 _ hpK.2)]
      with w hw1 hw2 hw3
    exact ⟨by simpa using hw3, hw2 (le_of_lt hw1)⟩
  rcases lt_or_eq_of_le hp1 with hin | hon
  · -- interior minimum
    have han : AnalyticAt ℂ (fun u => ∏ i, f i u) p := by
      have : DifferentiableOn ℂ (fun u => ∏ i, f i u) (Metric.ball 0 100) := by
        intro u hu
        exact (hFd u (by simpa using hu)).differentiableWithinAt
      exact this.analyticAt (Metric.isOpen_ball.mem_nhds (by simpa using hp100))
    refine no_int_min han hFp ?_
    have hop : ∀ᶠ w in nhds p, ‖w‖ < 1 := continuous_norm.continuousAt.eventually_lt continuousAt_const hin
    filter_upwards [hnear, hop] with w h1 h2
    exact ⟨hmin1 w (h1 h2.le), hmin2 w (h1 h2.le)⟩
  · -- boundary minimum
    set L : ℂ := ∑ i, logDeriv (f i) p with hL
    have hLd : HasDerivAt (fun u => ∏ i, f i u) ((∏ i, f i p) * L) p := by
      have h1 := (hFd p hp100).hasDerivAt
      have h2 := logDeriv_prod (s := Finset.univ) (f := f) (x := p) (fun i _ => hfne i)
        (fun i _ => hfd i p hp100)
      refine h1.congr_deriv ?_
      rw [logDeriv_apply] at h2
      rw [hL, ← h2]; field_simp
    refine radial_dec hLd hFp ?_ ?_
    · set Q : Fin n → ℂ := fun i => 1 / (2 * qq p) / (qq p + qq (v i)) with hQ
      have hQb : ∀ i, |(p * Q i).re| ≤ 1/300 := by
        intro i
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, hon, one_mul, hQ, norm_div, norm_div, norm_mul, norm_one]
        have h1 := (qq_add hp1 (hv1 i).le).1
        have h2 := (qq_add hp1 hp1).1
        have h3 : ‖qq p + qq p‖ = ‖(2:ℂ)‖ * ‖qq p‖ := by rw [← two_mul, norm_mul]
        rw [← h3, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have hterm : ∀ i, (if i ∈ T then (1/2:ℝ) else 0) - (if i ∈ I then (1/2 + 1/δ) else 0) - 1/300 ≤
          (p * logDeriv (f i) p).re := by
        intro i
        have hb := abs_le.mp (hQb i)
        have hg : HasDerivAt (fun u => qq u + qq (v i)) (1 / (2 * qq p)) p := (qq_deriv hp100).add_const _
        have hIn : 0 ≤ (if i ∈ I then (1/2 + 1/δ) else 0) := by split_ifs <;> positivity
        by_cases hi : i ∈ T
        · have h1 : f i = fun u => (u - a i) / (qq u + qq (v i)) := by funext u; simp only [hf, if_pos hi]
          have h2 : logDeriv (f i) p = 1/(p - a i) - Q i := by
            have h3 := ((hasDerivAt_id p).sub_const (a i)).div hg (hqne i)
            have h4 : HasDerivAt (f i) ((1 * (qq p + qq (v i)) - (p - a i) * (1 / (2 * qq p))) /
                (qq p + qq (v i))^2) p := by rw [h1]; exact h3
            rw [logDeriv_apply, h4.deriv]
            simp only [h1, hQ]
            have q1 := hpa i hi
            have q2 := hqne i
            have q3 : qq p ≠ 0 := by
              intro h; have := qq_re hp100; rw [h] at this; simp at this
            field_simp
          rw [h2, mul_sub, Complex.sub_re, if_pos hi]
          by_cases hiI : i ∈ I
          · rw [if_pos hiI]
            have h5 : |(p * (1/(p - a i))).re| ≤ 1/δ := by
              refine (Complex.abs_re_le_norm _).trans ?_
              rw [norm_mul, hon, one_mul, norm_div, norm_one]
              apply one_div_le_one_div_of_le hδ0
              have h6 : a i = ((1 + δ : ℝ) : ℂ) * v i := by simp only [ha, if_pos hiI]
              have h7 := norm_sub_norm_le (a i) p
              rw [norm_sub_rev, h6, norm_mul, hv1 i, Complex.norm_real, Real.norm_of_nonneg (by linarith), hon] at h7
              rw [h6]; linarith
            have := (abs_le.mp h5).1
            linarith [hb.2]
          · rw [if_neg hiI]
            have h6 : a i = v i := by simp only [ha, if_neg hiI]
            have h7 := hpa i hi
            rw [h6] at h7 ⊢
            rw [re_half hon (hv1 i) (sub_ne_zero.mp h7)]
            linarith [hb.2]
        · have h1 : f i = fun u => (qq u + qq (v i)) := by funext u; simp only [hf, if_neg hi]
          have h2 : logDeriv (f i) p = Q i := by
            rw [logDeriv_apply, h1, hg.deriv]
          rw [h2, if_neg hi]
          linarith [hb.1]
      have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
      rw [← Complex.re_sum, ← Finset.mul_sum, ← hL] at hs
      refine lt_of_lt_of_le ?_ hs
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem,
        Finset.univ_inter, Finset.univ_inter]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h1 : (I.card : ℝ) * (1/2 + 1/δ) ≤ M * (1/2 + 1/δ) := by gcongr
      have h2 : (M:ℝ) * (1/δ) = n/10 := by rw [hδ]; field_simp
      have h3 : (M:ℝ) ≤ M^2 := by nlinarith
      nlinarith
    · have hct : Filter.Tendsto (fun t : ℝ => ((1 - t : ℝ) : ℂ) * p) (nhds 0) (nhds p) := by
        have : Continuous (fun t : ℝ => ((1 - t : ℝ) : ℂ) * p) := by fun_prop
        simpa using this.tendsto 0
      have h1 := (hct.eventually hnear).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
      have h2 : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), t < 1 :=
        (eventually_lt_nhds one_pos).filter_mono nhdsWithin_le_nhds
      filter_upwards [h1, h2, self_mem_nhdsWithin] with t h3 h4 h5
      have h5' : 0 < t := h5
      refine hmin1 _ (h3 ?_)
      rw [norm_mul, hon, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith

lemma int_exp (m : ℤ) : ∫ t in (0:ℝ)..(2*Real.pi), Complex.exp (((m:ℂ) * Complex.I) * t) =
    if m = 0 then ((2*Real.pi : ℝ) : ℂ) else 0 := by
  split_ifs with h
  · simp [h]
  · rw [integral_exp_mul_complex (by simp [h])]
    have h1 : (m:ℂ) * Complex.I * ((2*Real.pi : ℝ) : ℂ) = (m:ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [h1, Complex.exp_int_mul_two_pi_mul_I]; simp

/-- Fourier coefficients of `log |u - v|` on `|u| = 1/2`. -/
lemma fourier_log {v : ℂ} (hv : ‖v‖ = 1) (l : ℕ) :
    ∫ t in (0:ℝ)..(2*Real.pi), ((Real.log ‖(1/2 : ℂ) * Complex.exp (t * Complex.I) - v‖ : ℝ) : ℂ) *
      Complex.exp (-(l:ℂ) * Complex.I * t) =
    if l = 0 then 0 else - (Real.pi / l) * ((starRingEnd ℂ) v / 2)^l := by
  set c : ℂ := (starRingEnd ℂ) v / 2 with hc
  have hcn : ‖c‖ = 1/2 := by rw [hc, norm_div, Complex.norm_conj, hv]; norm_num
  have hcn' : ‖(starRingEnd ℂ) c‖ = 1/2 := by rw [Complex.norm_conj, hcn]
  have hv0 : v ≠ 0 := by intro h; simp [h] at hv
  set f : ℕ → ℝ → ℂ := fun k t => -(1/(2*k)) * (c^k * Complex.exp ((((k:ℤ) - l : ℤ) : ℂ) * Complex.I * t)
      + (starRingEnd ℂ) c ^ k * Complex.exp (((-(k:ℤ) - l : ℤ) : ℂ) * Complex.I * t)) with hf
  have hexpn : ∀ (m : ℤ) (t : ℝ), ‖Complex.exp ((m:ℂ) * Complex.I * t)‖ = 1 := by
    intro m t
    have : (m:ℂ) * Complex.I * t = ((m * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hsum : ∀ t : ℝ, HasSum (fun k => f k t) (((Real.log ‖(1/2 : ℂ) * Complex.exp (t * Complex.I) - v‖ : ℝ) : ℂ) *
      Complex.exp (-(l:ℂ) * Complex.I * t)) := by
    intro t
    set x : ℂ := c * Complex.exp (t * Complex.I) with hx
    have hxn : ‖x‖ = 1/2 := by rw [hx, norm_mul, hcn, Complex.norm_exp_ofReal_mul_I]; norm_num
    have h1 := Complex.hasSum_taylorSeries_neg_log (z := x) (by rw [hxn]; norm_num)
    have h2 := Complex.hasSum_taylorSeries_neg_log (z := (starRingEnd ℂ) x) (by rw [Complex.norm_conj, hxn]; norm_num)
    have h3 := ((h1.add h2).mul_left (-(1/2) : ℂ)).mul_right (Complex.exp (-(l:ℂ) * Complex.I * t))
    have e1 : ‖(1/2 : ℂ) * Complex.exp (t * Complex.I) - v‖ = ‖1 - x‖ := by
      have : (1/2 : ℂ) * Complex.exp (t * Complex.I) - v = -v * (1 - x) := by
        have hvv : v * (starRingEnd ℂ) v = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hv]; simp
        rw [hx, hc]; linear_combination (-(1/2) * Complex.exp (t * Complex.I)) * hvv
      rw [this, norm_mul, norm_neg, hv, one_mul]
    have hre : 0 < (1 - x).re := by
      have := (abs_le.mp (Complex.abs_re_le_norm x)).2
      simp; linarith
    have e2 : -Complex.log (1 - x) + -Complex.log (1 - (starRingEnd ℂ) x) = -(2 * ((Real.log ‖1 - x‖ : ℝ) : ℂ)) := by
      have harg : (1 - x).arg ≠ Real.pi := by
        intro h; rw [Complex.arg_eq_pi_iff] at h; linarith [h.1]
      have : (1 - (starRingEnd ℂ) x) = (starRingEnd ℂ) (1 - x) := by simp
      rw [this, Complex.log_conj _ harg, ← Complex.log_re]
      apply Complex.ext <;> simp <;> ring
    rw [e2] at h3
    rw [e1]
    have e3 : ((Real.log ‖1 - x‖ : ℝ) : ℂ) * Complex.exp (-(l:ℂ) * Complex.I * t) =
      -(1/2) * -(2 * ((Real.log ‖1 - x‖ : ℝ) : ℂ)) * Complex.exp (-(l:ℂ) * Complex.I * t) := by ring
    rw [e3]
    have hfe : (fun k => f k t) = fun k : ℕ => -(1/2) * (x^k/(k:ℂ) + (starRingEnd ℂ) x^k/(k:ℂ)) *
        Complex.exp (-(l:ℂ) * Complex.I * t) := by
      funext k
      simp only [hf]
      have a1 : Complex.exp ((((k:ℤ) - l : ℤ) : ℂ) * Complex.I * t) =
          Complex.exp (t * Complex.I)^k * Complex.exp (-(l:ℂ) * Complex.I * t) := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
      have a2 : Complex.exp (((-(k:ℤ) - l : ℤ) : ℂ) * Complex.I * t) =
          (starRingEnd ℂ) (Complex.exp (t * Complex.I))^k * Complex.exp (-(l:ℂ) * Complex.I * t) := by
        rw [← Complex.exp_conj, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1
        simp; ring
      rw [a1, a2, hx, map_mul, mul_pow, mul_pow]
      by_cases hk : (k:ℂ) = 0
      · simp [hk]
      · field_simp
    rw [hfe]; exact h3
  have hbound : ∀ k t, ‖f k t‖ ≤ (1/2)^k := by
    intro k t
    simp only [hf]
    rw [norm_mul]
    have b1 : ‖-(1/(2*(k:ℂ)))‖ ≤ 1/2 := by
      rw [norm_neg, norm_div, norm_mul, Complex.norm_natCast, norm_one]
      rcases Nat.eq_zero_or_pos k with h | h
      · simp [h]
      · have : (1:ℝ) ≤ k := by exact_mod_cast h
        have h2 : ‖(2:ℂ)‖ = 2 := by norm_num
        rw [h2, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have b2 : ‖c^k * Complex.exp ((((k:ℤ) - l : ℤ) : ℂ) * Complex.I * t)
      + (starRingEnd ℂ) c ^ k * Complex.exp (((-(k:ℤ) - l : ℤ) : ℂ) * Complex.I * t)‖ ≤ 2 * (1/2)^k := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, hexpn, hexpn, norm_pow, norm_pow, hcn, hcn']; linarith
    calc _ ≤ (1/2 : ℝ) * (2 * (1/2)^k) := by gcongr
      _ = _ := by ring
  have hfc : ∀ k, Continuous (f k) := by intro k; simp only [hf]; fun_prop
  have hint := intervalIntegral.hasSum_integral_of_dominated_convergence (a := 0) (b := 2*Real.pi)
    (μ := MeasureTheory.volume) (F := f) (fun k _ => (1/2:ℝ)^k)
    (fun k => (hfc k).aestronglyMeasurable) (fun k => Filter.Eventually.of_forall fun t _ => hbound k t)
    (Filter.Eventually.of_forall fun t _ => summable_geometric_of_lt_one (by norm_num) (by norm_num))
    (by simp) (Filter.Eventually.of_forall fun t _ => hsum t)
  have hterm : ∀ k, ∫ t in (0:ℝ)..(2*Real.pi), f k t = if k = l then
      (if l = 0 then 0 else - (Real.pi / l) * c^l) else 0 := by
    intro k
    simp only [hf]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, int_exp, int_exp]
    by_cases hk : k = l
    · subst hk
      by_cases h0 : k = 0
      · simp [h0]
      · have : ¬ (-(k:ℤ) - k = 0) := by omega
        simp only [sub_self, if_true, if_neg this, if_neg h0]
        have : (k:ℂ) ≠ 0 := by exact_mod_cast h0
        push_cast
        field_simp
        ring
    · have h1 : ¬ ((k:ℤ) - l = 0) := by omega
      rw [if_neg h1, if_neg hk]
      by_cases h0 : k = 0
      · simp [h0]
      · have : ¬ (-(k:ℤ) - l = 0) := by omega
        rw [if_neg this]; simp
  simp_rw [hterm] at hint
  exact hint.unique (hasSum_ite_eq l _)

lemma taylor_err {n : ℕ} {u : ℂ} (hu : ‖u‖ ≤ 1/2) (v : Fin n → ℂ) (hv : ∀ i, ‖v i‖ = 1) (s : Fin n → ℝ) (L : ℝ)
    (hL : ∀ l : ℕ, ‖∑ i, (s i : ℂ) * v i ^ l‖ ≤ L * 4^l) :
    |∑ i, s i * (Real.log ‖qq u + qq (v i)‖ - Real.log 20)| ≤ L/7 := by
  set G : ℂ → ℂ := fun w => Complex.log ((qq u + qq w)/20) with hG
  have hre : ∀ w : ℂ, ‖w‖ < 100 → 0 < ((qq u + qq w)/20).re := by
    intro w hw
    have h1 := qq_re (u := u) (by linarith)
    have h2 := qq_re hw
    have : ((qq u + qq w)/20).re = ((qq u).re + (qq w).re)/20 := by
      have h20 : (20:ℂ) = ((20:ℝ):ℂ) := by norm_num
      rw [h20, Complex.div_ofReal_re, Complex.add_re]
    rw [this]; positivity
  have hd : DifferentiableOn ℂ G (Metric.ball 0 100) := by
    intro w hw
    have hw' : ‖w‖ < 100 := by simpa using hw
    have h1 : DifferentiableAt ℂ (fun w => (qq u + qq w)/20) w :=
      ((qq_deriv hw').differentiableAt.const_add _).div_const _
    exact (h1.clog (Or.inl (hre w hw'))).differentiableWithinAt
  have hbd : ∀ w ∈ Metric.sphere (0:ℂ) 16, ‖G w‖ ≤ 1/10 := by
    intro w hw
    have hw' : ‖w‖ = 16 := by simpa using hw
    have h1 := qq_near (u := u) (by linarith)
    have h2 := qq_near (u := w) (by linarith)
    set y : ℂ := (qq u + qq w)/20 - 1 with hy
    have hyn : ‖y‖ ≤ 33/400 := by
      have e : y = ((qq u - 10) + (qq w - 10))/20 := by rw [hy]; ring
      rw [e, norm_div]
      have h20 : ‖(20:ℂ)‖ = 20 := by norm_num
      rw [h20, div_le_iff₀ (by norm_num)]
      exact (norm_add_le _ _).trans (by linarith)
    have h3 := Complex.norm_log_one_add_le (z := y) (by linarith)
    have e2 : 1 + y = (qq u + qq w)/20 := by rw [hy]; ring
    rw [e2] at h3
    refine h3.trans ?_
    have h4 : (1 - ‖y‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have h5 : ‖y‖^2 ≤ (33/400)^2 := by gcongr
    have h6 : ‖y‖^2 * (1-‖y‖)⁻¹ ≤ (33/400)^2 * 2 := by
      apply mul_le_mul h5 h4 (inv_nonneg.mpr (by linarith)) (by positivity)
    linarith
  have hder : ∀ l, ‖iteratedDeriv l G 0‖ ≤ l.factorial * (1/10) / 16^l := by
    intro l
    refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le l (by norm_num) ?_ hbd
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by norm_num)]
    exact hd.mono (Metric.closedBall_subset_ball (by norm_num))
  have hts : ∀ i, HasSum (fun l : ℕ => (l.factorial : ℂ)⁻¹ • (v i - 0)^l • iteratedDeriv l G 0) (G (v i)) :=
    fun i => Complex.hasSum_taylorSeries_on_ball hd (by simp [hv i])
  have hS : HasSum (fun l : ℕ => ∑ i, (s i : ℂ) * ((l.factorial : ℂ)⁻¹ • (v i - 0)^l • iteratedDeriv l G 0))
      (∑ i, (s i : ℂ) * G (v i)) := hasSum_sum fun i _ => (hts i).mul_left _
  have hg : HasSum (fun l : ℕ => L/10 * (1/4:ℝ)^l) (L/10 * (1 - 1/4)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hn := hS.norm_le_of_bounded hg (by
    intro l
    have e : ∑ i, (s i : ℂ) * ((l.factorial : ℂ)⁻¹ • (v i - 0)^l • iteratedDeriv l G 0) =
        (∑ i, (s i : ℂ) * v i ^ l) * ((l.factorial : ℂ)⁻¹ * iteratedDeriv l G 0) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
      simp only [smul_eq_mul, sub_zero]; ring
    rw [e, norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
    have hf : (0:ℝ) < l.factorial := by exact_mod_cast l.factorial_pos
    have h1 : (l.factorial : ℝ)⁻¹ * ‖iteratedDeriv l G 0‖ ≤ (1/10) / 16^l := by
      rw [inv_mul_le_iff₀ hf]; refine (hder l).trans (le_of_eq (by ring))
    have hL0 : 0 ≤ L * 4^l := (norm_nonneg _).trans (hL l)
    calc _ ≤ (L * 4^l) * ((1/10)/16^l) := mul_le_mul (hL l) h1 (by positivity) hL0
      _ = L/10 * (4^l/16^l) := by ring
      _ = _ := by rw [← div_pow]; norm_num)
  have hL0 : 0 ≤ L := by have := (norm_nonneg _).trans (hL 0); simpa using this
  have e : ∑ i, s i * (Real.log ‖qq u + qq (v i)‖ - Real.log 20) = (∑ i, (s i : ℂ) * G (v i)).re := by
    rw [Complex.re_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_ofReal_mul, hG]
    simp only [Complex.log_re]
    have h20 : ‖(20:ℂ)‖ = 20 := by norm_num
    rw [norm_div, h20, Real.log_div (norm_ne_zero_iff.mpr (qq_add_ne (by linarith) (by rw [hv i]; norm_num)))
      (by norm_num)]
  rw [e]
  refine (Complex.abs_re_le_norm _).trans (hn.trans ?_)
  norm_num; linarith

lemma cont_log {v : ℂ} (hv : ‖v‖ = 1) :
    Continuous (fun t : ℝ => Real.log ‖(1/2 : ℂ) * Complex.exp (t * Complex.I) - v‖) := by
  refine Continuous.log (by fun_prop) fun t h => ?_
  rw [norm_eq_zero, sub_eq_zero] at h
  have := congrArg norm h
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, hv] at this
  norm_num at this

lemma two_mul_le_pow (l : ℕ) (hl : 1 ≤ l) : 2 * l ≤ 2^l := by
  induction l, hl using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; omega

/-- The Fourier step. -/
lemma fourier_step {n : ℕ} (v : Fin n → ℂ) (hv : ∀ i, ‖v i‖ = 1) (s : Fin n → ℝ) (c η : ℝ)
    (h : ∀ u : ℂ, ‖u‖ = 1/2 → |∑ i, s i * Real.log ‖u - v i‖ - c| ≤ ∑ i, Real.log ‖u - v i‖ + η)
    (l : ℕ) (hl : 1 ≤ l) : ‖∑ i, (s i : ℂ) * v i ^ l‖ ≤ η * 4^l := by
  have hl0 : l ≠ 0 := by omega
  have hlr : (1:ℝ) ≤ l := by exact_mod_cast hl
  set U : ℝ → ℂ := fun t => (1/2 : ℂ) * Complex.exp (t * Complex.I) with hU
  have hUn : ∀ t, ‖U t‖ = 1/2 := by
    intro t; rw [hU]; simp only; rw [norm_mul, Complex.norm_exp_ofReal_mul_I]; norm_num
  have hcl : ∀ i, Continuous (fun t => Real.log ‖U t - v i‖) := fun i => cont_log (hv i)
  set E : ℝ → ℂ := fun t => Complex.exp (-(l:ℂ) * Complex.I * t) with hE
  have hEc : Continuous E := by rw [hE]; fun_prop
  have hEn : ∀ t, ‖E t‖ = 1 := by
    intro t
    have : -(l:ℂ) * Complex.I * t = ((-(l * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hE]; simp only; rw [this, Complex.norm_exp_ofReal_mul_I]
  have hE0 : ∫ t in (0:ℝ)..(2*Real.pi), E t = 0 := by
    have := int_exp (-(l:ℤ))
    rw [if_neg (by omega)] at this
    rw [← this]
    simp only [hE]; push_cast; rfl
  have hα : ∫ t in (0:ℝ)..(2*Real.pi), ∑ i, Real.log ‖U t - v i‖ = 0 := by
    rw [intervalIntegral.integral_finset_sum fun i _ => (hcl i).intervalIntegrable _ _]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := fourier_log (hv i) 0
    simp only [Nat.cast_zero, neg_zero, zero_mul, Complex.exp_zero, mul_one, if_true] at this
    rw [intervalIntegral.integral_ofReal] at this
    exact_mod_cast this
  have hβ : ∫ t in (0:ℝ)..(2*Real.pi), ((∑ i, s i * Real.log ‖U t - v i‖ - c : ℝ) : ℂ) * E t =
      -(Real.pi / l) / 2^l * (starRingEnd ℂ) (∑ i, (s i : ℂ) * v i ^ l) := by
    have e : ∀ t, ((∑ i, s i * Real.log ‖U t - v i‖ - c : ℝ) : ℂ) * E t =
        (∑ i, (s i : ℂ) * (((Real.log ‖U t - v i‖ : ℝ) : ℂ) * E t)) - (c:ℂ) * E t := by
      intro t; push_cast; rw [sub_mul, Finset.sum_mul]; congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [e]
    have hci : ∀ i, Continuous (fun t => (s i : ℂ) * (((Real.log ‖U t - v i‖ : ℝ) : ℂ) * E t)) := fun i =>
      continuous_const.mul ((Complex.continuous_ofReal.comp (hcl i)).mul hEc)
    have hc2 : Continuous (fun t => (c : ℂ) * E t) := continuous_const.mul hEc
    rw [intervalIntegral.integral_sub
      ((continuous_finset_sum _ fun i _ => hci i).intervalIntegrable _ _)
      (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, hE0, mul_zero, sub_zero,
      intervalIntegral.integral_finset_sum fun i _ => (hci i).intervalIntegrable _ _, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_const_mul]
    have := fourier_log (hv i) l
    rw [if_neg hl0] at this
    simp only [hU, hE]
    rw [this, map_mul, map_pow, Complex.conj_ofReal, div_pow]; ring
  have hle : ‖∫ t in (0:ℝ)..(2*Real.pi), ((∑ i, s i * Real.log ‖U t - v i‖ - c : ℝ) : ℂ) * E t‖ ≤
      ∫ t in (0:ℝ)..(2*Real.pi), (∑ i, Real.log ‖U t - v i‖ + η) := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by positivity) ?_ ?_
    · refine Filter.Eventually.of_forall fun t _ => ?_
      rw [norm_mul, hEn, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact h (U t) (hUn t)
    · exact ((continuous_finset_sum _ fun i _ => hcl i).add continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_add ((continuous_finset_sum _ fun i _ => hcl i).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _), hα, hβ, intervalIntegral.integral_const, norm_mul,
    Complex.norm_conj] at hle
  have hpi := Real.pi_pos
  have e3 : ‖-((Real.pi:ℂ) / l) / 2^l‖ = Real.pi / l / 2^l := by
    rw [norm_div, norm_neg, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg hpi.le]; norm_num
  rw [e3] at hle
  set X := ‖∑ i, (s i : ℂ) * v i ^ l‖ with hX
  simp only [smul_eq_mul, sub_zero, zero_add] at hle
  have h1 : X ≤ η * (2 * l * 2^l) := by
    have : Real.pi / l / 2^l * X = Real.pi * (X / (l * 2^l)) := by field_simp
    rw [this] at hle
    have h2 : X / (l * 2^l) ≤ 2 * η := by
      refine le_of_mul_le_mul_left ?_ hpi
      linarith
    rw [div_le_iff₀ (by positivity)] at h2
    linarith
  have hη : 0 ≤ η := by
    by_contra hneg
    push Not at hneg
    have h3 : 0 ≤ X := norm_nonneg _
    have : 0 < 2 * (l:ℝ) * 2^l := by positivity
    nlinarith
  refine h1.trans ?_
  have h4 : 2 * (l:ℝ) ≤ 2^l := by exact_mod_cast two_mul_le_pow l hl
  have h5 : (4:ℝ)^l = 2^l * 2^l := by rw [← mul_pow]; norm_num
  rw [h5]; gcongr

lemma final_contra {n : ℕ} (hn : 0 < n) (hodd : Odd n) (z : Fin n → ℂ) (hz : ∀ i, z i ∈ twoOvals)
    (M : ℕ) (hM1 : 1 ≤ M)
    (hM : ∀ (S : Finset (Fin n)) c, (∀ i ∈ S, zcomp z i = c) → S.card ≤ M) (hMn : 10^4 * M^2 < n) : False := by
  classical
  set v : Fin n → ℂ := fun i => (z i)^2 - 100 with hvdef
  have hv : ∀ i, ‖v i‖ = 1 := hz
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hMn' : (10:ℝ)^4 * M^2 < n := by exact_mod_cast hMn
  set T1 : Finset (Fin n) := Finset.univ.filter (fun i => z i = 1 * qq (v i)) with hT1
  set T2 : Finset (Fin n) := Finset.univ.filter (fun i => z i = -1 * qq (v i)) with hT2
  have m1 : ∀ i, i ∈ T1 ↔ z i = 1 * qq ((z i)^2-100) := by intro i; simp [hT1, hvdef]
  have m2 : ∀ i, i ∈ T2 ↔ z i = -1 * qq ((z i)^2-100) := by intro i; simp [hT2, hvdef]
  have hcomp : T2 = T1ᶜ := by
    ext i
    rw [Finset.mem_compl, m1, m2]
    constructor
    · intro h1 h2
      have h3 := qq_re (u := v i) (by rw [hv i]; norm_num)
      have h4 := congrArg Complex.re (h1.symm.trans h2)
      simp only [neg_mul, one_mul, Complex.neg_re] at h4
      change -(qq (v i)).re = (qq (v i)).re at h4
      linarith
    · intro h1; exact sgn_choice (hz i) 1 (Or.inl rfl) h1
  have hcard : T1.card + T2.card = n := by
    rw [hcomp, Finset.card_add_card_compl, Fintype.card_fin]
  have hMM : M ≤ M^2 := by nlinarith
  have hbs : ∀ (σ : ℂ) (T : Finset (Fin n)), (σ = 1 ∨ σ = -1) → (∀ i, i ∈ T ↔ z i = σ * qq ((z i)^2-100)) →
      ¬ (2 * n ≤ 3 * T.card) := by
    intro σ T hσ hT hk
    have h1 := big_same z hz σ hσ T hT hk
    have h2 : T.Nonempty := by rw [← Finset.card_pos]; omega
    obtain ⟨i0, hi0⟩ := h2
    have := hM T (zcomp z i0) (fun i hi => h1 i hi i0 hi0)
    omega
  have b1 := hbs 1 T1 (Or.inl rfl) m1
  have b2 := hbs (-1) T2 (Or.inr rfl) m2
  set ε : ℝ := 20 * M^2 / n with hε
  have hε0 : 0 ≤ ε := by positivity
  have hε1 : ε ≤ 1/500 := by rw [hε, div_le_div_iff₀ hn0 (by norm_num)]; linarith
  set s : Fin n → ℝ := fun i => if i ∈ T1 then 1 else -1 with hs
  have hune : ∀ u : ℂ, ‖u‖ ≤ 1/2 → ∀ i, ‖u - v i‖ ≠ 0 := by
    intro u hu i h
    rw [norm_eq_zero, sub_eq_zero] at h
    have := hv i; rw [← h] at this; linarith
  have hlog1 : ∀ u : ℂ, ‖u‖ ≤ 1/2 → Real.log ‖∏ i, (1 * qq u - z i)‖ =
      (∑ i, Real.log ‖u - v i‖ + ∑ i, s i * Real.log ‖u - v i‖)/2 - ∑ i, s i * Real.log ‖qq u + qq (v i)‖ := by
    intro u hu
    have hqn : ∀ i, ‖qq u + qq (v i)‖ ≠ 0 := fun i =>
      norm_ne_zero_iff.mpr (qq_add_ne (by linarith) (by rw [hv i]; norm_num))
    have hfac : ∀ i, Real.log ‖1 * qq u - z i‖ = (Real.log ‖u - v i‖ + s i * Real.log ‖u - v i‖)/2
        - s i * Real.log ‖qq u + qq (v i)‖ ∧ ‖1 * qq u - z i‖ ≠ 0 := by
      intro i
      by_cases hi : i ∈ T1
      · have h1 : ‖1 * qq u - z i‖ = ‖u - v i‖ / ‖qq u + qq (v i)‖ := by
          conv_lhs => rw [(m1 i).mp hi]
          exact factor_same (by simp) (by linarith) (by have := hv i; simp only [hvdef] at this; rw [this]; norm_num)
        rw [h1, Real.log_div (hune u hu i) (hqn i)]
        simp only [hs, if_pos hi]
        exact ⟨by ring, div_ne_zero (hune u hu i) (hqn i)⟩
      · have h1 : ‖1 * qq u - z i‖ = ‖qq u + qq (v i)‖ := by
          conv_lhs => rw [(m2 i).mp (by rw [hcomp]; exact Finset.mem_compl.mpr hi)]
          exact factor_opp (σ := 1) (by simp)
        rw [h1]; simp only [hs, if_neg hi]
        exact ⟨by ring, hqn i⟩
    rw [norm_prod, Real.log_prod (fun i _ => (hfac i).2), Finset.sum_congr rfl (fun i _ => (hfac i).1),
      Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib]
  have hlog2 : ∀ u : ℂ, ‖u‖ ≤ 1/2 → Real.log ‖∏ i, (-1 * qq u - z i)‖ =
      (∑ i, Real.log ‖u - v i‖ - ∑ i, s i * Real.log ‖u - v i‖)/2 + ∑ i, s i * Real.log ‖qq u + qq (v i)‖ := by
    intro u hu
    have hqn : ∀ i, ‖qq u + qq (v i)‖ ≠ 0 := fun i =>
      norm_ne_zero_iff.mpr (qq_add_ne (by linarith) (by rw [hv i]; norm_num))
    have hfac : ∀ i, Real.log ‖-1 * qq u - z i‖ = (Real.log ‖u - v i‖ - s i * Real.log ‖u - v i‖)/2
        + s i * Real.log ‖qq u + qq (v i)‖ ∧ ‖-1 * qq u - z i‖ ≠ 0 := by
      intro i
      by_cases hi : i ∈ T1
      · have h1 : ‖-1 * qq u - z i‖ = ‖qq u + qq (v i)‖ := by
          conv_lhs => rw [(m1 i).mp hi]
          have := factor_opp (σ := -1) (u := u) (v := v i) (by simp)
          rw [neg_neg] at this; exact this
        rw [h1]; simp only [hs, if_pos hi]
        exact ⟨by ring, hqn i⟩
      · have h1 : ‖-1 * qq u - z i‖ = ‖u - v i‖ / ‖qq u + qq (v i)‖ := by
          conv_lhs => rw [(m2 i).mp (by rw [hcomp]; exact Finset.mem_compl.mpr hi)]
          exact factor_same (by simp) (by linarith) (by have := hv i; simp only [hvdef] at this; rw [this]; norm_num)
        rw [h1, Real.log_div (hune u hu i) (hqn i)]
        simp only [hs, if_neg hi]
        exact ⟨by ring, div_ne_zero (hune u hu i) (hqn i)⟩
    rw [norm_prod, Real.log_prod (fun i _ => (hfac i).2), Finset.sum_congr rfl (fun i _ => (hfac i).1),
      Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib]
  have hlow : ∀ (x : ℝ), Real.exp (-ε) ≤ x → -ε ≤ Real.log x := fun x hx =>
    (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) hx)).mpr hx
  have hmain : ∀ u : ℂ, ‖u‖ ≤ 1/2 →
      |∑ i, s i * Real.log ‖u - v i‖ - 2 * ∑ i, s i * Real.log ‖qq u + qq (v i)‖| ≤
        ∑ i, Real.log ‖u - v i‖ + 2 * ε := by
    intro u hu
    have k1 := hlow _ (shift hn z hz 1 (Or.inl rfl) T1 m1 M hM1 hM hMn (by omega) u hu)
    have k2 := hlow _ (shift hn z hz (-1) (Or.inr rfl) T2 m2 M hM1 hM hMn (by omega) u hu)
    rw [hlog1 u hu] at k1
    rw [hlog2 u hu] at k2
    rw [abs_le]; constructor <;> linarith
  -- the normalized supremum of the signed power sums
  set D : ℕ → ℂ := fun l => ∑ i, (s i : ℂ) * v i ^ l with hD
  have hDn : ∀ l, ‖D l‖ ≤ n := by
    intro l
    refine (norm_sum_le _ _).trans ?_
    have : ∀ i ∈ (Finset.univ : Finset (Fin n)), ‖(s i : ℂ) * v i ^ l‖ ≤ 1 := by
      intro i _
      rw [norm_mul, norm_pow, hv i, one_pow, mul_one, Complex.norm_real]
      simp only [hs]; split_ifs <;> simp
    refine (Finset.sum_le_sum this).trans (by simp)
  have hbdd : BddAbove (Set.range fun l => ‖D l‖ / 4^l) := by
    refine ⟨n, ?_⟩
    rintro x ⟨l, rfl⟩
    refine (div_le_self (norm_nonneg _) (one_le_pow₀ (by norm_num))).trans (hDn l)
  set L : ℝ := ⨆ l, ‖D l‖ / 4^l with hLdef
  have hL : ∀ l, ‖D l‖ ≤ L * 4^l := by
    intro l
    rw [← div_le_iff₀ (by positivity)]
    exact le_ciSup hbdd l
  have hL0 : 0 ≤ L := by have := (norm_nonneg _).trans (hL 0); simpa using this
  set d0 : ℝ := ∑ i, s i with hd0
  have hte : ∀ u : ℂ, ‖u‖ ≤ 1/2 → |∑ i, s i * Real.log ‖qq u + qq (v i)‖ - d0 * Real.log 20| ≤ L/7 := by
    intro u hu
    have := taylor_err hu v hv s L hL
    simp_rw [mul_sub] at this
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at this
    exact this
  have hD0 : ‖D 0‖ = |d0| := by
    simp only [hD, pow_zero, mul_one]
    rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
  have hzero : |d0| ≤ ε + L/7 := by
    have h1 := hmain 0 (by simp)
    have h2 := hte 0 (by simp)
    simp only [zero_sub, norm_neg, hv, Real.log_one, mul_zero, Finset.sum_const_zero, zero_add, abs_neg] at h1
    rw [abs_mul, abs_two] at h1
    have h3 : |d0 * Real.log 20| ≤ ε + L/7 := by
      rw [abs_le] at h2 ⊢
      have h1' := abs_le.mp (show |∑ i, s i * Real.log ‖qq 0 + qq (v i)‖| ≤ ε by linarith)
      constructor <;> linarith [h1'.1, h1'.2, h2.1, h2.2]
    have h4 : 1 ≤ Real.log 20 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]; linarith [Real.exp_one_lt_d9]
    rw [abs_mul, abs_of_pos (show 0 < Real.log 20 by linarith)] at h3
    nlinarith [abs_nonneg d0]
  have hpos : ∀ l, 1 ≤ l → ‖D l‖ ≤ (2*ε + 2*L/7) * 4^l := by
    intro l hl
    refine fourier_step v hv s (2 * (d0 * Real.log 20)) _ ?_ l hl
    intro u hu
    have h1 := hmain u hu.le
    have h2 := hte u hu.le
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hLle : L ≤ 2*ε + 2*L/7 := by
    refine ciSup_le fun l => ?_
    rw [div_le_iff₀ (by positivity)]
    rcases Nat.eq_zero_or_pos l with h | h
    · subst h; rw [hD0]; simp; linarith
    · exact hpos l h
  have hfin : |d0| < 1 := by linarith
  have hd0v : d0 = ((2 * T1.card - n : ℤ) : ℝ) := by
    rw [hd0]; simp only [hs]
    rw [Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have : (Finset.univ.filter (fun i => i ∉ T1)) = T2 := by rw [hcomp]; ext i; simp
    rw [this]
    have hc' : (T1.card : ℝ) + T2.card = n := by exact_mod_cast hcard
    simp only [Finset.sum_const, nsmul_eq_mul]
    push_cast; linarith
  rw [hd0v] at hfin
  have h7 : |(2 * T1.card - n : ℤ)| < 1 := by exact_mod_cast hfin
  rw [Int.abs_lt_one_iff] at h7
  obtain ⟨k, hk⟩ := hodd
  omega

lemma upper_bound {n : ℕ} (hn : 0 < n) (hodd : Odd n) (z : Fin n → ℂ) (hz : ∀ i, z i ∈ twoOvals) :
    (Nat.card (ClosedComponents z) : ℝ) ≤ (n : ℝ) + 1 - Real.sqrt (n : ℝ) / 100 := by
  classical
  have := comp_finite hn z
  have := Fintype.ofFinite (ClosedComponents z)
  have : Nonempty (ClosedComponents z) := ⟨zcomp z ⟨0, hn⟩⟩
  obtain ⟨c, hc⟩ := Finite.exists_max (fun c : ClosedComponents z => (Finset.univ.filter (fun i => zcomp z i = c)).card)
  set M := (Finset.univ.filter (fun i => zcomp z i = c)).card with hMdef
  have hM : ∀ (S : Finset (Fin n)) c, (∀ i ∈ S, zcomp z i = c) → S.card ≤ M := by
    intro S c' h
    refine le_trans (Finset.card_le_card fun i hi => ?_) (hc c')
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h i hi⟩
  have hM1 : 1 ≤ M := by
    have := hM {⟨0, hn⟩} (zcomp z ⟨0, hn⟩) (by simp)
    simpa using this
  have h1 := comp_card_le hn z (Finset.univ.filter (fun i => zcomp z i = c)) c (fun i hi => (Finset.mem_filter.mp hi).2)
  rw [← hMdef] at h1
  have h2 : n ≤ 10^4 * M^2 := by
    by_contra h
    exact final_contra hn hodd z hz M hM1 hM (not_le.mp h)
  have h2' : (n:ℝ) ≤ (100 * M)^2 := by
    have : (n:ℝ) ≤ 10^4 * M^2 := by exact_mod_cast h2
    linarith
  have h3 : Real.sqrt n ≤ 100 * M := Real.sqrt_le_iff.mpr ⟨by positivity, h2'⟩
  have h4 : (Nat.card (ClosedComponents z) : ℝ) + M ≤ n + 1 := by exact_mod_cast h1
  linarith

end Prove2MeErdosLemniscateComponentDeficit.Proof_odd_degree_component_bounds

open Prove2MeErdosLemniscateComponentDeficit.Proof_odd_degree_component_bounds

theorem Prove2MeErdosLemniscateComponentDeficit.odd_degree_component_bounds :
    IsCompact twoOvals ∧
    Filter.Tendsto (fun k : ℕ => feketeDiameter twoOvals (k + 2)) Filter.atTop (nhds (1 : ℝ)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → Odd n →
      (∀ z : Fin n → ℂ, (∀ i, z i ∈ twoOvals) →
        Finite (ClosedComponents z) ∧
        (Nat.card (ClosedComponents z) : ℝ) ≤ (n : ℝ) + 1 - Real.sqrt (n : ℝ) / 100) ∧
      ∃ z : Fin n → ℂ, (∀ i, z i ∈ twoOvals) ∧ Function.Injective z ∧
        Finite (ClosedComponents z) ∧
        (n : ℝ) - C * Real.sqrt (n : ℝ) ≤ (Nat.card (ClosedComponents z) : ℝ) := by
  refine ⟨ovals_compact, fekete_tendsto, ?_⟩
  obtain ⟨C, hC, h⟩ := construction
  refine ⟨C, hC, fun n hn hodd => ⟨fun z hz => ⟨comp_finite hn z, upper_bound hn hodd z hz⟩, ?_⟩⟩
  obtain ⟨z, h1, h2, h3⟩ := h n hn hodd
  exact ⟨z, h1, h2, comp_finite hn z, h3⟩
