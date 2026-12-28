-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeLebesgueLengths.Proof_chebyshev_not_extremal.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeLebesgueLengths

open Filter Topology Prove2MeLebesgueLengths

namespace Prove2MeLebesgueLengths.Proof_chebyshev_not_extremal

noncomputable def ang (n : ℕ) (a : ℝ) (i : ℕ) : ℝ :=
  ((i : ℝ) * Real.pi + Real.arccos ((-1 : ℝ) ^ i * a)) / (n : ℝ)

noncomputable def FF (θ v : ℝ) : ℝ := Real.sin v / |Real.cos θ - Real.cos v|

lemma arc_mem {a : ℝ} (h1 : -1 < a) (h2 : a < 1) (i : ℕ) :
    0 < Real.arccos ((-1 : ℝ) ^ i * a) ∧ Real.arccos ((-1 : ℝ) ^ i * a) < Real.pi := by
  have h : -1 < (-1 : ℝ) ^ i * a ∧ (-1 : ℝ) ^ i * a < 1 := by
    rcases neg_one_pow_eq_or ℝ i with h | h <;> rw [h] <;> constructor <;> linarith
  exact ⟨Real.arccos_pos.2 h.2, Real.arccos_lt_pi.2 h.1⟩

lemma ang_cell {n : ℕ} (hn : 0 < n) {a : ℝ} (h1 : -1 < a) (h2 : a < 1) (i : ℕ) :
    (i : ℝ) * (Real.pi / n) < ang n a i ∧ ang n a i < ((i : ℝ) + 1) * (Real.pi / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨h3, h4⟩ := arc_mem h1 h2 i
  unfold ang
  constructor
  · rw [← mul_div_assoc]; gcongr; linarith
  · rw [← mul_div_assoc]; gcongr; linarith

lemma ang_mem {n : ℕ} (hn : 0 < n) {a : ℝ} (h1 : -1 < a) (h2 : a < 1) {i : ℕ} (hi : i < n) :
    0 < ang n a i ∧ ang n a i < Real.pi := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨h3, h4⟩ := ang_cell hn h1 h2 i
  have hp := Real.pi_pos
  constructor
  · refine lt_of_le_of_lt ?_ h3; positivity
  · refine lt_of_lt_of_le h4 ?_
    have : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
    calc ((i : ℝ) + 1) * (Real.pi / n) ≤ n * (Real.pi / n) := by gcongr
      _ = Real.pi := by field_simp

lemma cos_n_ang {n : ℕ} (hn : 0 < n) {a : ℝ} (h1 : -1 < a) (h2 : a < 1) (i : ℕ) :
    Real.cos (n * ang n a i) = a := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h : (n : ℝ) * ang n a i = Real.arccos ((-1 : ℝ) ^ i * a) + i * Real.pi := by
    unfold ang; field_simp; ring
  rw [h, Real.cos_add_nat_mul_pi, Real.cos_arccos, ← mul_assoc, ← mul_pow]
  · norm_num
  all_goals rcases neg_one_pow_eq_or ℝ i with h | h <;> rw [h] <;> linarith

lemma abs_sin_n_ang {n : ℕ} (hn : 0 < n) {a : ℝ} (h1 : -1 < a) (h2 : a < 1) (i : ℕ) :
    |Real.sin (n * ang n a i)| = Real.sqrt (1 - a ^ 2) := by
  rw [Real.abs_sin_eq_sqrt_one_sub_cos_sq, cos_n_ang hn h1 h2]

lemma ang_strictMono {n : ℕ} (hn : 0 < n) {a : ℝ} (h1 : -1 < a) (h2 : a < 1) {i j : ℕ}
    (hij : i < j) : ang n a i < ang n a j := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp := Real.pi_pos
  refine (ang_cell hn h1 h2 i).2.trans_le (le_trans ?_ (ang_cell hn h1 h2 j).1.le)
  have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  gcongr

lemma row_inj {n : ℕ} (hn : 0 < n) {a : ℝ} (h1 : -1 < a) (h2 : a < 1) :
    Function.Injective (levelRow n a) := by
  intro i j hij
  have hi := ang_mem hn h1 h2 i.2
  have hj := ang_mem hn h1 h2 j.2
  have : ang n a i = ang n a j :=
    Real.injOn_cos ⟨hi.1.le, hi.2.le⟩ ⟨hj.1.le, hj.2.le⟩ hij
  rcases lt_trichotomy i.1 j.1 with h | h | h
  · exact absurd this (ang_strictMono hn h1 h2 h).ne
  · exact Fin.ext h
  · exact absurd this (ang_strictMono hn h1 h2 h).ne'

lemma row_isRow {n : ℕ} (hn : 0 < n) {a : ℝ} (h1 : -1 < a) (h2 : a < 1) :
    IsRow (levelRow n a) :=
  ⟨row_inj hn h1 h2, fun _ => ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩⟩

lemma poly_eq {n : ℕ} (hn : 0 < n) {a : ℝ} (h1 : -1 < a) (h2 : a < 1) :
    Polynomial.Chebyshev.T ℝ n - Polynomial.C a =
      Polynomial.C ((2 : ℝ) ^ (n - 1)) * Lagrange.nodal Finset.univ (levelRow n a) := by
  have hdT : (Polynomial.Chebyshev.T ℝ n).degree = n := by
    rw [Polynomial.Chebyshev.degree_T]; simp
  have hlT : (Polynomial.Chebyshev.T ℝ n).leadingCoeff = 2 ^ (n - 1) := by
    rw [Polynomial.Chebyshev.leadingCoeff_T]; simp
  have hCa : (Polynomial.C a).degree < (Polynomial.Chebyshev.T ℝ n).degree := by
    rw [hdT]
    exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast hn)
  have hd1 : (Polynomial.Chebyshev.T ℝ n - Polynomial.C a).degree = n := by
    rw [Polynomial.degree_sub_eq_left_of_degree_lt hCa, hdT]
  have hl1 : (Polynomial.Chebyshev.T ℝ n - Polynomial.C a).leadingCoeff = 2 ^ (n - 1) := by
    rw [Polynomial.leadingCoeff_sub_of_degree_lt hCa, hlT]
  have hd2 : (Polynomial.C ((2 : ℝ) ^ (n - 1)) *
      Lagrange.nodal Finset.univ (levelRow n a)).degree = n := by
    rw [Polynomial.degree_C_mul (by positivity), Lagrange.degree_nodal]; simp
  have hl2 : (Polynomial.C ((2 : ℝ) ^ (n - 1)) *
      Lagrange.nodal Finset.univ (levelRow n a)).leadingCoeff = 2 ^ (n - 1) := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      (Lagrange.nodal_monic).leadingCoeff, mul_one]
  classical
  apply Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq (Finset.univ.image (levelRow n a))
  · rw [Finset.card_image_of_injective _ (row_inj hn h1 h2), Finset.card_univ, Fintype.card_fin]
    have := Polynomial.degree_sub_lt (hd1.trans hd2.symm)
      (by intro h; rw [h] at hd1; simp at hd1) (hl1.trans hl2.symm)
    rwa [hd1] at this
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    rw [Polynomial.eval_mul, Lagrange.eval_nodal_at_node (Finset.mem_univ i), mul_zero,
      Polynomial.eval_sub, Polynomial.eval_C]
    have : levelRow n a i = Real.cos (ang n a i) := rfl
    rw [this, Polynomial.Chebyshev.T_real_cos]
    have := cos_n_ang hn h1 h2 i
    push_cast
    linarith

lemma leb_formula {n : ℕ} (hn : 0 < n) {a : ℝ} (h1 : -1 < a) (h2 : a < 1) (θ : ℝ)
    (hθ : Real.cos (n * θ) ≠ a) :
    lebesgueFunction (levelRow n a) (Real.cos θ) =
      |Real.cos (n * θ) - a| / (n * Real.sqrt (1 - a ^ 2)) *
        ∑ i ∈ Finset.range n, FF θ (ang n a i) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt (1 - a ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have hP := poly_eq hn h1 h2
  have hev : ∀ x, (Polynomial.Chebyshev.T ℝ n).eval x - a =
      2 ^ (n - 1) * ∏ j, (x - levelRow n a j) := by
    intro x
    have := congrArg (Polynomial.eval x) hP
    simpa [Lagrange.eval_nodal] using this
  have hder : ∀ i : Fin n, n * Real.sin (n * ang n a i) / Real.sin (ang n a i) =
      2 ^ (n - 1) * ∏ j ∈ Finset.univ.erase i, (levelRow n a i - levelRow n a j) := by
    intro i
    have := congrArg (fun p => Polynomial.eval (levelRow n a i) (Polynomial.derivative p)) hP
    simp only [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
      Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ i), Lagrange.eval_nodal,
      Polynomial.Chebyshev.T_derivative_eq_U] at this
    rw [← this]
    have h3 := Polynomial.Chebyshev.U_real_cos (ang n a i) ((n : ℤ) - 1)
    have h4 : Real.sin (ang n a i) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (ang_mem hn h1 h2 i.2).1 (ang_mem hn h1 h2 i.2).2).ne'
    have h5 : levelRow n a i = Real.cos (ang n a i) := rfl
    rw [h5, div_eq_iff h4, mul_assoc, h3]
    simp
  rw [Finset.sum_range, Finset.mul_sum]
  unfold lebesgueFunction
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsin : 0 < Real.sin (ang n a i) :=
    Real.sin_pos_of_pos_of_lt_pi (ang_mem hn h1 h2 i.2).1 (ang_mem hn h1 h2 i.2).2
  have h6 := hev (Real.cos θ)
  rw [Polynomial.Chebyshev.T_real_cos, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at h6
  have h7 := hder i
  have h8 := abs_sin_n_ang hn h1 h2 i
  have h5 : levelRow n a i = Real.cos (ang n a i) := rfl
  rw [Finset.prod_div_distrib, abs_div]
  unfold FF
  rw [← h5]
  push_cast at h6
  rw [h6, abs_mul, abs_mul]
  have h9 : |Real.cos θ - levelRow n a i| ≠ 0 := by
    rw [abs_ne_zero]
    intro h
    apply hθ
    rw [h] at h6
    linarith
  have h10 := congrArg abs h7
  rw [abs_div, abs_mul, abs_mul, h8, abs_of_pos hn', abs_of_pos hsin] at h10
  have h2p : |(2 : ℝ) ^ (n - 1)| ≠ 0 := by positivity
  have h11 : |∏ j ∈ Finset.univ.erase i, (levelRow n a i - levelRow n a j)| =
      n * Real.sqrt (1 - a ^ 2) / Real.sin (ang n a i) / |(2 : ℝ) ^ (n - 1)| := by
    rw [h10]; field_simp
  rw [h11]
  field_simp

lemma sum_sin_mid {n : ℕ} (hn : 0 < n) :
    ∑ i ∈ Finset.range n, Real.sin (((i : ℝ) + 1 / 2) * (Real.pi / n)) =
      1 / Real.sin (Real.pi / (2 * n)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp := Real.pi_pos
  have hs : 0 < Real.sin (Real.pi / (2 * n)) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have key : ∀ m : ℕ, 2 * Real.sin (Real.pi / (2 * n)) *
      ∑ i ∈ Finset.range m, Real.sin (((i : ℝ) + 1 / 2) * (Real.pi / n)) =
      1 - Real.cos (m * (Real.pi / n)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have e1 : Real.cos (m * (Real.pi / n)) =
          Real.cos (((m : ℝ) + 1 / 2) * (Real.pi / n) - Real.pi / (2 * n)) := by
        congr 1; field_simp; ring
      have e2 : Real.cos (((m + 1 : ℕ) : ℝ) * (Real.pi / n)) =
          Real.cos (((m : ℝ) + 1 / 2) * (Real.pi / n) + Real.pi / (2 * n)) := by
        congr 1; push_cast; field_simp; ring
      rw [e1, e2, Real.cos_sub, Real.cos_add]; ring
  have := key n
  rw [show (n : ℝ) * (Real.pi / n) = Real.pi by field_simp, Real.cos_pi] at this
  rw [eq_div_iff hs.ne']; linarith

lemma vol_cover (n : ℕ) (S : Set ℝ) (p q : ℕ → ℝ)
    (h0 : ∀ i < n, 0 ≤ p i ∧ p i ≤ q i ∧ q i ≤ Real.pi)
    (hS : ∀ x ∈ S, ∃ i < n, ∃ θ, p i ≤ θ ∧ θ ≤ q i ∧ x = Real.cos θ) :
    MeasureTheory.volume S ≤
      ENNReal.ofReal (∑ i ∈ Finset.range n, (Real.cos (p i) - Real.cos (q i))) := by
  have hsub : S ⊆ ⋃ i ∈ Finset.range n, Set.Icc (Real.cos (q i)) (Real.cos (p i)) := by
    intro x hx
    obtain ⟨i, hi, θ, h1, h2, rfl⟩ := hS x hx
    obtain ⟨h3, h4, h5⟩ := h0 i hi
    simp only [Set.mem_iUnion]
    refine ⟨i, Finset.mem_range.2 hi, ?_, ?_⟩
    · exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) h5 h2
    · exact Real.cos_le_cos_of_nonneg_of_le_pi h3 (by linarith) h1
  refine (MeasureTheory.measure_mono hsub).trans
    ((MeasureTheory.measure_biUnion_finset_le _ _).trans ?_)
  rw [ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [Real.volume_Icc]
  · intro i hi
    obtain ⟨h3, h4, h5⟩ := h0 i (Finset.mem_range.1 hi)
    have := Real.cos_le_cos_of_nonneg_of_le_pi h3 h5 h4
    linarith

lemma cell_exists {n : ℕ} (hn : 0 < n) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi) :
    ∃ i < n, (i : ℝ) * (Real.pi / n) ≤ θ ∧ θ ≤ ((i : ℝ) + 1) * (Real.pi / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp := Real.pi_pos
  have hh : 0 < Real.pi / n := by positivity
  rcases eq_or_lt_of_le h1 with h | h
  · refine ⟨n - 1, by omega, ?_, ?_⟩
    · rw [Nat.cast_sub hn, h]
      have : (n : ℝ) * (Real.pi / n) = Real.pi := by field_simp
      push_cast; nlinarith
    · rw [Nat.cast_sub hn, h]
      have : (n : ℝ) * (Real.pi / n) = Real.pi := by field_simp
      push_cast; nlinarith
  · refine ⟨⌊θ / (Real.pi / n)⌋₊, ?_, ?_, ?_⟩
    · rw [Nat.floor_lt (by positivity), div_lt_iff₀ hh]
      have : (n : ℝ) * (Real.pi / n) = Real.pi := by field_simp
      linarith
    · rw [← le_div_iff₀ hh]; exact Nat.floor_le (by positivity)
    · rw [← div_le_iff₀ hh]; exact (Nat.lt_floor_add_one _).le

noncomputable def UU (β : ℝ) (n : ℕ) : ℝ :=
  (Real.pi - Real.arccos β) / n * (1 / Real.sin (Real.pi / (2 * n)) + Real.pi)

lemma vol_le {n : ℕ} (hn : 0 < n) {β : ℝ} (hb1 : -1 ≤ β) (hb2 : β ≤ 1) (σ : ℝ)
    (hσ : σ = 1 ∨ σ = -1) :
    MeasureTheory.volume {x : ℝ | x ∈ Set.Icc (-1 : ℝ) 1 ∧
      σ * Real.cos (n * Real.arccos x) ≤ β} ≤ ENNReal.ofReal (UU β n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp := Real.pi_pos
  set φ := Real.arccos β with hφ
  have hφ0 : 0 ≤ φ := Real.arccos_nonneg _
  have hφ1 : φ ≤ Real.pi := Real.arccos_le_pi _
  have hcφ : Real.cos φ = β := Real.cos_arccos hb1 hb2
  have hpn : (n : ℝ) * (Real.pi / n) = Real.pi := by field_simp
  let e : ℕ → ℝ := fun i => if (-1 : ℝ) ^ i * σ = 1 then φ else 0
  have he0 : ∀ i, 0 ≤ e i ∧ e i ≤ φ := by
    intro i; dsimp only [e]; split_ifs <;> constructor <;> linarith
  have hcell : ∀ i < n, ((i : ℝ) + 1) * Real.pi ≤ n * Real.pi := by
    intro i hi
    have : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
    gcongr
  refine (vol_cover n _ (fun i => (i * Real.pi + e i) / n)
    (fun i => (i * Real.pi + e i + (Real.pi - φ)) / n) ?_ ?_).trans ?_
  · intro i hi
    have := he0 i
    refine ⟨by have := this.1; positivity, (div_le_div_iff_of_pos_right hn').2 (by linarith), ?_⟩
    rw [div_le_iff₀ hn']
    have := hcell i hi
    nlinarith
  · rintro x ⟨hx, hx2⟩
    obtain ⟨i, hi, h1, h2⟩ := cell_exists hn (Real.arccos_nonneg x) (Real.arccos_le_pi x)
    refine ⟨i, hi, Real.arccos x, ?_, ?_, (Real.cos_arccos hx.1 hx.2).symm⟩
    all_goals
      set θ := Real.arccos x
      have h1' : i * Real.pi ≤ n * θ := by
        have := mul_le_mul_of_nonneg_left h1 hn'.le
        calc (i : ℝ) * Real.pi = n * (i * (Real.pi / n)) := by field_simp
          _ ≤ _ := this
      have h2' : n * θ ≤ (i + 1) * Real.pi := by
        have := mul_le_mul_of_nonneg_left h2 hn'.le
        calc _ ≤ _ := this
          _ = _ := by field_simp
      have hc : Real.cos (n * θ) = (-1 : ℝ) ^ i * Real.cos (n * θ - i * Real.pi) := by
        have := Real.cos_add_nat_mul_pi (n * θ - i * Real.pi) i
        rw [← this]; congr 1; ring
      have hbd : e i ≤ n * θ - i * Real.pi ∧ n * θ - i * Real.pi ≤ e i + (Real.pi - φ) := by
        rw [hc] at hx2
        dsimp only [e]
        split_ifs with h
        · refine ⟨?_, by linarith⟩
          by_contra hlt
          push Not at hlt
          have := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) hφ1 hlt
          have h9 : σ * ((-1 : ℝ) ^ i * Real.cos (n * θ - i * Real.pi)) =
            ((-1 : ℝ) ^ i * σ) * Real.cos (n * θ - i * Real.pi) := by ring
          rw [h9, h] at hx2
          linarith
        · have h' : (-1 : ℝ) ^ i * σ = -1 := by
            have h12 : ((-1 : ℝ) ^ i * σ - 1) * ((-1 : ℝ) ^ i * σ + 1) = 0 := by
              rcases neg_one_pow_eq_or ℝ i with h3 | h3 <;> rcases hσ with h4 | h4 <;>
                rw [h3, h4] <;> ring
            rcases mul_eq_zero.1 h12 with h3 | h3
            · exact absurd (by linarith) h
            · linarith
          refine ⟨by linarith, ?_⟩
          by_contra hlt
          push Not at hlt
          have := Real.cos_lt_cos_of_nonneg_of_le_pi
            (x := Real.pi - (n * θ - i * Real.pi)) (by linarith) hφ1 (by linarith)
          have h9 : σ * ((-1 : ℝ) ^ i * Real.cos (n * θ - i * Real.pi)) =
            ((-1 : ℝ) ^ i * σ) * Real.cos (n * θ - i * Real.pi) := by ring
          rw [h9, h'] at hx2
          rw [Real.cos_pi_sub] at this
          linarith
    · rw [div_le_iff₀ hn']; linarith [hbd.1]
    · rw [le_div_iff₀ hn']; linarith [hbd.2]
  · apply ENNReal.ofReal_le_ofReal
    unfold UU
    rw [← sum_sin_mid hn]
    have hterm : ∀ i ∈ Finset.range n,
        Real.cos ((i * Real.pi + e i) / n) - Real.cos ((i * Real.pi + e i + (Real.pi - φ)) / n) ≤
        (Real.pi - φ) / n * (Real.sin (((i : ℝ) + 1 / 2) * (Real.pi / n)) + Real.pi / n) := by
      intro i hi
      have hee := he0 i
      set m := (i * Real.pi + e i + (Real.pi - φ) / 2) / n with hm
      set r := (Real.pi - φ) / (2 * n) with hr
      have hr0 : 0 ≤ r := by rw [hr]; apply div_nonneg <;> linarith
      have e1 : (i * Real.pi + e i) / n = m - r := by rw [hm, hr]; field_simp; ring
      have e2 : (i * Real.pi + e i + (Real.pi - φ)) / n = m + r := by
        rw [hm, hr]; field_simp; ring
      have e3 : (Real.pi - φ) / n = 2 * r := by rw [hr]; field_simp
      have hm0 : 0 ≤ m := by
        rw [hm]; apply div_nonneg _ hn'.le
        have : (0 : ℝ) ≤ i * Real.pi := by positivity
        linarith
      have hm1 : m ≤ Real.pi := by
        rw [hm, div_le_iff₀ hn']
        have := hcell i (Finset.mem_range.1 hi)
        nlinarith
      have hsm : 0 ≤ Real.sin m := Real.sin_nonneg_of_nonneg_of_le_pi hm0 hm1
      have hd : |m - ((i : ℝ) + 1 / 2) * (Real.pi / n)| ≤ Real.pi / n := by
        have : m - ((i : ℝ) + 1 / 2) * (Real.pi / n) = (e i - φ / 2) / n := by
          rw [hm]; field_simp; ring
        rw [this, abs_div, abs_of_pos hn']
        gcongr
        rw [abs_le]; constructor <;> linarith
      have hsd : Real.sin m ≤ Real.sin (((i : ℝ) + 1 / 2) * (Real.pi / n)) + Real.pi / n := by
        have h1 := Real.abs_sin_sub_sin_le m (((i : ℝ) + 1 / 2) * (Real.pi / n))
        have := le_abs_self (Real.sin m - Real.sin (((i : ℝ) + 1 / 2) * (Real.pi / n)))
        linarith
      rw [e1, e2, e3, Real.cos_sub, Real.cos_add]
      have hsr : Real.sin r ≤ r := Real.sin_le hr0
      calc _ = 2 * (Real.sin r * Real.sin m) := by ring
        _ ≤ 2 * (r * Real.sin m) := by gcongr
        _ ≤ 2 * (r * (Real.sin (((i : ℝ) + 1 / 2) * (Real.pi / n)) + Real.pi / n)) := by gcongr
        _ = _ := by ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, hpn]

lemma tendsto_UU (β : ℝ) :
    Tendsto (UU β) atTop (𝓝 (2 - 2 * Real.arccos β / Real.pi)) := by
  have hp := Real.pi_pos
  have h1 : Tendsto (fun n : ℕ => Real.pi / (2 * (n : ℝ))) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have := (tendsto_const_div_atTop_nhds_zero_nat (Real.pi / 2))
      refine this.congr fun n => ?_
      rw [div_div]
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have : (0 : ℝ) < n := by exact_mod_cast hn
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      positivity
  have h2 : Tendsto (fun x : ℝ => Real.sin x / x) (𝓝[≠] 0) (𝓝 1) := by
    have := (Real.hasDerivAt_sin 0)
    rw [hasDerivAt_iff_tendsto_slope] at this
    simp only [Real.cos_zero] at this
    refine this.congr fun x => ?_
    simp [slope_def_field]
  have h3 := (h2.comp h1).inv₀ one_ne_zero
  have h4 : Tendsto (fun n : ℕ => (Real.pi - Real.arccos β) * Real.pi / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have h5 := (h3.const_mul ((Real.pi - Real.arccos β) * (2 / Real.pi))).add h4
  have e : (Real.pi - Real.arccos β) * (2 / Real.pi) * (1 : ℝ)⁻¹ + 0 =
      2 - 2 * Real.arccos β / Real.pi := by field_simp; ring
  rw [e] at h5
  refine h5.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold UU
  simp only [Function.comp, inv_div]
  by_cases hs : Real.sin (Real.pi / (2 * n)) = 0
  · rw [hs]; simp; ring
  · field_simp

lemma trap {x σ u v : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1) (hσ : σ ^ 2 = 1) (h0 : 0 ≤ u)
    (huv : u < v) (hv : v ≤ Real.pi) (hg : ∀ s ∈ Set.Icc u v, 0 < σ * (Real.cos s - x)) :
    -σ * Real.log (σ * (Real.cos v - x)) + σ * Real.log (σ * (Real.cos u - x)) ≤
      (v - u) / 2 * (Real.sin u / (σ * (Real.cos u - x)) +
        Real.sin v / (σ * (Real.cos v - x))) := by
  set f : ℝ → ℝ := fun s => Real.sin s / (σ * (Real.cos s - x)) with hf
  have hdg : ∀ s, HasDerivAt (fun s => σ * (Real.cos s - x)) (σ * (-Real.sin s)) s := fun s =>
    ((Real.hasDerivAt_cos s).sub_const x).const_mul σ
  have hd1 : ∀ s ∈ Set.Icc u v, HasDerivAt f
      ((Real.cos s * (σ * (Real.cos s - x)) - Real.sin s * (σ * (-Real.sin s))) /
        (σ * (Real.cos s - x)) ^ 2) s := fun s hs =>
    (Real.hasDerivAt_sin s).div (hdg s) (hg s hs).ne'
  have hconv : ConvexOn ℝ (Set.Icc u v) f := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc u v)
      (f' := fun s => ((Real.cos s * (σ * (Real.cos s - x)) - Real.sin s * (σ * (-Real.sin s))) /
        (σ * (Real.cos s - x)) ^ 2))
      (f'' := fun s => Real.sin s * (2 - x ^ 2 - x * Real.cos s) / (σ * (Real.cos s - x)) ^ 3)
    · exact fun s hs => (hd1 s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hd1 s (interior_subset hs)).hasDerivWithinAt
    · intro s hs
      have hs' := interior_subset hs
      have hgs := hg s hs'
      have h1 := ((Real.hasDerivAt_cos s).mul (hdg s)).sub
        ((Real.hasDerivAt_sin s).mul (((Real.hasDerivAt_sin s).neg).const_mul σ))
      have h2 := h1.div ((hdg s).pow 2) (pow_ne_zero 2 hgs.ne')
      refine (h2.congr_deriv ?_).hasDerivWithinAt
      have hsc := Real.sin_sq_add_cos_sq s
      have hσ0 : σ ≠ 0 := by rintro rfl; norm_num at hσ
      have hcx : Real.cos s - x ≠ 0 := by
        intro h; rw [h] at hgs; simp at hgs
      simp only [Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Pi.sub_apply]
      rw [div_eq_div_iff (by positivity) (by positivity)]
      have hs2 : Real.sin s ^ 2 = 1 - Real.cos s ^ 2 := by linarith
      have hs3 : Real.sin s ^ 3 = Real.sin s * (1 - Real.cos s ^ 2) := by rw [← hs2]; ring
      have hσ4 : σ ^ 4 = 1 := by rw [show σ ^ 4 = (σ ^ 2) ^ 2 by ring, hσ]; norm_num
      have hσ5 : σ ^ 5 = σ := by rw [show σ ^ 5 = σ ^ 4 * σ by ring, hσ4]; ring
      have hσ3 : σ ^ 3 = σ := by rw [show σ ^ 3 = σ ^ 2 * σ by ring, hσ]; ring
      have hσ6 : σ ^ 6 = 1 := by rw [show σ ^ 6 = (σ ^ 2) ^ 3 by ring, hσ]; norm_num
      ring_nf
      simp only [hσ4, hσ5, hσ3, hσ6, hσ, hs3]
      ring
    · intro s hs
      have hs' := interior_subset hs
      have hgs := hg s hs'
      have := Real.sin_nonneg_of_nonneg_of_le_pi (h0.trans hs'.1) (hs'.2.trans hv)
      have h3 : 0 ≤ 2 - x ^ 2 - x * Real.cos s := by
        nlinarith [Real.neg_one_le_cos s, Real.cos_le_one s, sq_nonneg (x + Real.cos s),
          Real.sin_sq_add_cos_sq s, sq_nonneg (Real.sin s)]
      positivity
  let k := (f v - f u) / (v - u)
  have hvu : 0 < v - u := by linarith
  have hchord : ∀ s ∈ Set.Icc u v, f s ≤ f u + (s - u) * k := by
    intro s hs
    have : f (((v - s) / (v - u)) • u + ((s - u) / (v - u)) • v) ≤
        ((v - s) / (v - u)) • f u + ((s - u) / (v - u)) • f v :=
      hconv.2 (Set.left_mem_Icc.2 huv.le) (Set.right_mem_Icc.2 huv.le)
      (div_nonneg (by linarith [hs.2]) hvu.le) (div_nonneg (by linarith [hs.1]) hvu.le)
      (by field_simp; ring)
    simp only [smul_eq_mul] at this
    have e : (v - s) / (v - u) * u + (s - u) / (v - u) * v = s := by field_simp; ring
    rw [e] at this
    refine this.trans (le_of_eq ?_)
    dsimp only [k]; field_simp; ring
  have hmono : MonotoneOn (fun s => f u * s + (s - u) ^ 2 / 2 * k +
      σ * Real.log (σ * (Real.cos s - x))) (Set.Icc u v) := by
    have hder : ∀ s ∈ Set.Icc u v, HasDerivAt (fun s => f u * s + (s - u) ^ 2 / 2 * k +
      σ * Real.log (σ * (Real.cos s - x))) (f u + (s - u) * k - f s) s := by
      intro s hs
      have hgs := hg s hs
      have h1 := (((hasDerivAt_id s).const_mul (f u)).add
        (((((hasDerivAt_id s).sub_const u).pow 2).div_const 2).mul_const k)).add
        (((hdg s).log hgs.ne').const_mul σ)
      refine h1.congr_deriv ?_
      simp only [hf, id]
      have : σ * (σ * -Real.sin s / (σ * (Real.cos s - x))) =
        -(σ ^ 2 * (Real.sin s / (σ * (Real.cos s - x)))) := by ring
      rw [this, hσ]; push_cast; ring
    apply monotoneOn_of_deriv_nonneg (convex_Icc u v)
    · exact fun s hs => (hder s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hder s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hder s (interior_subset hs)).deriv]
      linarith [hchord s (interior_subset hs)]
  have := hmono (Set.left_mem_Icc.2 huv.le) (Set.right_mem_Icc.2 huv.le) huv.le
  simp only at this
  have e : (v - u) ^ 2 / 2 * k = (v - u) / 2 * (f v - f u) := by
    dsimp only [k]; field_simp
  rw [e] at this
  have e2 : (v - u) / 2 * (f u + f v) = f u * v + (v - u) / 2 * (f v - f u) - f u * u := by ring
  change _ ≤ (v - u) / 2 * (f u + f v)
  rw [e2]
  have e3 : (u - u) ^ 2 / 2 * k = 0 := by ring
  linarith

lemma FF_nonneg {θ v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ Real.pi) : 0 ≤ FF θ v :=
  div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 h1) (abs_nonneg _)

/-- grid of first-kind roots -/
noncomputable def gr (h : ℝ) (i : ℕ) : ℝ := ((i : ℝ) + 1 / 2) * h

lemma right_step {θ u v : ℝ} (h0 : 0 ≤ u) (huv : u < v) (hv : v ≤ Real.pi)
    (hg : Real.cos u < Real.cos θ) :
    Real.log (Real.cos θ - Real.cos v) - Real.log (Real.cos θ - Real.cos u) ≤
      (v - u) / 2 * (FF θ u + FF θ v) := by
  have hc : ∀ s ∈ Set.Icc u v, Real.cos s < Real.cos θ := fun s hs =>
    (Real.cos_le_cos_of_nonneg_of_le_pi h0 (hs.2.trans hv) hs.1).trans_lt hg
  have := trap (x := Real.cos θ) (σ := -1) (Real.neg_one_le_cos _) (Real.cos_le_one _)
    (by norm_num) h0 huv hv (fun s hs => by linarith [hc s hs])
  unfold FF
  rw [abs_of_pos (by linarith), abs_of_pos (by linarith [hc v (Set.right_mem_Icc.2 huv.le)])]
  have e : ∀ s, -1 * (Real.cos s - Real.cos θ) = Real.cos θ - Real.cos s := fun s => by ring
  simp only [e] at this
  linarith

lemma left_step {θ u v : ℝ} (h0 : 0 ≤ u) (huv : u < v) (hv : v ≤ Real.pi)
    (hg : Real.cos θ < Real.cos v) :
    Real.log (Real.cos u - Real.cos θ) - Real.log (Real.cos v - Real.cos θ) ≤
      (v - u) / 2 * (FF θ u + FF θ v) := by
  have hc : ∀ s ∈ Set.Icc u v, Real.cos θ < Real.cos s := fun s hs =>
    hg.trans_le (Real.cos_le_cos_of_nonneg_of_le_pi (h0.trans hs.1) hv hs.2)
  have := trap (x := Real.cos θ) (σ := 1) (Real.neg_one_le_cos _) (Real.cos_le_one _)
    (by norm_num) h0 huv hv (fun s hs => by linarith [hc s hs])
  unfold FF
  rw [abs_sub_comm, abs_of_pos (by linarith [hc u (Set.left_mem_Icc.2 huv.le)]), abs_sub_comm,
    abs_of_pos (by linarith)]
  simp only [one_mul] at this
  linarith

lemma right_sum {n : ℕ} (hn : 0 < n) {θ : ℝ} : ∀ m k : ℕ, k + m + 1 = n →
    Real.cos (gr (Real.pi / n) k) < Real.cos θ →
    Real.pi / n / 2 * FF θ (gr (Real.pi / n) k) + Real.log (Real.cos θ + 1) -
      Real.log (Real.cos θ - Real.cos (gr (Real.pi / n) k)) ≤
    Real.pi / n * ∑ j ∈ Finset.Ico k n, FF θ (gr (Real.pi / n) j) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp := Real.pi_pos
  set h := Real.pi / n with hh
  have hh0 : 0 < h := by positivity
  have hnh : (n : ℝ) * h = Real.pi := by rw [hh]; field_simp
  intro m
  induction m with
  | zero =>
    intro k hk hc
    have hk' : (k : ℝ) + 1 = n := by exact_mod_cast hk
    have e1 : Finset.Ico k n = {k} := by rw [← hk]; simp
    have hg0 : 0 ≤ gr h k := by unfold gr; positivity
    have hg1 : Real.pi - gr h k = h / 2 := by unfold gr; rw [← hnh, ← hk']; ring
    rw [e1, Finset.sum_singleton]
    have h1 := right_step hg0 (by linarith) le_rfl hc
    have h2 : FF θ Real.pi = 0 := by unfold FF; simp
    have h3 : 0 ≤ FF θ (gr h k) := FF_nonneg hg0 (by linarith)
    rw [h2, Real.cos_pi, hg1, sub_neg_eq_add] at h1
    nlinarith
  | succ m ih =>
    intro k hk hc
    have hk' : (k : ℝ) + m + 2 = n := by exact_mod_cast hk
    have hg0 : 0 ≤ gr h k := by unfold gr; positivity
    have hg1 : gr h (k + 1) - gr h k = h := by unfold gr; push_cast; ring
    have hg2 : gr h (k + 1) ≤ Real.pi := by
      unfold gr; rw [← hnh, ← hk']; push_cast
      have : (0 : ℝ) ≤ m := by positivity
      exact mul_le_mul_of_nonneg_right (by linarith) hh0.le
    have h1 := right_step hg0 (by linarith) hg2 hc
    have hc2 : Real.cos (gr h (k + 1)) < Real.cos θ :=
      (Real.cos_le_cos_of_nonneg_of_le_pi hg0 hg2 (by linarith)).trans_lt hc
    have h2 := ih (k + 1) (by omega) hc2
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    rw [hg1] at h1
    nlinarith

lemma left_sum {n : ℕ} (hn : 0 < n) {θ : ℝ} : ∀ k : ℕ, k < n →
    Real.cos θ < Real.cos (gr (Real.pi / n) k) →
    Real.pi / n / 2 * FF θ (gr (Real.pi / n) k) + Real.log (1 - Real.cos θ) -
      Real.log (Real.cos (gr (Real.pi / n) k) - Real.cos θ) ≤
    Real.pi / n * ∑ j ∈ Finset.range (k + 1), FF θ (gr (Real.pi / n) j) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp := Real.pi_pos
  set h := Real.pi / n with hh
  have hh0 : 0 < h := by positivity
  have hnh : (n : ℝ) * h = Real.pi := by rw [hh]; field_simp
  have hgle : ∀ k, k < n → gr h k ≤ Real.pi := by
    intro k hk
    have : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    unfold gr; rw [← hnh]; gcongr; linarith
  intro k
  induction k with
  | zero =>
    intro hk hc
    have hg0 : gr h 0 = h / 2 := by unfold gr; push_cast; ring
    have hg2 := hgle 0 hk
    have h1 := left_step le_rfl (by linarith) hg2 hc
    have h2 : FF θ 0 = 0 := by unfold FF; simp
    have h3 : 0 ≤ FF θ (gr h 0) := FF_nonneg (by linarith) hg2
    rw [h2, Real.cos_zero] at h1
    have e : gr h 0 - 0 = h / 2 := by linarith
    rw [e] at h1
    simp only [zero_add, Finset.sum_range_one]
    nlinarith
  | succ k ih =>
    intro hk hc
    have hg0 : 0 ≤ gr h k := by unfold gr; positivity
    have hg1 : gr h (k + 1) - gr h k = h := by unfold gr; push_cast; ring
    have hg2 := hgle _ hk
    have h1 := left_step hg0 (by linarith) hg2 hc
    have hc2 : Real.cos θ < Real.cos (gr h k) :=
      hc.trans_le (Real.cos_le_cos_of_nonneg_of_le_pi hg0 hg2 (by linarith))
    have h2 := ih (by omega) hc2
    rw [Finset.sum_range_succ]
    rw [hg1] at h1
    nlinarith

lemma end_num {n : ℕ} (hn : 2 ≤ n) {x b : ℝ} (hx : x ≤ 1) (hbx : b < x)
    (hb : 1 - (Real.pi / n) ^ 2 / 8 ≤ b) :
    2 * Real.log n + 1 / 4 ≤ Real.log (1 + x) - Real.log (x - b) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp := Real.pi_pos
  have hp2 : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_lt_d2]
  have e1 : (Real.pi / n) ^ 2 = Real.pi ^ 2 / n ^ 2 := by ring
  have hc : 0 < 16 / Real.pi ^ 2 := by positivity
  have hl : 1 / 4 ≤ Real.log (16 / Real.pi ^ 2) := by
    have := Real.one_sub_inv_le_log_of_pos hc
    rw [inv_div] at this
    linarith
  have hn2 : (4 : ℝ) ≤ n ^ 2 := by nlinarith
  have hx1 : 0 < x - b := by linarith
  have hpos : 0 < (n : ℝ) ^ 2 * (16 / Real.pi ^ 2) := by positivity
  have hle : (x - b) * (n ^ 2 * (16 / Real.pi ^ 2)) ≤ 1 + x := by
    have h1 : x - b ≤ x - 1 + Real.pi ^ 2 / n ^ 2 / 8 := by rw [← e1]; linarith
    have h2 : 1 ≤ (n : ℝ) ^ 2 * (16 / Real.pi ^ 2) := by
      have : 1 ≤ 16 / Real.pi ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
      nlinarith
    calc (x - b) * (n ^ 2 * (16 / Real.pi ^ 2)) ≤
        (x - 1 + Real.pi ^ 2 / n ^ 2 / 8) * (n ^ 2 * (16 / Real.pi ^ 2)) := by gcongr
      _ = (x - 1) * (n ^ 2 * (16 / Real.pi ^ 2)) + 2 := by field_simp; ring
      _ ≤ 1 + x := by nlinarith
  have h3 := Real.log_le_log (by positivity) hle
  rw [Real.log_mul hx1.ne' hpos.ne', Real.log_mul (by positivity) hc.ne', Real.log_pow] at h3
  push_cast at h3
  linarith

set_option maxHeartbeats 1000000 in
lemma near_num {P Q A B S C s c y : ℝ} (hA : 0 < A) (hB : 0 < B) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hS : 0 < S) (hs : 0 < s) (hc : 7 / 10 ≤ c) (hc2 : 1 / 2 ≤ c ^ 2)
    (e1 : P = S * c - C * s) (e2 : Q = S * c + C * s) (e3 : A + B = 2 * S * s)
    (hSC : S ^ 2 + C ^ 2 = 1) (hsc : s ^ 2 + c ^ 2 = 1) (hSs : 2 * s * c ≤ S) (hy : s ≤ y) :
    6 / 5 ≤ y * (P / A + Q / B) := by
  have hPQ : P * Q = S ^ 2 - s ^ 2 := by
    rw [e1, e2]
    have : (S * c - C * s) * (S * c + C * s) = S ^ 2 * c ^ 2 - C ^ 2 * s ^ 2 := by ring
    rw [this, show c ^ 2 = 1 - s ^ 2 by linarith, show C ^ 2 = 1 - S ^ 2 by linarith]; ring
  set r := Real.sqrt P with hr
  set q := Real.sqrt Q with hq
  have hr2 : r ^ 2 = P := Real.sq_sqrt hP
  have hq2 : q ^ 2 = Q := Real.sq_sqrt hQ
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hrq : r * q ≤ S := by
    apply le_of_sq_le_sq _ hS.le
    rw [mul_pow, hr2, hq2, hPQ]; nlinarith
  have hAB : 0 < A * B := by positivity
  have h1 : 2 * (P * Q) * (A * B) ≤ S * (P * B ^ 2 + Q * A ^ 2) := by
    have h2 : 0 ≤ S * (r * B - q * A) ^ 2 := by positivity
    have h3 : 0 ≤ (r * q) * (S - r * q) * (A * B) := by
      have : 0 ≤ S - r * q := by linarith
      positivity
    rw [← hr2, ← hq2]; nlinarith
  have h4 : 1 / 2 * S ^ 2 ≤ P * Q := by
    rw [hPQ]
    have h5 : (2 * s * c) ^ 2 ≤ S ^ 2 := by
      have : 0 ≤ 2 * s * c := by positivity
      gcongr
    nlinarith [sq_nonneg s, mul_le_mul_of_nonneg_left hc2 (sq_nonneg s)]
  have h6 : S ≤ P * (B / A) + Q * (A / B) := by
    have : P * (B / A) + Q * (A / B) = (P * B ^ 2 + Q * A ^ 2) / (A * B) := by field_simp
    rw [this, le_div_iff₀ hAB]
    have h7 := mul_le_mul_of_nonneg_right h4 hAB.le
    have h7' : S * (S * (A * B)) ≤ S * (P * B ^ 2 + Q * A ^ 2) := by linarith
    exact le_of_mul_le_mul_left h7' hS
  have h8 : (P / A + Q / B) * (2 * S * s) = P + Q + (P * (B / A) + Q * (A / B)) := by
    rw [← e3]; field_simp; ring
  have h9 : 0 ≤ P / A + Q / B := by positivity
  generalize P / A + Q / B = T at h8 h9 ⊢
  have h10 : c + 1 / 2 ≤ s * T := by
    have h11 : S * (2 * c + 1) ≤ S * (2 * (s * T)) := by linarith
    have := le_of_mul_le_mul_left h11 hS
    linarith
  have h12 := mul_le_mul_of_nonneg_right hy h9
  linarith

set_option maxHeartbeats 2000000 in
lemma cheb_lower {n : ℕ} (hn : 2 ≤ n) {θ : ℝ}
    (hne : ∀ j < n, Real.cos θ ≠ Real.cos (gr (Real.pi / n) j)) :
    2 * Real.log n + 1 / 4 ≤ Real.pi / n * ∑ j ∈ Finset.range n, FF θ (gr (Real.pi / n) j) := by
  have hn0 : 0 < n := by omega
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp := Real.pi_pos
  have hh0' : (Real.pi / n) ^ 2 = Real.pi ^ 2 / n ^ 2 := by ring
  have hr := @right_sum n hn0 θ
  have hl := @left_sum n hn0 θ
  have hen := @end_num n hn
  set h := Real.pi / n with hh
  have hh0 : 0 < h := by positivity
  have hnh : (n : ℝ) * h = Real.pi := by rw [hh]; field_simp
  have hh2 : h ≤ Real.pi / 2 := by nlinarith
  have hg0 : ∀ k, 0 ≤ gr h k := fun k => by unfold gr; positivity
  have hgle : ∀ k, k < n → gr h k + h / 2 ≤ Real.pi := by
    intro k hk
    have : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    unfold gr; rw [← hnh]; nlinarith
  have hF : ∀ k, k < n → 0 ≤ FF θ (gr h k) := fun k hk =>
    FF_nonneg (hg0 k) (by linarith [hgle k hk])
  have hg00 : gr h 0 = h / 2 := by unfold gr; push_cast; ring
  have hcb : 1 - h ^ 2 / 8 ≤ Real.cos (h / 2) := by
    have := @Real.one_sub_sq_div_two_le_cos (h / 2)
    linarith [show (h / 2) ^ 2 / 2 = h ^ 2 / 8 by ring]
  by_cases h1 : Real.cos (gr h 0) < Real.cos θ
  · have h2 := hr (n - 1) 0 (by omega) h1
    rw [← Finset.range_eq_Ico] at h2
    have h3 := hen (Real.cos_le_one θ) h1 (by rw [hg00]; exact hcb)
    have h4 := hF 0 hn0
    have h5 : 0 ≤ h / 2 * FF θ (gr h 0) := by positivity
    rw [add_comm 1] at h3
    linarith
  by_cases h2 : Real.cos θ < Real.cos (gr h (n - 1))
  · have h3 := hl (n - 1) (by omega) h2
    rw [Nat.sub_add_cancel hn0] at h3
    have e : gr h (n - 1) = Real.pi - h / 2 := by
      unfold gr; rw [Nat.cast_sub hn0, ← hnh]; push_cast; ring
    have h4 := @hen (-Real.cos θ) (Real.cos (h / 2)) (by linarith [Real.neg_one_le_cos θ])
      (by rw [e, Real.cos_pi_sub] at h2; linarith) hcb
    have h5 : 0 ≤ h / 2 * FF θ (gr h (n - 1)) := mul_nonneg (by linarith) (hF _ (by omega))
    have e2 : -Real.cos θ - Real.cos (h / 2) = Real.cos (gr h (n - 1)) - Real.cos θ := by
      rw [e, Real.cos_pi_sub]; ring
    rw [e2, ← sub_eq_add_neg] at h4
    linarith
  · have h2' : Real.cos (gr h (n - 1)) < Real.cos θ :=
      lt_of_le_of_ne (not_lt.1 h2) (hne _ (by omega)).symm
    classical
    have hex : ∃ j, Real.cos (gr h j) < Real.cos θ := ⟨n - 1, h2'⟩
    obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := by
      apply Nat.exists_eq_succ_of_ne_zero
      intro h0
      have := Nat.find_spec hex
      rw [h0] at this; exact h1 this
    have hkv : Real.cos (gr h (k + 1)) < Real.cos θ := by
      have := Nat.find_spec hex; rwa [hk] at this
    have hkn : k + 1 < n := by
      have := Nat.find_min' hex h2'; omega
    have hku : Real.cos θ < Real.cos (gr h k) :=
      lt_of_le_of_ne (not_lt.1 (Nat.find_min hex (by omega))) (hne _ (by omega))
    have h3 := hl k (by omega) hku
    have h4 := hr (n - 2 - k) (k + 1) (by omega) hkv
    have hsum : ∑ j ∈ Finset.range n, FF θ (gr h j) =
        ∑ j ∈ Finset.range (k + 1), FF θ (gr h j) + ∑ j ∈ Finset.Ico (k + 1) n, FF θ (gr h j) :=
      (Finset.sum_range_add_sum_Ico _ (by omega)).symm
    rw [hsum, mul_add]
    set m := ((k : ℝ) + 1) * h with hm
    set y := h / 2 with hy
    have eu : gr h k = m - y := by unfold gr; rw [hm, hy]; ring
    have ev : gr h (k + 1) = m + y := by unfold gr; rw [hm, hy]; push_cast; ring
    have hk0 : (0 : ℝ) ≤ k := by positivity
    have hkn' : (k : ℝ) + 2 ≤ n := by exact_mod_cast hkn
    have hm1 : h ≤ m := by rw [hm]; nlinarith
    have hm2 : m ≤ Real.pi - h := by rw [hm, ← hnh]; nlinarith
    have hy0 : 0 < y := by linarith
    have hy1 : y ≤ Real.pi / 4 := by linarith
    have hS : 0 < Real.sin m := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hs : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy0 (by linarith)
    have hsy : Real.sin y ≤ y := Real.sin_le hy0.le
    have hc : Real.sqrt 2 / 2 ≤ Real.cos y := by
      rw [← Real.cos_pi_div_four]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hy0.le (by linarith) hy1
    have hq2 : (1.4 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    have hq3 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hSs : 2 * Real.sin y * Real.cos y ≤ Real.sin m := by
      rw [← Real.sin_two_mul, show 2 * y = h by rw [hy]; ring]
      rcases le_total m (Real.pi / 2) with h9 | h9
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h9 hm1
      · rw [← Real.sin_pi_sub m]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    have hAA : 0 < Real.cos (gr h k) - Real.cos θ := by linarith
    have hBB : 0 < Real.cos θ - Real.cos (gr h (k + 1)) := by linarith
    have hnear : 6 / 5 ≤ y * (FF θ (gr h k) + FF θ (gr h (k + 1))) := by
      unfold FF
      rw [abs_sub_comm, abs_of_pos hAA, abs_of_pos hBB]
      refine near_num (S := Real.sin m) (C := Real.cos m) (s := Real.sin y) (c := Real.cos y)
        hAA hBB ?_ ?_ hS hs (by linarith) (by nlinarith) ?_ ?_ ?_
        (Real.sin_sq_add_cos_sq _) (Real.sin_sq_add_cos_sq _) hSs hsy
      · exact Real.sin_nonneg_of_nonneg_of_le_pi (hg0 _) (by linarith [hgle k (by omega)])
      · exact Real.sin_nonneg_of_nonneg_of_le_pi (hg0 _) (by linarith [hgle (k + 1) (by omega)])
      · rw [eu, Real.sin_sub]
      · rw [ev, Real.sin_add]
      · rw [eu, ev, Real.cos_sub, Real.cos_add]; ring
    have hx1 : Real.cos θ < 1 := hku.trans_le (Real.cos_le_one _)
    have hx2 : -1 < Real.cos θ := (Real.neg_one_le_cos _).trans_lt hkv
    have hprod : (Real.cos (gr h k) - Real.cos θ) * (Real.cos θ - Real.cos (gr h (k + 1))) *
        (4 / h ^ 2) ≤ (1 - Real.cos θ) * (Real.cos θ + 1) := by
      have h5 : (Real.cos (gr h k) - Real.cos θ) * (Real.cos θ - Real.cos (gr h (k + 1))) ≤
          (1 - Real.cos θ ^ 2) * Real.sin y ^ 2 := by
        rw [eu, ev, Real.cos_sub, Real.cos_add]
        have e1 : Real.sin m ^ 2 = 1 - Real.cos m ^ 2 := by linarith [Real.sin_sq_add_cos_sq m]
        have e2 : Real.sin y ^ 2 = 1 - Real.cos y ^ 2 := by linarith [Real.sin_sq_add_cos_sq y]
        have : (Real.cos m * Real.cos y + Real.sin m * Real.sin y - Real.cos θ) *
          (Real.cos θ - (Real.cos m * Real.cos y - Real.sin m * Real.sin y)) =
          Real.sin m ^ 2 * Real.sin y ^ 2 - (Real.cos m * Real.cos y - Real.cos θ) ^ 2 := by ring
        rw [this, e1, e2]
        nlinarith [sq_nonneg (Real.cos m - Real.cos y * Real.cos θ)]
      have h6 : (1 - Real.cos θ ^ 2) * Real.sin y ^ 2 ≤ (1 - Real.cos θ ^ 2) * y ^ 2 := by
        have : 0 ≤ 1 - Real.cos θ ^ 2 := by nlinarith
        gcongr
      calc _ ≤ (1 - Real.cos θ ^ 2) * y ^ 2 * (4 / h ^ 2) := by
            exact mul_le_mul_of_nonneg_right (h5.trans h6) (by positivity)
        _ = _ := by rw [hy]; field_simp; ring
    have h7 := Real.log_le_log (by positivity) hprod
    have h4n : 4 / h ^ 2 = n ^ 2 * (4 / Real.pi ^ 2) := by
      rw [hh]; field_simp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hAA.ne' hBB.ne',
      Real.log_mul (by linarith) (by linarith), h4n, Real.log_mul (by positivity) (by positivity),
      Real.log_pow] at h7
    have h8 : -(0.95 : ℝ) ≤ Real.log (4 / Real.pi ^ 2) := by
      have e1 : 4 / Real.pi ^ 2 = (2 * (Real.pi ^ 2 / 8))⁻¹ := by field_simp; norm_num
      rw [e1, Real.log_inv, Real.log_mul (by norm_num) (by positivity)]
      have h9 := Real.log_le_sub_one_of_pos (show 0 < Real.pi ^ 2 / 8 by positivity)
      have h10 : Real.pi ^ 2 < 9.9 := by nlinarith [Real.pi_lt_d4]
      linarith [Real.log_two_lt_d9]
    push_cast at h7
    linarith

lemma FF_approx {δ θ v : ℝ} (hδ : 0 < δ) (h1 : δ ≤ θ) (h2 : θ ≤ Real.pi - δ) (h3 : 0 ≤ v)
    (h4 : v ≤ Real.pi) (hne : v ≠ θ) :
    |FF θ v - 1 / (|v - θ|)| ≤ Real.pi / Real.sin (δ / 2) := by
  have hp := Real.pi_pos
  have hs : 0 < Real.sin (δ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsv : 0 ≤ Real.sin v := Real.sin_nonneg_of_nonneg_of_le_pi h3 h4
  have hsv1 := Real.sin_le_one v
  set d := |v - θ| with hd
  have hd0 : 0 < d := abs_pos.2 (sub_ne_zero.2 hne)
  have hdp : d ≤ Real.pi := by rw [hd, abs_le]; constructor <;> linarith
  set D := |Real.cos θ - Real.cos v| with hD
  have hlow : 2 * Real.sin (δ / 2) * d ≤ Real.pi * D := by
    have e : D = 2 * Real.sin ((θ + v) / 2) * Real.sin (d / 2) := by
      have hs1 : 0 ≤ Real.sin ((θ + v) / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have hs2 : 0 ≤ Real.sin (d / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      rw [hD, Real.cos_sub_cos, abs_mul, abs_mul, abs_of_nonneg hs1]
      have : |Real.sin ((θ - v) / 2)| = Real.sin (d / 2) := by
        rcases abs_cases (v - θ) with ⟨h, _⟩ | ⟨h, _⟩
        · rw [hd, h, show (θ - v) / 2 = -((v - θ) / 2) by ring, Real.sin_neg, abs_neg,
            abs_of_nonneg]
          rw [hd, h] at hs2; exact hs2
        · rw [hd, h, show (θ - v) / 2 = -(v - θ) / 2 by ring, abs_of_nonneg]
          rw [hd, h] at hs2; exact hs2
      rw [this]; norm_num
    have h5 : Real.sin (δ / 2) ≤ Real.sin ((θ + v) / 2) := by
      rcases le_total ((θ + v) / 2) (Real.pi / 2) with h9 | h9
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h9 (by linarith)
      · rw [← Real.sin_pi_sub ((θ + v) / 2)]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    have h6 : d ≤ Real.pi * Real.sin (d / 2) := by
      have := Real.mul_le_sin (x := d / 2) (by linarith) (by linarith)
      have h7 := mul_le_mul_of_nonneg_left this hp.le
      have e2 : Real.pi * (2 / Real.pi * (d / 2)) = d := by field_simp
      linarith
    rw [e]
    calc 2 * Real.sin (δ / 2) * d ≤
        2 * Real.sin ((θ + v) / 2) * (Real.pi * Real.sin (d / 2)) := by gcongr; linarith
      _ = _ := by ring
  have hD0 : 0 < D := by
    have : 0 < 2 * Real.sin (δ / 2) * d := by positivity
    by_contra h
    nlinarith
  have hsd : |Real.sin d - d| ≤ d ^ 2 := by
    have h5 := Real.sin_le hd0.le
    have h6 := Real.sin_gt_sub_cube hd0
    rw [abs_le]
    constructor
    · have : d ^ 3 / 6 ≤ d ^ 2 := by nlinarith [Real.pi_lt_d2, sq_nonneg d]
      linarith
    · nlinarith [sq_nonneg d]
  have hcd : |Real.cos d - 1| ≤ d ^ 2 := by
    have := @Real.one_sub_sq_div_two_le_cos d
    rw [abs_le]
    constructor
    · nlinarith [sq_nonneg d]
    · nlinarith [sq_nonneg d, Real.cos_le_one d]
  have htay : |Real.sin v * d - D| ≤ 2 * d ^ 2 := by
    have key : ∀ e : ℝ, (e = 1 ∨ e = -1) → Real.cos θ - Real.cos v =
        Real.cos v * (Real.cos d - 1) - e * (Real.sin v * (Real.sin d - d)) -
          e * (Real.sin v * d) → |Real.sin v * d - D| ≤ 2 * d ^ 2 := by
      intro e he h
      have h5 : |Real.sin v * d - D| ≤ |Real.sin v * d + e * (Real.cos θ - Real.cos v)| := by
        have h6 : |e * (Real.cos θ - Real.cos v)| = D := by
          rcases he with rfl | rfl <;> simp [hD, abs_sub_comm]
        have h7 : |Real.sin v * d| = Real.sin v * d := abs_of_nonneg (by positivity)
        have := abs_abs_sub_abs_le_abs_sub (Real.sin v * d) (-(e * (Real.cos θ - Real.cos v)))
        rwa [abs_neg, h6, h7, sub_neg_eq_add] at this
      have he2 : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
      have h8 : Real.sin v * d + e * (Real.cos θ - Real.cos v) =
          e * (Real.cos v * (Real.cos d - 1)) - Real.sin v * (Real.sin d - d) := by
        rw [h]; linear_combination (-(Real.sin v * (Real.sin d - d)) - Real.sin v * d) * he2
      rw [h8] at h5
      have hea : |e| = 1 := by rcases he with rfl | rfl <;> simp
      have h9 : |e * (Real.cos v * (Real.cos d - 1))| ≤ d ^ 2 := by
        rw [abs_mul, abs_mul, hea, one_mul]
        calc _ ≤ 1 * |Real.cos d - 1| := by gcongr; exact Real.abs_cos_le_one v
          _ ≤ _ := by linarith
      have h10 : |Real.sin v * (Real.sin d - d)| ≤ d ^ 2 := by
        rw [abs_mul]
        calc _ ≤ 1 * |Real.sin d - d| := by gcongr; exact Real.abs_sin_le_one v
          _ ≤ _ := by linarith
      have := abs_sub (e * (Real.cos v * (Real.cos d - 1))) (Real.sin v * (Real.sin d - d))
      linarith
    rcases abs_cases (v - θ) with ⟨h, _⟩ | ⟨h, _⟩
    · apply key (-1) (Or.inr rfl)
      have e : θ = v - d := by rw [hd, h]; ring
      nth_rw 1 [e]
      rw [Real.cos_sub]; ring
    · apply key 1 (Or.inl rfl)
      have e : θ = v + d := by rw [hd, h]; ring
      nth_rw 1 [e]
      rw [Real.cos_add]; ring
  have e : FF θ v - 1 / d = (Real.sin v * d - D) / (D * d) := by
    unfold FF; rw [← hD]; field_simp
  rw [e, abs_div, abs_of_pos (show 0 < D * d by positivity), div_le_div_iff₀ (by positivity) hs]
  calc |Real.sin v * d - D| * Real.sin (δ / 2) ≤ 2 * d ^ 2 * Real.sin (δ / 2) := by gcongr
    _ = (2 * Real.sin (δ / 2) * d) * d := by ring
    _ ≤ (Real.pi * D) * d := by gcongr
    _ = _ := by ring

lemma harm_upper (G : ℕ → ℝ) (D c : ℝ) (hD : 0 ≤ D) (hc : 0 ≤ c) (m : ℕ)
    (h0 : ∀ j < m, G j ≤ c) (h1 : ∀ j, j + 2 < m → G (j + 2) ≤ D * (1 / ((j : ℝ) + 1))) :
    ∑ j ∈ Finset.range m, G j ≤ 2 * c + D * (1 + Real.log m) := by
  have key : ∀ k, k + 2 ≤ m → ∑ j ∈ Finset.range (k + 2), G j ≤ 2 * c + D * (harmonic k : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      have := h0 0 (by omega); have := h0 1 (by omega)
      simp; linarith
    | succ k ih =>
      intro hk
      have h2 := ih (by omega)
      have h3 := h1 k (by omega)
      rw [Finset.sum_range_succ, harmonic_succ]
      push_cast
      rw [one_div] at h3
      rw [mul_add]; linarith
  rcases Nat.lt_or_ge m 2 with hm | hm
  · interval_cases m
    · simp; positivity
    · have := h0 0 (by omega)
      simp; linarith
  · have h2 := key (m - 2) (by omega)
    rw [Nat.sub_add_cancel hm] at h2
    have h3 := harmonic_le_one_add_log (m - 2)
    have h4 : Real.log ((m - 2 : ℕ) : ℝ) ≤ Real.log m := by
      rcases Nat.eq_zero_or_pos (m - 2) with h | h
      · rw [h]; simp; exact Real.log_natCast_nonneg m
      · apply Real.log_le_log (by exact_mod_cast h)
        exact_mod_cast Nat.sub_le m 2
    have : D * (harmonic (m - 2) : ℝ) ≤ D * (1 + Real.log m) := by gcongr; linarith
    linarith

/-- split range n around k, with both halves indexed by distance -/
lemma split_sum (g : ℕ → ℝ) {k n : ℕ} (hk : k ≤ n) :
    ∑ i ∈ Finset.range n, g i = ∑ j ∈ Finset.range k, g (k - 1 - j) +
      ∑ j ∈ Finset.range (n - k), g (k + j) := by
  rw [Finset.sum_range_reflect, ← Finset.sum_range_add_sum_Ico _ hk, Finset.sum_Ico_eq_sum_range]

lemma recip_upper {n : ℕ} (hn : 0 < n) {a θ : ℝ} (h1 : -1 < a) (h2 : a < 1) (h3 : 0 ≤ θ)
    (h4 : θ ≤ Real.pi) (hne : Real.cos (n * θ) ≠ a) :
    |Real.cos (n * θ) - a| * ∑ i ∈ Finset.range n, Real.pi / n * (1 / |ang n a i - θ|) ≤
      |Real.cos (n * θ) - a| * (2 * (1 + Real.log n)) + 4 * Real.pi := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp := Real.pi_pos
  obtain ⟨k, hk, hk1, hk2⟩ := cell_exists hn h3 h4
  set D := |Real.cos (n * θ) - a| with hD
  have hD0 : 0 ≤ D := abs_nonneg _
  set h := Real.pi / n with hh
  have hh0 : 0 < h := by positivity
  have hnh : (n : ℝ) * h = Real.pi := by rw [hh]; field_simp
  have hang : ∀ i : ℕ, (i : ℝ) * h < ang n a i ∧ ang n a i < ((i : ℝ) + 1) * h := ang_cell hn h1 h2
  have hdpos : ∀ i, 0 < |ang n a i - θ| := by
    intro i
    apply abs_pos.2
    intro h0
    apply hne
    rw [← sub_eq_zero.1 h0]; exact cos_n_ang hn h1 h2 i
  have hc : ∀ i, D * (h * (1 / |ang n a i - θ|)) ≤ Real.pi := by
    intro i
    have h5 : D ≤ n * |ang n a i - θ| := by
      rw [hD]
      have := Real.abs_cos_sub_cos_le (n * θ) (n * ang n a i)
      rw [cos_n_ang hn h1 h2 i, ← mul_sub, abs_mul, abs_of_pos hn', abs_sub_comm θ] at this
      exact this
    have := hdpos i
    calc D * (h * (1 / |ang n a i - θ|)) ≤
        (n * |ang n a i - θ|) * (h * (1 / |ang n a i - θ|)) := by gcongr
      _ = n * h := by field_simp
      _ = _ := hnh
  have hfar : ∀ i j : ℕ, ((j : ℝ) + 1) * h ≤ |ang n a i - θ| →
      D * (h * (1 / |ang n a i - θ|)) ≤ D * (1 / ((j : ℝ) + 1)) := by
    intro i j hij
    have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have := hdpos i
    gcongr
    rw [mul_one_div, div_le_div_iff₀ this hj]; linarith
  rw [Finset.mul_sum, split_sum _ hk.le]
  have hl1 : ∀ m : ℕ, m ≤ n → D * (1 + Real.log m) ≤ D * (1 + Real.log n) := by
    intro m hm
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h]; simp only [Nat.cast_zero, Real.log_zero]
      have := Real.log_natCast_nonneg n
      gcongr
    · have : Real.log m ≤ Real.log n := Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hm)
      gcongr
  have hL := harm_upper (fun j => D * (h * (1 / |ang n a (k - 1 - j) - θ|))) D Real.pi hD0 hp.le k
    (fun j _ => hc _) (by
      intro j hj
      apply hfar
      have h5 := (hang (k - 1 - (j + 2))).2
      have h6 : ((k - 1 - (j + 2) : ℕ) : ℝ) = (k : ℝ) - 1 - (j + 2) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      rw [h6] at h5
      rw [abs_sub_comm]
      refine le_trans ?_ (le_abs_self _)
      nlinarith)
  have hR := harm_upper (fun j => D * (h * (1 / |ang n a (k + j) - θ|))) D Real.pi hD0 hp.le (n - k)
    (fun j _ => hc _) (by
      intro j hj
      apply hfar
      have h5 := (hang (k + (j + 2))).1
      push_cast at h5
      refine le_trans ?_ (le_abs_self _)
      nlinarith)
  have h7 := hl1 k hk.le
  have h8 := hl1 (n - k) (Nat.sub_le _ _)
  linarith

lemma harm_lower (G : ℕ → ℝ) (m : ℕ) (h1 : ∀ j < m, 1 / ((j : ℝ) + 2) ≤ G j) :
    Real.log ((m : ℝ) + 1) - 1 ≤ ∑ j ∈ Finset.range m, G j := by
  have key : ∀ k, k ≤ m → (harmonic (k + 1) : ℝ) - 1 ≤ ∑ j ∈ Finset.range k, G j := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h2 := ih (by omega)
      have h3 := h1 k (by omega)
      rw [Finset.sum_range_succ, harmonic_succ]
      push_cast
      rw [one_div] at h3
      have e : (k : ℝ) + 1 + 1 = k + 2 := by ring
      rw [e]; linarith
  have h2 := key m le_rfl
  have h3 := log_add_one_le_harmonic (m + 1)
  have h4 : Real.log ((m : ℝ) + 1) ≤ Real.log ((m + 1 + 1 : ℕ) : ℝ) := by
    apply Real.log_le_log (by positivity); push_cast; linarith
  linarith

lemma recip_lower {n : ℕ} (hn : 0 < n) {a θ δ : ℝ} (h1 : -1 < a) (h2 : a < 1) (hδ : 0 < δ)
    (h3 : δ ≤ θ) (h4 : θ ≤ Real.pi - δ) (hne : Real.cos (n * θ) ≠ a) :
    2 * Real.log n + 2 * Real.log (δ / Real.pi) - 2 ≤
      ∑ i ∈ Finset.range n, Real.pi / n * (1 / |ang n a i - θ|) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp := Real.pi_pos
  obtain ⟨k, hk, hk1, hk2⟩ := cell_exists hn (by linarith) (by linarith : θ ≤ Real.pi)
  have hang : ∀ i : ℕ, (i : ℝ) * (Real.pi / n) < ang n a i ∧
    ang n a i < ((i : ℝ) + 1) * (Real.pi / n) := ang_cell hn h1 h2
  have hnh : (n : ℝ) * (Real.pi / n) = Real.pi := by field_simp
  have hh0 : 0 < Real.pi / n := by positivity
  have hδn : δ / Real.pi * n * (Real.pi / n) = δ := by field_simp
  generalize Real.pi / (n : ℝ) = h at *
  have hdpos : ∀ i, 0 < |ang n a i - θ| := by
    intro i
    apply abs_pos.2
    intro h0
    apply hne
    rw [← sub_eq_zero.1 h0]; exact cos_n_ang hn h1 h2 i
  have hnear : ∀ i j : ℕ, |ang n a i - θ| ≤ ((j : ℝ) + 2) * h →
      1 / ((j : ℝ) + 2) ≤ h * (1 / |ang n a i - θ|) := by
    intro i j hij
    have hj : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    rw [mul_one_div, div_le_div_iff₀ hj (hdpos i)]; linarith
  rw [split_sum _ hk.le]
  have hL := harm_lower (fun j => h * (1 / |ang n a (k - 1 - j) - θ|)) k (by
      intro j hj
      apply hnear
      have h5 := hang (k - 1 - j)
      have h6 : ((k - 1 - j : ℕ) : ℝ) = (k : ℝ) - 1 - j := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      rw [h6] at h5
      have hj0 : (0 : ℝ) ≤ j := by positivity
      rw [abs_le]
      constructor <;> nlinarith [h5.1, h5.2])
  have hR := harm_lower (fun j => h * (1 / |ang n a (k + j) - θ|)) (n - k) (by
      intro j hj
      apply hnear
      have h5 := hang (k + j)
      push_cast at h5
      have hj0 : (0 : ℝ) ≤ j := by positivity
      rw [abs_le]
      constructor <;> nlinarith [h5.1, h5.2])
  have hq : 0 < δ / Real.pi := by positivity
  have h7 : Real.log n + Real.log (δ / Real.pi) ≤ Real.log ((k : ℝ) + 1) := by
    rw [add_comm, ← Real.log_mul hq.ne' hn'.ne']
    apply Real.log_le_log (by positivity)
    apply le_of_mul_le_mul_right _ hh0
    linarith
  have h8 : Real.log n + Real.log (δ / Real.pi) ≤ Real.log (((n - k : ℕ) : ℝ) + 1) := by
    rw [add_comm, ← Real.log_mul hq.ne' hn'.ne', Nat.cast_sub hk.le]
    apply Real.log_le_log (by positivity)
    apply le_of_mul_le_mul_right _ hh0
    nlinarith
  linarith

lemma leb_node {n : ℕ} (hn : 0 < n) {a : ℝ} (h1 : -1 < a) (h2 : a < 1) (θ : ℝ)
    (hθ : Real.cos (n * θ) = a) :
    lebesgueFunction (levelRow n a) (Real.cos θ) = 1 := by
  have hP := congrArg (Polynomial.eval (Real.cos θ)) (poly_eq hn h1 h2)
  rw [Polynomial.eval_sub, Polynomial.Chebyshev.T_real_cos, Polynomial.eval_C,
    Polynomial.eval_mul, Polynomial.eval_C, Lagrange.eval_nodal] at hP
  push_cast at hP
  rw [hθ, sub_self] at hP
  have h3 : ∏ i, (Real.cos θ - levelRow n a i) = 0 := by
    rcases mul_eq_zero.1 hP.symm with h | h
    · exact absurd h (by positivity)
    · exact h
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h3
  rw [sub_eq_zero.1 hi]
  unfold lebesgueFunction
  rw [Finset.sum_eq_single i]
  · rw [Finset.prod_eq_one, abs_one]
    intro j hj
    apply div_self
    rw [sub_ne_zero]
    exact fun h => (Finset.ne_of_mem_erase hj) (row_inj hn h1 h2 h).symm
  · intro j _ hj
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hj.symm, Finset.mem_univ i⟩), abs_zero]
    simp
  · simp

lemma asymp {a δ : ℝ} (h1 : -1 < a) (h2 : a < 1) (hδ : 0 < δ) (hδ2 : δ < Real.pi) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 0 < n → ∀ θ, δ ≤ θ → θ ≤ Real.pi - δ →
      |Real.cos (n * θ) - a| * (2 * Real.log n) - K ≤
        Real.pi * Real.sqrt (1 - a ^ 2) * lebesgueFunction (levelRow n a) (Real.cos θ) ∧
      Real.pi * Real.sqrt (1 - a ^ 2) * lebesgueFunction (levelRow n a) (Real.cos θ) ≤
        |Real.cos (n * θ) - a| * (2 * Real.log n) + K := by
  have hp := Real.pi_pos
  have hs : 0 < Real.sqrt (1 - a ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have hsd : 0 < Real.sin (δ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  set C := Real.pi / Real.sin (δ / 2) with hC
  have hC0 : 0 < C := by positivity
  have hlogneg : Real.log (δ / Real.pi) ≤ 0 := by
    apply Real.log_nonpos (by positivity)
    rw [div_le_one hp]; linarith
  refine ⟨2 * (Real.pi * C) + 2 * (2 - 2 * Real.log (δ / Real.pi)) + 4 * Real.pi + 4 +
    Real.pi * Real.sqrt (1 - a ^ 2), ?_, ?_⟩
  · have : 0 < Real.pi * C := by positivity
    have : 0 < Real.pi * Real.sqrt (1 - a ^ 2) := by positivity
    linarith
  intro n hn θ h3 h4
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hK1 : 0 < Real.pi * C := by positivity
  have hK2 : 0 < Real.pi * Real.sqrt (1 - a ^ 2) := by positivity
  by_cases hne : Real.cos (n * θ) = a
  · rw [leb_node hn h1 h2 θ hne, hne]
    simp only [sub_self, abs_zero, zero_mul, mul_one]
    constructor <;> linarith
  have hform : Real.pi * Real.sqrt (1 - a ^ 2) * lebesgueFunction (levelRow n a) (Real.cos θ) =
      |Real.cos (n * θ) - a| * ∑ i ∈ Finset.range n, Real.pi / n * FF θ (ang n a i) := by
    rw [leb_formula hn h1 h2 θ hne, ← Finset.mul_sum]; field_simp
  rw [hform]
  have hdiff : |∑ i ∈ Finset.range n, Real.pi / n * FF θ (ang n a i) -
      ∑ i ∈ Finset.range n, Real.pi / n * (1 / |ang n a i - θ|)| ≤ Real.pi * C := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ i ∈ Finset.range n, |Real.pi / n * FF θ (ang n a i) -
        Real.pi / n * (1 / |ang n a i - θ|)| ≤ Real.pi / n * C := by
      intro i hi
      have hi' := ang_mem hn h1 h2 (Finset.mem_range.1 hi)
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / n)]
      gcongr
      apply FF_approx hδ h3 h4 hi'.1.le hi'.2.le
      rintro rfl
      exact hne (cos_n_ang hn h1 h2 i)
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
  have hU := recip_upper hn h1 h2 (by linarith) (by linarith) hne
  have hL := recip_lower hn h1 h2 hδ h3 h4 hne
  have hD2 : |Real.cos (n * θ) - a| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [Real.neg_one_le_cos (n * θ), Real.cos_le_one (n * θ)]
  have hD0 := abs_nonneg (Real.cos (n * θ) - a)
  generalize |Real.cos (n * θ) - a| = D at *
  generalize ∑ i ∈ Finset.range n, Real.pi / n * FF θ (ang n a i) = X at *
  generalize ∑ i ∈ Finset.range n, Real.pi / n * (1 / |ang n a i - θ|) = Y at *
  rw [abs_le] at hdiff
  constructor
  · have h5 : D * (2 * Real.log n + 2 * Real.log (δ / Real.pi) - 2 - Real.pi * C) ≤ D * X := by
      apply mul_le_mul_of_nonneg_left _ hD0; linarith
    have h6 : D * (2 - 2 * Real.log (δ / Real.pi) + Real.pi * C) ≤
        2 * (2 - 2 * Real.log (δ / Real.pi) + Real.pi * C) :=
      mul_le_mul_of_nonneg_right hD2 (by linarith)
    linarith
  · have h5 : D * X ≤ D * (Y + Real.pi * C) := by
      apply mul_le_mul_of_nonneg_left _ hD0; linarith
    have h6 : D * (2 + Real.pi * C) ≤ 2 * (2 + Real.pi * C) :=
      mul_le_mul_of_nonneg_right hD2 (by linarith)
    linarith

lemma UU_nonneg (β : ℝ) {n : ℕ} (hn : 0 < n) : 0 ≤ UU β n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp := Real.pi_pos
  have hs : 0 < Real.sin (Real.pi / (2 * n)) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have := Real.arccos_le_pi β
  unfold UU
  apply mul_nonneg
  · apply div_nonneg <;> linarith
  · positivity

lemma vol_edge {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    MeasureTheory.volume {x : ℝ | x ∈ Set.Icc (-1 : ℝ) 1 ∧
      (Real.arccos x < δ ∨ Real.pi - δ < Real.arccos x)} ≤ ENNReal.ofReal δ := by
  have hp := Real.pi_gt_three
  have hc := @Real.one_sub_sq_div_two_le_cos δ
  have hsub : {x : ℝ | x ∈ Set.Icc (-1 : ℝ) 1 ∧
      (Real.arccos x < δ ∨ Real.pi - δ < Real.arccos x)} ⊆
      Set.Icc (1 - δ ^ 2 / 2) 1 ∪ Set.Icc (-1) (-(1 - δ ^ 2 / 2)) := by
    rintro x ⟨hx, h | h⟩
    · left
      refine ⟨hc.trans ?_, hx.2⟩
      have := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg x) (by linarith) h.le
      rwa [Real.cos_arccos hx.1 hx.2] at this
    · right
      refine ⟨hx.1, ?_⟩
      have := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (Real.arccos_le_pi x) h.le
      rw [Real.cos_arccos hx.1 hx.2, Real.cos_pi_sub] at this
      linarith
  refine (MeasureTheory.measure_mono hsub).trans ((MeasureTheory.measure_union_le _ _).trans ?_)
  rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by nlinarith) (by nlinarith)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith

lemma length_lower {n : ℕ} (X : Fin n → ℝ) (u : ℝ) (B : Set ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hB : MeasureTheory.volume B ≤ ENNReal.ofReal r)
    (h : ∀ x ∈ Set.Icc (-1 : ℝ) 1, lebesgueFunction X x ≤ u → x ∈ B) :
    2 - r ≤ superlevelLength X u := by
  unfold superlevelLength
  set A := {x : ℝ | x ∈ Set.Icc (-1 : ℝ) 1 ∧ u < lebesgueFunction X x} with hA
  have hAf : MeasureTheory.volume A ≠ ⊤ :=
    ((MeasureTheory.measure_mono (fun x hx => hx.1 : A ⊆ Set.Icc (-1 : ℝ) 1)).trans_lt
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
  have hsub : Set.Icc (-1 : ℝ) 1 ⊆ A ∪ B := by
    intro x hx
    rcases lt_or_ge u (lebesgueFunction X x) with h1 | h1
    · exact Or.inl ⟨hx, h1⟩
    · exact Or.inr (h x hx h1)
  have h1 := (MeasureTheory.measure_mono hsub).trans ((MeasureTheory.measure_union_le _ _).trans
    (add_le_add_right hB _))
  rw [Real.volume_Icc, ← ENNReal.ofReal_toReal hAf,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg hr] at h1
  have h2 := (ENNReal.ofReal_le_ofReal_iff (add_nonneg ENNReal.toReal_nonneg hr)).1 h1
  linarith

lemma len_upper {a s t c : ℝ} (h1 : -1 < a) (h2 : a < 1) (hs : s = Real.sqrt (1 - a ^ 2))
    (ht : t = Real.pi * c / 2) (ht0 : 0 < s * t) (hb1 : -1 ≤ a - s * t) (hb2 : a + s * t ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, superlevelLength (levelRow n a) (c * Real.log n) <
      (2 - 2 * Real.arccos (a - s * t) / Real.pi) +
        (2 - 2 * Real.arccos (-(a + s * t)) / Real.pi) + ε := by
  have hp := Real.pi_gt_three
  set δ := min 1 (ε / 3) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ ε / 3 := min_le_right _ _
  obtain ⟨K, hK0, hK⟩ := asymp h1 h2 hδ0 (by linarith)
  have hcont : Continuous (fun η : ℝ => (2 - 2 * Real.arccos (a - s * t + η) / Real.pi) +
      (2 - 2 * Real.arccos (-(a + s * t) + η) / Real.pi)) := by
    have := Real.continuous_arccos
    fun_prop
  have h3 : ∀ᶠ η in 𝓝[>] (0 : ℝ), (2 - 2 * Real.arccos (a - s * t + η) / Real.pi) +
      (2 - 2 * Real.arccos (-(a + s * t) + η) / Real.pi) <
      (2 - 2 * Real.arccos (a - s * t) / Real.pi) +
        (2 - 2 * Real.arccos (-(a + s * t)) / Real.pi) + ε / 3 := by
    apply (hcont.tendsto 0).mono_left nhdsWithin_le_nhds |>.eventually_lt_const
    simp only [add_zero]; linarith
  obtain ⟨η, hη, hη0, hη1⟩ := (h3.and (Ioo_mem_nhdsGT ht0)).exists
  have h4 := ((tendsto_UU (a - s * t + η)).add (tendsto_UU (-(a + s * t) + η))).eventually_lt_const
    (lt_add_of_pos_right _ (show 0 < ε / 3 by linarith))
  have hlog : ∀ᶠ n : ℕ in atTop, K / (2 * η) + 1 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [h4, hlog, eventually_gt_atTop 0] with n h5 h6 hn
  have hU1 := UU_nonneg (a - s * t + η) hn
  have hU2 := UU_nonneg (-(a + s * t) + η) hn
  have hKlog : K < η * (2 * Real.log n) := by
    have := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 2 * η by linarith)
    have e : 2 * η * (K / (2 * η) + 1) = K + 2 * η := by field_simp
    linarith
  have hlogpos : 0 < 2 * Real.log n := by
    have : 0 ≤ K / (2 * η) := by positivity
    linarith
  have hmain : superlevelLength (levelRow n a) (c * Real.log n) ≤
      δ + (UU (a - s * t + η) n + UU (-(a + s * t) + η) n) := by
    unfold superlevelLength
    apply ENNReal.toReal_le_of_le_ofReal (by linarith)
    rw [ENNReal.ofReal_add hδ0.le (by linarith), ENNReal.ofReal_add hU1 hU2]
    refine le_trans (MeasureTheory.measure_mono ?_) ((MeasureTheory.measure_union_le _ _).trans
      (add_le_add (vol_edge hδ0 hδ1) ((MeasureTheory.measure_union_le _ _).trans
        (add_le_add (vol_le hn (by linarith) (by linarith) 1 (Or.inl rfl))
          (vol_le hn (by linarith) (by linarith) (-1) (Or.inr rfl))))))
    rintro x ⟨hx, hxL⟩
    by_cases hE : Real.arccos x < δ ∨ Real.pi - δ < Real.arccos x
    · exact Or.inl ⟨hx, hE⟩
    right
    push Not at hE
    have h7 := (hK n hn _ hE.1 hE.2).2
    rw [Real.cos_arccos hx.1 hx.2, ← hs] at h7
    have hs0 : 0 < s := by rw [hs]; exact Real.sqrt_pos.2 (by nlinarith)
    have h8 : Real.pi * s * (c * Real.log n) < Real.pi * s * lebesgueFunction (levelRow n a) x := by
      apply mul_lt_mul_of_pos_left hxL; positivity
    have h9 : (s * t - η) * (2 * Real.log n) <
        |Real.cos (n * Real.arccos x) - a| * (2 * Real.log n) := by
      have e : Real.pi * s * (c * Real.log n) = s * t * (2 * Real.log n) := by rw [ht]; ring
      linarith
    have h10 := lt_of_mul_lt_mul_right h9 hlogpos.le
    rcases lt_abs.1 h10 with h | h
    · right; exact ⟨hx, by linarith⟩
    · left; exact ⟨hx, by linarith⟩
  linarith

lemma len_lower {a s t c : ℝ} (h1 : -1 < a) (h2 : a < 1) (hs : s = Real.sqrt (1 - a ^ 2))
    (ht : t = Real.pi * c / 2) (ht0 : 0 < s * t) (hb1 : -1 < a - s * t)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 2 - 2 * Real.arccos (a - s * t) / Real.pi - ε <
      superlevelLength (levelRow n a) (c * Real.log n) := by
  have hp := Real.pi_gt_three
  set δ := min 1 (ε / 3) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ ε / 3 := min_le_right _ _
  obtain ⟨K, hK0, hK⟩ := asymp h1 h2 hδ0 (by linarith)
  have hcont : Continuous (fun η : ℝ =>
      (2 - 2 * Real.arccos (-(a - s * t) + η) / Real.pi)) := by
    have := Real.continuous_arccos
    fun_prop
  have h3 : ∀ᶠ η in 𝓝[>] (0 : ℝ), (2 - 2 * Real.arccos (-(a - s * t) + η) / Real.pi) <
      2 - 2 * Real.arccos (-(a - s * t)) / Real.pi + ε / 3 := by
    apply (hcont.tendsto 0).mono_left nhdsWithin_le_nhds |>.eventually_lt_const
    simp only [add_zero]; linarith
  obtain ⟨η, hη, hη0, hη1⟩ := (h3.and (Ioo_mem_nhdsGT (show 0 < 1 + (a - s * t) by linarith))).exists
  have h4 := (tendsto_UU (-(a - s * t) + η)).eventually_lt_const
    (lt_add_of_pos_right _ (show 0 < ε / 3 by linarith))
  have hlog : ∀ᶠ n : ℕ in atTop, K / (2 * η) + 1 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [h4, hlog, eventually_gt_atTop 0] with n h5 h6 hn
  have hU1 := UU_nonneg (-(a - s * t) + η) hn
  have hKlog : K < η * (2 * Real.log n) := by
    have := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 2 * η by linarith)
    have e : 2 * η * (K / (2 * η) + 1) = K + 2 * η := by field_simp
    linarith
  have hlogpos : 0 < 2 * Real.log n := by
    have : 0 ≤ K / (2 * η) := by positivity
    linarith
  have hmain := length_lower (levelRow n a) (c * Real.log n)
    ({x : ℝ | x ∈ Set.Icc (-1 : ℝ) 1 ∧ (Real.arccos x < δ ∨ Real.pi - δ < Real.arccos x)} ∪
      {x : ℝ | x ∈ Set.Icc (-1 : ℝ) 1 ∧
        (-1) * Real.cos (n * Real.arccos x) ≤ -(a - s * t) + η})
    (δ + UU (-(a - s * t) + η) n) (by linarith) (by
      rw [ENNReal.ofReal_add hδ0.le hU1]
      exact (MeasureTheory.measure_union_le _ _).trans
        (add_le_add (vol_edge hδ0 hδ1)
          (vol_le hn (by linarith) (by linarith) (-1) (Or.inr rfl)))) (by
      intro x hx hxL
      by_cases hE : Real.arccos x < δ ∨ Real.pi - δ < Real.arccos x
      · exact Or.inl ⟨hx, hE⟩
      right
      push Not at hE
      have h7 := (hK n hn _ hE.1 hE.2).1
      rw [Real.cos_arccos hx.1 hx.2, ← hs] at h7
      have hs0 : 0 < s := by rw [hs]; exact Real.sqrt_pos.2 (by nlinarith)
      have h8 : Real.pi * s * lebesgueFunction (levelRow n a) x ≤
          Real.pi * s * (c * Real.log n) := by
        apply mul_le_mul_of_nonneg_left hxL; positivity
      have h9 : |Real.cos (n * Real.arccos x) - a| * (2 * Real.log n) <
          (s * t + η) * (2 * Real.log n) := by
        have e : Real.pi * s * (c * Real.log n) = s * t * (2 * Real.log n) := by rw [ht]; ring
        linarith
      have h10 := lt_of_mul_lt_mul_right h9 hlogpos.le
      have := (abs_lt.1 h10).1
      exact ⟨hx, by linarith⟩)
  have e : 2 * (Real.pi - Real.arccos (a - s * t)) / Real.pi =
      2 - 2 * Real.arccos (a - s * t) / Real.pi := by field_simp
  rw [Real.arccos_neg, e] at hη
  linarith

lemma leb_one (X : Fin 1 → ℝ) (x : ℝ) : lebesgueFunction X x = 1 := by
  unfold lebesgueFunction
  rw [Fin.sum_univ_one, show (Finset.univ.erase (0 : Fin 1)) = ∅ by decide]
  simp

lemma ang_zero (n i : ℕ) : ang n 0 i = gr (Real.pi / n) i := by
  unfold ang gr; rw [mul_zero, Real.arccos_zero]; ring

lemma cheb_leb {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) :
    |Real.cos (n * θ)| * (2 * Real.log n + 1 / 4) ≤
      Real.pi * lebesgueFunction (levelRow n 0) (Real.cos θ) := by
  have hp := Real.pi_pos
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  by_cases h : Real.cos (n * θ) = 0
  · rw [leb_node hn0 (by norm_num) (by norm_num) θ h, h]; simp; positivity
  · rw [leb_formula hn0 (by norm_num) (by norm_num) θ h]
    have h1 := @cheb_lower n hn θ (by
      intro j hj h0
      apply h
      have h2 := congrArg (fun x => (Polynomial.Chebyshev.T ℝ n).eval x) h0
      simp only [Polynomial.Chebyshev.T_real_cos] at h2
      push_cast at h2
      rw [h2, ← ang_zero]
      exact cos_n_ang hn0 (by norm_num) (by norm_num) j)
    simp only [ang_zero]
    have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (Real.cos (n * θ)))
    refine h2.trans (le_of_eq ?_)
    norm_num
    field_simp

lemma vol_small {n : ℕ} (hn : 0 < n) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    MeasureTheory.volume {x : ℝ | x ∈ Set.Icc (-1 : ℝ) 1 ∧
      |Real.cos (n * Real.arccos x)| ≤ y} ≤
      ENNReal.ofReal (2 * Real.sin (Real.arcsin y / n) / Real.sin (Real.pi / (2 * n))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp := Real.pi_pos
  have hα0 : 0 ≤ Real.arcsin y := Real.arcsin_nonneg.2 hy0
  have hα1 := Real.arcsin_le_pi_div_two y
  have hy' : y ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hy1⟩
  set α := Real.arcsin y with hα
  have hgr : ∀ i, gr (Real.pi / n) i = (i * Real.pi + Real.pi / 2) / n := by
    intro i; unfold gr; ring
  refine (vol_cover n _ (fun i => gr (Real.pi / n) i - α / n)
    (fun i => gr (Real.pi / n) i + α / n) ?_ ?_).trans ?_
  · intro i hi
    have hi0 : (0 : ℝ) ≤ i * Real.pi := by positivity
    have hi' : ((i : ℝ) + 1) * Real.pi ≤ n * Real.pi := by
      have : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
      gcongr
    have h0 : 0 ≤ α / n := by positivity
    rw [hgr]
    refine ⟨?_, by linarith, ?_⟩
    · rw [← sub_div]; apply div_nonneg _ hn'.le; linarith
    · rw [← add_div, div_le_iff₀ hn']; linarith
  · rintro x ⟨hx, hx2⟩
    obtain ⟨i, hi, h1, h2⟩ := cell_exists hn (Real.arccos_nonneg x) (Real.arccos_le_pi x)
    set θ := Real.arccos x
    have h1' : i * Real.pi ≤ n * θ := by
      have := mul_le_mul_of_nonneg_left h1 hn'.le
      calc (i : ℝ) * Real.pi = n * (i * (Real.pi / n)) := by field_simp
        _ ≤ _ := this
    have h2' : n * θ ≤ (i + 1) * Real.pi := by
      have := mul_le_mul_of_nonneg_left h2 hn'.le
      calc _ ≤ _ := this
        _ = _ := by field_simp
    have hc : |Real.cos (n * θ)| = |Real.sin (n * θ - i * Real.pi - Real.pi / 2)| := by
      have := Real.cos_add_nat_mul_pi (n * θ - i * Real.pi) i
      rw [sub_add_cancel] at this
      rw [this, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Real.sin_sub_pi_div_two,
        abs_neg]
    rw [hc, abs_le] at hx2
    have h3 : n * θ - i * Real.pi - Real.pi / 2 ≤ α :=
      (Real.le_arcsin_iff_sin_le ⟨by linarith, by linarith⟩ hy').2 hx2.2
    have h4 : -(n * θ - i * Real.pi - Real.pi / 2) ≤ α :=
      (Real.le_arcsin_iff_sin_le ⟨by linarith, by linarith⟩ hy').2 (by
        rw [Real.sin_neg]; linarith [hx2.1])
    refine ⟨i, hi, θ, ?_, ?_, (Real.cos_arccos hx.1 hx.2).symm⟩
    · rw [hgr, ← sub_div, div_le_iff₀ hn']; linarith
    · rw [hgr, ← add_div, le_div_iff₀ hn']; linarith
  · apply ENNReal.ofReal_le_ofReal
    apply le_of_eq
    have : ∀ i ∈ Finset.range n, Real.cos (gr (Real.pi / n) i - α / n) -
        Real.cos (gr (Real.pi / n) i + α / n) =
        2 * Real.sin (α / n) * Real.sin (((i : ℝ) + 1 / 2) * (Real.pi / n)) := by
      intro i _
      rw [Real.cos_sub, Real.cos_add]; unfold gr; ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, sum_sin_mid hn]; ring

lemma roots_le {c t : ℝ} (hc : 0 < c) (ht : t = Real.pi * c / 2) (ht0 : 0 < t) (ht1 : t < 1)
    {n : ℕ} (hn : 0 < n) :
    4 / Real.pi * Real.arccos t ≤ superlevelLength (levelRow n 0) (c * Real.log n) := by
  have hp := Real.pi_pos
  have hα0 : 0 < Real.arcsin t := Real.arcsin_pos.2 ht0
  have hα1 := Real.arcsin_le_pi_div_two t
  have hroots : 4 / Real.pi * Real.arccos t = 2 - 4 / Real.pi * Real.arcsin t := by
    rw [Real.arccos_eq_pi_div_two_sub_arcsin]; field_simp; ring
  rw [hroots]
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · have : n = 1 := by omega
    subst this
    have h3 := length_lower (levelRow 1 0) (c * Real.log ((1 : ℕ) : ℝ)) ∅ 0 le_rfl (by simp) (by
      intro x _ hx
      rw [leb_one] at hx
      norm_num at hx)
    have h4 : 0 < 4 / Real.pi * Real.arcsin t := by positivity
    exact le_trans (by linarith) h3
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast h2
  have hlog : 0 < Real.log n := Real.log_pos (by linarith)
  set l := Real.log n with hl
  have hlogu : 2 * l + 1 / 4 ≤ 0.6 * n ^ 2 := by
    have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n / 2 by linarith)
    rw [Real.log_div (by linarith) (by norm_num)] at h3
    nlinarith [Real.log_two_lt_d9]
  set b := 2 * l / (2 * l + 1 / 4) with hb
  have hb0 : 0 < b := by positivity
  have hb1 : b ≤ 1 := by rw [hb, div_le_one (by positivity)]; linarith
  have hbt : b * t ≤ 1 := by nlinarith
  set a0 := Real.pi / (2 * n) with ha0
  have ha00 : 0 < a0 := by positivity
  have hsa : b * a0 ≤ Real.sin a0 := by
    have h3 := Real.sin_gt_sub_cube ha00
    have h4 : a0 ^ 2 / 6 ≤ 1 - b := by
      have e1 : 1 - b = 1 / 4 / (2 * l + 1 / 4) := by rw [hb]; field_simp; ring
      have e2 : a0 ^ 2 / 6 = Real.pi ^ 2 / (24 * n ^ 2) := by rw [ha0]; field_simp; norm_num
      rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
      have h10 : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_lt_d2]
      have h11 : Real.pi ^ 2 * (2 * l + 1 / 4) ≤ 10 * (0.6 * n ^ 2) := by gcongr
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 ha00.le
    have e3 : a0 * (a0 ^ 2 / 6) = a0 ^ 3 / 6 := by ring
    linarith
  have hsa0 : 0 < Real.sin a0 := lt_of_lt_of_le (by positivity) hsa
  have harc : Real.arcsin (b * t) ≤ b * Real.arcsin t := by
    have hbα : b * Real.arcsin t ≤ Real.pi / 2 := by nlinarith
    rw [Real.arcsin_le_iff_le_sin ⟨by linarith [mul_pos hb0 ht0], hbt⟩
      ⟨by linarith [mul_pos hb0 hα0], hbα⟩]
    have h3 := strictConcaveOn_sin_Icc.concaveOn.2 (x := Real.arcsin t) (y := 0)
      ⟨hα0.le, by linarith⟩ ⟨le_rfl, hp.le⟩ hb0.le (show 0 ≤ 1 - b by linarith) (by ring)
    simp only [smul_eq_mul, Real.sin_zero, mul_zero, add_zero] at h3
    rwa [Real.sin_arcsin (by linarith) ht1.le] at h3
  have hbt0 : 0 ≤ b * t := by positivity
  have hq0 : 0 ≤ Real.arcsin (b * t) / n := div_nonneg (Real.arcsin_nonneg.2 hbt0) (by linarith)
  have hR : 2 * Real.sin (Real.arcsin (b * t) / n) / Real.sin a0 ≤
      4 / Real.pi * Real.arcsin t := by
    rw [div_le_iff₀ hsa0]
    calc 2 * Real.sin (Real.arcsin (b * t) / n) ≤ 2 * (Real.arcsin (b * t) / n) := by
          gcongr; exact Real.sin_le hq0
      _ ≤ 2 * (b * Real.arcsin t / n) := by gcongr
      _ = 4 / Real.pi * Real.arcsin t * (b * a0) := by rw [ha0]; field_simp; norm_num
      _ ≤ _ := by gcongr
  have h3 := length_lower (levelRow n 0) (c * l) _ (4 / Real.pi * Real.arcsin t) (by positivity)
    ((vol_small hn hbt0 hbt).trans (ENNReal.ofReal_le_ofReal hR)) (by
      intro x hx hxL
      refine ⟨hx, ?_⟩
      have h4 := cheb_leb h2 (Real.arccos x)
      rw [Real.cos_arccos hx.1 hx.2, ← hl] at h4
      have h5 := mul_le_mul_of_nonneg_left hxL hp.le
      have e : b * t = Real.pi * (c * l) / (2 * l + 1 / 4) := by rw [hb, ht]; field_simp
      rw [e, le_div_iff₀ (by positivity)]
      linarith)
  exact h3

end Prove2MeLebesgueLengths.Proof_chebyshev_not_extremal

open Prove2MeLebesgueLengths.Proof_chebyshev_not_extremal

theorem Prove2MeLebesgueLengths.chebyshev_not_extremal (c : ℝ)
    (hc : 0 < c) (hc' : c < 2 / Real.pi) :
    let t := Real.pi * c / 2
    let a := (1 - t ^ 2) / (1 + t ^ 2)
    let shifted := 4 / Real.pi * Real.arcsin (Real.sqrt a)
    let roots := 4 / Real.pi * Real.arccos t
    let lengthAt := fun (b : ℝ) (n : ℕ) =>
      superlevelLength (levelRow n b) (c * Real.log (n : ℝ))
    (∀ n : ℕ, 0 < n → IsRow (levelRow n a) ∧ IsRow (levelRow n 0) ∧ roots ≤ lengthAt 0 n) ∧
    Tendsto (lengthAt a) atTop (𝓝 shifted) ∧
    Tendsto (lengthAt 0) atTop (𝓝 roots) ∧
    shifted < roots := by
  intro t a shifted roots lengthAt
  have hp := Real.pi_pos
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 := by
    rw [lt_div_iff₀ hp] at hc'
    change Real.pi * c / 2 < 1
    linarith
  have htdef : t = Real.pi * c / 2 := rfl
  have hadef : a = (1 - t ^ 2) / (1 + t ^ 2) := rfl
  have hsh : shifted = 4 / Real.pi * Real.arcsin (Real.sqrt a) := rfl
  have hro : roots = 4 / Real.pi * Real.arccos t := rfl
  have hlen : ∀ b n, lengthAt b n = superlevelLength (levelRow n b) (c * Real.log (n : ℝ)) :=
    fun _ _ => rfl
  clear_value t a shifted roots lengthAt
  have ht2 : t ^ 2 < 1 := by nlinarith
  have hq : 0 < 1 + t ^ 2 := by positivity
  have ha0 : 0 < a := by rw [hadef]; apply div_pos <;> linarith
  have ha1 : a < 1 := by rw [hadef, div_lt_one hq]; nlinarith [sq_pos_of_pos ht0]
  have hs : 2 * t / (1 + t ^ 2) = Real.sqrt (1 - a ^ 2) := by
    symm
    rw [Real.sqrt_eq_iff_mul_self_eq (by nlinarith) (by positivity), hadef]
    field_simp; ring
  have hst : 2 * t / (1 + t ^ 2) * t = 1 - a := by rw [hadef]; field_simp; ring
  have hs1 : (1 : ℝ) = Real.sqrt (1 - 0 ^ 2) := by norm_num
  have hroots : ∀ n : ℕ, 0 < n → roots ≤ lengthAt 0 n := fun n hn => by
    rw [hro, hlen]; exact roots_le hc htdef ht0 ht1 hn
  have hrootval : (2 - 2 * Real.arccos (0 - 1 * t) / Real.pi) +
        (2 - 2 * Real.arccos (-(0 + 1 * t)) / Real.pi) = roots := by
    rw [hro, one_mul, zero_sub, zero_add, Real.arccos_neg]; field_simp; ring
  have hshval : 2 - 2 * Real.arccos (a - 2 * t / (1 + t ^ 2) * t) / Real.pi = shifted := by
    have hα0 : 0 ≤ Real.arcsin (Real.sqrt a) := Real.arcsin_nonneg.2 (Real.sqrt_nonneg _)
    have hα1 := Real.arcsin_le_pi_div_two (Real.sqrt a)
    have hsq : Real.sqrt a ≤ 1 := Real.sqrt_le_one.2 ha1.le
    have e : a - 2 * t / (1 + t ^ 2) * t =
        Real.cos (Real.pi - 2 * Real.arcsin (Real.sqrt a)) := by
      rw [hst, Real.cos_pi_sub, Real.cos_two_mul, Real.cos_sq', Real.sin_arcsin
        (by linarith [Real.sqrt_nonneg a]) hsq, Real.sq_sqrt ha0.le]
      ring
    rw [e, Real.arccos_cos (by linarith) (by linarith), hsh]; field_simp; ring
  refine ⟨fun n hn => ⟨row_isRow hn (by linarith) ha1, row_isRow hn (by norm_num) (by norm_num),
    hroots n hn⟩, ?_, ?_, ?_⟩
  · rw [tendsto_order]
    constructor
    · intro r hr
      have := len_lower (c := c) (by linarith) ha1 hs htdef (by rw [hst]; linarith)
        (by rw [hst]; linarith) (sub_pos.2 hr)
      filter_upwards [this] with n hn
      rw [hshval] at hn
      rw [hlen]; linarith
    · intro r hr
      have := len_upper (c := c) (by linarith) ha1 hs htdef (by rw [hst]; linarith)
        (by rw [hst]; linarith) (by rw [hst]; linarith) (sub_pos.2 hr)
      filter_upwards [this] with n hn
      have e : 2 - 2 * Real.arccos (-(a + 2 * t / (1 + t ^ 2) * t)) / Real.pi = 0 := by
        rw [hst, show -(a + (1 - a)) = (-1 : ℝ) by ring, Real.arccos_neg_one]; field_simp; ring
      rw [hshval, e] at hn
      rw [hlen]; linarith
  · rw [tendsto_order]
    constructor
    · intro r hr
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact hr.trans_le (hroots n hn)
    · intro r hr
      have := len_upper (a := 0) (c := c) (by norm_num) (by norm_num) hs1 htdef (by linarith)
        (by linarith) (by linarith) (sub_pos.2 hr)
      filter_upwards [this] with n hn
      rw [hrootval] at hn
      rw [hlen]; linarith
  · rw [hsh, hro, Real.arccos_eq_arcsin ht0.le]
    have h1 : a < 1 - t ^ 2 := by
      rw [hadef, div_lt_iff₀ hq]; nlinarith [sq_pos_of_pos ht0]
    have h2 : Real.sqrt a < Real.sqrt (1 - t ^ 2) := Real.sqrt_lt_sqrt ha0.le h1
    have h3 : Real.arcsin (Real.sqrt a) < Real.arcsin (Real.sqrt (1 - t ^ 2)) :=
      Real.arcsin_lt_arcsin (by linarith [Real.sqrt_nonneg a]) h2
        (Real.sqrt_le_one.2 (by nlinarith))
    gcongr
