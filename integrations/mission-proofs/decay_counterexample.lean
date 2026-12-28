-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeErdosContractedZeros.Proof_decay_counterexample.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeErdosContractedZeros

open Filter Prove2MeErdosContractedZeros
open scoped Topology

namespace Prove2MeErdosContractedZeros.Proof_decay_counterexample

open Polynomial in
noncomputable def opP (L : Polynomial ℝ →ₗ[ℝ] ℝ) : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => X
  | (n+2) => X * opP L (n+1) - C (L (opP L (n+1) * opP L (n+1)) / L (opP L n * opP L n)) * opP L n

open Polynomial in
theorem opP_deg (L : Polynomial ℝ →ₗ[ℝ] ℝ) : ∀ n : ℕ, (opP L n).Monic ∧ (opP L n).natDegree = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [opP]
    | 1 => simp [opP, monic_X]
    | (n+2) =>
      obtain ⟨h1, h2⟩ := ih (n+1) (by omega)
      obtain ⟨h3, h4⟩ := ih n (by omega)
      have hm : (X * opP L (n+1)).Monic := monic_X.mul h1
      have hd : (X * opP L (n+1)).natDegree = n+2 := by
        rw [monic_X.natDegree_mul h1, h2, natDegree_X]; omega
      have hnd : (C (L (opP L (n+1) * opP L (n+1)) / L (opP L n * opP L n)) * opP L n).natDegree < (X * opP L (n+1)).natDegree := by
        rw [hd]
        refine lt_of_le_of_lt (natDegree_C_mul_le _ _) ?_
        rw [h4]; omega
      constructor
      · rw [opP]; exact hm.sub_of_left (degree_lt_degree hnd)
      · rw [opP, natDegree_sub_eq_left_of_natDegree_lt hnd, hd]

open Polynomial in
theorem opP_parity (L : Polynomial ℝ →ₗ[ℝ] ℝ) : ∀ n : ℕ, (opP L n).comp (-X) = C ((-1)^n) * opP L n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [opP]
    | 1 => simp [opP]
    | (n+2) =>
      rw [opP]
      simp only [sub_comp, mul_comp, X_comp, C_comp, ih (n+1) (by omega), ih n (by omega)]
      simp only [pow_succ, C_mul, C_neg, C_1]
      ring

open Polynomial in
theorem opP_orth (L : Polynomial ℝ →ₗ[ℝ] ℝ) (hpos : ∀ p, p ≠ 0 → 0 < L (p*p))
    (hev : ∀ p : Polynomial ℝ, L (p.comp (-X)) = L p) :
    ∀ n : ℕ, ∀ q : Polynomial ℝ, q.degree < (n : WithBot ℕ) → L (opP L n * q) = 0 := by
  have key : ∀ m : ℕ, ∀ q : Polynomial ℝ, q.degree < ((m+1 : ℕ) : WithBot ℕ) → ∃ (a : ℝ) (r : Polynomial ℝ), q = C a * opP L m + r ∧ r.degree < (m : WithBot ℕ) := by
    intro m q hq
    obtain ⟨h1, h2⟩ := opP_deg L m
    refine ⟨q.coeff m, q - C (q.coeff m) * opP L m, by ring, ?_⟩
    rw [degree_lt_iff_coeff_zero] at hq ⊢
    intro k hk
    rcases Nat.lt_or_ge m k with h | h
    · rw [coeff_sub, coeff_C_mul, hq k (by omega), coeff_eq_zero_of_natDegree_lt (by omega : (opP L m).natDegree < k)]; simp
    · have : k = m := by omega
      subst this
      have : (opP L k).coeff k = 1 := by
        have := h1.coeff_natDegree; rwa [h2] at this
      rw [coeff_sub, coeff_C_mul, this]; simp
  have hC : ∀ (a : ℝ) p, L (C a * p) = a * L p := by
    intro a p; rw [← smul_eq_C_mul, map_smul, smul_eq_mul]
  have hodd : ∀ m, L (opP L (m+1) * opP L m) = 0 := by
    intro m
    have h := hev (opP L (m+1) * opP L m)
    rw [mul_comp, opP_parity, opP_parity] at h
    have e : C ((-1:ℝ)^(m+1)) * opP L (m+1) * (C ((-1)^m) * opP L m) = C (-1) * (opP L (m+1) * opP L m) := by
      have : C ((-1:ℝ)^(m+1)) * C ((-1)^m) = C (-1) := by
        rw [← C_mul]; congr 1; rw [pow_succ, mul_right_comm, ← mul_pow]; simp
      calc _ = (C ((-1:ℝ)^(m+1)) * C ((-1)^m)) * (opP L (m+1) * opP L m) := by ring
        _ = _ := by rw [this]
    rw [e, hC] at h; linarith
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => intro q hq
           have : q = 0 := by
             ext k
             rw [degree_lt_iff_coeff_zero] at hq
             simpa using hq k (by omega)
           simp [this]
    | 1 => intro q hq
           obtain ⟨a, r, h, hr⟩ := key 0 q (by simpa using hq)
           have : r = 0 := by
             ext k
             rw [degree_lt_iff_coeff_zero] at hr
             simpa using hr k (by omega)
           rw [h, this, add_zero, mul_left_comm, hC, hodd 0, mul_zero]
    | (n+2) =>
      intro q hq
      obtain ⟨a, r, h, hr⟩ := key (n+1) q (by exact_mod_cast hq)
      obtain ⟨b, t, h', ht⟩ := key n r hr
      obtain ⟨h1, h2⟩ := opP_deg L (n+1)
      obtain ⟨h3, h4⟩ := opP_deg L n
      have e1 : L (opP L (n+2) * opP L (n+1)) = 0 := hodd (n+1)
      have hXd : (X * opP L n - opP L (n+1)).degree < ((n+1 : ℕ) : WithBot ℕ) := by
        have hm : (X * opP L n).Monic := monic_X.mul h3
        have hd : (X * opP L n).natDegree = n+1 := by
          rw [monic_X.natDegree_mul h3, h4, natDegree_X]; omega
        have hdd : (X * opP L n).degree = ((n+1 : ℕ) : WithBot ℕ) := by
          rw [degree_eq_natDegree hm.ne_zero, hd]
        rw [← hdd]
        refine degree_sub_lt_left ?_ hm.ne_zero ?_
        · rw [hdd, degree_eq_natDegree h1.ne_zero, h2]
        · rw [hm.leadingCoeff, h1.leadingCoeff]
      have hne := hpos _ h3.ne_zero
      have e2 : L (opP L (n+2) * opP L n) = 0 := by
        have : opP L (n+2) * opP L n = opP L (n+1) * (X * opP L n - opP L (n+1)) + opP L (n+1) * opP L (n+1) - C (L (opP L (n+1) * opP L (n+1)) / L (opP L n * opP L n)) * (opP L n * opP L n) := by
          rw [opP]; ring
        rw [this, map_sub, map_add, ih (n+1) (by omega) _ hXd, hC]
        field_simp; ring
      have e3 : L (opP L (n+2) * t) = 0 := by
        have : opP L (n+2) * t = opP L (n+1) * (X * t) - C (L (opP L (n+1) * opP L (n+1)) / L (opP L n * opP L n)) * (opP L n * t) := by
          rw [opP]; ring
        rw [this, map_sub, hC, ih n (by omega) t ht, ih (n+1) (by omega)]
        · simp
        · rw [degree_lt_iff_coeff_zero] at ht ⊢
          intro k hk
          obtain ⟨k, rfl⟩ : ∃ l, k = l+1 := ⟨k-1, by omega⟩
          rw [coeff_X_mul]; exact ht k (by omega)
      have : opP L (n+2) * q = C a * (opP L (n+2) * opP L (n+1)) + (C b * (opP L (n+2) * opP L n) + opP L (n+2) * t) := by
        rw [h, h']; ring
      rw [this, map_add, map_add, hC, hC, e1, e2, e3]; simp

open Polynomial in
theorem simple_roots (L : Polynomial ℝ →ₗ[ℝ] ℝ)
    (hpos' : ∀ p : Polynomial ℝ, p ≠ 0 → (∀ x, 0 ≤ p.eval x) → L p ≠ 0)
    (p : Polynomial ℝ) (n : ℕ) (hm : p.Monic) (hd : p.natDegree = n)
    (ho : ∀ q : Polynomial ℝ, q.degree < (n : WithBot ℕ) → L (p * q) = 0) : p.roots.card = n ∧ p.roots.Nodup := by
  have main : ∀ g s : Polynomial ℝ, p = s * g → 0 < s.natDegree → (∀ x, 0 ≤ s.eval x) → False := by
    intro g s h hs hx
    have hg : g ≠ 0 := by rintro rfl; simp at h; exact hm.ne_zero h
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs
    refine hpos' (p * g) (mul_ne_zero hm.ne_zero hg) ?_ (ho g ?_)
    · intro x; rw [h]; simp only [eval_mul]
      nlinarith [mul_nonneg (hx x) (mul_self_nonneg (eval x g))]
    · rw [degree_eq_natDegree hg]
      have := natDegree_mul hs0 hg
      rw [← h] at this
      exact_mod_cast (by omega : g.natDegree < n)
  constructor
  · obtain ⟨q, h1, h2, h3⟩ := p.exists_prod_multiset_X_sub_C_mul
    by_contra hne
    have hq : q.natDegree ≠ 0 := by omega
    have hq0 : q ≠ 0 := by rintro rfl; simp at hq
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ q (by
      intro h; exact hq (natDegree_eq_of_degree_eq_some h))
    by_cases him : z.im = 0
    · have : z = (z.re : ℂ) := by apply Complex.ext <;> simp [him]
      rw [this] at hz
      have hz' : q.eval z.re = 0 := by
        have h5 : aeval ((z.re:ℝ):ℂ) q = ((q.eval z.re : ℝ) : ℂ) := by
          have := aeval_algebraMap_apply ℂ z.re q
          simpa using this
        rw [h5] at hz; exact_mod_cast hz
      have : z.re ∈ q.roots := by rw [mem_roots hq0]; exact hz'
      rw [h3] at this; simp at this
    · obtain ⟨g, hg⟩ := (quadratic_dvd_of_aeval_eq_zero_im_ne_zero q hz him).trans (Dvd.intro_left _ h1)
      refine main g _ hg ?_ ?_
      · have : (X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) : Polynomial ℝ).natDegree = 2 := by compute_degree!
        omega
      · intro x
        simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
        rw [Complex.sq_norm, Complex.normSq_apply]
        nlinarith [sq_nonneg (x - z.re), mul_self_nonneg z.im]
  · by_contra hnd
    rw [Multiset.nodup_iff_count_le_one] at hnd
    push Not at hnd
    obtain ⟨r, hr⟩ := hnd
    rw [count_roots] at hr
    obtain ⟨g, hg⟩ := (pow_dvd_pow (X - C r) (show 2 ≤ _ from hr)).trans (pow_rootMultiplicity_dvd p r)
    refine main g _ hg ?_ ?_
    · rw [natDegree_pow, natDegree_X_sub_C]; norm_num
    · intro x; simp only [eval_pow]; positivity

noncomputable def GG (b : ℕ → ℝ) (n : ℕ) : ℕ → ℕ → ℕ → ℝ
  | 0, i, j => if i = j then 1 else 0
  | (k+1), i, j => (if 1 ≤ j then GG b n k i (j-1) else 0) + (if j+1 < n then GG b n k i (j+1) * b (j+1) else 0)

noncomputable def TT (b : ℕ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (if (j:ℕ) = i+1 then 1 else 0) + (if (i:ℕ) = j+1 then b i else 0)

theorem TT_pow (b : ℕ → ℝ) (n k : ℕ) (i j : Fin n) : ((TT b n)^k) i j = GG b n k i j := by
  induction k generalizing j with
  | zero => simp [GG, Matrix.one_apply, Fin.ext_iff]
  | succ k ih =>
    have hT : ∀ i j, TT b n i j = (if (j:ℕ) = i+1 then 1 else 0) + (if (i:ℕ) = j+1 then b i else 0) := fun _ _ => rfl
    rw [pow_succ, Matrix.mul_apply, GG]
    simp only [ih, hT, mul_add, Finset.sum_add_distrib]
    congr 1
    · split_ifs with h
      · rw [Finset.sum_eq_single (⟨(j:ℕ)-1, by omega⟩ : Fin n)]
        · rw [if_pos (by simp; omega)]; simp
        · intro x _ hx
          rw [if_neg (by intro h'; apply hx; ext; simp; omega)]; simp
        · simp
      · apply Finset.sum_eq_zero
        intro x _
        rw [if_neg (by omega)]; simp
    · split_ifs with h
      · rw [Finset.sum_eq_single (⟨(j:ℕ)+1, h⟩ : Fin n)]
        · simp
        · intro x _ hx
          rw [if_neg (by intro h'; apply hx; ext; simp; omega)]; simp
        · simp
      · apply Finset.sum_eq_zero
        intro x _
        rw [if_neg (by omega)]; simp

open Polynomial in
theorem power_sums (P : ℕ → Polynomial ℝ) (hP0 : P 0 = 1) (hP1 : P 1 = X) (c : ℕ → ℝ)
    (hrec : ∀ n, P (n+2) = X * P (n+1) - C (c (n+1)) * P n)
    (hdeg : ∀ n, (P n).Monic ∧ (P n).natDegree = n) (s : ℝ) (hs : 0 < s) (n : ℕ)
    (hr : (P n).roots.card = n ∧ (P n).roots.Nodup) (k : ℕ) :
    (((P n).roots.map (fun x => (x/s)^k)).sum) = ∑ m ∈ Finset.range n, GG (fun m => c m / s^2) n k m m := by
  set b : ℕ → ℝ := fun m => c m / s^2 with hb
  obtain ⟨hc, hnd⟩ := hr
  let S : Finset ℝ := ⟨(P n).roots, hnd⟩
  have hSc : S.card = n := hc
  let e := S.orderIsoOfFin hSc
  let x : Fin n → ℝ := fun i => (e i : ℝ)
  have hxinj : Function.Injective x := fun i j h => e.injective (Subtype.ext h)
  have hxr : ∀ i, (P n).eval (x i) = 0 := by
    intro i
    have : x i ∈ (P n).roots := (e i).2
    exact (mem_roots'.1 this).2
  let V : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (P j).eval (x i)
  have hV : IsUnit V.det := by
    have h1 := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde x (fun j => P j) (fun j => (hdeg j).2) (fun j => (hdeg j).1)
    have h2 : V.det = (Matrix.vandermonde x).det := h1.symm
    have : V.det ≠ 0 := by
      rw [h2]; exact Matrix.det_vandermonde_ne_zero_iff.2 hxinj
    exact this.isUnit
  let D' : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun j => (s^(j:ℕ))⁻¹)
  let W := V * D'
  have hW : IsUnit W.det := by
    rw [Matrix.det_mul]; refine hV.mul ?_
    rw [Matrix.det_diagonal]
    exact (Finset.prod_ne_zero_iff.2 (fun i _ => inv_ne_zero (pow_ne_zero _ hs.ne'))).isUnit
  have hWa : ∀ i j, W i j = (P j).eval (x i) * (s^(j:ℕ))⁻¹ := by
    intro i j; simp [W, D', V, Matrix.mul_diagonal]
  let Y : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i => x i / s)
  have hrec' : ∀ (i : Fin n) (m : ℕ), x i * (P m).eval (x i) = (P (m+1)).eval (x i) + (if 1 ≤ m then c m * (P (m-1)).eval (x i) else 0) := by
    intro i m
    rcases m with _ | m
    · simp [hP0, hP1]
    · have := congrArg (fun p => p.eval (x i)) (hrec m)
      simp only [eval_sub, eval_mul, eval_X, eval_C] at this
      simp [this]
  have hint : W * (TT b n).transpose = Y * W := by
    ext i j
    rw [Matrix.mul_apply, Matrix.diagonal_mul]
    simp only [Matrix.transpose_apply, TT, Matrix.of_apply, mul_add, Finset.sum_add_distrib, hWa]
    have h1 : ∑ y : Fin n, (P y).eval (x i) * (s^(y:ℕ))⁻¹ * (if (y:ℕ) = j+1 then 1 else 0) = (P (j+1)).eval (x i) * (s^((j:ℕ)+1))⁻¹ := by
      by_cases h : (j:ℕ)+1 < n
      · rw [Finset.sum_eq_single (⟨(j:ℕ)+1, h⟩ : Fin n)]
        · simp
        · intro y _ hy
          rw [if_neg (by intro h'; apply hy; ext; simp; omega)]; simp
        · simp
      · have : (j:ℕ)+1 = n := by omega
        rw [this, hxr, zero_mul]
        apply Finset.sum_eq_zero
        intro y _; rw [if_neg (by omega)]; simp
    have h2 : ∑ y : Fin n, (P y).eval (x i) * (s^(y:ℕ))⁻¹ * (if (j:ℕ) = y+1 then b j else 0) = (if 1 ≤ (j:ℕ) then c j * (P (j-1)).eval (x i) else 0) * (s^((j:ℕ)+1))⁻¹ := by
      split_ifs with h
      · rw [Finset.sum_eq_single (⟨(j:ℕ)-1, by omega⟩ : Fin n)]
        · rw [if_pos (by simp; omega)]
          obtain ⟨m, hm⟩ : ∃ m, (j:ℕ) = m+1 := ⟨j-1, by omega⟩
          simp only [hm, hb, Nat.add_sub_cancel]
          field_simp
          ring
        · intro y _ hy
          rw [if_neg (by intro h'; apply hy; ext; simp; omega)]; simp
        · simp
      · rw [zero_mul]; apply Finset.sum_eq_zero
        intro y _; rw [if_neg (by omega)]; simp
    rw [h1, h2, ← add_mul, ← hrec' i j]
    field_simp
    ring
  have hpow : W * ((TT b n).transpose)^k = Y^k * W := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, hint, ← mul_assoc, ← pow_succ]
  have htr : ((TT b n)^k).trace = (Y^k).trace := by
    have h1 : ((TT b n).transpose)^k = W⁻¹ * (Y^k * W) := by
      rw [← hpow, ← mul_assoc, Matrix.nonsing_inv_mul _ hW, one_mul]
    rw [← Matrix.trace_transpose, Matrix.transpose_pow, h1, Matrix.trace_mul_comm, mul_assoc, Matrix.mul_nonsing_inv _ hW, mul_one]
  have hl : (Y^k).trace = ∑ i, (x i / s)^k := by
    simp [Y, Matrix.diagonal_pow, Matrix.trace_diagonal]
  have hr : ((TT b n)^k).trace = ∑ m ∈ Finset.range n, GG b n k m m := by
    rw [Finset.sum_range]
    simp [Matrix.trace, TT_pow]
  rw [← hr, htr, hl]
  change ∑ y ∈ S, (y/s)^k = _
  rw [← Finset.sum_coe_sort S]
  exact (Equiv.sum_comp e.toEquiv (fun y : S => ((y:ℝ)/s)^k)).symm

noncomputable def ee (β : ℝ) : ℕ → ℤ → ℝ
  | 0, d => if d = 0 then 1 else 0
  | (k+1), d => ee β k (d-1) + ee β k (d+1) * β

theorem ee_supp (β : ℝ) (k : ℕ) : ∀ d : ℤ, (k:ℤ) < |d| → ee β k d = 0 := by
  induction k with
  | zero => intro d hd; rw [ee, if_neg]; rintro rfl; simp at hd
  | succ k ih =>
    intro d hd
    push_cast at hd
    rw [ee, ih _ (by rw [lt_abs] at *; omega), ih _ (by rw [lt_abs] at *; omega)]; simp

theorem ee_val (β : ℝ) (k : ℕ) : ∀ j : ℕ, ee β k (2*(j:ℤ)-k) = (k.choose j : ℝ) * β^(k-j) := by
  induction k with
  | zero =>
    intro j
    rcases j with _ | j
    · simp [ee]
    · rw [ee, if_neg (by push_cast; omega)]; simp
  | succ k ih =>
    intro j
    rw [ee]
    rcases j with _ | j
    · rw [ee_supp _ _ _ (by rw [lt_abs]; push_cast; omega)]
      have := ih 0
      rw [show (2*((0:ℕ):ℤ) - ((k+1:ℕ):ℤ) + 1) = 2*((0:ℕ):ℤ)-k by push_cast; ring, this]
      simp [pow_succ]
    · rw [show (2*((j+1:ℕ):ℤ) - ((k+1:ℕ):ℤ) - 1) = 2*(j:ℤ)-k by push_cast; ring,
        show (2*((j+1:ℕ):ℤ) - ((k+1:ℕ):ℤ) + 1) = 2*((j+1:ℕ):ℤ)-k by push_cast; ring, ih, ih]
      rw [Nat.choose_succ_succ, Nat.add_sub_add_right]
      rcases Nat.lt_or_ge j k with h | h
      · obtain ⟨t, rfl⟩ : ∃ t, k = j+1+t := ⟨k-(j+1), by omega⟩
        rw [show j+1+t-j = t+1 by omega, show j+1+t-(j+1) = t by omega]
        push_cast; ring
      · rw [Nat.choose_eq_zero_of_lt (by omega : k < j+1)]; push_cast; ring

theorem ee_bound (β : ℝ) (h : |β| ≤ 1) (k : ℕ) : ∀ d : ℤ, |ee β k d| ≤ 2^k := by
  induction k with
  | zero => intro d; rw [ee]; split_ifs <;> simp
  | succ k ih =>
    intro d
    rw [ee]
    calc _ ≤ |ee β k (d-1)| + |ee β k (d+1) * β| := abs_add_le _ _
      _ ≤ 2^k + 2^k * 1 := by
        rw [abs_mul]
        exact add_le_add (ih _) (mul_le_mul (ih _) h (abs_nonneg _) (by positivity))
      _ = _ := by ring

theorem GG_bound (b : ℕ → ℝ) (n : ℕ) (h : ∀ m, m < n → |b m| ≤ 1) (k i : ℕ) : ∀ j : ℕ, |GG b n k i j| ≤ 2^k := by
  induction k with
  | zero => intro d; rw [GG]; split_ifs <;> simp
  | succ k ih =>
    intro d
    rw [GG]
    refine (abs_add_le _ _).trans ?_
    have h1 : |if 1 ≤ d then GG b n k i (d-1) else 0| ≤ 2^k := by
      split_ifs
      · exact ih _
      · simp
    have h2 : |if d+1 < n then GG b n k i (d+1) * b (d+1) else 0| ≤ 2^k := by
      split_ifs with h3
      · rw [abs_mul]
        calc _ ≤ (2:ℝ)^k * 1 := mul_le_mul (ih _) (h _ h3) (abs_nonneg _) (by positivity)
          _ = _ := by ring
      · simp
    calc _ ≤ (2:ℝ)^k + 2^k := add_le_add h1 h2
      _ = _ := by ring

theorem GG_supp (b : ℕ → ℝ) (n : ℕ) (k i : ℕ) : ∀ j : ℕ, (k:ℤ) < |(j:ℤ)-i| → GG b n k i j = 0 := by
  induction k with
  | zero => intro d hd; rw [GG, if_neg]; rintro rfl; simp at hd
  | succ k ih =>
    intro d hd
    push_cast at hd
    rw [GG]
    have h1 : (if 1 ≤ d then GG b n k i (d-1) else 0) = 0 := by
      split_ifs with h
      · apply ih; rw [lt_abs] at *; push_cast [h]; omega
      · rfl
    have h2 : (if d+1 < n then GG b n k i (d+1) * b (d+1) else 0) = 0 := by
      split_ifs with h
      · rw [ih _ (by rw [lt_abs] at *; push_cast; omega)]; simp
      · rfl
    rw [h1, h2]; simp

theorem GG_close (b : ℕ → ℝ) (n : ℕ) (h : ∀ m, m < n → |b m| ≤ 1) (β δ : ℝ) (hβ : |β| ≤ 1) (hδ : 0 ≤ δ) (i K : ℕ)
    (hi : K ≤ i) (hi' : i + K < n) (hc : ∀ l : ℕ, l < n → |(l:ℤ)-i| ≤ K → |b l - β| ≤ δ) (k : ℕ) (hk : k ≤ K) :
    ∀ j : ℕ, j < n → |GG b n k i j - ee β k ((j:ℤ)-i)| ≤ k*2^k*δ := by
  induction k with
  | zero =>
    intro j hj
    rw [GG, ee]
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg h, if_neg (by omega)]; simp
  | succ k ih =>
    intro j hj
    have ih := ih (by omega)
    rw [GG, ee]
    have h1 : |(if 1 ≤ j then GG b n k i (j-1) else 0) - ee β k ((j:ℤ)-i-1)| ≤ k*2^k*δ := by
      split_ifs with h'
      · have := ih (j-1) (by omega)
        rwa [show (((j-1:ℕ):ℤ) - i) = (j:ℤ)-i-1 by push_cast [h']; ring] at this
      · rw [ee_supp _ _ _ (by rw [lt_abs]; omega)]; simp; positivity
    have h2 : |(if j+1 < n then GG b n k i (j+1) * b (j+1) else 0) - ee β k ((j:ℤ)-i+1) * β| ≤ k*2^k*δ + 2^k*δ := by
      split_ifs with h'
      · have h3 := ih (j+1) h'
        rw [show (((j+1:ℕ):ℤ) - i) = (j:ℤ)-i+1 by push_cast; ring] at h3
        rcases lt_or_ge (k:ℤ) |((j+1:ℕ):ℤ)-i| with h4 | h4
        · rw [GG_supp _ _ _ _ _ h4, ee_supp _ _ _ (by push_cast at h4; rwa [show (j:ℤ)-i+1 = j+1-i by ring])]
          simp; positivity
        · have h5 := hc (j+1) h' (by omega)
          have : GG b n k i (j+1) * b (j+1) - ee β k ((j:ℤ)-i+1) * β = (GG b n k i (j+1) - ee β k ((j:ℤ)-i+1)) * b (j+1) + ee β k ((j:ℤ)-i+1) * (b (j+1) - β) := by ring
          rw [this]
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul]
            calc _ ≤ (k*2^k*δ) * 1 := mul_le_mul h3 (h _ h') (abs_nonneg _) (by positivity)
              _ = _ := by ring
          · rw [abs_mul]
            exact mul_le_mul (ee_bound β hβ k _) h5 (abs_nonneg _) (by positivity)
      · rw [ee_supp _ _ _ (by rw [lt_abs]; omega)]; simp; positivity
    have e : ∀ a b c d : ℝ, a + b - (c + d) = (a - c) + (b - d) := by intros; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have h6 : (0:ℝ) ≤ 2^k*δ := by positivity
    calc _ ≤ _ := add_le_add h1 h2
      _ ≤ _ := by push_cast; rw [pow_succ]; nlinarith

theorem moment_err (n d : ℕ) (hn : 0 < n) (b : ℕ → ℝ) (η : ℝ) (hη : 0 ≤ η) (h : ∀ m, m < n → |b m| ≤ 1)
    (hb : ∀ m : ℕ, m < n → |b m - m/(4*n)| ≤ η) :
    |∑ m ∈ Finset.range n, GG b n (2*d) m m - ∑ m ∈ Finset.range n, ((2*d).choose d : ℝ) * ((m:ℝ)/(4*n))^d|
      ≤ (4*d)*(2*4^d) + n*(2*d*4^d*(η + 2*d/(4*n))) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [← Finset.sum_sub_distrib]
  have hβ : ∀ m : ℕ, m < n → |(m:ℝ)/(4*n)| ≤ 1 := by
    intro m hm
    have : (m:ℝ) < n := by exact_mod_cast hm
    rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]; linarith
  have hev : ∀ β : ℝ, ee β (2*d) 0 = ((2*d).choose d : ℝ) * β^d := by
    intro β
    have := ee_val β (2*d) d
    rw [show (2*(d:ℤ) - ((2*d:ℕ):ℤ)) = 0 by push_cast; ring, show 2*d-d = d by omega] at this
    exact this
  have h4 : (2:ℝ)^(2*d) = 4^d := by rw [pow_mul]; norm_num
  have hsmall : (0:ℝ) ≤ 2*d*4^d*(η + 2*d/(4*n)) := by positivity
  have hterm : ∀ m ∈ Finset.range n, |GG b n (2*d) m m - ((2*d).choose d : ℝ) * ((m:ℝ)/(4*n))^d| ≤ (if m < 2*d ∨ n ≤ m+2*d then 2*4^d else 0) + 2*d*4^d*(η + 2*d/(4*n)) := by
    intro m hm
    rw [Finset.mem_range] at hm
    rw [← hev]
    split_ifs with hc
    · have h1 := GG_bound b n h (2*d) m m
      have h2 := ee_bound _ (hβ m hm) (2*d) 0
      rw [h4] at h1 h2
      have := abs_sub (GG b n (2*d) m m) (ee ((m:ℝ)/(4*n)) (2*d) 0)
      linarith
    · push Not at hc
      have := GG_close b n h ((m:ℝ)/(4*n)) (η + 2*d/(4*n)) (hβ m hm) (by positivity) m (2*d) hc.1 hc.2 ?_ (2*d) le_rfl m hm
      · rw [sub_self, h4] at this
        push_cast at this
        linarith
      · intro l hl hlm
        have h1 := hb l hl
        have h2 : |(l:ℝ)/(4*n) - m/(4*n)| ≤ 2*d/(4*n) := by
          rw [← sub_div, abs_div, abs_of_pos (by positivity : (0:ℝ) < 4*n)]
          gcongr
          exact_mod_cast hlm
        calc |b l - m/(4*n)| = |(b l - l/(4*n)) + ((l:ℝ)/(4*n) - m/(4*n))| := by ring_nf
          _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1 h2)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  gcongr
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  gcongr
  have : (Finset.range n).filter (fun m => m < 2*d ∨ n ≤ m+2*d) ⊆ Finset.range (2*d) ∪ Finset.Ico (n-2*d) n := by
    intro m hm
    simp at hm ⊢; omega
  have h5 := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
  simp only [Finset.card_range, Nat.card_Ico] at h5
  exact_mod_cast (by omega : _ ≤ 4*d)

theorem pow_sum_bounds (d n : ℕ) : ((d:ℝ)+1) * ∑ m ∈ Finset.range n, (m:ℝ)^d ≤ (n:ℝ)^(d+1) ∧
    (n:ℝ)^(d+1) ≤ ((d:ℝ)+1) * ∑ m ∈ Finset.range n, (m:ℝ)^d + (d+1)*(n:ℝ)^d := by
  have a1 : ∀ x : ℝ, 0 ≤ x → ∀ d : ℕ, x^(d+1) + (d+1)*x^d ≤ (x+1)^(d+1) := by
    intro x hx d
    induction d with
    | zero => simp
    | succ d ih =>
      have := mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ x+1)
      have h2 : 0 ≤ ((d:ℝ)+1)*x^d := by positivity
      push_cast
      calc _ ≤ (x+1)*(x^(d+1) + (d+1)*x^d) := by ring_nf; ring_nf at h2; linarith
        _ ≤ _ := this
        _ = _ := by ring
  induction n with
  | zero => simp; positivity
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have := a1 n (by positivity) d
    push_cast
    constructor
    · nlinarith [ih.1]
    · have a2 : ∀ x : ℝ, 0 ≤ x → ∀ d : ℕ, (x+1)^(d+1) ≤ x^(d+1) + (d+1)*(x+1)^d := by
        intro x hx d
        induction d with
        | zero => simp
        | succ d ih =>
          have := mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ x+1)
          have h2 : x^(d+1) ≤ (x+1)^(d+1) := by gcongr; linarith
          push_cast
          calc _ = (x+1)*(x+1)^(d+1) := by ring
            _ ≤ _ := this
            _ = x^(d+1+1) + x^(d+1) + (d+1)*(x+1)^(d+1) := by ring
            _ ≤ _ := by linarith
      have := a2 n (by positivity) d
      nlinarith [ih.2]

theorem moment_lim (d : ℕ) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (hN0 : ∀ j, 0 < N j) (b : ℕ → ℕ → ℝ) (η : ℕ → ℝ)
    (hη : Tendsto η atTop (𝓝 0)) (hη0 : ∀ j, 0 ≤ η j) (h : ∀ᶠ j in atTop, ∀ m, m < N j → |b j m| ≤ 1)
    (hb : ∀ᶠ j in atTop, ∀ m : ℕ, m < N j → |b j m - m/(4*N j)| ≤ η j) :
    Tendsto (fun j => (∑ m ∈ Finset.range (N j), GG (b j) (N j) (2*d) m m) / N j) atTop
      (𝓝 (((2*d).choose d : ℝ) / (4^d*(d+1)))) := by
  have hNr : Tendsto (fun j => ((N j : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
  have h1 : Tendsto (fun j => (∑ m ∈ Finset.range (N j), ((2*d).choose d : ℝ) * ((m:ℝ)/(4*N j))^d) / N j) atTop
      (𝓝 (((2*d).choose d : ℝ) / (4^d*(d+1)))) := by
    have h2 : Tendsto (fun j => (∑ m ∈ Finset.range (N j), (m:ℝ)^d) / (N j:ℝ)^(d+1)) atTop (𝓝 (1/((d:ℝ)+1))) := by
      have hl : Tendsto (fun j => 1/((d:ℝ)+1) - ((N j : ℝ))⁻¹) atTop (𝓝 (1/((d:ℝ)+1))) := by
        simpa using hNr.const_sub (1/((d:ℝ)+1))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds ?_ ?_
      · intro j
        have hp : (0:ℝ) < N j := by exact_mod_cast hN0 j
        have := (pow_sum_bounds d (N j)).2
        simp only
        rw [le_div_iff₀ (by positivity)]
        have e : (1/((d:ℝ)+1) - ((N j : ℝ))⁻¹) * (N j:ℝ)^(d+1) = ((N j:ℝ)^(d+1) - (d+1)*(N j:ℝ)^d)/(d+1) := by
          field_simp
          ring
        rw [e, div_le_iff₀ (by positivity)]; linarith
      · intro j
        have hp : (0:ℝ) < N j := by exact_mod_cast hN0 j
        have := (pow_sum_bounds d (N j)).1
        simp only
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have h3 := h2.const_mul (((2*d).choose d : ℝ)/4^d)
    refine (h3.congr ?_).trans (by rw [div_mul_div_comm, mul_one])
    intro j
    have hp : (0:ℝ) < N j := by exact_mod_cast hN0 j
    rw [← Finset.mul_sum]
    simp only [div_pow, ← Finset.sum_div]
    rw [mul_pow]
    field_simp
    ring
  have h2 : Tendsto (fun j => (4*d)*(2*4^d) * ((N j:ℝ))⁻¹ + (2*d*4^d*(η j + 2*d/4*((N j:ℝ))⁻¹))) atTop (𝓝 0) := by
    have := (hNr.const_mul (((4:ℝ)*d)*(2*4^d))).add ((hη.add (hNr.const_mul ((2:ℝ)*d/4))).const_mul ((2:ℝ)*d*4^d))
    simpa using this
  have h3 : Tendsto (fun j => (∑ m ∈ Finset.range (N j), GG (b j) (N j) (2*d) m m) / N j - (∑ m ∈ Finset.range (N j), ((2*d).choose d : ℝ) * ((m:ℝ)/(4*N j))^d) / N j) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [h, hb] with j h hb
    have hp : (0:ℝ) < N j := by exact_mod_cast hN0 j
    rw [← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    refine (moment_err (N j) d (hN0 j) (b j) (η j) (hη0 j) h hb).trans (le_of_eq ?_)
    field_simp
  simpa using h3.add h1

def RR (j : ℕ) : ℕ := 4^(3^j)

theorem RR_ge (j : ℕ) : j + 4 ≤ RR j := by
  have h1 : j + 1 ≤ 3^j := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ]; omega
  have h2 : ∀ k : ℕ, k + 4 ≤ 4^(k+1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ]; omega
  exact (h2 j).trans (Nat.pow_le_pow_right (by norm_num) h1)

theorem RR_succ (j : ℕ) : RR (j+1) = (RR j)^3 := by
  unfold RR; rw [← pow_mul, pow_succ]

theorem RR_mono : Monotone RR := by
  intro a b h
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem half_pow_RR (l : ℕ) : (2:ℝ)^(RR l) * (1/2)^(2*RR l) ≤ (1/2)^l := by
  have : (2:ℝ)^(RR l) * (1/2)^(2*RR l) = (1/2)^(RR l) := by
    rw [two_mul, pow_add, ← mul_assoc, ← mul_pow]; norm_num
  rw [this]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by have := RR_ge l; omega)

noncomputable def tC (l : ℕ) (z : ℂ) : ℂ := (2:ℂ)^(RR l) * (1 - Complex.exp (-(z/(RR l:ℂ))^(2*RR l)))
noncomputable def tR (l : ℕ) (x : ℝ) : ℝ := (2:ℝ)^(RR l) * (1 - Real.exp (-(x/(RR l:ℝ))^(2*RR l)))
noncomputable def AC (z : ℂ) : ℂ := 1 + ∑' l, tC l z
noncomputable def AR (x : ℝ) : ℝ := 1 + ∑' l, tR l x

theorem tC_ofReal (l : ℕ) (x : ℝ) : tC l (x:ℂ) = (tR l x : ℂ) := by
  unfold tC tR; push_cast; rfl

theorem AC_ofReal (x : ℝ) : AC (x:ℂ) = (AR x : ℂ) := by
  unfold AC AR; push_cast; simp only [tC_ofReal]

noncomputable def uu (r : ℝ) (l : ℕ) : ℝ := if 2*r ≤ RR l then 2*(1/2)^l else (2:ℝ)^(RR l) * (1 + Real.exp ((r/(RR l:ℝ))^(2*RR l)))

theorem uu_summable (r : ℝ) : Summable (uu r) := by
  refine Summable.of_norm_bounded_eventually_nat (g := fun l => 2*(1/2:ℝ)^l) ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2) ?_
  filter_upwards [eventually_ge_atTop ⌈2*r⌉₊] with l hl
  have h1 : 2*r ≤ RR l := by
    have h2 : 2*r ≤ l := Nat.ceil_le.1 hl
    have h3 : (l:ℝ) ≤ RR l := by exact_mod_cast (by have := RR_ge l; omega : l ≤ RR l)
    linarith
  rw [uu, if_pos h1, Real.norm_of_nonneg (by positivity)]

theorem tC_bound (r : ℝ) (z : ℂ) (hz : ‖z‖ ≤ r) (l : ℕ) : ‖tC l z‖ ≤ uu r l := by
  have hR : (0:ℝ) < RR l := by exact_mod_cast (by have := RR_ge l; omega : 0 < RR l)
  have hr : 0 ≤ r := (norm_nonneg _).trans hz
  have h0 : ‖(z/(RR l:ℂ))^(2*RR l)‖ ≤ (r/(RR l:ℝ))^(2*RR l) := by
    rw [norm_pow, norm_div, Complex.norm_natCast]; gcongr
  rw [tC, norm_mul, norm_pow, Complex.norm_ofNat, uu]
  split_ifs with h
  · have h1 : (r/(RR l:ℝ))^(2*RR l) ≤ (1/2)^(2*RR l) := by
      apply pow_le_pow_left₀ (by positivity)
      rw [div_le_iff₀ hR]; linarith
    have h2 : ‖-(z/(RR l:ℂ))^(2*RR l)‖ ≤ 1 := by
      rw [norm_neg]; exact (h0.trans h1).trans (pow_le_one₀ (by norm_num) (by norm_num))
    have h3 := Complex.norm_exp_sub_one_le h2
    rw [norm_neg] at h3
    rw [norm_sub_rev]
    calc _ ≤ (2:ℝ)^(RR l) * (2 * (1/2)^(2*RR l)) := by gcongr; linarith
      _ = 2 * ((2:ℝ)^(RR l) * (1/2)^(2*RR l)) := by ring
      _ ≤ _ := by have := half_pow_RR l; linarith
  · gcongr
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    gcongr
    refine (Complex.norm_exp_le_exp_norm _).trans ?_
    rw [norm_neg]; exact Real.exp_le_exp.2 h0

theorem AC_diff : Differentiable ℂ AC := by
  intro z
  have h : DifferentiableOn ℂ (fun w => ∑' l, tC l w) (Metric.ball 0 (‖z‖+1)) := by
    refine Complex.differentiableOn_tsum_of_summable_norm (uu_summable (‖z‖+1)) ?_ Metric.isOpen_ball ?_
    · intro l
      apply Differentiable.differentiableOn
      unfold tC; fun_prop
    · intro l w hw
      exact tC_bound _ _ (by simpa using (mem_ball_zero_iff.1 hw).le) l
  have := (h z (by simp)).differentiableAt (Metric.isOpen_ball.mem_nhds (by simp))
  exact this.const_add 1

theorem tR_summable (x : ℝ) : Summable (fun l => tR l x) := by
  refine Summable.of_norm_bounded (uu_summable |x|) ?_
  intro l
  have := tC_bound |x| (x:ℂ) (by simp) l
  rwa [tC_ofReal, Complex.norm_real] at this

theorem tR_nonneg (l : ℕ) (x : ℝ) : 0 ≤ tR l x := by
  unfold tR
  have : Real.exp (-(x/(RR l:ℝ))^(2*RR l)) ≤ 1 := Real.exp_le_one_iff.2 (by
    have := (even_two_mul (RR l)).pow_nonneg (x/(RR l:ℝ)); linarith)
  have h2 : (0:ℝ) < 2^(RR l) := by positivity
  nlinarith

theorem AR_ge (x : ℝ) : 1 ≤ AR x := by
  unfold AR; have : 0 ≤ ∑' l, tR l x := tsum_nonneg (fun l => tR_nonneg l x)
  linarith

theorem AR_even (x : ℝ) : AR (-x) = AR x := by
  unfold AR tR; simp only [neg_div, (even_two_mul _).neg_pow]

theorem AR_mono : MonotoneOn AR (Set.Ici 0) := by
  intro x hx y hy hxy
  unfold AR
  have : ∑' l, tR l x ≤ ∑' l, tR l y := by
    refine (tR_summable x).tsum_le_tsum ?_ (tR_summable y)
    intro l
    unfold tR
    have hx' : (0:ℝ) ≤ x := hx
    gcongr
  linarith

def BB (j : ℕ) : ℕ := 1 + ∑ l ∈ Finset.range (j+1), 2^(RR l)

theorem BB_ge (j : ℕ) : 2^(RR j) ≤ BB j := by
  unfold BB
  have := Finset.single_le_sum (f := fun l => 2^(RR l)) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ j)
  omega

theorem AR_flat (j : ℕ) (x : ℝ) (h1 : 2*(RR j:ℝ) ≤ x) (h2 : x ≤ (RR j:ℝ)^3/2) : |AR x - BB j| ≤ 2 := by
  have hx : 0 ≤ x := le_trans (by positivity) h1
  have hB : (BB j : ℝ) = 1 + ∑' l, (if l ∈ Finset.range (j+1) then (2:ℝ)^(RR l) else 0) := by
    rw [tsum_eq_sum (s := Finset.range (j+1)) (by intro l hl; rw [if_neg hl])]
    unfold BB; push_cast
    congr 1
    exact Finset.sum_congr rfl (fun l hl => by rw [if_pos hl])
  have hs : Summable (fun l => (if l ∈ Finset.range (j+1) then (2:ℝ)^(RR l) else 0)) :=
    summable_of_ne_finset_zero (s := Finset.range (j+1)) (by intro l hl; rw [if_neg hl])
  have : AR x - BB j = ∑' l, (tR l x - (if l ∈ Finset.range (j+1) then (2:ℝ)^(RR l) else 0)) := by
    rw [(tR_summable x).tsum_sub hs, hB]; unfold AR; ring
  rw [this, ← Real.norm_eq_abs]
  have hg : HasSum (fun l : ℕ => (1/2:ℝ)^l) 2 := hasSum_geometric_two
  refine tsum_of_norm_bounded hg ?_
  intro l
  have hR : (0:ℝ) < RR l := by exact_mod_cast (by have := RR_ge l; omega : 0 < RR l)
  refine le_trans ?_ (half_pow_RR l)
  unfold tR
  split_ifs with h
  · have hl : l ≤ j := by simpa [Nat.lt_succ_iff] using h
    have h3 : (RR l:ℝ) ≤ RR j := by exact_mod_cast RR_mono hl
    have h4 : (2:ℝ)^(2*RR l) ≤ (x/(RR l:ℝ))^(2*RR l) := by
      apply pow_le_pow_left₀ (by norm_num)
      rw [le_div_iff₀ hR]; linarith
    have h5 : Real.exp (-(x/(RR l:ℝ))^(2*RR l)) ≤ (1/2)^(2*RR l) := by
      calc _ ≤ Real.exp (-(2:ℝ)^(2*RR l)) := by gcongr
        _ = (Real.exp ((2:ℝ)^(2*RR l)))⁻¹ := Real.exp_neg _
        _ ≤ ((2:ℝ)^(2*RR l))⁻¹ := by
          gcongr
          have := Real.add_one_le_exp ((2:ℝ)^(2*RR l)); linarith
        _ = _ := by rw [one_div, inv_pow]
    have e : (2:ℝ)^(RR l) * (1 - Real.exp (-(x/(RR l:ℝ))^(2*RR l))) - 2^(RR l) = -(2^(RR l) * Real.exp (-(x/(RR l:ℝ))^(2*RR l))) := by ring
    rw [e, norm_neg, Real.norm_of_nonneg (by positivity)]
    gcongr
  · have hl : j+1 ≤ l := by simpa using h
    have h3 : (RR (j+1):ℝ) ≤ RR l := by exact_mod_cast RR_mono hl
    rw [RR_succ] at h3; push_cast at h3
    have h4 : (x/(RR l:ℝ))^(2*RR l) ≤ (1/2)^(2*RR l) := by
      apply pow_le_pow_left₀ (by positivity)
      rw [div_le_iff₀ hR]; linarith
    have h5 := Real.add_one_le_exp (-(x/(RR l:ℝ))^(2*RR l))
    have h6 := tR_nonneg l x
    unfold tR at h6
    rw [sub_zero, Real.norm_of_nonneg h6]
    gcongr
    linarith

theorem QC_ex : ∃ F : ℂ → ℂ, F 0 = 0 ∧ ∀ z, HasDerivAt F (2*z*AC z) z := by
  have hd : Differentiable ℂ (fun z => 2*z*AC z) := by
    have := AC_diff; fun_prop
  obtain ⟨g, hg⟩ := hd.isExactOn_univ
  refine ⟨fun z => g z - g 0, by simp, fun z => ?_⟩
  exact (hg z (Set.mem_univ _)).sub_const _

noncomputable def QC : ℂ → ℂ := Classical.choose QC_ex
noncomputable def QR (x : ℝ) : ℝ := (QC x).re

theorem QC_deriv (z : ℂ) : HasDerivAt QC (2*z*AC z) z := (Classical.choose_spec QC_ex).2 z
theorem QC_zero : QC 0 = 0 := (Classical.choose_spec QC_ex).1

theorem QR_deriv (x : ℝ) : HasDerivAt QR (2*x*AR x) x := by
  have := (QC_deriv x).real_of_complex
  rw [AC_ofReal] at this
  exact this.congr_deriv (by rw [show (2*(x:ℂ)*(AR x:ℂ)) = ((2*x*AR x : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re])

theorem QR_zero : QR 0 = 0 := by unfold QR; simp [QC_zero]

theorem QC_ofReal (x : ℝ) : QC (x:ℂ) = (QR x : ℂ) := by
  have h1 : ∀ y : ℝ, HasDerivAt (fun y : ℝ => QC y - (QR y : ℂ)) 0 y := by
    intro y
    have h2 := (QC_deriv y).comp_ofReal
    have h3 := (QR_deriv y).ofReal_comp
    have := h2.sub h3
    rw [AC_ofReal] at this
    exact this.congr_deriv (by push_cast; ring)
  have h4 := is_const_of_deriv_eq_zero (fun y => (h1 y).differentiableAt) (fun y => (h1 y).deriv) x 0
  simp only [Complex.ofReal_zero, QC_zero, QR_zero, sub_zero] at h4
  exact sub_eq_zero.1 h4

theorem QR_even (x : ℝ) : QR (-x) = QR x := by
  have h1 : ∀ y : ℝ, HasDerivAt (fun y : ℝ => QR (-y) - QR y) 0 y := by
    intro y
    have h2 : HasDerivAt (fun y : ℝ => QR (-y)) (2*(-y)*AR (-y) * (-1)) y :=
      (QR_deriv (-y)).comp y (hasDerivAt_neg y)
    have := h2.sub (QR_deriv y)
    rw [AR_even] at this
    exact this.congr_deriv (by ring)
  have h4 := is_const_of_deriv_eq_zero (fun y => (h1 y).differentiableAt) (fun y => (h1 y).deriv) x 0
  simp only [neg_zero, sub_self] at h4
  exact sub_eq_zero.1 h4

theorem QR_abs (x : ℝ) : QR |x| = QR x := by
  rcases abs_choice x with h | h <;> rw [h]
  exact QR_even x

theorem QR_lower (a m : ℝ) (ha : 0 ≤ a) (h : ∀ y, a ≤ y → m ≤ AR y) (x : ℝ) (hx : a ≤ x) :
    QR a + m*(x^2-a^2) ≤ QR x := by
  have hd : ∀ y, HasDerivAt (fun y => QR y - m*y^2) (2*y*AR y - m*(2*y)) y := by
    intro y
    have := (QR_deriv y).sub ((hasDerivAt_pow 2 y).const_mul m)
    exact this.congr_deriv (by norm_num)
  have : MonotoneOn (fun y => QR y - m*y^2) (Set.Ici a) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici a) (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    rw [interior_Ici] at hy
    rw [(hd y).deriv]
    have hy' : a < y := hy
    have := h y hy'.le
    have : 0 ≤ 2*y*(AR y - m) := mul_nonneg (by linarith) (by linarith)
    linarith
  have := this (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  simp only at this
  linarith

theorem QR_ge_sq (x : ℝ) : x^2 ≤ QR x := by
  have := QR_lower 0 1 le_rfl (fun y _ => AR_ge y) |x| (abs_nonneg x)
  rw [QR_zero, QR_abs, sq_abs] at this
  linarith

theorem AR_diff : Differentiable ℝ AR := by
  intro x
  have h := (AC_diff x).hasDerivAt.real_of_complex
  have : (fun x : ℝ => (AC x).re) = AR := by
    ext y; rw [AC_ofReal, Complex.ofReal_re]
  rw [this] at h
  exact h.differentiableAt

theorem QR_deriv2 (x : ℝ) : 2 ≤ deriv (deriv QR) x := by
  have h1 : deriv QR = fun x => 2*x*AR x := by ext y; exact (QR_deriv y).deriv
  have h2 : HasDerivAt (fun x => 2*x*AR x) (2*AR x + 2*x*deriv AR x) x := by
    have := ((hasDerivAt_id x).const_mul 2).mul (AR_diff x).hasDerivAt
    exact this.congr_deriv (by simp)
  rw [h1, h2.deriv]
  have hpos : ∀ y : ℝ, 0 < y → 0 ≤ deriv AR y := by
    intro y hy
    have := AR_mono.derivWithin_nonneg (x := y)
    rwa [derivWithin_of_mem_nhds (Ici_mem_nhds hy)] at this
  have h3 : 0 ≤ x * deriv AR x := by
    rcases lt_trichotomy x 0 with h | h | h
    · have h4 := deriv_comp_neg AR x
      have h5 : (fun x => AR (-x)) = AR := by ext y; exact AR_even y
      rw [h5] at h4
      have := hpos (-x) (by linarith)
      rw [h4]; nlinarith
    · simp [h]
    · exact mul_nonneg h.le (hpos x h)
  have := AR_ge x
  linarith

theorem QR_mono_ratio : MonotoneOn (fun x : ℝ => deriv QR x / x) (Set.Ioi 0) := by
  have h : ∀ x ∈ Set.Ioi (0:ℝ), deriv QR x / x = 2 * AR x := by
    intro x hx
    have hx' : (0:ℝ) < x := hx
    rw [(QR_deriv x).deriv]; field_simp
  intro x hx y hy hxy
  simp only
  rw [h x hx, h y hy]
  have := AR_mono (Set.mem_Ici.2 (le_of_lt hx)) (Set.mem_Ici.2 (le_of_lt hy)) hxy
  linarith

theorem AR_ge_flat (j : ℕ) (y : ℝ) (hy : 2*(RR j:ℝ) ≤ y) : (BB j:ℝ) - 2 ≤ AR y := by
  have hR : (4:ℝ) ≤ RR j := by exact_mod_cast (by have := RR_ge j; omega : 4 ≤ RR j)
  have h2 := AR_flat j (2*RR j) le_rfl (by nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ RR j) (by nlinarith : (0:ℝ) ≤ (RR j:ℝ)^2 - 4)])
  have h3 := AR_mono (Set.mem_Ici.2 (by positivity : (0:ℝ) ≤ 2*RR j)) (Set.mem_Ici.2 (le_trans (by positivity) hy)) hy
  have := (abs_le.1 h2).1
  linarith

theorem RR_tendsto : Tendsto (fun j => (RR j : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (fun j => ?_) tendsto_natCast_atTop_atTop
  exact_mod_cast (by have := RR_ge j; omega : j ≤ RR j)

theorem QR_decay (k : ℝ) (hk : 0 < k) : Tendsto (fun x => QR x - x^k) atTop atTop := by
  have h1 : ∀ᶠ R : ℝ in atTop, (3*R^3)^k ≤ (2:ℝ)^R := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3*k) (Real.log 2) (Real.log_pos (by norm_num))).const_mul ((3:ℝ)^k)
    rw [mul_zero] at h
    filter_upwards [h.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)), eventually_gt_atTop 0] with R h hR
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast R 3, ← Real.rpow_mul hR.le, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    have e : Real.exp (-Real.log 2 * R) = (Real.exp (Real.log 2 * R))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
    rw [e, ← mul_assoc, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)] at h
    push_cast
    exact h.le
  rw [tendsto_atTop]
  intro M
  have h2 := RR_tendsto.eventually (h1.and (eventually_ge_atTop M))
  obtain ⟨J, hJ⟩ := eventually_atTop.1 h2
  filter_upwards [eventually_ge_atTop (3*(RR J:ℝ))] with x hx
  have hex : ∃ j, J ≤ j ∧ x < 3*(RR (j+1):ℝ) := by
    have := (RR_tendsto.eventually (eventually_gt_atTop x)).and (eventually_ge_atTop J)
    obtain ⟨j, h3, h4⟩ := this.exists
    refine ⟨j, h4, ?_⟩
    have h5 : (RR j:ℝ) ≤ RR (j+1) := by exact_mod_cast RR_mono (Nat.le_succ j)
    have : (0:ℝ) ≤ RR (j+1) := by positivity
    linarith
  classical
  obtain ⟨hj1, hj2⟩ := Nat.find_spec hex
  have hj3 : 3*(RR (Nat.find hex):ℝ) ≤ x := by
    by_contra hcon
    push Not at hcon
    rcases Nat.eq_or_lt_of_le hj1 with h | h
    · rw [← h] at hcon; linarith
    · have := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
      apply this
      refine ⟨by omega, ?_⟩
      rwa [show Nat.find hex - 1 + 1 = Nat.find hex by omega]
  generalize Nat.find hex = j at hj1 hj2 hj3
  obtain ⟨h5, h6⟩ := hJ j hj1
  have hR : (4:ℝ) ≤ RR j := by exact_mod_cast (by have := RR_ge j; omega : 4 ≤ RR j)
  rw [RR_succ] at hj2; push_cast at hj2
  have h7 : x^k ≤ (2:ℝ)^(RR j:ℝ) :=
    (Real.rpow_le_rpow (by linarith) hj2.le hk.le).trans h5
  rw [Real.rpow_natCast] at h7
  have h8 := QR_lower (2*RR j) (BB j - 2) (by positivity) (AR_ge_flat j) x (by linarith)
  have h9 := (sq_nonneg (2*(RR j:ℝ))).trans (QR_ge_sq (2*RR j))
  have hB : (2:ℝ)^(RR j) ≤ BB j := by exact_mod_cast BB_ge j
  have h10 : (RR j:ℝ) ≤ (2:ℝ)^(RR j) := by exact_mod_cast (Nat.lt_two_pow_self).le
  have h11 : 5*(RR j:ℝ)^2 ≤ x^2-(2*(RR j:ℝ))^2 := by nlinarith
  have h12 : ((BB j:ℝ) - 2) * (5*(RR j:ℝ)^2) ≤ ((BB j:ℝ) - 2) * (x^2-(2*(RR j:ℝ))^2) :=
    mul_le_mul_of_nonneg_left h11 (by linarith)
  have h13 : ((BB j:ℝ) - 2) * 4 ≤ ((BB j:ℝ) - 2) * (5*(RR j:ℝ)^2) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  linarith

noncomputable def wR (x : ℝ) : ℝ := Real.exp (-QR x)

theorem wR_decay : HasErdosDecay wR := by
  intro k hk
  have h : Tendsto (fun x : ℝ => QR |x| - |x|^k) (Filter.comap (fun x : ℝ => |x|) atTop) atTop :=
    (QR_decay k hk).comp tendsto_comap
  have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp h
  refine h2.congr ?_
  intro x
  simp only [Function.comp, wR]
  rw [← Real.exp_sub, QR_abs]; congr 1; ring

theorem QR_cont : Continuous QR := continuous_iff_continuousAt.2 (fun x => (QR_deriv x).continuousAt)
theorem wR_cont : Continuous wR := Real.continuous_exp.comp QR_cont.neg
theorem wR_pos (x : ℝ) : 0 < wR x := Real.exp_pos _
theorem wR_even (x : ℝ) : wR (-x) = wR x := by unfold wR; rw [QR_even]
theorem wR_le (x : ℝ) : wR x ≤ Real.exp (-x^2) := Real.exp_le_exp.2 (by have := QR_ge_sq x; linarith)

open MeasureTheory in
theorem abs_pow_int (m : ℕ) : Integrable (fun x : ℝ => |x|^m * wR x) := by
  have h := (integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos (s := m) (by have : (0:ℝ) ≤ m := by positivity
                                                                              linarith)).norm
  refine Integrable.mono' h (by have := wR_cont; exact (by fun_prop : Continuous (fun x : ℝ => |x|^m * wR x)).aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Real.rpow_natCast, norm_mul, norm_mul, norm_pow, norm_pow, Real.norm_of_nonneg (wR_pos x).le, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs, abs_abs, Real.norm_eq_abs]
  have := wR_le x
  rw [show (-1*x^2) = -x^2 by ring]
  gcongr

theorem wR_weight : IsWeight wR := by
  refine ⟨⟨2, fun x => ⟨wR_pos x, ?_⟩⟩, abs_pow_int⟩
  have := wR_le x
  have h2 : Real.exp (-x^2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg x])
  linarith

open MeasureTheory in
theorem poly_int_of (g : ℝ → ℝ) (h : ∀ m : ℕ, Integrable (fun x : ℝ => x^m * g x)) (p : Polynomial ℝ) :
    Integrable (fun x => p.eval x * g x) := by
  have : (fun x => p.eval x * g x) = fun x => ∑ i ∈ Finset.range (p.natDegree+1), p.coeff i * (x^i * g x) := by
    ext x; rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [this]
  exact integrable_finset_sum _ (fun i _ => (h i).const_mul _)

open MeasureTheory in
theorem poly_int (p : Polynomial ℝ) : Integrable (fun x => p.eval x * wR x) := by
  refine poly_int_of _ (fun m => ?_) p
  refine Integrable.mono' (abs_pow_int m) (by have := wR_cont; exact (by fun_prop : Continuous (fun x : ℝ => x^m * wR x)).aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg (wR_pos x).le]

noncomputable def dQ (x : ℝ) : ℝ := 2*x*AR x

theorem dQ_cont : Continuous dQ := by
  have := AR_diff.continuous
  unfold dQ; fun_prop

open MeasureTheory in
theorem half_int : Integrable (fun x => dQ x * Real.exp (-QR x/2)) := by
  have h1 : IntegrableOn (fun x => -(dQ x * Real.exp (-QR x/2))) (Set.Ioi 0) := by
    have hd : ∀ x, HasDerivAt (fun x => 2*Real.exp (-QR x/2)) (-(dQ x * Real.exp (-QR x/2))) x := by
      intro x
      have := (((QR_deriv x).neg.div_const 2).exp).const_mul 2
      exact this.congr_deriv (by unfold dQ; simp only [Pi.neg_apply]; ring)
    refine integrableOn_Ioi_deriv_of_nonpos (l := 0) (hd 0).continuousAt.continuousWithinAt (fun x _ => hd x) ?_ ?_
    · intro x hx
      have hx' : (0:ℝ) < x := hx
      have := AR_ge x
      have : 0 ≤ dQ x := by unfold dQ; positivity
      have := mul_nonneg this (Real.exp_pos (-QR x/2)).le
      linarith
    · have h2 : Tendsto (fun x => QR x/2) atTop atTop := by
        refine Tendsto.atTop_div_const (by norm_num) ?_
        exact tendsto_atTop_mono QR_ge_sq (tendsto_pow_atTop (by norm_num))
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h2).const_mul 2
      rw [mul_zero] at this
      refine this.congr (fun x => ?_)
      simp only [Function.comp]; rw [neg_div]
  have h1' : IntegrableOn (fun x => (dQ x * Real.exp (-QR x/2))) (Set.Ioi 0) := by
    simpa using h1.neg
  have h3 : IntegrableOn (fun x => -(dQ (-x) * Real.exp (-QR (-x)/2))) (Set.Iio 0) :=
    IntegrableOn.comp_neg_Iio (f := fun x => -(dQ x * Real.exp (-QR x/2))) (by simpa using h1)
  have h4 : (fun x => -(dQ (-x) * Real.exp (-QR (-x)/2))) = (fun x => (dQ x * Real.exp (-QR x/2))) := by
    ext x; unfold dQ; rw [QR_even, AR_even]; ring
  rw [h4] at h3
  have h5 : IntegrableOn (fun x => (dQ x * Real.exp (-QR x/2))) (Set.Iic 0) :=
    (integrableOn_Iic_iff_integrableOn_Iio).2 h3
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0:ℝ))]
  exact h5.union h1'

open MeasureTheory in
theorem dQ_int (p : Polynomial ℝ) : Integrable (fun x => p.eval x * (dQ x * wR x)) := by
  refine poly_int_of _ (fun m => ?_) p
  have h : Integrable (fun x => (x^m * Real.exp (-QR x/2)) * (dQ x * Real.exp (-QR x/2))) := by
    refine half_int.bdd_mul (c := m.factorial * Real.exp (1/2)) ?_ ?_
    · have := QR_cont
      exact (by fun_prop : Continuous (fun x : ℝ => x^m * Real.exp (-QR x/2))).aestronglyMeasurable
    · filter_upwards with x
      rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
      have h1 := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) m
      rw [div_le_iff₀ (by positivity)] at h1
      have h2 := QR_ge_sq x
      calc _ ≤ (Real.exp |x| * m.factorial) * Real.exp (-QR x/2) := by gcongr
        _ = m.factorial * Real.exp (|x| + -QR x/2) := by rw [Real.exp_add]; ring
        _ ≤ _ := by
          gcongr
          nlinarith [sq_nonneg (|x|-1), sq_abs x]
  refine h.congr ?_
  filter_upwards with x
  have : wR x = Real.exp (-QR x/2) * Real.exp (-QR x/2) := by
    rw [← Real.exp_add]; unfold wR; congr 1; ring
  rw [this]; ring

open MeasureTheory in
noncomputable def LL : Polynomial ℝ →ₗ[ℝ] ℝ where
  toFun p := ∫ x, p.eval x * wR x
  map_add' p q := by
    simp only [Polynomial.eval_add, add_mul]
    exact integral_add (poly_int p) (poly_int q)
  map_smul' a p := by
    simp only [Polynomial.eval_smul, smul_eq_mul, mul_assoc, RingHom.id_apply]
    exact integral_const_mul _ _

open MeasureTheory in
theorem LL_apply (p : Polynomial ℝ) : LL p = ∫ x, p.eval x * wR x := rfl

open MeasureTheory in
theorem LL_pos (p : Polynomial ℝ) (hp : p ≠ 0) (h : ∀ x, 0 ≤ p.eval x) : 0 < LL p := by
  rw [LL_apply, integral_pos_iff_support_of_nonneg (fun x => mul_nonneg (h x) (wR_pos x).le) (poly_int p)]
  have hc : Continuous (fun x => p.eval x * wR x) := p.continuous.mul wR_cont
  refine hc.isOpen_support.measure_pos _ ?_
  have : ∃ x, p.eval x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hp (Polynomial.funext (by simpa using hcon))
  obtain ⟨x, hx⟩ := this
  exact ⟨x, mul_ne_zero hx (wR_pos x).ne'⟩

open MeasureTheory in
theorem LL_even (p : Polynomial ℝ) : LL (p.comp (-Polynomial.X)) = LL p := by
  rw [LL_apply, LL_apply, ← integral_neg_eq_self (fun x => p.eval x * wR x)]
  congr 1; ext x
  simp [wR_even]

open MeasureTheory in
theorem ibp (p : Polynomial ℝ) : ∫ x, p.eval x * (dQ x * wR x) = LL (Polynomial.derivative p) := by
  have h : ∀ x, HasDerivAt (fun x => p.eval x * wR x) ((Polynomial.derivative p).eval x * wR x - p.eval x * (dQ x * wR x)) x := by
    intro x
    have h1 : HasDerivAt wR (wR x * -(2*x*AR x)) x := (QR_deriv x).neg.exp
    have := (p.hasDerivAt x).mul h1
    exact this.congr_deriv (by unfold dQ; ring)
  have := integral_eq_zero_of_hasDerivAt_of_integrable h ((poly_int _).sub (dQ_int p)) (poly_int p)
  rw [integral_sub (poly_int _) (dQ_int p)] at this
  rw [LL_apply]; linarith

noncomputable def PP (n : ℕ) : Polynomial ℝ := opP LL n
noncomputable def hh (n : ℕ) : ℝ := LL (PP n * PP n)
noncomputable def cc (m : ℕ) : ℝ := if m = 0 then 0 else hh m / hh (m-1)

theorem LL_sq_pos (p : Polynomial ℝ) (hp : p ≠ 0) : 0 < LL (p*p) :=
  LL_pos (p*p) (mul_self_ne_zero.2 hp) (fun x => by rw [Polynomial.eval_mul]; exact mul_self_nonneg _)

theorem hh_pos (n : ℕ) : 0 < hh n := LL_sq_pos _ (opP_deg LL n).1.ne_zero

theorem PP_orth (n : ℕ) (q : Polynomial ℝ) (h : q.degree < (n : WithBot ℕ)) : LL (PP n * q) = 0 :=
  opP_orth LL LL_sq_pos LL_even n q h

open Polynomial in
theorem PP_rec (n : ℕ) : PP (n+2) = X * PP (n+1) - C (cc (n+1)) * PP n := by
  unfold cc hh PP
  rw [if_neg (by omega), opP]; rfl

open Polynomial in
theorem LL_C (a : ℝ) (p : Polynomial ℝ) : LL (C a * p) = a * LL p := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

theorem PP_coeff (n k : ℕ) (h : n ≤ k) : (PP n).coeff k = if k = n then 1 else 0 := by
  obtain ⟨h1, h2⟩ := opP_deg LL n
  split_ifs with h3
  · subst h3
    have := h1.coeff_natDegree; rwa [h2] at this
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by unfold PP; omega)

open Polynomial in
theorem id1 (m : ℕ) : LL (derivative (PP (m+1) * PP m)) = ((m:ℝ)+1) * hh m := by
  have h1 : (derivative (PP (m+1)) - C ((m:ℝ)+1) * PP m).degree < (m : WithBot ℕ) := by
    rw [degree_lt_iff_coeff_zero]
    intro k hk
    rw [coeff_sub, coeff_C_mul, coeff_derivative, PP_coeff _ _ (by omega), PP_coeff _ _ hk]
    by_cases h : k = m
    · subst h; simp
    · rw [if_neg (by omega), if_neg h]; simp
  have h2 : (derivative (PP m)).degree < ((m+1 : ℕ) : WithBot ℕ) := by
    rw [degree_lt_iff_coeff_zero]
    intro k hk
    rw [coeff_derivative, PP_coeff _ _ (by omega), if_neg (by omega)]; simp
  have e : derivative (PP (m+1) * PP m) = PP m * (derivative (PP (m+1)) - C ((m:ℝ)+1) * PP m) + C ((m:ℝ)+1) * (PP m * PP m) + PP (m+1) * derivative (PP m) := by
    rw [derivative_mul]; ring
  rw [e, map_add, map_add, PP_orth _ _ h1, PP_orth _ _ h2, LL_C]
  unfold hh; ring

open Polynomial in
theorem id2 (m : ℕ) : LL (derivative (X * (PP m * PP m))) = (2*(m:ℝ)+1) * hh m := by
  have h1 : (X * derivative (PP m) - C (m:ℝ) * PP m).degree < (m : WithBot ℕ) := by
    rw [degree_lt_iff_coeff_zero]
    intro k hk
    rw [coeff_sub, coeff_C_mul, PP_coeff _ _ hk]
    rcases k with _ | k
    · have : m = 0 := by omega
      subst this; simp
    · rw [coeff_X_mul, coeff_derivative, PP_coeff _ _ hk]
      by_cases h : k+1 = m
      · subst h; simp
      · rw [if_neg h]; simp
  have e : derivative (X * (PP m * PP m)) = C (2:ℝ) * (PP m * (X * derivative (PP m) - C (m:ℝ) * PP m)) + C (2*(m:ℝ)+1) * (PP m * PP m) := by
    rw [derivative_mul, derivative_mul, derivative_X, C_add, C_mul, C_1, show (C (2:ℝ)) = 2 from rfl]; ring
  rw [e, map_add, LL_C, LL_C, PP_orth _ _ h1]
  unfold hh; ring

open Polynomial in
theorem id3 (m : ℕ) : LL (X * (PP (m+1) * PP m)) = hh (m+1) := by
  have h1 : (X * PP m - PP (m+1)).degree < ((m+1 : ℕ) : WithBot ℕ) := by
    rw [degree_lt_iff_coeff_zero]
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ l, k = l+1 := ⟨k-1, by omega⟩
    rw [coeff_sub, coeff_X_mul, PP_coeff _ _ (by omega), PP_coeff _ _ hk]
    by_cases h : k = m
    · subst h; simp
    · rw [if_neg (by omega), if_neg (by omega)]; simp
  have e : X * (PP (m+1) * PP m) = PP (m+1) * (X * PP m - PP (m+1)) + PP (m+1) * PP (m+1) := by ring
  rw [e, map_add, PP_orth _ _ h1, zero_add]; rfl

theorem E_bound (j : ℕ) (x : ℝ) : |dQ x - 2*(BB j:ℝ)*x| ≤ (4*(RR j:ℝ)*BB j + 2*(RR j:ℝ)^3) + 2/(RR j:ℝ)^3 * (x * dQ x) := by
  have hR : (4:ℝ) ≤ RR j := by exact_mod_cast (by have := RR_ge j; omega : 4 ≤ RR j)
  have hB : (4:ℝ) ≤ BB j := by
    have h1 : (2:ℝ)^(RR j) ≤ BB j := by exact_mod_cast BB_ge j
    have h2 : (RR j:ℝ) ≤ (2:ℝ)^(RR j) := by exact_mod_cast (Nat.lt_two_pow_self).le
    linarith
  have hA : AR |x| = AR x := by
    rcases abs_choice x with h | h <;> rw [h]
    exact AR_even x
  have e1 : |dQ x - 2*(BB j:ℝ)*x| = 2*|x| * |AR x - BB j| := by
    unfold dQ
    rw [show 2*x*AR x - 2*(BB j:ℝ)*x = 2*x*(AR x - BB j) by ring, abs_mul, abs_mul]; norm_num
  have e2 : x * dQ x = 2*|x|^2*AR x := by unfold dQ; rw [sq_abs]; ring
  have hA1 := AR_ge x
  have hx := abs_nonneg x
  have hlast : 0 ≤ 2/(RR j:ℝ)^3 * (x * dQ x) := by rw [e2]; positivity
  rw [e1]
  have hR3 : (0:ℝ) < (RR j:ℝ)^3 := by positivity
  rcases le_total |x| (2*RR j) with h | h
  · have h1 := AR_flat j (2*RR j) le_rfl (by nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ RR j) (by nlinarith : (0:ℝ) ≤ (RR j:ℝ)^2 - 4)])
    have h2 := AR_mono (Set.mem_Ici.2 hx) (Set.mem_Ici.2 (hx.trans h)) h
    rw [hA] at h2
    have h3 : |AR x - BB j| ≤ BB j := by
      rw [abs_le]; have := (abs_le.1 h1).2; constructor <;> linarith
    have : 2*|x| * |AR x - BB j| ≤ 2*(2*RR j)*BB j := by gcongr
    nlinarith
  · rcases le_total |x| ((RR j:ℝ)^3/2) with h' | h'
    · have h1 := AR_flat j |x| h h'
      rw [hA] at h1
      have : 2*|x| * |AR x - BB j| ≤ 2*((RR j:ℝ)^3/2)*2 := by gcongr
      have : 0 ≤ 4*(RR j:ℝ)*BB j := by positivity
      linarith
    · have h1 := AR_ge_flat j |x| h
      rw [hA] at h1
      have h3 : |AR x - BB j| ≤ AR x := by
        rw [abs_le]; constructor <;> linarith
      have h4 : 2*|x| * |AR x - BB j| ≤ 2*|x| * AR x := by gcongr
      have h5 : 2*|x| * AR x ≤ 2/(RR j:ℝ)^3 * (x * dQ x) := by
        rw [e2, div_mul_eq_mul_div, le_div_iff₀ hR3]
        have : 0 ≤ 2*|x| * AR x := by positivity
        nlinarith
      have : 0 ≤ 4*(RR j:ℝ)*BB j := by positivity
      linarith

open Polynomial MeasureTheory in
theorem est1 (j m : ℕ) (t : ℝ) (ht : 0 < t) :
    |((m:ℝ)+1) * hh m - 2*(BB j:ℝ) * hh (m+1)| ≤
      (4*(RR j:ℝ)*BB j + 2*(RR j:ℝ)^3) * (t/2*hh (m+1) + 1/(2*t)*hh m)
      + 2/(RR j:ℝ)^3 * (t/2*((2*((m+1:ℕ):ℝ)+1)*hh (m+1)) + 1/(2*t)*((2*(m:ℝ)+1)*hh m)) := by
  set K := (4*(RR j:ℝ)*BB j + 2*(RR j:ℝ)^3)
  set κ := 2/(RR j:ℝ)^3
  let S : Polynomial ℝ := C (t/2) * (PP (m+1) * PP (m+1)) + C (1/(2*t)) * (PP m * PP m)
  have hS : LL S = t/2*hh (m+1) + 1/(2*t)*hh m := by
    simp only [S, map_add, LL_C]; rfl
  have hS2 : LL (derivative (X*S)) = t/2*((2*((m+1:ℕ):ℝ)+1)*hh (m+1)) + 1/(2*t)*((2*(m:ℝ)+1)*hh m) := by
    have : X*S = C (t/2) * (X * (PP (m+1) * PP (m+1))) + C (1/(2*t)) * (X * (PP m * PP m)) := by
      simp only [S]; ring
    rw [this, derivative_add, derivative_C_mul, derivative_C_mul, map_add, LL_C, LL_C, id2, id2]
  rw [← hS, ← hS2, ← id1, ← id3, ← ibp, ← ibp, LL_apply, LL_apply, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_sub (dQ_int _) ((poly_int _).const_mul _),
    ← integral_add ((poly_int _).const_mul _) ((dQ_int _).const_mul _), ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (((poly_int _).const_mul _).add ((dQ_int _).const_mul _)) ?_
  filter_upwards with x
  have hw := wR_pos x
  have hE := E_bound j x
  simp only [S, eval_mul, eval_add, eval_C, eval_X]
  set u := (PP (m+1)).eval x
  set v := (PP m).eval x
  have e1 : u*v*(dQ x * wR x) - 2*(BB j:ℝ)*(x*(u*v)*wR x) = (u*v)*(dQ x - 2*(BB j:ℝ)*x)*wR x := by ring
  have huv : |u*v| ≤ t/2*(u*u) + 1/(2*t)*(v*v) := by
    have h1 : t/2*(u*u) + 1/(2*t)*(v*v) - u*v = (t*u-v)^2/(2*t) := by field_simp; ring
    have h2 : t/2*(u*u) + 1/(2*t)*(v*v) + u*v = (t*u+v)^2/(2*t) := by field_simp; ring
    have h3 : 0 ≤ (t*u-v)^2/(2*t) := by positivity
    have h4 : 0 ≤ (t*u+v)^2/(2*t) := by positivity
    rw [abs_le]; constructor <;> linarith
  rw [e1, norm_mul, norm_mul, Real.norm_of_nonneg hw.le, Real.norm_eq_abs, Real.norm_eq_abs]
  have hS0 : 0 ≤ t/2*(u*u) + 1/(2*t)*(v*v) := (abs_nonneg _).trans huv
  calc _ ≤ (t/2*(u*u) + 1/(2*t)*(v*v)) * (K + κ*(x * dQ x)) * wR x := by
        gcongr
    _ = _ := by ring

theorem est2 (j m : ℕ) (hj : 1 ≤ j) (hm : m < BB j * RR j^4) :
    0 ≤ cc m / (2*(RR j:ℝ)^4) ∧ cc m / (2*(RR j:ℝ)^4) ≤ 1 ∧
    |cc m / (2*(RR j:ℝ)^4) - (m:ℝ)/(4*((BB j * RR j^4 : ℕ):ℝ))| ≤ (6:ℝ)/(RR j:ℝ) := by
  have hR : (64:ℝ) ≤ RR j := by
    have h := RR_mono hj
    have h2 : RR 1 = 64 := by norm_num [RR]
    rw [h2] at h; exact_mod_cast h
  rcases m with _ | m
  · have : (0:ℝ) ≤ 6/(RR j:ℝ) := by positivity
    simp [cc, this]
  have hc : cc (m+1) = hh (m+1) / hh m := by unfold cc; rw [if_neg (by omega)]; rfl
  have hp := hh_pos m
  have hp1 := hh_pos (m+1)
  set R : ℝ := (RR j : ℝ) with hRdef
  have hBn : (RR j)^2 ≤ BB j := by
    refine le_trans ?_ (BB_ge j)
    have : ∀ k : ℕ, 4 ≤ k → k^2 ≤ 2^k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ k hk ih => rw [pow_succ 2 k]; nlinarith
    exact this _ (by have := RR_ge j; omega)
  have hB : R^2 ≤ BB j := by rw [hRdef]; exact_mod_cast hBn
  set B : ℝ := (BB j : ℝ) with hBdef
  have hm' : (m:ℝ)+1 ≤ B*R^4 := by
    rw [hBdef, hRdef]; exact_mod_cast hm.le
  set b := cc (m+1) / (2*R^4) with hb
  have hR0 : 0 < R := by linarith
  have hB0 : 0 < B := by nlinarith
  have hb0 : 0 ≤ b := by rw [hb, hc]; positivity
  have hh1 : hh (m+1) = 2*R^4*b*hh m := by rw [hb, hc]; field_simp
  have h := est1 j m (1/R^2) (by positivity)
  rw [← hRdef, ← hBdef, hh1] at h
  have h2 : |((m:ℝ)+1) - 4*B*R^4*b| * hh m ≤ (6*B*R^3*(2*b+1)) * hh m := by
    have e1 : |((m:ℝ)+1) - 4*B*R^4*b| * hh m = |((m:ℝ)+1) * hh m - 2*B*(2*R^4*b*hh m)| := by
      rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp]; congr 1; ring
    rw [e1]
    refine h.trans ?_
    have e2 : (4*R*B + 2*R^3) * (1/R^2/2*(2*R^4*b*hh m) + 1/(2*(1/R^2))*hh m)
      + 2/R^3 * (1/R^2/2*((2*((m+1:ℕ):ℝ)+1)*(2*R^4*b*hh m)) + 1/(2*(1/R^2))*((2*(m:ℝ)+1)*hh m))
      = ((4*R*B + 2*R^3) * R^2/2 * (2*b+1) + (1/R) * ((2*(m:ℝ)+3)*(2*b) + (2*m+1))) * hh m := by
      push_cast; field_simp; ring
    rw [e2]
    gcongr
    have h3 : (1/R) * ((2*(m:ℝ)+3)*(2*b) + (2*m+1)) ≤ (3*B*R^3) * (2*b+1) := by
      have h4 : (2*(m:ℝ)+3) ≤ 3*B*R^4 := by
        have : (1:ℝ) ≤ B*R^4 := by linarith [(by positivity : (0:ℝ) ≤ m)]
        linarith
      rw [one_div, inv_mul_le_iff₀ hR0]
      calc _ ≤ (2*(m:ℝ)+3)*(2*b+1) := by linarith
        _ ≤ 3*B*R^4*(2*b+1) := by gcongr
        _ = _ := by ring
    have h5 : (4*R*B + 2*R^3) * R^2/2 * (2*b+1) ≤ (3*B*R^3) * (2*b+1) := by
      gcongr
      have : R^2*R^3 ≤ B*R^3 := by gcongr
      have : 0 ≤ R^3*B := by positivity
      nlinarith
    linarith
  have h3 := le_of_mul_le_mul_right h2 hp
  have h4 : |b - ((m:ℝ)+1)/(4*(B*R^4))| ≤ 2/R*(2*b+1) := by
    have e : b - ((m:ℝ)+1)/(4*(B*R^4)) = -((((m:ℝ)+1) - 4*B*R^4*b)/(4*(B*R^4))) := by field_simp; ring
    rw [e, abs_neg, abs_div, abs_of_pos (by positivity : 0 < 4*(B*R^4)), div_le_iff₀ (by positivity)]
    refine h3.trans ?_
    have e2 : 2/R*(2*b+1)*(4*(B*R^4)) = 8*B*R^3*(2*b+1) := by field_simp; ring
    rw [e2]; gcongr; norm_num
  have h5 : 2/R ≤ 1/32 := by rw [div_le_iff₀ hR0]; linarith
  have h6 : ((m:ℝ)+1)/(4*(B*R^4)) ≤ 1/4 := by rw [div_le_iff₀ (by positivity)]; linarith
  have h7 : b ≤ 1 := by
    have := (abs_le.1 h4).2
    have : 2/R*(2*b+1) ≤ 1/32*(2*b+1) := by gcongr
    linarith
  refine ⟨hb0, h7, ?_⟩
  push_cast
  rw [← hRdef, ← hBdef]
  refine h4.trans ?_
  calc 2/R*(2*b+1) ≤ 2/R*3 := by gcongr; linarith
    _ = _ := by ring

theorem count_ge (g : ℝ → ℝ) (q : ℝ → Prop) [DecidablePred q] (s : Multiset ℝ)
    (h : ∀ x ∈ s, g x ≤ if q x then 1 else 0) : (s.map g).sum ≤ ((s.filter q).card : ℝ) := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    have h1 := h a (Multiset.mem_cons_self a s)
    have h2 := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.filter_cons]
    split_ifs at h1 ⊢ with h3
    · rw [Multiset.card_add]; push_cast; simp only [Multiset.card_singleton, Nat.cast_one]; linarith
    · rw [zero_add]; linarith

noncomputable def tp (u : ℝ) : ℝ := (6621380150000/6895200589119) + (28809652437500/6895200589119)*u + (-830233595937500/6895200589119)*u^2
  + (3863876600000000/6895200589119)*u^3 + (-7574116250000000/6895200589119)*u^4 + (6819770000000000/6895200589119)*u^5 + (-2323750000000000/6895200589119)*u^6

theorem tp_fac (u : ℝ) : tp u = (1-5*u)*(1-20*u/11)^2*(1-20*u/17)^2*(6621380150000/6895200589119 + 101574017187500/6895200589119*u) := by
  unfold tp; ring

theorem tp_le_zero (u : ℝ) (h : 1/5 ≤ u) : tp u ≤ 0 := by
  rw [tp_fac]
  have h1 : 0 ≤ (1-20*u/11)^2*(1-20*u/17)^2*(6621380150000/6895200589119 + 101574017187500/6895200589119*u) := by
    have : 0 ≤ u := by linarith
    positivity
  have h2 : 1-5*u ≤ 0 := by linarith
  have := mul_nonpos_of_nonpos_of_nonneg h2 h1
  linarith

theorem tp_le_one (u : ℝ) (h0 : 0 ≤ u) (h : u ≤ 1/5) : tp u ≤ 1 := by
  have e : 1 - tp u = (u-1/50)^2*((684551097797500/6895200589119)*u^0 + (-3569021314000000/6895200589119)*u^1 + (2434704650000000/2298400196373)*u^2 + (-6726820000000000/6895200589119)*u^3 + (2323750000000000/6895200589119)*u^4) := by unfold tp; ring
  have h1 : 0 ≤ (684551097797500/6895200589119)*u^0 + (-3569021314000000/6895200589119)*u^1 + (2434704650000000/2298400196373)*u^2 + (-6726820000000000/6895200589119)*u^3 + (2323750000000000/6895200589119)*u^4 := by
    nlinarith [mul_nonneg (sq_nonneg u) (by linarith : 0 ≤ 1/5-u), sq_nonneg (u-3/20), sq_nonneg (u^2)]
  have := mul_nonneg (sq_nonneg (u-1/50)) h1
  linarith

theorem freq_lower (p : Polynomial ℝ) (n : ℕ) (hn : 0 < n) (hd : p.natDegree = n) (hc : p.roots.card = n)
    (hsym : ∀ x ∈ p.roots, -x ∈ p.roots) (s : ℝ) (hs : 0 < s)
    (h6 : 0 < (p.roots.map (fun x => (x/s)^(2*6))).sum)
    (h7 : 4/5 * (p.roots.map (fun x => (x/s)^(2*6))).sum ≤ (p.roots.map (fun x => (x/s)^(2*7))).sum) :
    (p.roots.map (fun x => tp ((x/s)^2))).sum / n ≤ arcFrequency p (Real.pi / 3) (2 * Real.pi / 3) := by
  classical
  have hne : p.roots.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty]; intro h; rw [h] at hc; simp at hc; omega
  set H := p.roots.toFinset.max' hne with hH
  have hHm : H ∈ p.roots := Multiset.mem_toFinset.1 (Finset.max'_mem _ hne)
  have hHle : ∀ x ∈ p.roots, x ≤ H := fun x hx => Finset.le_max' _ _ (Multiset.mem_toFinset.2 hx)
  have hHge : ∀ x ∈ p.roots, -H ≤ x := fun x hx => by have := hHle _ (hsym x hx); linarith
  have hsup : sSup {x : ℝ | x ∈ p.roots} = H := IsGreatest.csSup_eq ⟨hHm, fun x hx => hHle x hx⟩
  have hinf : leastZero p = -H := IsLeast.csInf_eq ⟨hsym H hHm, fun x hx => hHge x hx⟩
  have hspan : zeroSpan p = 2*H := by unfold zeroSpan; rw [hsup, hinf]; ring
  have hH0 : 0 ≤ H := by have := hHge H hHm; linarith
  have hH2 : 4/5 ≤ (H/s)^2 := by
    have h8 : (p.roots.map (fun x => (x/s)^(2*7))).sum ≤ (p.roots.map (fun x => (H/s)^2 * (x/s)^(2*6))).sum := by
      apply Multiset.sum_map_le_sum_map
      intro x hx
      have : (x/s)^2 ≤ (H/s)^2 := by
        rw [div_pow, div_pow]
        have : x^2 ≤ H^2 := sq_le_sq' (hHge x hx) (hHle x hx)
        gcongr
      calc (x/s)^(2*7) = (x/s)^2 * ((x/s)^6)^2 := by ring
        _ ≤ (H/s)^2 * ((x/s)^6)^2 := by gcongr
        _ = _ := by ring
    rw [Multiset.sum_map_mul_left] at h8
    exact le_of_mul_le_mul_right (h7.trans h8) h6
  have hHpos : 0 < H := by
    rcases hH0.eq_or_lt with h | h
    · rw [← h] at hH2; norm_num at hH2
    · exact h
  unfold arcFrequency
  rw [hd]
  simp only
  gcongr
  apply count_ge
  intro x hx
  have hang : contractedAngle p x = Real.arccos (x/H) := by
    unfold contractedAngle; rw [hinf, hspan]; congr 1; field_simp; ring
  by_cases hsmall : (x/s)^2 < 1/5
  · have hq : contractedAngle p x ∈ Set.Ioo (Real.pi/3) (2*Real.pi/3) := by
      rw [hang]
      have h9 : (x/H)^2 < (1/2)^2 := by
        have : (x/H)^2 = (x/s)^2/(H/s)^2 := by field_simp
        rw [this, div_lt_iff₀ (by positivity)]
        linarith
      have h10 := abs_lt_of_sq_lt_sq h9 (by norm_num)
      rw [abs_lt] at h10
      have a1 : Real.arccos (1/2) = Real.pi/3 := by
        rw [← Real.cos_pi_div_three]
        exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])
      have a2 : Real.arccos (-(1/2)) = 2*Real.pi/3 := by rw [Real.arccos_neg, a1]; ring
      constructor
      · rw [← a1]; exact Real.arccos_lt_arccos (by linarith) h10.2 (by norm_num)
      · rw [← a2]; exact Real.arccos_lt_arccos (by norm_num) h10.1 (by linarith)
    rw [if_pos hq]
    exact tp_le_one _ (sq_nonneg _) hsmall.le
  · refine (tp_le_zero _ (not_lt.1 hsmall)).trans ?_
    split_ifs <;> norm_num

theorem PP_roots (n : ℕ) : (PP n).roots.card = n ∧ (PP n).roots.Nodup :=
  simple_roots LL (fun p hp h => (LL_pos p hp h).ne') (PP n) n (opP_deg LL n).1 (opP_deg LL n).2 (PP_orth n)

theorem PP_sym (n : ℕ) : ∀ x ∈ (PP n).roots, -x ∈ (PP n).roots := by
  intro x hx
  have h0 : PP n ≠ 0 := (opP_deg LL n).1.ne_zero
  rw [Polynomial.mem_roots h0] at hx ⊢
  have h := congrArg (fun p => Polynomial.eval x p) (opP_parity LL n)
  simp only [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, Polynomial.eval_mul] at h
  have hx' : Polynomial.eval x (opP LL n) = 0 := hx
  rw [hx', mul_zero] at h
  exact h

def NN (j : ℕ) : ℕ := BB j * RR j^4

theorem NN_ge (j : ℕ) : j + 1 ≤ NN j := by
  unfold NN
  have h1 := RR_ge j
  have h2 : 1 ≤ BB j := le_trans Nat.one_le_two_pow (BB_ge j)
  calc j+1 ≤ RR j := by omega
    _ ≤ RR j^4 := Nat.le_self_pow (by norm_num) _
    _ ≤ _ := Nat.le_mul_of_pos_left _ h2

theorem NN_tendsto : Tendsto NN atTop atTop :=
  tendsto_atTop_mono (fun j => (Nat.le_succ j).trans (NN_ge j)) tendsto_id

noncomputable def sc (j : ℕ) : ℝ := Real.sqrt 2 * (RR j:ℝ)^2

theorem sc_pos (j : ℕ) : 0 < sc j := by
  have : (0:ℝ) < RR j := by exact_mod_cast (by have := RR_ge j; omega : 0 < RR j)
  unfold sc; positivity

theorem sc_sq (j : ℕ) : (sc j)^2 = 2*(RR j:ℝ)^4 := by
  unfold sc; rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring

theorem PP_moment (d : ℕ) : Tendsto (fun j => ((PP (NN j)).roots.map (fun x => (x/sc j)^(2*d))).sum / (NN j:ℝ)) atTop
    (𝓝 (((2*d).choose d : ℝ) / (4^d*(d+1)))) := by
  have h := moment_lim d NN NN_tendsto (fun j => by have := NN_ge j; omega) (fun j m => cc m / (sc j)^2) (fun j => 6/(RR j:ℝ))
    (by simpa using RR_tendsto.const_div_atTop 6) (fun j => by positivity) ?_ ?_
  · refine h.congr (fun j => ?_)
    rw [power_sums PP rfl rfl cc PP_rec (opP_deg LL) (sc j) (sc_pos j) (NN j) (PP_roots _) (2*d)]
  · filter_upwards [eventually_ge_atTop 1] with j hj m hm
    obtain ⟨h1, h2, h3⟩ := est2 j m hj hm
    rw [sc_sq, abs_of_nonneg h1]; exact h2
  · filter_upwards [eventually_ge_atTop 1] with j hj m hm
    obtain ⟨h1, h2, h3⟩ := est2 j m hj hm
    rw [sc_sq]; exact h3

theorem tp_sum (s : ℝ) (S : Multiset ℝ) : (S.map (fun x => tp ((x/s)^2))).sum =
    (6621380150000/6895200589119) * (S.map (fun x => (x/s)^(2*0))).sum + (28809652437500/6895200589119)*(S.map (fun x => (x/s)^(2*1))).sum
    + (-830233595937500/6895200589119)*(S.map (fun x => (x/s)^(2*2))).sum
    + (3863876600000000/6895200589119)*(S.map (fun x => (x/s)^(2*3))).sum + (-7574116250000000/6895200589119)*(S.map (fun x => (x/s)^(2*4))).sum
    + (6819770000000000/6895200589119)*(S.map (fun x => (x/s)^(2*5))).sum + (-2323750000000000/6895200589119)*(S.map (fun x => (x/s)^(2*6))).sum := by
  simp only [← Multiset.sum_map_mul_left, ← Multiset.sum_map_add]
  congr 1
  apply Multiset.map_congr rfl
  intro x _
  unfold tp; ring

theorem PP_freq : ∀ᶠ j in atTop, (7/20:ℝ) ≤ arcFrequency (PP (NN j)) (Real.pi / 3) (2 * Real.pi / 3) := by
  have hT : Tendsto (fun j => ((PP (NN j)).roots.map (fun x => tp ((x/sc j)^2))).sum / (NN j:ℝ)) atTop
     (𝓝 ((6621380150000/6895200589119) * (((2*0).choose 0 : ℝ) / (4^0*((0:ℕ)+1))) + (28809652437500/6895200589119)*(((2*1).choose 1 : ℝ) / (4^1*((1:ℕ)+1)))
    + (-830233595937500/6895200589119)*(((2*2).choose 2 : ℝ) / (4^2*((2:ℕ)+1)))
    + (3863876600000000/6895200589119)*(((2*3).choose 3 : ℝ) / (4^3*((3:ℕ)+1))) + (-7574116250000000/6895200589119)*(((2*4).choose 4 : ℝ) / (4^4*((4:ℕ)+1)))
    + (6819770000000000/6895200589119)*(((2*5).choose 5 : ℝ) / (4^5*((5:ℕ)+1))) + (-2323750000000000/6895200589119)*(((2*6).choose 6 : ℝ) / (4^6*((6:ℕ)+1))))) := by
    refine ((((((((PP_moment 0).const_mul _).add ((PP_moment 1).const_mul _)).add ((PP_moment 2).const_mul _)).add ((PP_moment 3).const_mul _)).add ((PP_moment 4).const_mul _)).add ((PP_moment 5).const_mul _)).add ((PP_moment 6).const_mul _)).congr (fun j => ?_)
    rw [tp_sum]; ring
  have c0 : (2*0).choose 0 = 1 := by decide
  have c1 : (2*1).choose 1 = 2 := by decide
  have c2 : (2*2).choose 2 = 6 := by decide
  have c3 : (2*3).choose 3 = 20 := by decide
  have c4 : (2*4).choose 4 = 70 := by decide
  have c5 : (2*5).choose 5 = 252 := by decide
  have c6 : (2*6).choose 6 = 924 := by decide
  have c7 : (2*7).choose 7 = 3432 := by decide
  rw [c0, c1, c2, c3, c4, c5, c6] at hT
  have m6 := PP_moment 6
  have m7 := PP_moment 7
  rw [c6] at m6
  rw [c7] at m7
  have e1 := hT.eventually (lt_mem_nhds (show (7/20:ℝ) < _ by norm_num))
  have e2 := m6.eventually (lt_mem_nhds (show (0:ℝ) < _ by norm_num))
  have e3 := (m7.sub (m6.const_mul (4/5))).eventually (lt_mem_nhds (show (0:ℝ) < _ by norm_num))
  filter_upwards [e1, e2, e3] with j e1 e2 e3
  have hN : 0 < NN j := by have := NN_ge j; omega
  have hN' : (0:ℝ) < NN j := by exact_mod_cast hN
  refine e1.le.trans (freq_lower (PP (NN j)) (NN j) hN (opP_deg LL _).2 (PP_roots _).1 (PP_sym _) (sc j) (sc_pos j) ?_ ?_)
  · exact (div_pos_iff_of_pos_right hN').1 e2
  · rw [← mul_div_assoc, ← sub_div] at e3
    have := (div_pos_iff_of_pos_right hN').1 e3
    linarith

end Prove2MeErdosContractedZeros.Proof_decay_counterexample

open Prove2MeErdosContractedZeros.Proof_decay_counterexample

theorem Prove2MeErdosContractedZeros.decay_counterexample :
    ∃ (Q w : ℝ → ℝ) (P : ℕ → Polynomial ℝ),
      (∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ x : ℝ, F (x : ℂ) = (Q x : ℂ)) ∧
      (∀ x : ℝ, Q (-x) = Q x) ∧ (∀ x : ℝ, 2 ≤ deriv (deriv Q) x) ∧
      MonotoneOn (fun x : ℝ => deriv Q x / x) (Set.Ioi 0) ∧
      (∀ x : ℝ, w x = Real.exp (-Q x)) ∧ IsWeight w ∧ HasErdosDecay w ∧
      IsMonicOrthogonal w P ∧
      (∀ n : ℕ, (P n).roots.card = n ∧ (P n).roots.Nodup) ∧
      ¬ Tendsto (fun n => arcFrequency (P n) (Real.pi / 3) (2 * Real.pi / 3))
        atTop (𝓝 (1 / 3 : ℝ)) := by
  refine ⟨QR, wR, PP, ⟨QC, fun z => (QC_deriv z).differentiableAt, QC_ofReal⟩, QR_even, QR_deriv2, QR_mono_ratio,
    fun _ => rfl, wR_weight, wR_decay, ?_, PP_roots, ?_⟩
  · intro n
    refine ⟨(opP_deg LL n).1, (opP_deg LL n).2, fun m hm => ?_⟩
    have h := PP_orth n (Polynomial.X^m) (by
      rw [Polynomial.degree_X_pow]; exact_mod_cast hm)
    rw [LL_apply] at h
    simpa only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] using h
  · intro h
    have h1 := (h.comp NN_tendsto).eventually (gt_mem_nhds (show (1/3:ℝ) < 7/20 by norm_num))
    obtain ⟨j, h2, h3⟩ := (h1.and PP_freq).exists
    simp only [Function.comp] at h2
    linarith
