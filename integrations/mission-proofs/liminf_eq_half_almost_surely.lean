-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeErdosReveszLocalTimeHistogram.Proof_liminf_eq_half_almost_surely.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeErdosReveszLocalTimeHistogram

open Prove2MeErdosReveszLocalTimeHistogram

namespace Prove2MeErdosReveszLocalTimeHistogram.Proof_liminf_eq_half_almost_surely

noncomputable def QQ (i j : ℕ) : ℝ := ((i + j - 1).choose j : ℝ) * (1/2)^(i+j)

lemma QQ_nonneg (i j : ℕ) : 0 ≤ QQ i j := by unfold QQ; positivity

lemma QQ_hasSum (i : ℕ) : HasSum (QQ i) 1 := by
  rcases i with _ | n
  · have : QQ 0 = fun j => if j = 0 then (1:ℝ) else 0 := by
      funext j
      rcases j with _ | j
      · simp [QQ]
      · simp [QQ]
    rw [this]
    exact hasSum_ite_eq 0 1
  · have h := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) n (r := 1/2) (by norm_num)).mul_left ((1/2:ℝ)^(n+1))
    have e : (1/2:ℝ)^(n+1) * (1 / (1 - 1/2)^(n+1)) = 1 := by
      norm_num
    rw [e] at h
    refine HasSum.congr_fun h ?_
    intro j
    unfold QQ
    have : n + 1 + j - 1 = j + n := by omega
    rw [this, Nat.choose_symm_add, pow_add]
    ring

lemma QQ_ratio (i j : ℕ) (hi : 1 ≤ i) : 2 * ((j:ℝ)+1) * QQ i (j+1) = ((i:ℝ)+j) * QQ i j := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
  unfold QQ
  have h := Nat.add_one_mul_choose_eq (n+j) j
  have h' : ((n:ℝ)+j+1) * ((n+j).choose j : ℝ) = ((n+j+1).choose (j+1) : ℝ) * (j+1) := by exact_mod_cast h
  have e1 : n + 1 + (j+1) - 1 = n + j + 1 := by omega
  have e2 : n + 1 + j - 1 = n + j := by omega
  rw [e1, e2, show n+1+(j+1) = (n+1+j)+1 by ring, pow_succ]
  push_cast
  linear_combination (-(1/2:ℝ)^(n+1+j)) * h'

lemma QQ_mean (i : ℕ) : HasSum (fun j : ℕ => (j:ℝ) * QQ i j) i := by
  have h := (QQ_hasSum (i+1)).mul_left (i:ℝ)
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
  rw [mul_one] at h
  refine HasSum.congr_fun h ?_
  intro j
  unfold QQ
  have h := Nat.choose_succ_right_eq (i+j) j
  have h' : ((i+j).choose (j+1) : ℝ) * (j+1) = ((i+j).choose j : ℝ) * i := by
    have : i + j - j = i := by omega
    rw [this] at h
    exact_mod_cast h
  have e1 : i + (j+1) - 1 = i + j := by omega
  have e2 : i + 1 + j - 1 = i + j := by omega
  rw [e1, e2, show i+1+j = i + (j+1) by ring]
  push_cast
  linear_combination ((1/2:ℝ)^(i+(j+1))) * h'

noncomputable def Phi (s i : ℕ) : ℝ := (min i s : ℕ) / (s:ℝ)

lemma Phi_nonneg (s i : ℕ) : 0 ≤ Phi s i := by unfold Phi; positivity
lemma Phi_le_one (s i : ℕ) : Phi s i ≤ 1 := by
  unfold Phi
  apply div_le_one_of_le₀ _ (by positivity)
  exact_mod_cast min_le_right _ _

lemma QPhi_summable (s i : ℕ) : Summable (fun j => QQ i j * Phi s j) :=
  Summable.of_nonneg_of_le (fun j => mul_nonneg (QQ_nonneg _ _) (Phi_nonneg _ _))
    (fun j => by simpa using mul_le_mul_of_nonneg_left (Phi_le_one s j) (QQ_nonneg i j)) (QQ_hasSum i).summable

noncomputable def hh (s i : ℕ) : ℝ := Phi s i - ∑' j, QQ i j * Phi s j

lemma QPhi_hasSum (s i : ℕ) : HasSum (fun j => QQ i j * Phi s j) (Phi s i - hh s i) := by
  have := (QPhi_summable s i).hasSum
  unfold hh; simpa using this

lemma QPhi_nonneg (s i : ℕ) : 0 ≤ Phi s i - hh s i :=
  (QPhi_hasSum s i).nonneg (fun j => mul_nonneg (QQ_nonneg _ _) (Phi_nonneg _ _))

lemma hh_low (s i : ℕ) (hs : 1 ≤ s) (his : i ≤ s) (T : Finset ℕ) :
    ∑ j ∈ T, QQ i j * ((j:ℝ) - (min j s : ℕ)) ≤ s * hh s i := by
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have h1 := (QQ_mean i).sub ((QPhi_hasSum s i).mul_left (s:ℝ))
  have e : (i:ℝ) - s * (Phi s i - hh s i) = s * hh s i := by
    have : (s:ℝ) * Phi s i = i := by unfold Phi; rw [min_eq_left his]; field_simp
    linear_combination -this
  rw [e] at h1
  refine le_trans (le_of_eq ?_) (sum_le_hasSum T ?_ h1)
  · refine Finset.sum_congr rfl fun j _ => ?_
    unfold Phi; field_simp
  · intro j _
    have : (s:ℝ) * (QQ i j * Phi s j) = QQ i j * (min j s : ℕ) := by unfold Phi; field_simp
    rw [this]
    have h2 : ((min j s : ℕ):ℝ) ≤ j := by exact_mod_cast min_le_left _ _
    nlinarith [QQ_nonneg i j]

lemma hh_high (s i : ℕ) (hs : 1 ≤ s) (his : s ≤ i) (T : Finset ℕ) :
    ∑ j ∈ T, QQ i j * ((s:ℝ) - (min j s : ℕ)) ≤ s * hh s i := by
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have h1 := ((QQ_hasSum i).mul_left (s:ℝ)).sub ((QPhi_hasSum s i).mul_left (s:ℝ))
  have e : (s:ℝ) * 1 - s * (Phi s i - hh s i) = s * hh s i := by
    have : (s:ℝ) * Phi s i = s := by unfold Phi; rw [min_eq_right his]; field_simp
    linear_combination -this
  rw [e] at h1
  refine le_trans (le_of_eq ?_) (sum_le_hasSum T ?_ h1)
  · refine Finset.sum_congr rfl fun j _ => ?_
    unfold Phi; field_simp
  · intro j _
    have : (s:ℝ) * (QQ i j * Phi s j) = QQ i j * (min j s : ℕ) := by unfold Phi; field_simp
    rw [this]
    have h2 : ((min j s : ℕ):ℝ) ≤ s := by exact_mod_cast min_le_right _ _
    nlinarith [QQ_nonneg i j]

lemma hh_nonneg (s i : ℕ) (hs : 1 ≤ s) : 0 ≤ hh s i := by
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have : 0 ≤ (s:ℝ) * hh s i := by
    rcases le_total i s with h | h
    · simpa using hh_low s i hs h ∅
    · simpa using hh_high s i hs h ∅
  exact nonneg_of_mul_nonneg_right this hs'

lemma hh_le_Phi (s i : ℕ) : hh s i ≤ Phi s i := by linarith [QPhi_nonneg s i]

lemma super_one (s i : ℕ) (hs : 1 ≤ s) (T : Finset ℕ) :
    ∑ j ∈ T, QQ i j * (Real.exp (hh s i / 8) * (1 + Phi s j / 4)) ≤ 1 + Phi s i / 4 := by
  have h1 := ((QQ_hasSum i).add ((QPhi_hasSum s i).mul_left (1/4:ℝ))).mul_left (Real.exp (hh s i / 8))
  have h2 : ∑ j ∈ T, QQ i j * (Real.exp (hh s i / 8) * (1 + Phi s j / 4)) ≤
      Real.exp (hh s i / 8) * (1 + 1/4 * (Phi s i - hh s i)) := by
    refine le_trans (le_of_eq ?_) (sum_le_hasSum T ?_ h1)
    · exact Finset.sum_congr rfl fun j _ => by ring
    · intro j _
      have := QQ_nonneg i j
      have := Phi_nonneg s j
      positivity
  refine h2.trans ?_
  have a := hh_nonneg s i hs
  have b := hh_le_Phi s i
  have c := Phi_le_one s i
  have d := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := hh s i / 8) (by rw [abs_of_nonneg (by positivity)]; linarith))).2
  have e : Real.exp (hh s i / 8) ≤ 1 + hh s i / 8 + (hh s i / 8)^2 := by linarith
  refine (mul_le_mul_of_nonneg_right e (by linarith)).trans ?_
  set x := hh s i
  set y := Phi s i
  nlinarith [mul_nonneg a (sub_nonneg.2 b), mul_nonneg a (sub_nonneg.2 c), mul_nonneg (mul_nonneg a a) (sub_nonneg.2 b), mul_nonneg (mul_nonneg a a) (sub_nonneg.2 c)]

lemma super_two (r s i : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) (lam d : ℝ) (hl : 0 ≤ lam) (hd : lam * d ≤ 1/100)
    (hrs : ∀ j, |Phi r j - Phi s j| ≤ d) (T : Finset ℕ) :
    ∑ j ∈ T, QQ i j * (Real.exp (lam * (hh r i - hh s i) - lam/10 * (hh r i + hh s i)) * (1 + lam * (Phi r j - Phi s j)))
      ≤ 1 + lam * (Phi r i - Phi s i) := by
  have hpos : ∀ j, 0 ≤ 1 + lam * (Phi r j - Phi s j) := fun j => by
    have := abs_le.1 (hrs j)
    nlinarith
  set E := Real.exp (lam * (hh r i - hh s i) - lam/10 * (hh r i + hh s i)) with hE
  have hD := (((QPhi_hasSum r i).sub (QPhi_hasSum s i)).mul_left lam)
  have h1 := ((QQ_hasSum i).add hD).mul_left E
  have h2 : ∑ j ∈ T, QQ i j * (E * (1 + lam * (Phi r j - Phi s j))) ≤
      E * (1 + lam * ((Phi r i - hh r i) - (Phi s i - hh s i))) := by
    refine le_trans (le_of_eq ?_) (sum_le_hasSum T ?_ h1)
    · exact Finset.sum_congr rfl fun j _ => by ring
    · intro j _
      have e : E * (QQ i j + lam * (QQ i j * Phi r j - QQ i j * Phi s j)) = QQ i j * (E * (1 + lam * (Phi r j - Phi s j))) := by ring
      rw [e]
      exact mul_nonneg (QQ_nonneg _ _) (mul_nonneg (Real.exp_pos _).le (hpos j))
  refine h2.trans ?_
  have hQ : |(Phi r i - hh r i) - (Phi s i - hh s i)| ≤ d := by
    have hx := (QPhi_hasSum r i).sub (QPhi_hasSum s i)
    have hy := (QQ_hasSum i).mul_left d
    rw [abs_le]
    constructor
    · have := hasSum_le (fun j => ?_) (hy.neg) hx
      · linarith
      · have := abs_le.1 (hrs j); have := QQ_nonneg i j; nlinarith
    · have := hasSum_le (fun j => ?_) hx hy
      · linarith
      · have := abs_le.1 (hrs j); have := QQ_nonneg i j; nlinarith
  have a := hh_nonneg s i hs
  have a' := hh_nonneg r i hr
  have hP := abs_le.1 (hrs i)
  have hQ' := abs_le.1 hQ
  set x := hh r i
  set y := hh s i
  set p := Phi r i - Phi s i with hp
  have hq : (Phi r i - x) - (Phi s i - y) = p - (x - y) := by rw [hp]; ring
  rw [hq] at hQ' ⊢
  set z := lam * (x - y) with hz
  have hz1 : |z| ≤ 2 * (lam * d) := by
    rw [abs_le]; constructor <;> nlinarith
  have hz2 : |z| ≤ lam * (x + y) := by
    rw [abs_le]; constructor <;> nlinarith
  have hE2 : E = Real.exp z * Real.exp (-(lam/10*(x+y))) := by rw [hE, ← Real.exp_add]; ring_nf
  have b := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := z) (by linarith))).2
  have key : Real.exp z * (1 + lam * (p - (x-y))) ≤ (1 + lam/10*(x+y)) * (1 + lam * p) := by
    have e : lam * (p - (x-y)) = lam * p - z := by rw [hz]; ring
    rw [e]
    set P := lam * p with hPdef
    have hP1 : |P| ≤ 1/100 := by rw [abs_le]; constructor <;> nlinarith
    have hPz : |P - z| ≤ 1/100 := by rw [← e, abs_le]; constructor <;> nlinarith
    set k := lam * (x+y) with hk
    have hk' : lam/10*(x+y) = k/10 := by rw [hk]; ring
    rw [hk']
    have hzz : z^2 ≤ k * (1/50) := by
      rw [← sq_abs, sq]; exact mul_le_mul hz2 (by linarith) (abs_nonneg _) ((abs_nonneg _).trans hz2)
    have hzP : |z * (P - z)| ≤ k * (1/100) := by
      rw [abs_mul]; exact mul_le_mul hz2 hPz (abs_nonneg _) ((abs_nonneg _).trans hz2)
    have hk0 : 0 ≤ k := (abs_nonneg _).trans hz2
    have t1 := abs_le.1 hP1
    have t2 := abs_le.1 hPz
    have t3 := abs_le.1 hzP
    have : Real.exp z * (1 + (P - z)) ≤ (1 + z + z^2) * (1 + (P - z)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    nlinarith [sq_nonneg z]
  have hk0 : 0 ≤ lam/10*(x+y) := by positivity
  have f : 1 + lam/10*(x+y) ≤ Real.exp (lam/10*(x+y)) := by linarith [Real.add_one_le_exp (lam/10*(x+y))]
  have hPp : 0 ≤ 1 + lam * p := hpos i
  rw [hE2]
  calc _ = Real.exp (-(lam/10*(x+y))) * (Real.exp z * (1 + lam * (p - (x-y)))) := by ring
    _ ≤ Real.exp (-(lam/10*(x+y))) * (Real.exp (lam/10*(x+y)) * (1 + lam * p)) := by
        refine mul_le_mul_of_nonneg_left (key.trans (mul_le_mul_of_nonneg_right f hPp)) (Real.exp_pos _).le
    _ = _ := by rw [← mul_assoc, ← Real.exp_add]; simp

lemma QQ_anti (i j n : ℕ) (hi : 1 ≤ i) (hj : i ≤ j + 2) : QQ i (j+n) ≤ QQ i j := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine le_trans ?_ ih
    have h := QQ_ratio i (j+n) hi
    have h0 := QQ_nonneg i (j+n)
    have h1 : (i:ℝ) ≤ j + 2 := by exact_mod_cast hj
    push_cast at h
    rw [← add_assoc]
    by_contra hc
    push Not at hc
    have : (0:ℝ) ≤ n := by positivity
    have : (0:ℝ) ≤ j := by positivity
    nlinarith

lemma QQ_mono (i j n : ℕ) (hi : 1 ≤ i) (hj : j + n + 1 ≤ i) : QQ i j ≤ QQ i (j+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine le_trans (ih (by omega)) ?_
    have h := QQ_ratio i (j+n) hi
    have h0 := QQ_nonneg i (j+n)
    have h1 : (j:ℝ) + n + 2 ≤ i := by exact_mod_cast (by omega : j + n + 2 ≤ i)
    push_cast at h
    rw [← add_assoc]
    by_contra hc
    push Not at hc
    have : (0:ℝ) ≤ n := by positivity
    have : (0:ℝ) ≤ j := by positivity
    nlinarith

lemma QQ_up (i j n : ℕ) (hi : 1 ≤ i) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : ∀ m < n, ((j:ℝ)+m+2-i) ≤ δ * (2*(j+m+1))) :
    (1 - n * δ) * QQ i j ≤ QQ i (j+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih' := ih (fun m hm => hδ m (by omega))
    have h := QQ_ratio i (j+n) hi
    have h0 := QQ_nonneg i (j+n)
    have h0' := QQ_nonneg i j
    have h1 := hδ n (by omega)
    push_cast at h ⊢
    rw [← add_assoc]
    have h2 : (1-δ) * QQ i (j+n) ≤ QQ i (j+n+1) := by
      by_contra hc
      push Not at hc
      have : (0:ℝ) ≤ n := by positivity
      have : (0:ℝ) ≤ j := by positivity
      nlinarith
    rcases le_total 1 δ with h3 | h3
    · have : (1 - ((n:ℝ)+1)*δ) ≤ 0 := by nlinarith [(by positivity : (0:ℝ) ≤ n)]
      nlinarith [QQ_nonneg i (j+n+1)]
    · refine le_trans ?_ h2
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ih' (by linarith))
      have : (0:ℝ) ≤ n := by positivity
      nlinarith [mul_nonneg (mul_nonneg this (mul_nonneg hδ0 hδ0)) h0']

lemma QQ_down (i j n : ℕ) (hi : 1 ≤ i) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : ∀ m < n, ((i:ℝ)-(j+m)-2) ≤ δ * (i+j+m)) :
    (1 - n * δ) * QQ i (j+n) ≤ QQ i j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih' := ih (fun m hm => hδ m (by omega))
    have h := QQ_ratio i (j+n) hi
    have h0 := QQ_nonneg i (j+n)
    have h0' := QQ_nonneg i j
    have h00 := QQ_nonneg i (j+n+1)
    have h1 := hδ n (by omega)
    have hn0 : (0:ℝ) ≤ n := by positivity
    have hj0 : (0:ℝ) ≤ j := by positivity
    have hi0 : (1:ℝ) ≤ i := by exact_mod_cast hi
    push_cast at h ⊢
    rw [← add_assoc]
    have h2 : (1-δ) * QQ i (j+n+1) ≤ QQ i (j+n) := by
      by_contra hc
      push Not at hc
      nlinarith
    rcases le_total 1 (n*δ) with h3 | h3
    · have : (1 - ((n:ℝ)+1)*δ) ≤ 0 := by nlinarith
      nlinarith
    · refine le_trans ?_ ih'
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (by linarith))
      nlinarith [mul_nonneg (mul_nonneg hn0 (mul_nonneg hδ0 hδ0)) h00]

lemma QQ_le_one (i j : ℕ) : QQ i j ≤ 1 := le_hasSum (QQ_hasSum i) j (fun k _ => QQ_nonneg i k)

lemma ptwise_small (r i : ℕ) (hr : 1 ≤ r) (hi : 1 ≤ i) (hir : i ≤ r) (h64 : (r+1)/2 < 64) :
    QQ i (r-i) ≤ (64 * 2^130) * hh ((r+1)/2) i := by
  set ρ := (r+1)/2 with hρ
  have hρ1 : 1 ≤ ρ := by omega
  have h1 : (1/2:ℝ)^130 ≤ ρ * hh ρ i := by
    rcases le_total i ρ with h | h
    · refine le_trans ?_ (hh_low ρ i hρ1 h {ρ+1})
      rw [Finset.sum_singleton, min_eq_right (by omega)]
      unfold QQ
      have : 1 ≤ (i + (ρ+1) - 1).choose (ρ+1) := Nat.choose_pos (by omega)
      have h2 : (1:ℝ) ≤ ((i + (ρ+1) - 1).choose (ρ+1) : ℝ) := by exact_mod_cast this
      have h3 : (1/2:ℝ)^130 ≤ (1/2)^(i+(ρ+1)) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      push_cast
      nlinarith [(by positivity : (0:ℝ) ≤ (1/2)^130)]
    · refine le_trans ?_ (hh_high ρ i hρ1 h {0})
      rw [Finset.sum_singleton]
      unfold QQ
      have h3 : (1/2:ℝ)^130 ≤ (1/2)^(i+0) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have h4 : (1:ℝ) ≤ ρ := by exact_mod_cast hρ1
      simp only [Nat.choose_zero_right, Nat.zero_min, Nat.cast_zero, sub_zero, Nat.cast_one, one_mul]
      nlinarith [(by positivity : (0:ℝ) ≤ (1/2)^130)]
  have h2 : (ρ:ℝ) ≤ 64 := by exact_mod_cast h64.le
  have h3 := hh_nonneg ρ i hρ1
  have h4 : (1/2:ℝ)^130 ≤ 64 * hh ρ i := h1.trans (mul_le_mul_of_nonneg_right h2 h3)
  refine (QQ_le_one _ _).trans ?_
  have : (1:ℝ) = 2^130 * (1/2)^130 := by norm_num
  rw [this]
  nlinarith [(by positivity : (0:ℝ) < 2^130)]

lemma ptwise_big (r i m : ℕ) (hm : 1 ≤ m) (hi : 1 ≤ i) (hir : i ≤ r) (h1 : 64 * m^2 ≤ (r+1)/2)
    (h2 : (r+1)/2 ≤ 256 * m^2) :
    QQ i (r-i) ≤ 512 * hh ((r+1)/2) i := by
  set ρ := (r+1)/2 with hρ
  have hmm : m ≤ m^2 := by nlinarith
  have hρ1 : 1 ≤ ρ := by omega
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h1' : 64 * (m:ℝ)^2 ≤ ρ := by exact_mod_cast h1
  have h2' : (ρ:ℝ) ≤ 256 * (m:ℝ)^2 := by exact_mod_cast h2
  have hq := QQ_nonneg i (r-i)
  have hhn := hh_nonneg ρ i hρ1
  have hdel : (0:ℝ) ≤ 1/(4*m) := by positivity
  have hdelta : (1/(4*(m:ℝ))) * ρ ≥ 16 * m := by
    rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; nlinarith
  have hnd : ∀ n : ℕ, n ≤ 2*m → (n:ℝ) * (1/(4*m)) ≤ 1/2 := by
    intro n hn
    have : (n:ℝ) ≤ 2*m := by exact_mod_cast hn
    rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
  have key : (m:ℝ) * (QQ i (r-i) / 2 * m) ≤ ρ * hh ρ i := by
    rcases le_or_gt i ρ with h | h
    · refine le_trans ?_ (hh_low ρ i hρ1 h (Finset.Ico (ρ+m) (ρ+2*m)))
      have hc : (Finset.Ico (ρ+m) (ρ+2*m)).card = m := by rw [Nat.card_Ico]; omega
      have := Finset.card_nsmul_le_sum (Finset.Ico (ρ+m) (ρ+2*m)) (fun j => QQ i j * ((j:ℝ) - (min j ρ : ℕ))) (QQ i (r-i) / 2 * m) ?_
      · rw [hc, nsmul_eq_mul] at this; exact this
      intro j hj
      rw [Finset.mem_Ico] at hj
      rw [min_eq_right (by omega)]
      have hj1 : (ρ:ℝ) + m ≤ j := by exact_mod_cast hj.1
      refine mul_le_mul ?_ (by linarith) (by positivity) (QQ_nonneg _ _)
      rcases le_total j (r-i) with hja | hja
      · have := QQ_anti i j (r-i-j) hi (by omega)
        rw [show j + (r-i-j) = r-i by omega] at this
        linarith
      · have := QQ_up i (r-i) (j-(r-i)) hi (1/(4*m)) hdel ?_
        · rw [show (r-i) + (j-(r-i)) = j by omega] at this
          have h3 := hnd (j-(r-i)) (by omega)
          nlinarith
        · intro m' hm'
          have h4 : (((r-i:ℕ)):ℝ) + m' + 2 ≤ i + (4*m+1) := by exact_mod_cast (by omega : (r-i) + m' + 2 ≤ i + (4*m+1))
          have h5 : (ρ:ℝ) ≤ ((r-i:ℕ):ℝ) + m' + 1 := by exact_mod_cast (by omega : ρ ≤ (r-i) + m' + 1)
          have h6 := mul_le_mul_of_nonneg_left h5 hdel
          nlinarith
    · refine le_trans ?_ (hh_high ρ i hρ1 h.le (Finset.Ico (ρ-2*m) (ρ-m)))
      have hc : (Finset.Ico (ρ-2*m) (ρ-m)).card = m := by rw [Nat.card_Ico]; omega
      have := Finset.card_nsmul_le_sum (Finset.Ico (ρ-2*m) (ρ-m)) (fun j => QQ i j * ((ρ:ℝ) - (min j ρ : ℕ))) (QQ i (r-i) / 2 * m) ?_
      · rw [hc, nsmul_eq_mul] at this; exact this
      intro j hj
      rw [Finset.mem_Ico] at hj
      rw [min_eq_left (by omega)]
      have hj1 : (j:ℝ) + m ≤ ρ := by exact_mod_cast (by omega : j + m ≤ ρ)
      refine mul_le_mul ?_ (by linarith) (by positivity) (QQ_nonneg _ _)
      rcases le_total (r-i) j with hja | hja
      · have := QQ_mono i (r-i) (j-(r-i)) hi (by omega)
        rw [show (r-i) + (j-(r-i)) = j by omega] at this
        linarith
      · have := QQ_down i j (r-i-j) hi (1/(4*m)) hdel ?_
        · rw [show j + (r-i-j) = r-i by omega] at this
          have h3 := hnd (r-i-j) (by omega)
          nlinarith
        · intro m' hm'
          have h4 : (i:ℝ) ≤ j + (4*m) := by exact_mod_cast (by omega : i ≤ j + 4*m)
          have h5 : (ρ:ℝ) ≤ (i:ℝ) + j + m' := by exact_mod_cast (by omega : ρ ≤ i + j + m')
          have h6 := mul_le_mul_of_nonneg_left h5 hdel
          have : (0:ℝ) ≤ m' := by positivity
          nlinarith
  have hρ0 : (0:ℝ) < ρ := by exact_mod_cast hρ1
  have : (ρ:ℝ) * QQ i (r-i) ≤ ρ * (512 * hh ρ i) := by nlinarith
  exact le_of_mul_le_mul_left this hρ0

lemma ptwise : ∃ C : ℝ, 0 < C ∧ ∀ r i : ℕ, 1 ≤ r → i ≤ r → QQ i (r-i) ≤ C * hh ((r+1)/2) i := by
  refine ⟨64 * 2^130, by positivity, fun r i hr hir => ?_⟩
  have hρ1 : 1 ≤ (r+1)/2 := by omega
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have : QQ 0 (r-0) = 0 := by
      unfold QQ
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    rw [this]
    have := hh_nonneg _ 0 hρ1
    positivity
  rcases lt_or_ge ((r+1)/2) 64 with h | h
  · exact ptwise_small r i hr hi hir h
  · have hm1 : Nat.sqrt ((r+1)/2) / 8 * 8 ≤ Nat.sqrt ((r+1)/2) := Nat.div_mul_le_self _ _
    have hs := Nat.sqrt_le' ((r+1)/2)
    have hs2 := Nat.lt_succ_sqrt' ((r+1)/2)
    have h8 : 8 ≤ Nat.sqrt ((r+1)/2) := by rw [Nat.le_sqrt']; omega
    have hm2 : Nat.sqrt ((r+1)/2) < 8 * (Nat.sqrt ((r+1)/2) / 8) + 8 := by omega
    set S := Nat.sqrt ((r+1)/2)
    have hm : 1 ≤ S/8 := by omega
    have := ptwise_big r i (S/8) hm hi hir (by nlinarith) (by
      have : S + 1 ≤ 16 * (S/8) := by omega
      have : (S+1)^2 ≤ (16 * (S/8))^2 := Nat.pow_le_pow_left this 2
      simp only [Nat.succ_eq_add_one] at hs2
      nlinarith)
    refine this.trans (mul_le_mul_of_nonneg_right (by norm_num) (hh_nonneg _ _ hρ1))

lemma sum_biUnion_le' {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have h2 : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
    linarith

/-- codes of one side: lists of up-sets, starting from i crossings -/
def codes (B : ℕ) : ℕ → ℕ → Finset (List (Finset ℕ))
  | 0, _ => {[]}
  | d+1, i => (Finset.range B).biUnion fun j => (Finset.powersetCard j (Finset.range (i+j-1))).biUnion
      fun U => (codes B d j).image (List.cons U)

def clen : ℕ → List (Finset ℕ) → ℕ
  | _, [] => 0
  | i, U :: l => (i + U.card) + clen U.card l

/-- expectation of functional G over one side -/
noncomputable def EE (B d i : ℕ) (G : ℕ → List ℕ → ℝ) : ℝ :=
  ∑ l ∈ codes B d i, (1/2:ℝ)^(clen i l) * G i (l.map Finset.card)

lemma EE_succ (B d i : ℕ) (G : ℕ → List ℕ → ℝ) (hG : ∀ i l, 0 ≤ G i l) :
    EE B (d+1) i G ≤ ∑ j ∈ Finset.range B, QQ i j * EE B d j (fun j l => G i (j :: l)) := by
  unfold EE
  rw [codes]
  refine (sum_biUnion_le' _ _ (fun l => (1/2:ℝ)^(clen i l) * G i (l.map Finset.card)) (fun x => by have := hG i (x.map Finset.card); positivity)).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  refine (sum_biUnion_le' _ _ (fun l => (1/2:ℝ)^(clen i l) * G i (l.map Finset.card)) (fun x => by have := hG i (x.map Finset.card); positivity)).trans ?_
  have : ∀ U ∈ Finset.powersetCard j (Finset.range (i+j-1)),
      ∑ l ∈ (codes B d j).image (List.cons U), (1/2:ℝ)^(clen i l) * G i (l.map Finset.card) =
      (1/2:ℝ)^(i+j) * ∑ l ∈ codes B d j, (1/2:ℝ)^(clen j l) * G i (j :: l.map Finset.card) := by
    intro U hU
    have hc := (Finset.mem_powersetCard.1 hU).2
    rw [Finset.sum_image (fun a _ b _ h => by simpa using h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [clen, hc, List.map_cons, pow_add]
    ring
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_powersetCard, Finset.card_range, nsmul_eq_mul]
  unfold QQ
  exact le_of_eq (by ring)

lemma EE_mono (B d i : ℕ) (G G' : ℕ → List ℕ → ℝ) (h : ∀ l, G i l ≤ G' i l) : EE B d i G ≤ EE B d i G' :=
  Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (h _) (by positivity)

lemma EE_smul (B d i : ℕ) (c : ℝ) (G : ℕ → List ℕ → ℝ) : EE B d i (fun i l => c * G i l) = c * EE B d i G := by
  unfold EE; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring

/-- multiplicative functional -/
def mulF (φ : ℕ → ℕ → ℝ) : ℕ → List ℕ → ℝ
  | _, [] => 1
  | i, j :: l => φ i j * mulF φ j l

lemma mulF_nonneg (φ : ℕ → ℕ → ℝ) (h : ∀ i j, 0 ≤ φ i j) (i : ℕ) (l : List ℕ) : 0 ≤ mulF φ i l := by
  induction l generalizing i with
  | nil => simp [mulF]
  | cons j l ih => exact mul_nonneg (h _ _) (ih _)

lemma EE_mulF (B : ℕ) (φ : ℕ → ℕ → ℝ) (hφ : ∀ i j, 0 ≤ φ i j) (u : ℕ → ℝ) (m : ℝ) (hm : 0 ≤ m) (hu : ∀ i, m ≤ u i)
    (hs : ∀ i, ∀ T : Finset ℕ, ∑ j ∈ T, QQ i j * (φ i j * u j) ≤ u i) (d i : ℕ) :
    m * EE B d i (mulF φ) ≤ u i := by
  induction d generalizing i with
  | zero => simp [EE, codes, mulF, clen, hu]
  | succ d ih =>
    refine (mul_le_mul_of_nonneg_left (EE_succ B d i _ (mulF_nonneg φ hφ)) hm).trans ?_
    refine le_trans ?_ (hs i (Finset.range B))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have e : EE B d j (fun j l => mulF φ i (j :: l)) = φ i j * EE B d j (mulF φ) := by
      unfold EE; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [mulF]; ring
    rw [e]
    calc m * (QQ i j * (φ i j * EE B d j (mulF φ))) = QQ i j * (φ i j * (m * EE B d j (mulF φ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ih j) (hφ _ _)) (QQ_nonneg _ _)

lemma EE_one (B d i : ℕ) : EE B d i (fun _ _ => 1) ≤ 1 := by
  have h := EE_mulF B (fun _ _ => 1) (fun _ _ => zero_le_one) (fun _ => 1) 1 zero_le_one (fun _ => le_rfl)
    (fun i T => by simpa using sum_le_hasSum T (fun j _ => QQ_nonneg i j) (QQ_hasSum i)) d i
  have e : mulF (fun _ _ => (1:ℝ)) = fun _ _ => 1 := by
    funext i l
    induction l generalizing i with
    | nil => rfl
    | cons j l ih => simp [mulF, ih]
  rw [e, one_mul] at h; exact h

/-- indicator that some entry is at least J -/
noncomputable def maxF (J : ℕ) (i : ℕ) (l : List ℕ) : ℝ := if J ≤ i ∨ ∃ j ∈ l, J ≤ j then 1 else 0

lemma EE_maxF (B J : ℕ) (hJ : 1 ≤ J) (d i : ℕ) : EE B d i (maxF J) ≤ Phi J i := by
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  have hbig : ∀ i, J ≤ i → Phi J i = 1 := fun i h => by
    unfold Phi; rw [min_eq_right h]; field_simp
  induction d generalizing i with
  | zero =>
    simp only [EE, codes, Finset.sum_singleton, clen, List.map_nil, maxF]
    split_ifs with h
    · have : J ≤ i := by simpa using h
      rw [hbig i this]; simp
    · simpa using Phi_nonneg J i
  | succ d ih =>
    rcases le_or_gt J i with h | h
    · rw [hbig i h]
      refine (EE_mono _ _ _ _ (fun _ _ => 1) (fun l => ?_)).trans (EE_one B (d+1) i)
      unfold maxF; split_ifs <;> norm_num
    · refine (EE_succ B d i _ (fun i l => by unfold maxF; split_ifs <;> norm_num)).trans ?_
      have e : ∀ j, EE B d j (fun j l => maxF J i (j :: l)) = EE B d j (maxF J) := by
        intro j
        unfold EE
        refine Finset.sum_congr rfl fun l _ => ?_
        have : maxF J i (j :: l.map Finset.card) = maxF J j (l.map Finset.card) := by
          unfold maxF
          have : ¬ J ≤ i := by omega
          simp [this]
        simp only [this]
      calc _ ≤ ∑ j ∈ Finset.range B, QQ i j * Phi J j :=
            Finset.sum_le_sum fun j _ => by rw [e]; exact mul_le_mul_of_nonneg_left (ih j) (QQ_nonneg _ _)
        _ ≤ Phi J i - hh J i := sum_le_hasSum _ (fun j _ => mul_nonneg (QQ_nonneg _ _) (Phi_nonneg _ _)) (QPhi_hasSum J i)
        _ ≤ _ := by linarith [hh_nonneg J i hJ]

lemma mem_codes (B : ℕ) (c : ℕ → Finset ℕ) (hB : ∀ t, (c t).card < B)
    (hc : ∀ t, c (t+1) ⊆ Finset.range ((c t).card + (c (t+1)).card - 1)) (d s : ℕ) :
    (List.range d).map (fun t => c (s+1+t)) ∈ codes B d (c s).card := by
  induction d generalizing s with
  | zero => simp [codes]
  | succ d ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, codes]
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_range, Finset.mem_powersetCard]
    refine ⟨(c (s+1)).card, hB _, c (s+1), ⟨hc s, rfl⟩, _, ih (s+1), ?_⟩
    simp only [add_zero, List.cons.injEq, true_and]
    refine List.map_congr_left fun t _ => ?_
    simp only [Function.comp, Nat.succ_eq_add_one]
    congr 1; omega

lemma clen_range (c : ℕ → Finset ℕ) (d s : ℕ) :
    clen (c s).card ((List.range d).map (fun t => c (s+1+t))) =
      ∑ t ∈ Finset.range d, ((c (s+t)).card + (c (s+t+1)).card) := by
  induction d generalizing s with
  | zero => simp [clen]
  | succ d ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, clen, Finset.sum_range_succ', add_comm]
    have : (List.range d).map ((fun t => c (s+1+t)) ∘ Nat.succ) = (List.range d).map (fun t => c (s+1+1+t)) := by
      refine List.map_congr_left fun t _ => ?_
      simp only [Function.comp, Nat.succ_eq_add_one]; congr 1; omega
    rw [this, add_zero, ih (s+1)]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 3 <;> omega

lemma mulF_range (φ : ℕ → ℕ → ℝ) (z : ℕ → ℕ) (d s : ℕ) :
    mulF φ (z s) ((List.range d).map (fun t => z (s+1+t))) = ∏ t ∈ Finset.range d, φ (z (s+t)) (z (s+t+1)) := by
  induction d generalizing s with
  | zero => simp [mulF]
  | succ d ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, mulF, Finset.prod_range_succ', mul_comm]
    have : (List.range d).map ((fun t => z (s+1+t)) ∘ Nat.succ) = (List.range d).map (fun t => z (s+1+1+t)) := by
      refine List.map_congr_left fun t _ => ?_
      simp only [Function.comp, Nat.succ_eq_add_one]; congr 1; omega
    rw [this, add_zero, ih (s+1)]
    congr 1
    refine Finset.prod_congr rfl fun t _ => ?_
    congr 2 <;> omega

lemma pos_succ (ω : ℕ → Bool) (n : ℕ) : position ω (n+1) = position ω n + if ω n = true then 1 else -1 := by
  unfold position; rw [Finset.sum_range_succ]

lemma pos_zero (ω : ℕ → Bool) : position ω 0 = 0 := by simp [position]

lemma pos_congr (ω ω' : ℕ → Bool) (n : ℕ) (h : ∀ i < n, ω i = ω' i) : position ω n = position ω' n := by
  unfold position; exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.1 hi)]

def flipB (ω : ℕ → Bool) : ℕ → Bool := fun i => !(ω i)

lemma pos_flip (ω : ℕ → Bool) (n : ℕ) : position (flipB ω) n = - position ω n := by
  induction n with
  | zero => simp [pos_zero]
  | succ n ih => rw [pos_succ, pos_succ, ih]; unfold flipB; cases ω n <;> simp <;> ring

/-- visits strictly before n (time zero included) -/
def vis (ω : ℕ → Bool) (n : ℕ) (x : ℤ) : ℕ := ((Finset.range n).filter fun j => position ω j = x).card
def ups (ω : ℕ → Bool) (n : ℕ) (x : ℤ) : ℕ := ((Finset.range n).filter fun j => position ω j = x ∧ ω j = true).card
def dns (ω : ℕ → Bool) (n : ℕ) (x : ℤ) : ℕ := ((Finset.range n).filter fun j => position ω j = x ∧ ω j = false).card
def upS (ω : ℕ → Bool) (n : ℕ) (x : ℤ) : Finset ℕ :=
  ((Finset.range n).filter fun j => position ω j = x ∧ ω j = true).image fun j => vis ω j x

lemma vis_succ (ω : ℕ → Bool) (n : ℕ) (x : ℤ) : vis ω (n+1) x = vis ω n x + if position ω n = x then 1 else 0 := by
  unfold vis; rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

lemma ups_succ (ω : ℕ → Bool) (n : ℕ) (x : ℤ) : ups ω (n+1) x = ups ω n x + if position ω n = x ∧ ω n = true then 1 else 0 := by
  unfold ups; rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

lemma dns_succ (ω : ℕ → Bool) (n : ℕ) (x : ℤ) : dns ω (n+1) x = dns ω n x + if position ω n = x ∧ ω n = false then 1 else 0 := by
  unfold dns; rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

lemma vis_eq (ω : ℕ → Bool) (n : ℕ) (x : ℤ) : vis ω n x = ups ω n x + dns ω n x := by
  induction n with
  | zero => simp [vis, ups, dns]
  | succ n ih =>
    rw [vis_succ, ups_succ, dns_succ, ih]
    by_cases h : position ω n = x <;> cases ω n <;> simp [h] <;> omega

lemma cross (ω : ℕ → Bool) (n : ℕ) (x : ℤ) :
    (ups ω n x : ℤ) + (if x < 0 then 1 else 0) = dns ω n (x+1) + if x < position ω n then 1 else 0 := by
  induction n with
  | zero => simp [ups, dns, pos_zero]
  | succ n ih =>
    rw [ups_succ, dns_succ, pos_succ]
    push_cast
    cases hw : ω n <;> simp only [hw] at ih ⊢ <;> simp at ih ⊢ <;> split_ifs at ih ⊢ <;> omega

lemma dns_flip (ω : ℕ → Bool) (n : ℕ) (x : ℤ) : dns ω n x = ups (flipB ω) n (-x) := by
  unfold dns ups; congr 1; ext j
  simp only [Finset.mem_filter, pos_flip, flipB, neg_inj]; simp

lemma vis_flip (ω : ℕ → Bool) (n : ℕ) (x : ℤ) : vis (flipB ω) n x = vis ω n (-x) := by
  unfold vis; congr 1; ext j
  simp only [Finset.mem_filter, pos_flip, neg_eq_iff_eq_neg]

lemma vis_mono (ω : ℕ → Bool) (x : ℤ) : Monotone (fun n => vis ω n x) :=
  monotone_nat_of_le_succ fun n => by rw [vis_succ]; omega

lemma vis_lt (ω : ℕ → Bool) (x : ℤ) (i j : ℕ) (h : i < j) (hi : position ω i = x) : vis ω i x < vis ω j x := by
  have := vis_mono ω x (Nat.succ_le_of_lt h)
  simp only [Nat.succ_eq_add_one, vis_succ, hi, if_true] at this; omega

lemma upS_card (ω : ℕ → Bool) (n : ℕ) (x : ℤ) : (upS ω n x).card = ups ω n x := by
  unfold upS ups
  refine Finset.card_image_of_injOn ?_
  intro i hi j hj h
  simp only [Finset.coe_filter, Set.mem_setOf_eq] at hi hj
  simp only at h
  rcases lt_trichotomy i j with h1 | h1 | h1
  · have := vis_lt ω x i j h1 hi.2.1; omega
  · exact h1
  · have := vis_lt ω x j i h1 hj.2.1; omega

lemma mem_upS (ω : ℕ → Bool) (n j : ℕ) (hj : j < n) : vis ω j (position ω j) ∈ upS ω n (position ω j) ↔ ω j = true := by
  unfold upS
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨i, ⟨hi, h1, h2⟩, h⟩
    rcases lt_trichotomy i j with h3 | h3 | h3
    · have := vis_lt ω _ i j h3 h1; omega
    · rw [← h3]; exact h2
    · have := vis_lt ω _ j i h3 rfl; omega
  · intro h; exact ⟨j, ⟨hj, rfl, h⟩, rfl⟩

/-- the last departure from x ≥ 1 is downward if we end at 0 -/
lemma upS_sub (ω : ℕ → Bool) (n : ℕ) (x : ℤ) (hx : 1 ≤ x) (hn : position ω n ≤ 0) :
    upS ω n x ⊆ Finset.range (vis ω n x - 1) := by
  intro v hv
  unfold upS at hv
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hv ⊢
  obtain ⟨j, ⟨hj, h1, h2⟩, rfl⟩ := hv
  -- there is a later visit to x
  have : ∃ k, j < k ∧ k < n ∧ position ω k = x := by
    by_contra hcon
    push Not at hcon
    have : ∀ k, j < k → k ≤ n → x < position ω k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => intro _; rw [pos_succ, h1, h2]; simp
      | succ k hk ih =>
        intro hkn
        have a := ih (by omega)
        have b : position ω (k+1) ≥ x := by rw [pos_succ]; split_ifs <;> omega
        rcases Nat.lt_or_ge (k+1) n with c | c
        · have := hcon (k+1) (by omega) c; omega
        · have : k + 1 = n := by omega
          rw [this] at b; omega
    have := this n hj le_rfl
    omega
  obtain ⟨k, hk1, hk2, hk3⟩ := this
  have a := vis_lt ω x j k hk1 h1
  have b := vis_lt ω x k n hk2 hk3
  omega

lemma vis_congr (ω ω' : ℕ → Bool) (n : ℕ) (x : ℤ) (h : ∀ i < n, ω i = ω' i) : vis ω n x = vis ω' n x := by
  unfold vis; congr 1
  refine Finset.filter_congr fun j hj => ?_
  rw [pos_congr ω ω' j (fun i hi => h i (hi.trans (Finset.mem_range.1 hj)))]

/-- stacks determine the path -/
lemma stacks_inj (ω ω' : ℕ → Bool) (n n' : ℕ)
    (hU : ∀ x : ℤ, 0 ≤ x → upS ω n x = upS ω' n' x)
    (hD : ∀ x : ℤ, 0 < x → upS (flipB ω) n x = upS (flipB ω') n' x) :
    ∀ m, m ≤ n → m ≤ n' → ∀ i < m, ω i = ω' i := by
  intro m
  induction m with
  | zero => intro _ _ i hi; omega
  | succ m ih =>
    intro h1 h2
    have ih' := ih (by omega) (by omega)
    have hp := pos_congr ω ω' m ih'
    have key : ω m = ω' m := by
      rcases le_or_gt 0 (position ω m) with h | h
      · have a := mem_upS ω n m (by omega)
        have b := mem_upS ω' n' m (by omega)
        rw [← hp, ← hU _ h, ← vis_congr ω ω' m _ ih', a] at b
        exact Bool.eq_iff_iff.2 b
      · have ih2 : ∀ i < m, flipB ω i = flipB ω' i := fun i hi => by unfold flipB; rw [ih' i hi]
        have a := mem_upS (flipB ω) n m (by omega)
        have b := mem_upS (flipB ω') n' m (by omega)
        rw [← pos_congr _ _ m ih2, ← hD _ (by rw [pos_flip]; omega), ← vis_congr _ _ m _ ih2, a] at b
        have := Bool.eq_iff_iff.2 b
        unfold flipB at this
        simpa using this
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · exact ih' i h
    · rw [h]; exact key

lemma localTime_eq_vis (ω : ℕ → Bool) (n : ℕ) (x : ℤ) :
    localTime ω n x + (if x = 0 then 1 else 0) = vis ω n x + if position ω n = x then 1 else 0 := by
  rw [← vis_succ]
  unfold localTime vis
  have : Finset.range (n+1) = insert 0 (Finset.Icc 1 n) := by ext j; simp; omega
  rw [this, Finset.filter_insert]
  by_cases h : x = 0
  · rw [if_pos h, if_pos (by rw [pos_zero, h]), Finset.card_insert_of_notMem (by simp)]
  · rw [if_neg h, if_neg (by rw [pos_zero]; exact fun h' => h h'.symm)]; rfl

instance fair_prob : MeasureTheory.IsProbabilityMeasure fairBits := by unfold fairBits; infer_instance

lemma fair_pt (b : Bool) : (PMF.uniformOfFintype Bool).toMeasure {b} = 1/2 := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b)]; simp

/-- a prescribed prefix of length n has probability 2^-n -/
lemma fair_cyl (n : ℕ) (w : ℕ → Bool) : fairBits {ω | ∀ i < n, ω i = w i} = (1/2)^n := by
  have : {ω : ℕ → Bool | ∀ i < n, ω i = w i} = (↑(Finset.range n) : Set ℕ).pi (fun i => {w i}) := by
    ext ω; simp [Set.pi]
  rw [this]
  unfold fairBits
  rw [MeasureTheory.Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton _)]
  simp only [fair_pt, Finset.prod_const, Finset.card_range]

lemma fair_agree (n : ℕ) (A : Set (ℕ → Bool)) (h : ∀ ω ∈ A, ∀ ω' ∈ A, ∀ i < n, ω i = ω' i) :
    fairBits A ≤ (1/2)^n := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
  · simp
  · rw [← fair_cyl n w]
    exact MeasureTheory.measure_mono fun ω hω => h ω hω w hw

lemma fairR_agree (n : ℕ) (A : Set (ℕ → Bool)) (h : ∀ ω ∈ A, ∀ ω' ∈ A, ∀ i < n, ω i = ω' i) :
    fairBits.real A ≤ (1/2:ℝ)^n := by
  have := ENNReal.toReal_mono (by finiteness) (fair_agree n A h)
  simpa [MeasureTheory.measureReal_def] using this

/-- n is the K-th return to zero -/
def isTau (K : ℕ) (ω : ℕ → Bool) (n : ℕ) : Prop := position ω n = 0 ∧ localTime ω n 0 = K

lemma tau_vis {K n : ℕ} {ω : ℕ → Bool} (h : isTau K ω n) (x : ℤ) : localTime ω n x = vis ω n x := by
  have := localTime_eq_vis ω n x
  rw [h.1] at this
  by_cases hx : x = 0
  · simp [hx] at this ⊢; exact this
  · have h' : ¬ (0 = x) := fun h' => hx h'.symm
    simpa [hx, h'] using this

lemma tau_flip {K n : ℕ} {ω : ℕ → Bool} (h : isTau K ω n) : isTau K (flipB ω) n := by
  have h0 : position (flipB ω) n = 0 := by rw [pos_flip, h.1]; rfl
  refine ⟨h0, ?_⟩
  have a := localTime_eq_vis (flipB ω) n 0
  have b := localTime_eq_vis ω n 0
  rw [vis_flip, h0] at a; rw [h.1] at b
  simp at a b
  rw [a, ← b]; exact h.2

lemma lt_mono (ω : ℕ → Bool) (x : ℤ) (m n : ℕ) (h : m < n) (hn : position ω n = x) : localTime ω m x < localTime ω n x := by
  unfold localTime
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨n, by simp [hn]; omega, by simp; omega⟩
  · intro j; simp only [Finset.mem_filter, Finset.mem_Icc]; rintro ⟨⟨a, b⟩, c⟩; exact ⟨⟨a, by omega⟩, c⟩

lemma lt_congr (ω ω' : ℕ → Bool) (n : ℕ) (x : ℤ) (h : ∀ i < n, ω i = ω' i) : localTime ω n x = localTime ω' n x := by
  unfold localTime; congr 1
  refine Finset.filter_congr fun j hj => ?_
  rw [pos_congr ω ω' j (fun i hi => h i (lt_of_lt_of_le hi (Finset.mem_Icc.1 hj).2))]

/-- positive side stack sequence -/
def cc (ω : ℕ → Bool) (n : ℕ) (t : ℕ) : Finset ℕ := upS ω n (t:ℤ)
def zz (ω : ℕ → Bool) (n : ℕ) (t : ℕ) : ℕ := ups ω n (t:ℤ)

lemma cc_card (ω : ℕ → Bool) (n t : ℕ) : (cc ω n t).card = zz ω n t := upS_card _ _ _

lemma zz_vis {ω : ℕ → Bool} {n : ℕ} (h : position ω n = 0) (t : ℕ) : vis ω n ((t:ℤ)+1) = zz ω n t + zz ω n (t+1) := by
  rw [vis_eq]
  have := cross ω n t
  rw [h] at this
  have h1 : ¬ ((t:ℤ) < 0) := by omega
  simp only [h1, if_false, add_zero] at this
  unfold zz
  push_cast
  omega

lemma cc_sub {ω : ℕ → Bool} {n : ℕ} (h : position ω n = 0) (t : ℕ) :
    cc ω n (t+1) ⊆ Finset.range ((cc ω n t).card + (cc ω n (t+1)).card - 1) := by
  rw [cc_card, cc_card, ← zz_vis h]
  exact upS_sub ω n _ (by push_cast; omega) h.le

lemma zz_zero {K n : ℕ} {ω : ℕ → Bool} (h : isTau K ω n) : zz ω n 0 + zz (flipB ω) n 0 = K := by
  have a := vis_eq ω n 0
  have b := tau_vis h 0
  rw [h.2] at b
  rw [← b, dns_flip] at a
  unfold zz; simpa using a.symm

lemma cc_zero {K n : ℕ} {ω : ℕ → Bool} (h : isTau K ω n) : cc ω n 0 ⊆ Finset.range K := by
  intro v hv
  unfold cc upS at hv
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hv ⊢
  obtain ⟨j, ⟨hj, h1, h2⟩, rfl⟩ := hv
  have := vis_lt ω _ j n hj h1
  rw [← tau_vis h] at this
  simpa [h.2] using this

lemma pos_abs (ω : ℕ → Bool) (n : ℕ) : |position ω n| ≤ n := by
  induction n with
  | zero => simp [pos_zero]
  | succ n ih => rw [pos_succ]; push_cast; rw [abs_le] at *; split_ifs <;> constructor <;> omega

lemma vis_total (ω : ℕ → Bool) (n L : ℕ) (hL : n ≤ L) :
    n = vis ω n 0 + ∑ t ∈ Finset.range L, vis ω n ((t:ℤ)+1) + ∑ t ∈ Finset.range L, vis (flipB ω) n ((t:ℤ)+1) := by
  induction n with
  | zero => simp [vis]
  | succ n ih =>
    have ih' := ih (by omega)
    simp only [vis_succ, Finset.sum_add_distrib]
    have hp := abs_le.1 (pos_abs ω n)
    have : (if position ω n = 0 then 1 else 0) + ∑ t ∈ Finset.range L, (if position ω n = (t:ℤ)+1 then 1 else 0)
      + ∑ t ∈ Finset.range L, (if position (flipB ω) n = (t:ℤ)+1 then 1 else 0) = 1 := by
      rw [pos_flip]
      rcases lt_trichotomy (position ω n) 0 with h | h | h
      · obtain ⟨k, hk⟩ : ∃ k : ℕ, position ω n = -((k:ℤ)+1) := ⟨(-position ω n - 1).toNat, by omega⟩
        rw [hk]
        have e1 : ∀ t : ℕ, ¬ (-((k:ℤ)+1) = (t:ℤ)+1) := fun t => by omega
        have e2 : ∀ t : ℕ, (- -((k:ℤ)+1) = (t:ℤ)+1) ↔ k = t := fun t => by omega
        have e3 : ¬ (-((k:ℤ)+1) = 0) := by omega
        simp only [e1, e2, e3, if_false, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_range]
        rw [if_pos (by omega)]
        all_goals norm_num
      · have e1 : ∀ t : ℕ, ¬ ((0:ℤ) = (t:ℤ)+1) := fun t => by omega
        simp only [h, neg_zero, e1, if_false, if_true, Finset.sum_const_zero]
        all_goals norm_num
      · obtain ⟨k, hk⟩ : ∃ k : ℕ, position ω n = ((k:ℤ)+1) := ⟨(position ω n - 1).toNat, by omega⟩
        rw [hk]
        have e1 : ∀ t : ℕ, ¬ (-((k:ℤ)+1) = (t:ℤ)+1) := fun t => by omega
        have e2 : ∀ t : ℕ, (((k:ℤ)+1) = (t:ℤ)+1) ↔ k = t := fun t => by omega
        have e3 : ¬ (((k:ℤ)+1) = 0) := by omega
        simp only [e1, e2, e3, if_false, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_range]
        rw [if_pos (by omega)]
        all_goals norm_num
    omega

/-- list of positive-side sizes z_1..z_L -/
def zl (L : ℕ) (ω : ℕ → Bool) (n : ℕ) : List ℕ := (List.range L).map (fun t => zz ω n (0+1+t))
def cl (L : ℕ) (ω : ℕ → Bool) (n : ℕ) : List (Finset ℕ) := (List.range L).map (fun t => cc ω n (0+1+t))

lemma cl_card (L : ℕ) (ω : ℕ → Bool) (n : ℕ) : (cl L ω n).map Finset.card = zl L ω n := by
  unfold cl zl; rw [List.map_map]
  exact List.map_congr_left fun t _ => cc_card _ _ _

lemma zz_le (ω : ℕ → Bool) (n t : ℕ) : zz ω n t ≤ n := by
  unfold zz ups; exact (Finset.card_filter_le _ _).trans (by simp)

lemma cl_mem {ω : ℕ → Bool} {n L : ℕ} (h : position ω n = 0) (hL : n ≤ L) : cl L ω n ∈ codes (L+1) L (zz ω n 0) := by
  have := mem_codes (L+1) (cc ω n) (fun t => by rw [cc_card]; have := zz_le ω n t; omega) (cc_sub h) L 0
  rw [cc_card] at this; exact this

lemma cl_len {ω : ℕ → Bool} {n L : ℕ} (h : position ω n = 0) :
    clen (zz ω n 0) (cl L ω n) = ∑ t ∈ Finset.range L, vis ω n ((t:ℤ)+1) := by
  have := clen_range (cc ω n) L 0
  rw [cc_card] at this
  unfold cl; rw [this]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [zz_vis h, cc_card, cc_card, zero_add]

lemma upS_far (ω : ℕ → Bool) (n : ℕ) (x : ℤ) (h : (n:ℤ) ≤ x) : upS ω n x = ∅ := by
  unfold upS
  rw [Finset.image_eq_empty, Finset.filter_eq_empty_iff]
  intro j hj
  rw [Finset.mem_range] at hj
  have := abs_le.1 (pos_abs ω j)
  rintro ⟨h1, -⟩; omega

lemma cl_inj {ω ω' : ℕ → Bool} {n n' L : ℕ} (hn : n ≤ L) (hn' : n' ≤ L) (h : cl L ω n = cl L ω' n') (x : ℤ) (hx : 0 < x) :
    upS ω n x = upS ω' n' x := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, x = (k:ℤ)+1 := ⟨(x-1).toNat, by omega⟩
  rcases lt_or_ge k L with hk | hk
  · have := congrArg (fun l => l[k]?) h
    simp only [cl, List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.some.injEq] at this
    unfold cc at this
    have e : ((0+1+k : ℕ) : ℤ) = (k:ℤ)+1 := by push_cast; ring
    rw [e] at this; exact this
  · rw [upS_far _ _ _ (by omega), upS_far _ _ _ (by omega)]

/-- Ray-Knight upper bound: nonneg product functional -/
lemma rayknight (K L : ℕ) (E : Set (ℕ → Bool)) (G : ℕ → List ℕ → ℝ) (G' : ℕ → List ℕ → ℝ)
    (hG : ∀ i l, 0 ≤ G i l) (hG' : ∀ i l, 0 ≤ G' i l) (c : ℝ) (hc : 0 ≤ c)
    (hE : ∀ ω ∈ E, ∃ n ≤ L, isTau K ω n ∧ 1 ≤ G (zz ω n 0) (zl L ω n) * G' (zz (flipB ω) n 0) (zl L (flipB ω) n))
    (hb : ∀ i ≤ K, EE (L+1) L i G * EE (L+1) L (K-i) G' ≤ c) :
    fairBits.real E ≤ c := by
  classical
  let A : Finset ℕ → List (Finset ℕ) → List (Finset ℕ) → Set (ℕ → Bool) := fun U l l' =>
    {ω | ∃ n ≤ L, isTau K ω n ∧ cc ω n 0 = U ∧ cl L ω n = l ∧ cl L (flipB ω) n = l' ∧ 1 ≤ G (zz ω n 0) (zl L ω n) * G' (zz (flipB ω) n 0) (zl L (flipB ω) n)}
  have hA : ∀ U ∈ (Finset.range K).powerset, ∀ l l', fairBits.real (A U l l') ≤
      (1/2:ℝ)^K * (((1/2:ℝ)^(clen U.card l) * G U.card (l.map Finset.card)) * ((1/2:ℝ)^(clen (K-U.card) l') * G' (K-U.card) (l'.map Finset.card))) := by
    intro U hU l l'
    rcases (A U l l').eq_empty_or_nonempty with h | ⟨w, m, hm, h1, h2, h3, h4, h5⟩
    · rw [h]; simp only [MeasureTheory.measureReal_empty]
      have := hG U.card (l.map Finset.card)
      have := hG' (K-U.card) (l'.map Finset.card)
      positivity
    have hz : zz w m 0 = U.card := by rw [← h2, cc_card]
    have hz' : zz (flipB w) m 0 = K - U.card := by have := zz_zero h1; omega
    have hlen : m = K + clen U.card l + clen (K-U.card) l' := by
      have a := vis_total w m L hm
      rw [← cl_len h1.1, ← cl_len (tau_flip h1).1, h3, h4, hz, hz', ← tau_vis h1, h1.2] at a
      exact a
    have hag : fairBits.real (A U l l') ≤ (1/2:ℝ)^m := by
      apply fairR_agree
      have : ∀ ω ∈ A U l l', ∀ i < m, ω i = w i := by
        rintro ω ⟨n, hn, k1, k2, k3, k4, k5⟩
        have hst := stacks_inj ω w n m (fun x hx => by
            rcases hx.eq_or_lt with rfl | hx
            · have := k2.trans h2.symm; unfold cc at this; simpa using this
            · exact cl_inj hn hm (k3.trans h3.symm) x hx)
          (fun x hx => cl_inj hn hm (k4.trans h4.symm) x hx)
        rcases lt_trichotomy n m with h | h | h
        · exfalso
          have a := hst n le_rfl h.le
          have b := lt_congr ω w n 0 a
          have c := lt_mono w 0 n m h h1.1
          rw [← b, k1.2, h1.2] at c; omega
        · exact hst m h.ge le_rfl
        · exfalso
          have a := hst m h.le le_rfl
          have b := lt_congr ω w m 0 a
          have c := lt_mono ω 0 m n h k1.1
          rw [b, k1.2, h1.2] at c; omega
      intro ω hω ω' hω' i hi
      rw [this ω hω i hi, this ω' hω' i hi]
    refine hag.trans ?_
    rw [← cl_card, ← cl_card, h3, h4, hz, hz'] at h5
    have e : (1/2:ℝ)^m = (1/2:ℝ)^K * ((1/2:ℝ)^(clen U.card l) * (1/2:ℝ)^(clen (K-U.card) l')) := by
      rw [← pow_add, ← pow_add, ← add_assoc]; congr 1
    rw [e]
    calc _ ≤ ((1/2:ℝ)^K * ((1/2:ℝ)^(clen U.card l) * (1/2:ℝ)^(clen (K-U.card) l'))) * (G U.card (l.map Finset.card) * G' (K-U.card) (l'.map Finset.card)) :=
          le_mul_of_one_le_right (by positivity) h5
      _ = _ := by ring
  have hcover : E ⊆ ⋃ U ∈ (Finset.range K).powerset, ⋃ l ∈ codes (L+1) L U.card, ⋃ l' ∈ codes (L+1) L (K-U.card), A U l l' := by
    intro ω hω
    obtain ⟨n, hn, h1, h2⟩ := hE ω hω
    simp only [Set.mem_iUnion]
    refine ⟨cc ω n 0, Finset.mem_powerset.2 (cc_zero h1), cl L ω n, ?_, cl L (flipB ω) n, ?_, n, hn, h1, rfl, rfl, rfl, h2⟩
    · rw [cc_card]; exact cl_mem h1.1 hn
    · rw [cc_card]
      have := zz_zero h1
      rw [show K - zz ω n 0 = zz (flipB ω) n 0 by omega]
      exact cl_mem (tau_flip h1).1 hn
  calc fairBits.real E ≤ _ := MeasureTheory.measureReal_mono hcover (MeasureTheory.measure_ne_top _ _)
    _ ≤ ∑ U ∈ (Finset.range K).powerset, ∑ l ∈ codes (L+1) L U.card, ∑ l' ∈ codes (L+1) L (K-U.card), fairBits.real (A U l l') := by
        refine (MeasureTheory.measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun U _ => ?_)
        refine (MeasureTheory.measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
        exact MeasureTheory.measureReal_biUnion_finset_le _ _
    _ ≤ ∑ U ∈ (Finset.range K).powerset, (1/2:ℝ)^K * c := by
        refine Finset.sum_le_sum fun U hU => ?_
        have hUc : U.card ≤ K := by simpa using Finset.card_le_card (Finset.mem_powerset.1 hU)
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (hb U.card hUc) (by positivity))
        unfold EE
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun l _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun l' _ => hA U hU l l'
    _ = c := by
        rw [Finset.sum_const, Finset.card_powerset, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
        push_cast
        rw [← mul_pow]; norm_num

/-- total of ψ along both sides -/
noncomputable def tot (L : ℕ) (ψ : ℕ → ℕ → ℝ) (ω : ℕ → Bool) (n : ℕ) : ℝ :=
  ∑ t ∈ Finset.range L, ψ (zz ω n t) (zz ω n (t+1)) + ∑ t ∈ Finset.range L, ψ (zz (flipB ω) n t) (zz (flipB ω) n (t+1))

lemma mulF_exp (L : ℕ) (ψ : ℕ → ℕ → ℝ) (ω : ℕ → Bool) (n : ℕ) :
    mulF (fun i j => Real.exp (ψ i j)) (zz ω n 0) (zl L ω n) = Real.exp (∑ t ∈ Finset.range L, ψ (zz ω n t) (zz ω n (t+1))) := by
  have := mulF_range (fun i j => Real.exp (ψ i j)) (zz ω n) L 0
  unfold zl; rw [this, Real.exp_sum]
  simp only [zero_add]

lemma rk_add (K L : ℕ) (ψ : ℕ → ℕ → ℝ) (a M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ i, EE (L+1) L i (mulF (fun i j => Real.exp (ψ i j))) ≤ M) :
    fairBits.real {ω | ∃ n ≤ L, isTau K ω n ∧ a ≤ tot L ψ ω n} ≤ Real.exp (-a) * M^2 := by
  have hpos := mulF_nonneg (fun i j => Real.exp (ψ i j)) (fun i j => (Real.exp_pos _).le)
  refine rayknight K L _ (fun i l => Real.exp (-a) * mulF (fun i j => Real.exp (ψ i j)) i l) (mulF (fun i j => Real.exp (ψ i j)))
    (fun i l => mul_nonneg (Real.exp_pos _).le (hpos i l)) hpos _ (by positivity) ?_ ?_
  · rintro ω ⟨n, hn, h1, h2⟩
    refine ⟨n, hn, h1, ?_⟩
    rw [mulF_exp, mulF_exp, ← Real.exp_add, ← Real.exp_add]
    apply Real.one_le_exp
    unfold tot at h2; linarith
  · intro i _
    rw [EE_smul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [sq]
    refine mul_le_mul (hM _) (hM _) ?_ hM0
    exact Finset.sum_nonneg fun l _ => mul_nonneg (by positivity) (hpos _ _)

lemma ev_one (K L s : ℕ) (hs : 1 ≤ s) (u : ℝ) :
    fairBits.real {ω | ∃ n ≤ L, isTau K ω n ∧ u ≤ tot L (fun i _ => hh s i) ω n} ≤ 2 * Real.exp (-(u/8)) := by
  have h := rk_add K L (fun i _ => hh s i / 8) (u/8) (5/4) (by norm_num) (fun i => by
    have := EE_mulF (L+1) (fun i _ => Real.exp (hh s i / 8)) (fun i j => (Real.exp_pos _).le) (fun i => 1 + Phi s i / 4) 1 zero_le_one
      (fun i => by linarith [Phi_nonneg s i]) (fun i T => super_one s i hs T) L i
    linarith [Phi_le_one s i])
  refine (le_trans (MeasureTheory.measureReal_mono ?_ (MeasureTheory.measure_ne_top _ _)) h).trans ?_
  · rintro ω ⟨n, hn, h1, h2⟩
    refine ⟨n, hn, h1, ?_⟩
    have : tot L (fun i _ => hh s i / 8) ω n = tot L (fun i _ => hh s i) ω n / 8 := by
      unfold tot; rw [← Finset.sum_div, ← Finset.sum_div]; ring
    rw [this]; linarith
  · nlinarith [Real.exp_pos (-(u/8))]

lemma ev_two (K L r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) (lam d u : ℝ) (hl : 0 ≤ lam) (hd : lam * d ≤ 1/100)
    (hrs : ∀ j, |Phi r j - Phi s j| ≤ d) :
    fairBits.real {ω | ∃ n ≤ L, isTau K ω n ∧ u ≤ 9/10 * tot L (fun i _ => hh r i) ω n - 11/10 * tot L (fun i _ => hh s i) ω n}
      ≤ 2 * Real.exp (-(lam*u)) := by
  have hb : ∀ j, |lam * (Phi r j - Phi s j)| ≤ 1/100 := fun j => by
    rw [abs_mul, abs_of_nonneg hl]; exact (mul_le_mul_of_nonneg_left (hrs j) hl).trans hd
  have h := rk_add K L (fun i _ => lam * (hh r i - hh s i) - lam/10 * (hh r i + hh s i)) (lam*u) (11/10) (by norm_num) (fun i => by
    have := EE_mulF (L+1) (fun i _ => Real.exp (lam * (hh r i - hh s i) - lam/10 * (hh r i + hh s i))) (fun i j => (Real.exp_pos _).le)
      (fun i => 1 + lam * (Phi r i - Phi s i)) (99/100) (by norm_num)
      (fun i => by linarith [(abs_le.1 (hb i)).1]) (fun i T => super_two r s i hr hs lam d hl hd hrs T) L i
    linarith [(abs_le.1 (hb i)).2])
  refine (le_trans (MeasureTheory.measureReal_mono ?_ (MeasureTheory.measure_ne_top _ _)) h).trans ?_
  · rintro ω ⟨n, hn, h1, h2⟩
    refine ⟨n, hn, h1, ?_⟩
    have : tot L (fun i _ => lam * (hh r i - hh s i) - lam/10 * (hh r i + hh s i)) ω n
        = lam * (9/10 * tot L (fun i _ => hh r i) ω n - 11/10 * tot L (fun i _ => hh s i) ω n) := by
      unfold tot
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]; ring
    rw [this]; exact mul_le_mul_of_nonneg_left h2 hl
  · nlinarith [Real.exp_pos (-(lam*u))]

lemma super_three (C : ℝ) (hC : 0 < C) (hpt : ∀ r i : ℕ, 1 ≤ r → i ≤ r → QQ i (r-i) ≤ C * hh ((r+1)/2) i)
    (r i : ℕ) (hr : 1 ≤ r) (θ : ℝ) (hθ : 0 ≤ θ) (T : Finset ℕ) :
    ∑ j ∈ T, QQ i j * (Real.exp (θ * (if i + j = r then 1 else 0) - (Real.exp θ - 1) * (C * hh ((r+1)/2) i)) * 1) ≤ 1 := by
  set w := (Real.exp θ - 1) * (C * hh ((r+1)/2) i) with hw
  have he : 0 ≤ Real.exp θ - 1 := by linarith [Real.one_le_exp hθ]
  have hh0 := hh_nonneg ((r+1)/2) i (by omega)
  have h1 : ∀ j, QQ i j * (Real.exp (θ * (if i + j = r then 1 else 0) - w) * 1) =
      Real.exp (-w) * (QQ i j + (Real.exp θ - 1) * (if i + j = r then QQ i j else 0)) := by
    intro j
    rw [sub_eq_add_neg, Real.exp_add]
    split_ifs <;> simp <;> ring
  rw [Finset.sum_congr rfl fun j _ => h1 j, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h2 : ∑ j ∈ T, QQ i j ≤ 1 := sum_le_hasSum T (fun j _ => QQ_nonneg i j) (QQ_hasSum i)
  have h3 : ∑ j ∈ T, (if i + j = r then QQ i j else 0) ≤ C * hh ((r+1)/2) i := by
    rcases le_or_gt i r with h | h
    · refine le_trans ?_ (hpt r i hr h)
      have : ∀ j, (if i + j = r then QQ i j else 0) = if r - i = j then QQ i j else 0 := fun j => by
        by_cases h' : i + j = r
        · rw [if_pos h', if_pos (by omega)]
        · rw [if_neg h', if_neg (by omega)]
      rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_ite_eq]
      split_ifs
      · exact le_rfl
      · exact QQ_nonneg _ _
    · rw [Finset.sum_eq_zero fun j _ => if_neg (by omega)]; positivity
  have h4 := mul_le_mul_of_nonneg_left h3 he
  have h5 := Real.add_one_le_exp w
  calc _ ≤ Real.exp (-w) * Real.exp w := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

lemma ev_three (C : ℝ) (hC : 0 < C) (hpt : ∀ r i : ℕ, 1 ≤ r → i ≤ r → QQ i (r-i) ≤ C * hh ((r+1)/2) i)
    (K L r : ℕ) (hr : 1 ≤ r) (θ k v : ℝ) (hθ : 0 ≤ θ) :
    fairBits.real {ω | ∃ n ≤ L, isTau K ω n ∧ k ≤ tot L (fun i j => if i + j = r then 1 else 0) ω n ∧
      tot L (fun i _ => hh ((r+1)/2) i) ω n ≤ v} ≤ Real.exp (-(θ * k - Real.exp θ * (C * v))) := by
  have h := rk_add K L (fun i j => θ * (if i + j = r then 1 else 0) - (Real.exp θ - 1) * (C * hh ((r+1)/2) i))
    (θ * k - (Real.exp θ - 1) * (C * v)) 1 (by norm_num) (fun i => by
      have := EE_mulF (L+1) (fun i j => Real.exp (θ * (if i + j = r then 1 else 0) - (Real.exp θ - 1) * (C * hh ((r+1)/2) i)))
        (fun i j => (Real.exp_pos _).le) (fun i => 1) 1 (by norm_num) (fun i => le_rfl)
        (fun i T => super_three C hC hpt r i hr θ hθ T) L i
      rwa [one_mul] at this)
  have he : 0 ≤ Real.exp θ - 1 := by linarith [Real.one_le_exp hθ]
  by_cases hv : 0 ≤ v
  · refine (le_trans (MeasureTheory.measureReal_mono ?_ (MeasureTheory.measure_ne_top _ _)) h).trans ?_
    · rintro ω ⟨n, hn, h1, h2, h3⟩
      refine ⟨n, hn, h1, ?_⟩
      have : tot L (fun i j => θ * (if i + j = r then 1 else 0) - (Real.exp θ - 1) * (C * hh ((r+1)/2) i)) ω n
          = θ * tot L (fun i j => if i + j = r then 1 else 0) ω n - (Real.exp θ - 1) * (C * tot L (fun i _ => hh ((r+1)/2) i) ω n) := by
        unfold tot
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
      rw [this]
      have a := mul_le_mul_of_nonneg_left h2 hθ
      have b := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hC.le) he
      linarith
    · rw [one_pow, mul_one]
      apply Real.exp_le_exp.2
      have : 0 ≤ C * v := by positivity
      nlinarith
  · have : {ω | ∃ n ≤ L, isTau K ω n ∧ k ≤ tot L (fun i j => if i + j = r then 1 else 0) ω n ∧
      tot L (fun i _ => hh ((r+1)/2) i) ω n ≤ v} = ∅ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨n, _, _, _, h3⟩
      apply hv; refine le_trans ?_ h3
      unfold tot
      exact add_nonneg (Finset.sum_nonneg fun _ _ => hh_nonneg _ _ (by omega)) (Finset.sum_nonneg fun _ _ => hh_nonneg _ _ (by omega))
    rw [this, MeasureTheory.measureReal_empty]; positivity

/-- all z's are below J except with small probability -/
lemma ev_zero (K L J : ℕ) (hJ : 1 ≤ J) :
    fairBits.real {ω | ∃ n ≤ L, isTau K ω n ∧ ∃ t ≤ L, J ≤ zz ω n t ∨ J ≤ zz (flipB ω) n t} ≤ 2 * (K / J) := by
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  have hP : ∀ i ≤ K, Phi J i ≤ K / J := fun i hi => by
    unfold Phi; gcongr; exact (min_le_left _ _).trans hi
  have h0 : ∀ i l, 0 ≤ maxF J i l := fun i l => by unfold maxF; split_ifs <;> norm_num
  have hmx : ∀ ω n t, t ≤ L → J ≤ zz ω n t → maxF J (zz ω n 0) (zl L ω n) = 1 := by
    intro ω n t ht h
    unfold maxF; rw [if_pos]
    rcases t with _ | t
    · exact Or.inl h
    · right
      refine ⟨_, ?_, h⟩
      unfold zl; rw [List.mem_map]
      exact ⟨t, List.mem_range.2 (by omega), by congr 1; omega⟩
  have e0 : ∀ i, 0 ≤ EE (L+1) L i (maxF J) := fun i => Finset.sum_nonneg fun l _ => mul_nonneg (by positivity) (h0 _ _)
  have e1 : ∀ i, 0 ≤ EE (L+1) L i (fun _ _ => 1) := fun i => Finset.sum_nonneg fun l _ => by positivity
  have a1 := rayknight K L {ω | ∃ n ≤ L, isTau K ω n ∧ ∃ t ≤ L, J ≤ zz ω n t} (maxF J) (fun _ _ => 1) h0 (fun _ _ => zero_le_one) (K/J) (by positivity)
    (by rintro ω ⟨n, hn, h1, t, ht, h2⟩; exact ⟨n, hn, h1, by rw [hmx ω n t ht h2]; norm_num⟩)
    (fun i hi => by
      have := mul_le_mul ((EE_maxF (L+1) J hJ L i).trans (hP i hi)) (EE_one (L+1) L (K-i)) (e1 _) (by positivity)
      rwa [mul_one] at this)
  have a2 := rayknight K L {ω | ∃ n ≤ L, isTau K ω n ∧ ∃ t ≤ L, J ≤ zz (flipB ω) n t} (fun _ _ => 1) (maxF J) (fun _ _ => zero_le_one) h0 (K/J) (by positivity)
    (by rintro ω ⟨n, hn, h1, t, ht, h2⟩; exact ⟨n, hn, h1, by rw [hmx _ n t ht h2]; norm_num⟩)
    (fun i hi => by
      have := mul_le_mul (EE_one (L+1) L i) ((EE_maxF (L+1) J hJ L (K-i)).trans (hP _ (by omega))) (e0 _) (by positivity)
      rwa [one_mul] at this)
  have : {ω | ∃ n ≤ L, isTau K ω n ∧ ∃ t ≤ L, J ≤ zz ω n t ∨ J ≤ zz (flipB ω) n t} ⊆
      {ω | ∃ n ≤ L, isTau K ω n ∧ ∃ t ≤ L, J ≤ zz ω n t} ∪ {ω | ∃ n ≤ L, isTau K ω n ∧ ∃ t ≤ L, J ≤ zz (flipB ω) n t} := by
    rintro ω ⟨n, hn, h1, t, ht, h | h⟩
    · exact Or.inl ⟨n, hn, h1, t, ht, h⟩
    · exact Or.inr ⟨n, hn, h1, t, ht, h⟩
  have b := MeasureTheory.measureReal_mono (μ := fairBits) this (MeasureTheory.measure_ne_top _ _)
  have b2 := MeasureTheory.measureReal_union_le (μ := fairBits) {ω | ∃ n ≤ L, isTau K ω n ∧ ∃ t ≤ L, J ≤ zz ω n t} {ω | ∃ n ≤ L, isTau K ω n ∧ ∃ t ≤ L, J ≤ zz (flipB ω) n t}
  linarith

lemma Phi_close (r s D : ℕ) (hs : 1 ≤ s) (hsr : s ≤ r) (hD : 1 ≤ D) (h : (r - s) * D ≤ r) (j : ℕ) :
    |Phi r j - Phi s j| ≤ 1 / D := by
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have hr' : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  have hsr' : (s:ℝ) ≤ r := by exact_mod_cast hsr
  have h' : ((r:ℝ) - s) * D ≤ r := by have := h; rw [← Nat.cast_sub hsr]; exact_mod_cast this
  have hk : ((r:ℝ) - s) / r ≤ 1 / D := by rw [div_le_div_iff₀ hr' hD']; linarith
  have hk0 : 0 ≤ ((r:ℝ) - s) / r := div_nonneg (by linarith) hr'.le
  rw [abs_sub_comm]
  unfold Phi
  rcases le_total j s with h1 | h1
  · rw [min_eq_left h1, min_eq_left (h1.trans hsr)]
    have h1' : (j:ℝ) ≤ s := by exact_mod_cast h1
    have e : (j:ℝ)/s - j/r = (j/s) * ((r-s)/r) := by field_simp
    have e2 : (j:ℝ)/s ≤ 1 := by rw [div_le_one hs']; exact h1'
    have e3 : (0:ℝ) ≤ j/s := by positivity
    rw [e, abs_of_nonneg (by positivity)]
    nlinarith
  · rw [min_eq_right h1]
    rcases le_total j r with h2 | h2
    · rw [min_eq_left h2]
      have h1' : (s:ℝ) ≤ j := by exact_mod_cast h1
      have h2' : (j:ℝ) ≤ r := by exact_mod_cast h2
      have e : (s:ℝ)/s - j/r = (r-j)/r := by field_simp
      rw [e, abs_of_nonneg (div_nonneg (by linarith) hr'.le)]
      refine le_trans ?_ hk
      gcongr
    · rw [min_eq_right h2, div_self hs'.ne', div_self hr'.ne']; simp

/-- grid point below r -/
def gr (D r : ℕ) : ℕ := r / 2^(Nat.log 2 (r/D)) * 2^(Nat.log 2 (r/D))

lemma gr_spec (D r : ℕ) (hD : 1 ≤ D) (hr : 1 ≤ r) : 1 ≤ gr D r ∧ gr D r ≤ r ∧ (r - gr D r) * D ≤ r ∧
    r / 2^(Nat.log 2 (r/D)) < 2 * D ∧ Nat.log 2 (r/D) ≤ Nat.log 2 r := by
  unfold gr
  set m := Nat.log 2 (r/D)
  have hle : r / 2^m * 2^m ≤ r := Nat.div_mul_le_self _ _
  have hmod := Nat.div_add_mod r (2^m)
  have hlt := Nat.mod_lt r (Nat.pos_of_ne_zero (by positivity : (2^m) ≠ 0))
  have hlog : m ≤ Nat.log 2 r := Nat.log_mono_right (Nat.div_le_self _ _)
  have h1 : r / D < 2^(m+1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 : r < 2^(m+1) * D := (Nat.div_lt_iff_lt_mul hD).1 h1
  have h3 : r / 2^m < 2 * D := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]; rw [pow_succ] at h2; nlinarith
  rcases Nat.eq_zero_or_pos (r/D) with h | h
  · have hm : m = 0 := by simp only [m, h]; simp
    rw [hm] at h3 ⊢; simp at h3 ⊢; exact ⟨by omega, h3⟩
  · have h4 : 2^m ≤ r / D := Nat.pow_log_le_self 2 h.ne'
    have h5 : 2^m * D ≤ r := (Nat.le_div_iff_mul_le hD).1 h4
    have h6 : 2^m ≤ r := h4.trans (Nat.div_le_self _ _)
    have h7 : 1 ≤ r / 2^m := Nat.div_pos h6 (by positivity)
    have h8 : 1 ≤ 2^m := Nat.one_le_two_pow
    refine ⟨by nlinarith, hle, ?_, h3, hlog⟩
    have h9 : r - r / 2^m * 2^m ≤ 2^m := by rw [mul_comm] at hle ⊢; omega
    exact (Nat.mul_le_mul_right D h9).trans h5

lemma tot_ind (L r : ℕ) (ω : ℕ → Bool) (n : ℕ) : tot L (fun i j => if i + j = r then (1:ℝ) else 0) ω n =
    (((Finset.range L).filter fun t => zz ω n t + zz ω n (t+1) = r).card : ℝ) +
    (((Finset.range L).filter fun t => zz (flipB ω) n t + zz (flipB ω) n (t+1) = r).card : ℝ) := by
  unfold tot; rw [Finset.sum_boole, Finset.sum_boole]

lemma site_count {K n L r : ℕ} {ω : ℕ → Bool} (h : isTau K ω n) (hL : n ≤ L) :
    ((((Finset.Icc 1 n).image (position ω)).filter fun x => localTime ω n x = r).card : ℝ) ≤
      1 + tot L (fun i j => if i + j = r then (1:ℝ) else 0) ω n := by
  classical
  rw [tot_ind]
  have hsub : (((Finset.Icc 1 n).image (position ω)).filter fun x => localTime ω n x = r) ⊆
      ({0} : Finset ℤ) ∪ (((Finset.range L).filter fun t => zz ω n t + zz ω n (t+1) = r).image (fun t : ℕ => (t:ℤ)+1) ∪
       ((Finset.range L).filter fun t => zz (flipB ω) n t + zz (flipB ω) n (t+1) = r).image (fun t : ℕ => -((t:ℤ)+1))) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Icc] at hx
    obtain ⟨⟨j, hj, hjx⟩, hr⟩ := hx
    have hp := abs_le.1 (pos_abs ω j)
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    rcases lt_trichotomy x 0 with h0 | h0 | h0
    · right; right
      refine ⟨(-x-1).toNat, ⟨by omega, ?_⟩, by omega⟩
      rw [← zz_vis (tau_flip h).1, vis_flip, ← tau_vis h, ← hr]
      congr 1; omega
    · left; exact h0
    · right; left
      refine ⟨(x-1).toNat, ⟨by omega, ?_⟩, by omega⟩
      rw [← zz_vis h.1, ← tau_vis h, ← hr]
      congr 1; omega
  have h1 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  have h2 := Finset.card_image_le (s := (Finset.range L).filter fun t => zz ω n t + zz ω n (t+1) = r) (f := fun t : ℕ => (t:ℤ)+1)
  have h3 := Finset.card_image_le (s := (Finset.range L).filter fun t => zz (flipB ω) n t + zz (flipB ω) n (t+1) = r) (f := fun t : ℕ => -((t:ℤ)+1))
  rw [Finset.card_singleton] at h1
  exact_mod_cast (by omega)

lemma upper_core (C : ℝ) (hC : 0 < C) (hpt : ∀ r i : ℕ, 1 ≤ r → i ≤ r → QQ i (r-i) ≤ C * hh ((r+1)/2) i)
    (K L J D k : ℕ) (hJ : 1 ≤ J) (hD : 1 ≤ D) (hk : 1 ≤ k) (u u' v θ lam : ℝ) (hθ : 0 ≤ θ) (hl : 0 ≤ lam)
    (hlD : lam * (1/D) ≤ 1/100) (huv : 11/10 * u + u' ≤ 9/10 * v) :
    fairBits.real {ω | ∃ n ≤ L, isTau K ω n ∧ k < maxMultiplicity ω n} ≤
      2 * (K / J) + (2*D) * (Nat.log 2 (2*J) + 1) * (2 * Real.exp (-(u/8))) + (2*J) * (2 * Real.exp (-(lam*u')))
        + (2*J) * Real.exp (-(θ * k - Real.exp θ * (C * v))) := by
  classical
  let ρ : ℕ → ℕ := fun r => (r+1)/2
  let E1 : Set (ℕ → Bool) := {ω | ∃ n ≤ L, isTau K ω n ∧ ∃ t ≤ L, J ≤ zz ω n t ∨ J ≤ zz (flipB ω) n t}
  let E2 : ℕ × ℕ → Set (ℕ → Bool) := fun p => {ω | 1 ≤ p.1 * 2^p.2 ∧ ∃ n ≤ L, isTau K ω n ∧ u ≤ tot L (fun i _ => hh (p.1 * 2^p.2) i) ω n}
  let E3 : ℕ → Set (ℕ → Bool) := fun r => {ω | ∃ n ≤ L, isTau K ω n ∧ u' ≤ 9/10 * tot L (fun i _ => hh (ρ r) i) ω n - 11/10 * tot L (fun i _ => hh (gr D (ρ r)) i) ω n}
  let E4 : ℕ → Set (ℕ → Bool) := fun r => {ω | ∃ n ≤ L, isTau K ω n ∧ (k:ℝ) ≤ tot L (fun i j => if i + j = r then 1 else 0) ω n ∧
      tot L (fun i _ => hh ((r+1)/2) i) ω n ≤ v}
  let P := Finset.range (2*D) ×ˢ Finset.range (Nat.log 2 (2*J) + 1)
  let R := Finset.Icc 1 (2*J)
  have hsub : {ω | ∃ n ≤ L, isTau K ω n ∧ k < maxMultiplicity ω n} ⊆ E1 ∪ ((⋃ p ∈ P, E2 p) ∪ ((⋃ r ∈ R, E3 r) ∪ (⋃ r ∈ R, E4 r))) := by
    rintro ω ⟨n, hn, h1, h2⟩
    by_contra hcon
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hcon
    obtain ⟨c1, c2, c3, c4⟩ := hcon
    unfold maxMultiplicity at h2
    simp only [Finset.lt_sup_iff] at h2
    obtain ⟨r, hr, h3⟩ := h2
    have hr1 := (Finset.mem_Icc.1 hr).1
    have h4 := site_count (r := r) h1 hn
    have h5 : (k:ℝ) + 1 ≤ 1 + tot L (fun i j => if i + j = r then (1:ℝ) else 0) ω n := le_trans (by exact_mod_cast h3) h4
    have h6 : (k:ℝ) ≤ tot L (fun i j => if i + j = r then (1:ℝ) else 0) ω n := by linarith
    have hr2 : r ≤ 2*J := by
      by_contra hr2
      have : tot L (fun i j => if i + j = r then (1:ℝ) else 0) ω n = 0 := by
        rw [tot_ind, Finset.filter_eq_empty_iff.2, Finset.filter_eq_empty_iff.2]
        · simp
        · intro t ht h
          have ht' := Finset.mem_range.1 ht
          have a1 : ¬ J ≤ zz (flipB ω) n t := fun h => c1 ⟨n, hn, h1, t, by omega, Or.inr h⟩
          have a2 : ¬ J ≤ zz (flipB ω) n (t+1) := fun h => c1 ⟨n, hn, h1, t+1, by omega, Or.inr h⟩
          omega
        · intro t ht h
          have ht' := Finset.mem_range.1 ht
          have a1 : ¬ J ≤ zz ω n t := fun h => c1 ⟨n, hn, h1, t, by omega, Or.inl h⟩
          have a2 : ¬ J ≤ zz ω n (t+1) := fun h => c1 ⟨n, hn, h1, t+1, by omega, Or.inl h⟩
          omega
      rw [this] at h6
      have : (1:ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hrR : r ∈ R := Finset.mem_Icc.2 ⟨hr1, hr2⟩
    have hρ : 1 ≤ ρ r := by simp only [ρ]; omega
    have hgs := gr_spec D (ρ r) hD hρ
    apply c4 r hrR
    refine ⟨n, hn, h1, h6, ?_⟩
    have b3 : ¬ _ := fun h => c3 r hrR ⟨n, hn, h1, h⟩
    have b2 : ¬ u ≤ tot L (fun i _ => hh (gr D (ρ r)) i) ω n := fun h => by
      refine c2 (ρ r / 2^(Nat.log 2 (ρ r/D)), Nat.log 2 (ρ r/D)) ?_ ⟨hgs.1, n, hn, h1, h⟩
      refine Finset.mem_product.2 ⟨Finset.mem_range.2 hgs.2.2.2.1, Finset.mem_range.2 ?_⟩
      have : Nat.log 2 (ρ r) ≤ Nat.log 2 (2*J) := Nat.log_mono_right (by simp only [ρ]; omega)
      have := hgs.2.2.2.2
      simp only; omega
    push Not at b3 b2
    change tot L (fun i _ => hh (ρ r) i) ω n ≤ v
    linarith
  have b1 : fairBits.real E1 ≤ 2 * (K/J) := ev_zero K L J hJ
  have b2 : fairBits.real (⋃ p ∈ P, E2 p) ≤ (2*D) * (Nat.log 2 (2*J) + 1) * (2 * Real.exp (-(u/8))) := by
    refine (MeasureTheory.measureReal_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul P _ (2 * Real.exp (-(u/8))) fun p _ => ?_).trans ?_
    · by_cases hp : 1 ≤ p.1 * 2^p.2
      · refine le_trans (MeasureTheory.measureReal_mono ?_ (MeasureTheory.measure_ne_top _ _)) (ev_one K L _ hp u)
        rintro ω ⟨_, h⟩; exact h
      · have : E2 p = ∅ := by ext ω; simp only [E2, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]; exact fun h => hp h.1
        rw [this, MeasureTheory.measureReal_empty]; positivity
    · rw [nsmul_eq_mul, Finset.card_product, Finset.card_range, Finset.card_range]; push_cast; exact le_rfl
  have hRc : (R.card : ℝ) = 2 * J := by simp [R]
  have b3 : fairBits.real (⋃ r ∈ R, E3 r) ≤ (2*J) * (2 * Real.exp (-(lam*u'))) := by
    refine (MeasureTheory.measureReal_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul R _ (2 * Real.exp (-(lam*u'))) fun r hr => ?_).trans ?_
    · have hr1 := (Finset.mem_Icc.1 hr).1
      have hρ : 1 ≤ ρ r := by simp only [ρ]; omega
      have hgs := gr_spec D (ρ r) hD hρ
      exact ev_two K L (ρ r) (gr D (ρ r)) hρ hgs.1 lam (1/D) u' hl hlD (Phi_close _ _ D hgs.1 hgs.2.1 hD hgs.2.2.1)
    · rw [nsmul_eq_mul, hRc]
  have b4 : fairBits.real (⋃ r ∈ R, E4 r) ≤ (2*J) * Real.exp (-(θ * k - Real.exp θ * (C * v))) := by
    refine (MeasureTheory.measureReal_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul R _ (Real.exp (-(θ * k - Real.exp θ * (C * v)))) fun r hr => ?_).trans ?_
    · exact ev_three C hC hpt K L r (Finset.mem_Icc.1 hr).1 θ k v hθ
    · rw [nsmul_eq_mul, hRc]
  have := MeasureTheory.measureReal_mono (μ := fairBits) hsub (MeasureTheory.measure_ne_top _ _)
  have t1 := MeasureTheory.measureReal_union_le (μ := fairBits) E1 ((⋃ p ∈ P, E2 p) ∪ ((⋃ r ∈ R, E3 r) ∪ (⋃ r ∈ R, E4 r)))
  have t2 := MeasureTheory.measureReal_union_le (μ := fairBits) (⋃ p ∈ P, E2 p) ((⋃ r ∈ R, E3 r) ∪ (⋃ r ∈ R, E4 r))
  have t3 := MeasureTheory.measureReal_union_le (μ := fairBits) (⋃ r ∈ R, E3 r) (⋃ r ∈ R, E4 r)
  linarith

/-- A depends only on the first n bits -/
def Dep (n : ℕ) (A : Set (ℕ → Bool)) : Prop := ∀ ω ω' : ℕ → Bool, (∀ i < n, ω i = ω' i) → (ω ∈ A → ω' ∈ A)

def ext0 {n : ℕ} (w : Fin n → Bool) : ℕ → Bool := fun i => if h : i < n then w ⟨i, h⟩ else false
def cyl (n : ℕ) (w : ℕ → Bool) : Set (ℕ → Bool) := {ω | ∀ i < n, ω i = w i}
def sh (a : ℕ) (ω : ℕ → Bool) : ℕ → Bool := fun i => ω (a + i)

lemma cyl_meas (n : ℕ) (w : ℕ → Bool) : MeasurableSet (cyl n w) := by
  have : cyl n w = ⋂ i, ⋂ (_ : i < n), (fun ω : ℕ → Bool => ω i) ⁻¹' {w i} := by ext ω; simp [cyl]
  rw [this]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => measurable_pi_apply i (measurableSet_singleton _)

lemma cyl_real (n : ℕ) (w : ℕ → Bool) : fairBits.real (cyl n w) = (1/2:ℝ)^n := by
  unfold cyl; rw [MeasureTheory.measureReal_def, fair_cyl]; simp

open Classical in
noncomputable def WW (n : ℕ) (A : Set (ℕ → Bool)) : Finset (Fin n → Bool) := Finset.univ.filter fun w => ext0 w ∈ A

lemma mem_cyl_ext {n : ℕ} (ω : ℕ → Bool) : ω ∈ cyl n (ext0 (fun i : Fin n => ω i)) := by
  intro i hi; simp [ext0, hi]

lemma dep_union {n : ℕ} {A : Set (ℕ → Bool)} (hA : Dep n A) : A = ⋃ w ∈ WW n A, cyl n (ext0 w) := by
  classical
  ext ω
  simp only [Set.mem_iUnion]
  constructor
  · intro h
    refine ⟨fun i => ω i, ?_, mem_cyl_ext ω⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hA ω _ (mem_cyl_ext ω) h⟩
  · rintro ⟨w, hw, h⟩
    exact hA _ ω (fun i hi => (h i hi).symm) (Finset.mem_filter.1 hw).2

lemma cyl_disj {n : ℕ} (w w' : Fin n → Bool) (h : w ≠ w') : Disjoint (cyl n (ext0 w)) (cyl n (ext0 w')) := by
  rw [Set.disjoint_left]
  intro ω h1 h2
  apply h; funext i
  have a := h1 i i.2; have b := h2 i i.2
  rw [a] at b; simpa [ext0] using b

lemma dep_meas {n : ℕ} {A : Set (ℕ → Bool)} (hA : Dep n A) : MeasurableSet A := by
  rw [dep_union hA]; exact Finset.measurableSet_biUnion _ fun w _ => cyl_meas _ _

lemma dep_real {n : ℕ} {A : Set (ℕ → Bool)} (hA : Dep n A) : fairBits.real A = (WW n A).card * (1/2:ℝ)^n := by
  conv_lhs => rw [dep_union hA]
  rw [MeasureTheory.measureReal_biUnion_finset (fun w _ w' _ h => cyl_disj w w' h) (fun w _ => cyl_meas _ _)]
  simp only [cyl_real, Finset.sum_const, nsmul_eq_mul]

lemma cyl_shift (a m : ℕ) (w w' : ℕ → Bool) : fairBits.real (cyl a w ∩ {ω | sh a ω ∈ cyl m w'}) = (1/2:ℝ)^a * (1/2:ℝ)^m := by
  have : cyl a w ∩ {ω | sh a ω ∈ cyl m w'} = cyl (a+m) (fun i => if i < a then w i else w' (i-a)) := by
    ext ω
    simp only [cyl, sh, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      split_ifs with h
      · exact h1 i h
      · have := h2 (i-a) (by omega); rwa [show a + (i-a) = i by omega] at this
    · intro h
      refine ⟨fun i hi => by have := h i (by omega); simpa [hi] using this, fun i hi => ?_⟩
      have := h (a+i) (by omega); simpa using this
  rw [this, cyl_real, pow_add]

lemma fair_shift {a m : ℕ} {A B : Set (ℕ → Bool)} (hA : Dep a A) (hB : Dep m B) :
    fairBits.real (A ∩ {ω | sh a ω ∈ B}) = fairBits.real A * fairBits.real B := by
  have hsm : Measurable (sh a) := measurable_pi_lambda _ fun i => measurable_pi_apply _
  have : A ∩ {ω | sh a ω ∈ B} = ⋃ p ∈ (WW a A) ×ˢ (WW m B), (cyl a (ext0 p.1) ∩ {ω | sh a ω ∈ cyl m (ext0 p.2)}) := by
    conv_lhs => rw [dep_union hA, dep_union hB]
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_setOf_eq, Finset.mem_product]
    constructor
    · rintro ⟨⟨w, h1, h2⟩, ⟨w', h3, h4⟩⟩; exact ⟨(w, w'), ⟨h1, h3⟩, h2, h4⟩
    · rintro ⟨⟨w, w'⟩, ⟨h1, h3⟩, h2, h4⟩; exact ⟨⟨w, h1, h2⟩, ⟨w', h3, h4⟩⟩
  rw [this, MeasureTheory.measureReal_biUnion_finset, dep_real hA, dep_real hB]
  · simp only [cyl_shift, Finset.sum_const, nsmul_eq_mul, Finset.card_product]; push_cast; ring
  · rintro ⟨w, w'⟩ _ ⟨v, v'⟩ _ h
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨h1, h2⟩ ⟨h3, h4⟩
    apply h
    have e1 : w = v := by by_contra hh; exact Set.disjoint_left.1 (cyl_disj w v hh) h1 h3
    have e2 : w' = v' := by by_contra hh; exact Set.disjoint_left.1 (cyl_disj w' v' hh) h2 h4
    rw [e1, e2]
  · intro p _
    exact (cyl_meas _ _).inter (hsm (cyl_meas _ _))

lemma dep_pos (n : ℕ) (x : ℤ) : Dep n {ω | position ω n = x} := fun ω ω' h hx => by
  simp only [Set.mem_setOf_eq] at *; rw [← pos_congr ω ω' n h]; exact hx

lemma step_real {n : ℕ} {A : Set (ℕ → Bool)} (hA : Dep n A) (b : Bool) : fairBits.real (A ∩ {ω | ω n = b}) = fairBits.real A * (1/2) := by
  have h := fair_shift hA (B := cyl 1 (fun _ => b)) (m := 1) (fun ω ω' h h' i hi => by rw [← h i hi]; exact h' i hi)
  rw [cyl_real, pow_one] at h
  rw [← h]; congr 1; ext ω; simp [cyl, sh]

lemma pos_binom (n i : ℕ) : fairBits.real {ω | position ω n = 2 * (i:ℤ) - n} = (n.choose i : ℝ) * (1/2)^n := by
  induction n generalizing i with
  | zero =>
    rcases i with _ | i
    · simp [pos_zero]
    · have : {ω : ℕ → Bool | position ω 0 = 2 * ((i+1:ℕ):ℤ) - (0:ℕ)} = ∅ := by
        ext ω; simp only [pos_zero, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]; push_cast; omega
      rw [this]; simp
  | succ n ih =>
    have hs : {ω : ℕ → Bool | position ω (n+1) = 2 * (i:ℤ) - (n+1:ℕ)} =
        ({ω | position ω n = 2 * (i:ℤ) - n - 2} ∩ {ω | ω n = true}) ∪ ({ω | position ω n = 2 * (i:ℤ) - n} ∩ {ω | ω n = false}) := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff, pos_succ]
      push_cast
      cases ω n <;> simp <;> omega
    rw [hs, MeasureTheory.measureReal_union, step_real (dep_pos _ _), step_real (dep_pos _ _), ih]
    · rcases i with _ | i
      · have : {ω : ℕ → Bool | position ω n = 2 * ((0:ℕ):ℤ) - n - 2} = ∅ := by
          ext ω; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          have := (abs_le.1 (pos_abs ω n)).1; push_cast; omega
        rw [this]; simp; ring
      · have : (2 * ((i+1:ℕ):ℤ) - n - 2) = 2 * (i:ℤ) - n := by push_cast; ring
        rw [this, ih, Nat.choose_succ_succ]; push_cast; ring
    · rw [Set.disjoint_left]; rintro ω ⟨_, h1⟩ ⟨_, h2⟩; simp only [Set.mem_setOf_eq] at h1 h2; rw [h1] at h2; simp at h2
    · have hm : MeasurableSet ((fun f : ℕ → Bool => f n) ⁻¹' {false}) := (measurable_pi_apply n) (measurableSet_singleton false)
      exact (dep_meas (dep_pos _ _)).inter hm

lemma p0_even (j : ℕ) : fairBits.real {ω | position ω (2*j) = 0} = (j.centralBinom : ℝ) * (1/4)^j := by
  have := pos_binom (2*j) j
  rw [show (2 * (j:ℤ) - (2*j:ℕ)) = 0 by push_cast; ring] at this
  rw [this, Nat.centralBinom_eq_two_mul_choose, pow_mul]; norm_num

lemma pos_parity (ω : ℕ → Bool) (n : ℕ) : (position ω n - n) % 2 = 0 := by
  induction n with
  | zero => simp [pos_zero]
  | succ n ih => rw [pos_succ]; push_cast; split_ifs <;> omega

lemma p0_odd (j : ℕ) : fairBits.real {ω | position ω (2*j+1) = 0} = 0 := by
  have : {ω : ℕ → Bool | position ω (2*j+1) = 0} = ∅ := by
    ext ω; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    have := pos_parity ω (2*j+1); push_cast at this; omega
  rw [this]; simp

lemma cb_bound (j : ℕ) : (j.centralBinom)^2 * (2*j+1) ≤ 16^j := by
  induction j with
  | zero => simp
  | succ n ih =>
    have h := Nat.succ_mul_centralBinom_succ n
    have : (n+1)^2 * ((n+1).centralBinom^2 * (2*(n+1)+1)) ≤ (n+1)^2 * 16^(n+1) := by
      calc _ = ((n+1) * (n+1).centralBinom)^2 * (2*n+3) := by ring
        _ = (n.centralBinom^2 * (2*n+1)) * (4 * (2*n+1) * (2*n+3)) := by rw [h]; ring
        _ ≤ 16^n * (16 * (n+1)^2) := Nat.mul_le_mul ih (by nlinarith)
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left this (by positivity)

lemma p0_upper (j : ℕ) : fairBits.real {ω | position ω (2*j) = 0} ≤ 1 / Real.sqrt (2*j+1) := by
  rw [p0_even, le_div_iff₀ (by positivity)]
  apply abs_le_of_sq_le_sq' _ zero_le_one |>.2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), one_pow, ← pow_mul, mul_comm j 2, pow_mul]
  have h : ((j.centralBinom:ℝ))^2 * (2*j+1) ≤ 16^j := by exact_mod_cast cb_bound j
  calc _ = ((j.centralBinom:ℝ))^2 * (2*j+1) * (1/16)^j := by norm_num; ring
    _ ≤ 16^j * (1/16)^j := by gcongr
    _ = 1 := by rw [← mul_pow]; norm_num

lemma p0_lower (j : ℕ) (hj : 1 ≤ j) : 1 / (2*(j:ℝ)) ≤ fairBits.real {ω | position ω (2*j) = 0} := by
  rw [p0_even, div_le_iff₀ (by positivity)]
  have h : (4:ℝ)^j ≤ 2 * j * j.centralBinom := by exact_mod_cast Nat.four_pow_le_two_mul_self_mul_centralBinom j hj
  calc (1:ℝ) = 4^j * (1/4)^j := by rw [← mul_pow]; norm_num
    _ ≤ (2 * j * j.centralBinom) * (1/4)^j := by gcongr
    _ = _ := by ring

lemma pos_shift (ω : ℕ → Bool) (a i : ℕ) : position ω (a+i) = position ω a + position (sh a ω) i := by
  unfold position sh; rw [Finset.sum_range_add]

def NR (m : ℕ) : Set (ℕ → Bool) := {ω | ∀ i, 1 ≤ i → i ≤ m → position ω i ≠ 0}

lemma NR_dep (m : ℕ) : Dep m (NR m) := fun ω ω' h hx i h1 h2 => by
  rw [← pos_congr ω ω' i (fun j hj => h j (by omega))]; exact hx i h1 h2

lemma sh_meas (a : ℕ) : Measurable (sh a) := measurable_pi_lambda _ fun i => measurable_pi_apply _

lemma dep_shift_meas {a m : ℕ} {B : Set (ℕ → Bool)} (hB : Dep m B) : MeasurableSet {ω | sh a ω ∈ B} := sh_meas a (dep_meas hB)

lemma NR_bound (m : ℕ) : fairBits.real (NR (2*m)) * ∑ j ∈ Finset.Icc 1 m, 1 / (2*(j:ℝ)) ≤ 1 := by
  have h1 : fairBits.real (⋃ j ∈ Finset.Icc 1 m, ({ω | position ω (2*j) = 0} ∩ {ω | sh (2*j) ω ∈ NR (2*m)})) ≤ 1 := MeasureTheory.measureReal_le_one
  rw [MeasureTheory.measureReal_biUnion_finset] at h1
  · refine le_trans ?_ h1
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [fair_shift (dep_pos _ _) (NR_dep _), mul_comm]
    exact mul_le_mul_of_nonneg_right (p0_lower j (Finset.mem_Icc.1 hj).1) MeasureTheory.measureReal_nonneg
  · have key : ∀ i j : ℕ, i < j → j ≤ m → ∀ ω, position ω (2*i) = 0 → sh (2*i) ω ∈ NR (2*m) → position ω (2*j) = 0 → False := by
      intro i j hij hj ω h1 h2 h3
      have := pos_shift ω (2*i) (2*j-2*i)
      rw [show 2*i + (2*j-2*i) = 2*j by omega, h1, h3] at this
      exact h2 (2*j-2*i) (by omega) (by omega) (by omega)
    intro i hi j hj hij
    have hi' := Finset.mem_Icc.1 (Finset.mem_coe.1 hi); have hj' := Finset.mem_Icc.1 (Finset.mem_coe.1 hj)
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨a1, a2⟩ ⟨b1, b2⟩
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h hj'.2 ω a1 a2 b1
    · exact key j i h hi'.2 ω b1 b2 a1
  · intro j _
    exact (dep_meas (dep_pos _ _)).inter (dep_shift_meas (NR_dep _))

lemma lt_succ' (ω : ℕ → Bool) (n : ℕ) : localTime ω (n+1) 0 = localTime ω n 0 + if position ω (n+1) = 0 then 1 else 0 := by
  unfold localTime
  have : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by ext j; simp; omega
  rw [this, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

lemma tau_dep (K n : ℕ) : Dep n {ω | isTau K ω n} := fun ω ω' h hx => by
  refine ⟨?_, ?_⟩
  · rw [← pos_congr ω ω' n h]; exact hx.1
  · rw [← lt_congr ω ω' n 0 h]; exact hx.2

lemma tau_next {K j m : ℕ} {ω : ℕ → Bool} (h : isTau K ω j) (hr : sh j ω ∉ NR m) : ∃ n ≤ j + m, isTau (K+1) ω n := by
  classical
  have hr' : ∃ i, 1 ≤ i ∧ i ≤ m ∧ position (sh j ω) i = 0 := by
    unfold NR at hr; simp only [Set.mem_setOf_eq] at hr; push Not at hr; exact hr
  obtain ⟨h1, h2, h3⟩ := Nat.find_spec hr'
  have hmin := fun i hi => Nat.find_min hr' (m := i) hi
  set i := Nat.find hr'
  have hp : position ω (j+i) = 0 := by rw [pos_shift, h.1, h3]; rfl
  have hc : ∀ i', i' < i → localTime ω (j+i') 0 = K := by
    intro i'
    induction i' with
    | zero => intro _; exact h.2
    | succ i' ih =>
      intro hi'
      rw [← add_assoc, lt_succ', ih (by omega), if_neg]; · rfl
      intro hh
      apply hmin (i'+1) hi'
      refine ⟨by omega, by omega, ?_⟩
      rw [add_assoc, pos_shift, h.1] at hh; simpa using hh
  refine ⟨j+i, by omega, hp, ?_⟩
  have := lt_succ' ω (j+(i-1))
  rw [show j + (i-1) + 1 = j + i by omega, hc (i-1) (by omega), hp] at this
  simpa using this

lemma tau_unique {K i j : ℕ} {ω : ℕ → Bool} (h : isTau K ω i) (h' : isTau K ω j) : i = j := by
  rcases lt_trichotomy i j with h1 | h1 | h1
  · have := lt_mono ω 0 i j h1 h'.1; rw [h.2, h'.2] at this; omega
  · exact h1
  · have := lt_mono ω 0 j i h1 h.1; rw [h.2, h'.2] at this; omega

lemma tau_exists (m K : ℕ) : fairBits.real {ω | ∀ n ≤ K*m, ¬ isTau K ω n} ≤ K * fairBits.real (NR m) := by
  induction K with
  | zero =>
    have : {ω | ∀ n ≤ 0*m, ¬ isTau 0 ω n} = ∅ := by
      ext ω; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro h; exact h 0 (by simp) ⟨pos_zero ω, by simp [localTime]⟩
    rw [this]; simp
  | succ K ih =>
    have hsub : {ω | ∀ n ≤ (K+1)*m, ¬ isTau (K+1) ω n} ⊆ {ω | ∀ n ≤ K*m, ¬ isTau K ω n} ∪
        ⋃ j ∈ Finset.range (K*m+1), ({ω | isTau K ω j} ∩ {ω | sh j ω ∈ NR m}) := by
      intro ω hω
      by_cases h : ∀ n ≤ K*m, ¬ isTau K ω n
      · exact Or.inl h
      · right
        push Not at h
        obtain ⟨j, hj, h1⟩ := h
        simp only [Set.mem_iUnion]
        refine ⟨j, Finset.mem_range.2 (by omega), h1, ?_⟩
        by_contra h2
        obtain ⟨n, hn, h3⟩ := tau_next h1 h2
        exact hω n (by rw [add_mul, one_mul]; omega) h3
    have h1 := (MeasureTheory.measureReal_mono (μ := fairBits) hsub (MeasureTheory.measure_ne_top _ _)).trans (MeasureTheory.measureReal_union_le _ _)
    have h2 : fairBits.real (⋃ j ∈ Finset.range (K*m+1), ({ω | isTau K ω j} ∩ {ω | sh j ω ∈ NR m})) ≤ fairBits.real (NR m) := by
      refine (MeasureTheory.measureReal_biUnion_finset_le _ _).trans ?_
      rw [Finset.sum_congr rfl fun j _ => fair_shift (tau_dep K j) (NR_dep m), ← Finset.sum_mul]
      have : ∑ j ∈ Finset.range (K*m+1), fairBits.real {ω | isTau K ω j} ≤ 1 := by
        rw [← MeasureTheory.measureReal_biUnion_finset]
        · exact MeasureTheory.measureReal_le_one
        · intro i _ j _ hij
          rw [Function.onFun, Set.disjoint_left]
          intro ω a b; exact hij (tau_unique a b)
        · intro j _; exact dep_meas (tau_dep K j)
      calc _ ≤ 1 * fairBits.real (NR m) := mul_le_mul_of_nonneg_right this MeasureTheory.measureReal_nonneg
        _ = _ := one_mul _
    push_cast; linarith

lemma NR_tendsto : Filter.Tendsto (fun m : ℕ => fairBits.real (NR (2*m))) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun m : ℕ => ∑ j ∈ Finset.Icc 1 m, 1 / (2*(j:ℝ))) Filter.atTop Filter.atTop := by
    have h2 := Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 1/2)
    refine h2.congr fun m => ?_
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_Icc_succ_top (by omega)]
      congr 1; push_cast; field_simp
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => MeasureTheory.measureReal_nonneg) ?_ h1.inv_tendsto_atTop
  filter_upwards [h1.eventually_gt_atTop 0] with m hm
  simp only [Pi.inv_apply]
  rw [← one_div, le_div_iff₀ hm]; exact NR_bound m

lemma sum_p0 (m : ℕ) : ∑ j ∈ Finset.range m, fairBits.real {ω | position ω (2*j) = 0} ≤ 2 * Real.sqrt m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have h := p0_upper m
    have a : 0 ≤ Real.sqrt m := Real.sqrt_nonneg _
    have b : 0 < Real.sqrt (m+1) := Real.sqrt_pos.2 (by positivity)
    have a2 : Real.sqrt m ^2 = m := Real.sq_sqrt (by positivity)
    have b2 : Real.sqrt (m+1) ^2 = m+1 := Real.sq_sqrt (by positivity)
    have hab : Real.sqrt m ≤ Real.sqrt (m+1) := Real.sqrt_le_sqrt (by linarith)
    have c : Real.sqrt (m+1) ≤ Real.sqrt (2*m+1) ∨ m = 0 := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · exact Or.inr h0
      · left; apply Real.sqrt_le_sqrt; have : (1:ℝ) ≤ m := by exact_mod_cast h0
        linarith
    push_cast
    rcases c with c | c
    · have : 1 / Real.sqrt (2*m+1) ≤ 1 / Real.sqrt (m+1) := one_div_le_one_div_of_le b c
      have h3 : 1 / Real.sqrt (m+1) ≤ 2 * (Real.sqrt (m+1) - Real.sqrt m) := by
        rw [div_le_iff₀ b]; nlinarith [sq_nonneg (Real.sqrt (m+1) - Real.sqrt m)]
      linarith
    · subst c
      have h9 : fairBits.real {ω | position ω (2*0) = 0} ≤ 1 := MeasureTheory.measureReal_le_one
      refine le_trans (add_le_add ih h9) ?_
      norm_num

lemma sum_p0_all (m : ℕ) : ∑ j ∈ Finset.range (2*m), fairBits.real {ω | position ω j = 0} ≤ 2 * Real.sqrt m := by
  refine le_trans (le_of_eq ?_) (sum_p0 m)
  induction m with
  | zero => simp
  | succ m ih => rw [show 2*(m+1) = 2*m+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, p0_odd, add_zero]

lemma markov_count {ι : Type*} (s : Finset ι) (A : ι → Set (ℕ → Bool)) (hA : ∀ i ∈ s, MeasurableSet (A i)) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (c : ℝ) (hc : 0 < c) :
    fairBits.real {ω | c ≤ ∑ i ∈ s, (A i).indicator (fun _ => w i) ω} ≤ (∑ i ∈ s, w i * fairBits.real (A i)) / c := by
  have hint : ∀ i ∈ s, MeasureTheory.Integrable ((A i).indicator (fun _ => w i)) fairBits := fun i hi =>
    (MeasureTheory.integrable_const _).indicator (hA i hi)
  have h := MeasureTheory.mul_meas_ge_le_integral_of_nonneg (μ := fairBits) (f := fun ω => ∑ i ∈ s, (A i).indicator (fun _ => w i) ω)
    (Filter.Eventually.of_forall fun ω => Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => hw i) _) (MeasureTheory.integrable_finset_sum _ hint) c
  rw [MeasureTheory.integral_finset_sum _ hint] at h
  rw [le_div_iff₀ hc, mul_comm]
  refine h.trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_))
  rw [MeasureTheory.integral_indicator (hA i hi)]; simp [mul_comm]

lemma tau_small (K m : ℕ) (hK : 1 ≤ K) : fairBits.real {ω | ∃ n < 2*m, isTau K ω n} ≤ 2 * Real.sqrt m / K := by
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have h := markov_count (Finset.range (2*m)) (fun j => {ω | position ω j = 0}) (fun j _ => dep_meas (dep_pos j 0)) (fun _ => 1) (fun _ => zero_le_one) K hK'
  simp only [one_mul] at h
  refine (MeasureTheory.measureReal_mono ?_ (MeasureTheory.measure_ne_top _ _)).trans (h.trans (by gcongr; exact sum_p0_all m))
  rintro ω ⟨n, hn, h1⟩
  simp only [Set.mem_setOf_eq, Set.indicator_apply, Finset.sum_boole]
  rw [← h1.2]
  unfold localTime
  exact_mod_cast Finset.card_le_card (fun j hj => by
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hj ⊢; exact ⟨by omega, hj.2⟩)

lemma asymR (a C η : ℝ) (ha : 0 < a) (hC : 0 < C) (hη : 0 < η) : ∀ᶠ x : ℝ in Filter.atTop,
    100 ≤ x ∧ 1 ≤ Real.log x ∧ 2 ≤ a * Real.log x ∧ Real.log x ≤ a/4 * x ∧ C * (40 * Real.log x) ≤ a/2 * x^a ∧ x^2 ≤ Real.exp (a*x) ∧ 3000/x ≤ η
      ∧ 4 * x ≤ Real.exp x := by
  have h1 := Real.tendsto_log_atTop.eventually_ge_atTop 1
  have h2 := (Real.tendsto_log_atTop.const_mul_atTop ha).eventually_ge_atTop 2
  have h3 := (isLittleO_log_rpow_atTop (r := 1) one_pos).def (by positivity : 0 < a/4)
  have h4 := (isLittleO_log_rpow_atTop ha).def (by positivity : 0 < a/2/(C*40))
  have h5 := (isLittleO_pow_exp_pos_mul_atTop (k := 2) ha).def one_pos
  have h6 := (isLittleO_pow_exp_pos_mul_atTop (k := 1) one_pos).def (by norm_num : (0:ℝ) < 1/4)
  have h7 : Filter.Tendsto (fun x : ℝ => 3000/x) Filter.atTop (nhds 0) := Filter.Tendsto.div_atTop tendsto_const_nhds Filter.tendsto_id
  filter_upwards [h1, h2, h3, h4, h5, h6, h7.eventually_le_const hη, Filter.eventually_ge_atTop 100] with x h1 h2 h3 h4 h5 h6 h7 h8
  have hx : 0 < x := by linarith
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by positivity)] at h3 h4
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h5 h6
  refine ⟨h8, h1, h2, by simpa using h3, ?_, by simpa using h5, h7, ?_⟩
  · have := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ C*40)
    calc _ = C*40*Real.log x := by ring
      _ ≤ _ := this
      _ = _ := by field_simp
  · simp only [pow_one, one_mul] at h6; linarith

set_option maxHeartbeats 4000000 in
lemma upper_params (C : ℝ) (hC : 0 < C) (hpt : ∀ r i : ℕ, 1 ≤ r → i ≤ r → QQ i (r-i) ≤ C * hh ((r+1)/2) i)
    (ε η : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 < η) : ∀ᶠ K : ℕ in Filter.atTop, ∃ k m : ℕ,
      (∀ L, fairBits.real {ω | ∃ n ≤ L, isTau K ω n ∧ k < maxMultiplicity ω n} ≤ η) ∧
      2 * Real.sqrt m / K ≤ η ∧ ∀ n : ℕ, 2*m ≤ n → (k:ℝ) * Real.log (Real.log n) / Real.log n < 1/2 + ε := by
  set a := ε/10 with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1/10 := by rw [ha]; linarith
  have hev := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (asymR a C η ha0 hC hη)
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with K hK hK1
  simp only [Function.comp] at hK
  have hK0 : (0:ℝ) < K := by exact_mod_cast hK1
  have hKe : (K:ℝ) = Real.exp (Real.log K) := (Real.exp_log hK0).symm
  set x := Real.log K with hx
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := hK
  set y := Real.log x with hy
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hxe : Real.exp y = x := Real.exp_log hx0
  set k := ⌈(1+4*a)*x/y⌉₊ with hk
  have hk1 : (1+4*a)*x/y ≤ k := Nat.le_ceil _
  have hk2 : (k:ℝ) < (1+4*a)*x/y + 1 := Nat.ceil_lt_add_one (by positivity)
  set m := ⌈(K:ℝ)^2/x^2⌉₊ with hm
  have hm1 : (K:ℝ)^2/x^2 ≤ m := Nat.le_ceil _
  have hm2 : (m:ℝ) < (K:ℝ)^2/x^2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hKx : 4 * x ≤ K := by rw [hKe]; exact p8
  refine ⟨k, m, fun L => ?_, ?_, ?_⟩
  · set J := ⌈(K:ℝ)*x⌉₊ with hJ
    have hJ1 : (K:ℝ)*x ≤ J := Nat.le_ceil _
    have hJ2 : (J:ℝ) < K*x + 1 := Nat.ceil_lt_add_one (by positivity)
    have hJ0 : 1 ≤ J := Nat.ceil_pos.2 (by positivity)
    have hKx1 : 1 ≤ (K:ℝ) * x := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    have hJ3 : (J:ℝ) ≤ 2 * (K*x) := by linarith
    set D := ⌈100*x⌉₊ with hD
    have hD1 : 100*x ≤ D := Nat.le_ceil _
    have hD2 : (D:ℝ) < 100*x+1 := Nat.ceil_lt_add_one (by positivity)
    have hD0 : 1 ≤ D := Nat.ceil_pos.2 (by positivity)
    have hD0' : (0:ℝ) < D := by exact_mod_cast hD0
    have hk0 : 1 ≤ k := Nat.ceil_pos.2 (by positivity)
    have hcore := upper_core C hC hpt K L J D k hJ0 hD0 hk0 (24*y) 3 (40*y) ((1-a)*y) x (mul_nonneg (by linarith) hy0.le) hx0.le
      (by rw [mul_one_div, div_le_div_iff₀ hD0' (by norm_num)]; linarith) (by linarith)
    refine hcore.trans (le_trans ?_ p7)
    have hJ0' : (0:ℝ) < J := by exact_mod_cast hJ0
    have t1 : 2 * ((K:ℝ)/J) ≤ 2/x := by
      have : (K:ℝ)/J ≤ 1/x := by rw [div_le_div_iff₀ hJ0' hx0]; linarith
      calc _ ≤ 2 * (1/x) := by linarith
        _ = _ := by ring
    have hlog : ((Nat.log 2 (2*J) : ℕ):ℝ) + 1 ≤ 5*x := by
      have h1 : (2:ℝ)^(Nat.log 2 (2*J)) ≤ 2*J := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : 2*J ≠ 0)
      have h2 : (2*(J:ℝ)) ≤ K^2 := by linarith [mul_le_mul_of_nonneg_left hKx hK0.le, sq (K:ℝ)]
      have h3 := Real.log_le_log (by positivity) (h1.trans h2)
      rw [Real.log_pow, Real.log_pow, ← hx] at h3
      have h4 := Real.log_two_gt_d9
      push_cast at h3
      have h5 : (0:ℝ) ≤ ((Nat.log 2 (2*J) : ℕ):ℝ) := by positivity
      nlinarith
    have t2 : (2*(D:ℝ)) * (((Nat.log 2 (2*J) : ℕ):ℝ) + 1) * (2 * Real.exp (-(24*y/8))) ≤ 2100/x := by
      have e : Real.exp (-(24*y/8)) = 1/x^3 := by
        rw [show 24*y/8 = (3:ℕ)*y by push_cast; ring, Real.exp_neg, Real.exp_nat_mul, hxe, one_div]
      rw [e]
      calc _ ≤ (2*(101*x)) * (5*x) * (2 * (1/x^3)) := by gcongr; linarith
        _ = 2020/x := by field_simp; norm_num
        _ ≤ _ := by gcongr; norm_num
    have t3 : (2*(J:ℝ)) * (2 * Real.exp (-(x*3))) ≤ 8/x := by
      have e : Real.exp (-(x*3)) = 1/(K:ℝ)^3 := by
        rw [show x*3 = (3:ℕ)*x by push_cast; ring, Real.exp_neg, Real.exp_nat_mul, ← hKe, one_div]
      rw [e]
      calc _ ≤ (2*(2*(K*x))) * (2*(1/(K:ℝ)^3)) := by gcongr
        _ = 8*x/K^2 := by field_simp; norm_num
        _ ≤ 8/x := by rw [div_le_div_iff₀ (by positivity) hx0]; linarith [mul_self_le_mul_self hx0.le (by linarith : x ≤ K), sq (K:ℝ)]
    have t4 : (2*(J:ℝ)) * Real.exp (-((1-a)*y*k - Real.exp ((1-a)*y) * (C*(40*y)))) ≤ 4/x := by
      have e1 : Real.exp ((1-a)*y) * (C*(40*y)) ≤ a/2*x := by
        have : Real.exp ((1-a)*y) = x^(1-a) := by rw [Real.rpow_def_of_pos hx0]; congr 1; change _ = y * (1-a); ring
        rw [this]
        calc _ ≤ x^(1-a) * (a/2*x^a) := by gcongr
          _ = a/2 * (x^(1-a) * x^a) := by ring
          _ = _ := by rw [← Real.rpow_add hx0]; simp
      have e2 : (1+2*a)*x ≤ (1-a)*y*k := by
        have : (1+4*a)*x ≤ y*k := by rw [div_le_iff₀ hy0] at hk1; linarith
        calc (1+2*a)*x ≤ (1-a)*((1+4*a)*x) := by nlinarith [mul_nonneg (mul_nonneg ha0.le hx0.le) (by linarith : 0 ≤ 1-4*a)]
          _ ≤ (1-a)*(y*k) := mul_le_mul_of_nonneg_left this (by linarith)
          _ = _ := by ring
      have e3 : Real.exp (-((1-a)*y*k - Real.exp ((1-a)*y) * (C*(40*y)))) ≤ Real.exp (-x) * Real.exp (-(a*x)) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.2; nlinarith
      have e4 : Real.exp (-x) = 1/K := by rw [Real.exp_neg, ← hKe, one_div]
      have e5 : Real.exp (-(a*x)) ≤ 1/x^2 := by rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by positivity) p6
      calc _ ≤ (2*(2*(K*x))) * ((1/K) * (1/x^2)) := by
            gcongr; exact e3.trans (by rw [e4]; gcongr)
        _ = 4/x := by field_simp; norm_num
    have e : 2/x + 2100/x + 8/x + 4/x ≤ 3000/x := by
      rw [← add_div, ← add_div, ← add_div]; gcongr; norm_num
    linarith
  · have h1 : (m:ℝ) ≤ (2*(K/x))^2 := by
      have : 1 ≤ (K:ℝ)^2/x^2 := by rw [le_div_iff₀ (by positivity), one_mul]; exact pow_le_pow_left₀ hx0.le (by linarith) 2
      calc (m:ℝ) ≤ 4*((K:ℝ)^2/x^2) := by linarith
        _ = _ := by ring
    have h2 : Real.sqrt m ≤ 2*(K/x) := Real.sqrt_le_iff.2 ⟨by positivity, h1⟩
    calc _ ≤ 2*(2*(K/x))/K := by gcongr
      _ = 4/x := by field_simp; norm_num
      _ ≤ 3000/x := by gcongr; norm_num
      _ ≤ η := p7
  · intro n hn
    have hn1 : (K:ℝ)^2/x^2 ≤ n := by
      have : (2*(m:ℝ)) ≤ n := by exact_mod_cast hn
      have : (0:ℝ) ≤ m := by positivity
      linarith
    have hz : (2-a)*x ≤ Real.log n := by
      have := Real.log_le_log (by positivity) hn1
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow, ← hx, ← hy] at this
      push_cast at this; linarith
    set z := Real.log n
    have hz1 : x ≤ (2-a)*x := by linarith [mul_le_mul_of_nonneg_right (by linarith : 1 ≤ 2-a) hx0.le]
    have hz0 : 1 ≤ (2-a)*x := by linarith
    have he : Real.exp 1 ≤ (2-a)*x := by have := Real.exp_one_lt_d9; linarith
    have hmono : Real.log z / z ≤ Real.log ((2-a)*x) / ((2-a)*x) :=
      Real.log_div_self_antitoneOn (Set.mem_setOf_eq ▸ he) (Set.mem_setOf_eq ▸ he.trans hz) hz
    have hl : Real.log ((2-a)*x) ≤ (1+a)*y := by
      rw [Real.log_mul (by linarith) hx0.ne']
      have : Real.log (2-a) ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by linarith : 0 < 2-a); linarith
      linarith
    have hky : (k:ℝ) * y ≤ (1+5*a)*x := by
      have := mul_lt_mul_of_pos_right hk2 hy0
      rw [add_mul, div_mul_cancel₀ _ hy0.ne'] at this
      nlinarith
    rw [mul_div_assoc]
    calc (k:ℝ) * (Real.log z / z) ≤ k * (((1+a)*y) / ((2-a)*x)) := by
          refine mul_le_mul_of_nonneg_left (hmono.trans ?_) (by positivity)
          gcongr
      _ = (1+a) * (k*y) / ((2-a)*x) := by ring
      _ ≤ (1+a) * ((1+5*a)*x) / ((2-a)*x) := by gcongr
      _ < 1/2 + ε := by
          rw [div_lt_iff₀ (by linarith)]
          have : ε = 10*a := by rw [ha]; ring
          rw [this]
          have : (1+a)*(1+5*a) < (1/2+10*a)*(2-a) := by nlinarith
          nlinarith

lemma upper_half (ε : ℝ) (hε : 0 < ε) (N : ℕ) : ∀ᵐ ω ∂fairBits, ∃ n : ℕ, N ≤ n ∧ scaledMaximum ω n < 1/2 + ε := by
  wlog hε1 : ε ≤ 1 generalizing ε
  · filter_upwards [this 1 one_pos le_rfl] with ω ⟨n, h1, h2⟩
    exact ⟨n, h1, by push Not at hε1; linarith⟩
  obtain ⟨C, hC, hpt⟩ := ptwise
  rw [MeasureTheory.ae_iff]
  set B := {ω | ¬ ∃ n : ℕ, N ≤ n ∧ scaledMaximum ω n < 1/2 + ε}
  have key : ∀ η : ℝ, 0 < η → fairBits.real B ≤ 3 * η := by
    intro η hη
    obtain ⟨K, ⟨k, m, h1, h2, h3⟩, hKN⟩ := ((upper_params C hC hpt ε η hε hε1 hη).and (Filter.eventually_ge_atTop (N+1))).exists
    have hK0 : (0:ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    obtain ⟨M, hM⟩ := (NR_tendsto.eventually_le_const (by positivity : 0 < η/K)).exists
    have h4 := tau_exists (2*M) K
    have h5 : fairBits.real {ω | ∀ n ≤ K*(2*M), ¬ isTau K ω n} ≤ η := by
      refine h4.trans ((mul_le_mul_of_nonneg_left hM hK0.le).trans (le_of_eq (by field_simp)))
    have h6 := (tau_small K m (by omega)).trans h2
    have h7 := h1 (K*(2*M))
    have hsub : B ⊆ {ω | ∀ n ≤ K*(2*M), ¬ isTau K ω n} ∪ ({ω | ∃ n < 2*m, isTau K ω n} ∪ {ω | ∃ n ≤ K*(2*M), isTau K ω n ∧ k < maxMultiplicity ω n}) := by
      intro ω hω
      by_contra hcon
      simp only [Set.mem_union, not_or, Set.mem_setOf_eq] at hcon
      obtain ⟨c1, c2, c3⟩ := hcon
      push Not at c1 c2 c3
      obtain ⟨n, hn, ht⟩ := c1
      apply hω
      have hnK : K ≤ n := by
        rw [← ht.2]; unfold localTime
        exact (Finset.card_filter_le _ _).trans (by simp)
      refine ⟨n, by omega, ?_⟩
      have hm := c3 n hn ht
      have hnm : 2*m ≤ n := by by_contra h; exact c2 n (by omega) ht
      by_cases hn3 : 3 ≤ n
      · refine lt_of_le_of_lt ?_ (h3 n hnm)
        unfold scaledMaximum
        have hl : 1 ≤ Real.log n := by
          rw [Real.le_log_iff_exp_le (by positivity)]
          have := Real.exp_one_lt_d9
          have : (3:ℝ) ≤ n := by exact_mod_cast hn3
          linarith
        have := Real.log_nonneg hl
        gcongr
      · have : n = 1 ∨ n = 2 ∨ n = 0 := by omega
        have hll : Real.log (Real.log n) ≤ 0 ∧ 0 ≤ Real.log n := by
          have h2 := Real.log_two_lt_d9
          have h2' := Real.log_two_gt_d9
          rcases this with h | h | h <;> subst h
          · simp
          · push_cast; exact ⟨Real.log_nonpos (by linarith) (by linarith), by linarith⟩
          · simp
        unfold scaledMaximum
        have : (maxMultiplicity ω n : ℝ) * Real.log (Real.log n) / Real.log n ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hll.1) hll.2
        linarith
    have a1 := MeasureTheory.measureReal_mono (μ := fairBits) hsub (MeasureTheory.measure_ne_top _ _)
    have a2 := MeasureTheory.measureReal_union_le (μ := fairBits) {ω | ∀ n ≤ K*(2*M), ¬ isTau K ω n} ({ω | ∃ n < 2*m, isTau K ω n} ∪ {ω | ∃ n ≤ K*(2*M), isTau K ω n ∧ k < maxMultiplicity ω n})
    have a3 := MeasureTheory.measureReal_union_le (μ := fairBits) {ω | ∃ n < 2*m, isTau K ω n} {ω | ∃ n ≤ K*(2*M), isTau K ω n ∧ k < maxMultiplicity ω n}
    linarith
  have h0 : fairBits.real B = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun η hη => ?_) MeasureTheory.measureReal_nonneg
    have := key (η/3) (by positivity); linarith
  exact (MeasureTheory.measureReal_eq_zero_iff (MeasureTheory.measure_ne_top _ _)).1 h0

lemma cheb (n : ℕ) (H : ℝ) (hH : 0 < H) : fairBits.real {ω | H ≤ |(position ω n : ℝ)|} ≤ n / H^2 := by
  let X : ℕ → (ℕ → Bool) → ℝ := fun i ω => if ω i = true then 1 else -1
  have hmeas : ∀ i, Measurable (X i) := fun i =>
    (measurable_of_finite (fun b : Bool => if b = true then (1:ℝ) else -1)).comp (measurable_pi_apply i)
  have hbd : ∀ i ω, |X i ω| ≤ 1 := fun i ω => by simp only [X]; split_ifs <;> simp
  have hL : ∀ i, MeasureTheory.MemLp (X i) 2 fairBits := fun i =>
    MeasureTheory.MemLp.of_bound (hmeas i).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hbd i ω)
  have hind : ProbabilityTheory.iIndepFun X fairBits := by
    unfold fairBits
    exact ProbabilityTheory.iIndepFun_infinitePi (X := fun (_ : ℕ) (b : Bool) => if b = true then (1:ℝ) else -1) (fun _ => measurable_of_finite _)
  have hmean : ∀ i, ∫ ω, X i ω ∂fairBits = 0 := by
    intro i
    have h1 := step_real (n := i) (A := Set.univ) (fun _ _ _ _ => trivial) true
    rw [Set.univ_inter] at h1
    have h1' : fairBits.real {ω | ω i = true} = 1/2 := by rw [h1]; simp
    have hms : MeasurableSet {ω : ℕ → Bool | ω i = true} := by
      have hm : MeasurableSet ((fun f : ℕ → Bool => f i) ⁻¹' {true}) := (measurable_pi_apply i) (measurableSet_singleton true)
      exact hm
    have e : X i = fun ω => ({ω : ℕ → Bool | ω i = true}.indicator (fun _ => (2:ℝ)) ω) - 1 := by
      funext ω; simp only [X, Set.indicator_apply, Set.mem_setOf_eq]; split_ifs <;> norm_num
    rw [e, MeasureTheory.integral_sub ((MeasureTheory.integrable_const _).indicator hms) (MeasureTheory.integrable_const _),
      MeasureTheory.integral_indicator hms]
    simp [h1']
  have hsum : ∀ ω, (position ω n : ℝ) = (∑ i ∈ Finset.range n, X i) ω := by
    intro ω; unfold position; rw [Finset.sum_apply]; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [X]
  have hvar : ProbabilityTheory.variance (∑ i ∈ Finset.range n, X i) fairBits ≤ n := by
    rw [ProbabilityTheory.IndepFun.variance_sum (fun i _ => hL i) (fun i _ j _ hij => hind.indepFun hij)]
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp)
    refine (ProbabilityTheory.variance_le_expectation_sq (hmeas i).aestronglyMeasurable).trans ?_
    have : (X i ^ 2) = fun _ => (1:ℝ) := by
      funext ω; simp only [Pi.pow_apply, X]; split_ifs <;> norm_num
    rw [this]; simp
  have hm0 : ∫ ω, (∑ i ∈ Finset.range n, X i) ω ∂fairBits = 0 := by
    simp only [Finset.sum_apply]
    rw [MeasureTheory.integral_finset_sum _ fun i _ => (hL i).integrable (by norm_num)]
    exact Finset.sum_eq_zero fun i _ => hmean i
  have h := ProbabilityTheory.meas_ge_le_variance_div_sq (μ := fairBits) (MeasureTheory.memLp_finset_sum' (Finset.range n) fun i _ => hL i) hH
  rw [hm0] at h
  simp only [sub_zero] at h
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (div_nonneg (ProbabilityTheory.variance_nonneg _ _) (by positivity))] at h2
  simp only [hsum]
  rw [MeasureTheory.measureReal_def]
  exact h2.trans (by gcongr)

/-- loops of blocks [2i,2i+2], i<B, centred at x -/
def lpS (ω : ℕ → Bool) (B : ℕ) (x : ℤ) : Finset ℕ := (Finset.range B).filter fun i => position ω (2*i) = x ∧ ω (2*i) ≠ ω (2*i+1)

def ctr (ω : ℕ → Bool) (B b : ℕ) : Finset ℤ := ((Finset.range B).image fun i => position ω (2*i)).filter fun x => b ≤ (lpS ω B x).card

lemma pair_real (i j : ℕ) (hij : i ≤ j) : fairBits.real {ω | position ω (2*i) = position ω (2*j)} = fairBits.real {ω | position ω (2*(j-i)) = 0} := by
  have h := fair_shift (a := 2*i) (A := Set.univ) (fun _ _ _ _ => trivial) (dep_pos (2*(j-i)) 0)
  rw [Set.univ_inter, MeasureTheory.probReal_univ, one_mul] at h
  rw [← h]; congr 1; ext ω
  have := pos_shift ω (2*i) (2*(j-i))
  rw [show 2*i + 2*(j-i) = 2*j by omega] at this
  simp only [Set.mem_setOf_eq]; omega

lemma pair_sum (B : ℕ) : ∑ i ∈ Finset.range B, ∑ j ∈ Finset.range B, fairBits.real {ω | position ω (2*i) = position ω (2*j)} ≤ B * (4 * Real.sqrt B) := by
  refine (Finset.sum_le_card_nsmul _ _ (4 * Real.sqrt B) fun i hi => ?_).trans (by simp)
  have hi' := Finset.mem_range.1 hi
  set f : ℕ → ℝ := fun d => fairBits.real {ω | position ω (2*d) = 0} with hf
  have f0 : ∀ d, 0 ≤ f d := fun d => MeasureTheory.measureReal_nonneg
  have hs := sum_p0 B
  have h1 : ∑ j ∈ Finset.range (i+1), fairBits.real {ω | position ω (2*i) = position ω (2*j)} ≤ ∑ d ∈ Finset.range B, f d := by
    have : ∑ j ∈ Finset.range (i+1), fairBits.real {ω | position ω (2*i) = position ω (2*j)} = ∑ j ∈ Finset.range (i+1), f (i+1-1-j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_range.1 hj
      rw [show i+1-1-j = i-j by omega, hf]; simp only
      rw [← pair_real j i (by omega)]; congr 1; ext ω; exact eq_comm
    rw [this, Finset.sum_range_reflect]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun d _ _ => f0 d
  have h2 : ∑ j ∈ Finset.Ico (i+1) B, fairBits.real {ω | position ω (2*i) = position ω (2*j)} ≤ ∑ d ∈ Finset.range B, f d := by
    have : ∑ j ∈ Finset.Ico (i+1) B, fairBits.real {ω | position ω (2*i) = position ω (2*j)} = ∑ j ∈ (Finset.Ico (i+1) B).image (fun j => j - i), f j := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [pair_real i j (by have := (Finset.mem_Ico.1 hj).1; omega)]
      · intro a ha b hb hab
        have := (Finset.mem_Ico.1 (Finset.mem_coe.1 ha)).1; have := (Finset.mem_Ico.1 (Finset.mem_coe.1 hb)).1
        simp only at hab; omega
    rw [this]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun d _ _ => f0 d
    intro d hd
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hd
    have := Finset.mem_Ico.1 hj; exact Finset.mem_range.2 (by omega)
  rw [← Finset.sum_range_add_sum_Ico _ (by omega : i+1 ≤ B)]
  linarith

lemma good_det (ω : ℕ → Bool) (B b : ℕ) (H Q : ℝ) (hH : 0 ≤ H) (hb : (b:ℝ) * (2*H+1) ≤ B/16)
    (h1 : (((Finset.range B).filter fun i => ω (2*i) = ω (2*i+1)).card : ℝ) < 3/4*B)
    (h2 : (((Finset.range B ×ˢ Finset.range B).filter fun p => position ω (2*p.1) = position ω (2*p.2)).card : ℝ) < Q)
    (h3 : (((Finset.range B).filter fun i => H ≤ |(position ω (2*i) : ℝ)|).card : ℝ) < B/8) :
    ((B:ℝ)/16)^2 ≤ (ctr ω B b).card * Q := by
  classical
  let good := (Finset.range B).filter fun i => position ω (2*i) ∈ ctr ω B b ∧ ω (2*i) ≠ ω (2*i+1)
  let small := (Finset.range B).filter fun i => position ω (2*i) ∉ ctr ω B b ∧ ω (2*i) ≠ ω (2*i+1) ∧ |(position ω (2*i) : ℝ)| < H
  have hsmall : (small.card : ℝ) ≤ b * (2*H+1) := by
    let S := Finset.Icc (-⌊H⌋) ⌊H⌋
    have hmap : ∀ i ∈ small, position ω (2*i) ∈ S := by
      intro i hi
      have h := (Finset.mem_filter.1 hi).2.2.2
      rw [abs_lt] at h
      refine Finset.mem_Icc.2 ⟨?_, Int.le_floor.2 h.2.le⟩
      rw [neg_le]; apply Int.le_floor.2; push_cast; linarith
    have hc := Finset.card_le_mul_card_image_of_maps_to hmap b (fun x hx => by
      by_cases hxc : x ∈ ctr ω B b
      · rw [Finset.card_eq_zero.2]; · omega
        rw [Finset.filter_eq_empty_iff]; intro i hi h
        exact (Finset.mem_filter.1 hi).2.1 (h ▸ hxc)
      · by_contra hcon
        push Not at hcon
        have hsub : (small.filter fun i => position ω (2*i) = x) ⊆ lpS ω B x := by
          intro i hi
          have a := Finset.mem_filter.1 hi
          have c := Finset.mem_filter.1 a.1
          exact Finset.mem_filter.2 ⟨c.1, a.2, c.2.2.1⟩
        have hle := Finset.card_le_card hsub
        obtain ⟨i, hi⟩ := Finset.card_pos.1 (by omega : 0 < (small.filter fun i => position ω (2*i) = x).card)
        have a := Finset.mem_filter.1 hi
        exact hxc (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨i, (Finset.mem_filter.1 a.1).1, a.2⟩, by omega⟩))
    have hSc : (S.card : ℝ) ≤ 2*H+1 := by
      have h0 : 0 ≤ ⌊H⌋ := Int.floor_nonneg.2 hH
      have : (S.card : ℤ) = 2*⌊H⌋+1 := by rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]; ring
      have h' : (S.card : ℝ) = 2*(⌊H⌋:ℝ)+1 := by exact_mod_cast this
      rw [h']; linarith [Int.floor_le H]
    calc (small.card : ℝ) ≤ b * S.card := by exact_mod_cast hc
      _ ≤ _ := by gcongr
  have hcover : Finset.range B ⊆ ((Finset.range B).filter fun i => ω (2*i) = ω (2*i+1)) ∪ (((Finset.range B).filter fun i => H ≤ |(position ω (2*i) : ℝ)|) ∪ (small ∪ good)) := by
    intro i hi
    simp only [Finset.mem_union, Finset.mem_filter, small, good, hi, true_and]
    by_cases a : ω (2*i) = ω (2*i+1)
    · exact Or.inl a
    · by_cases c : H ≤ |(position ω (2*i) : ℝ)|
      · exact Or.inr (Or.inl c)
      · push Not at c
        by_cases d : position ω (2*i) ∈ ctr ω B b
        · exact Or.inr (Or.inr (Or.inr ⟨d, a⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨d, a, c⟩))
  have hcard := (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)) _))
  rw [Finset.card_range] at hcard
  have hcard' : (B:ℝ) ≤ (((Finset.range B).filter fun i => ω (2*i) = ω (2*i+1)).card : ℝ) + ((((Finset.range B).filter fun i => H ≤ |(position ω (2*i) : ℝ)|).card : ℝ) + ((small.card:ℝ) + good.card)) := by exact_mod_cast hcard
  have hgood : (B:ℝ)/16 ≤ good.card := by linarith
  have hg2 : (good.card : ℝ) = ∑ x ∈ ctr ω B b, ((lpS ω B x).card : ℝ) := by
    have := Finset.card_eq_sum_card_fiberwise (s := good) (t := ctr ω B b) (f := fun i => position ω (2*i)) (fun i hi => (Finset.mem_filter.1 hi).2.1)
    rw [this]; push_cast
    refine Finset.sum_congr rfl fun x hx => ?_
    congr 2; ext i
    simp only [good, lpS, Finset.mem_filter]
    constructor
    · rintro ⟨⟨a, _, c⟩, d⟩; exact ⟨a, d, c⟩
    · rintro ⟨a, d, c⟩; exact ⟨⟨a, d ▸ hx, c⟩, d⟩
  have hsq : ∑ x ∈ ctr ω B b, ((lpS ω B x).card : ℝ)^2 ≤ Q := by
    refine le_trans ?_ h2.le
    have : ∑ x ∈ ctr ω B b, (lpS ω B x).card^2 ≤ ((Finset.range B ×ˢ Finset.range B).filter fun p => position ω (2*p.1) = position ω (2*p.2)).card := by
      calc _ = ∑ x ∈ ctr ω B b, (lpS ω B x ×ˢ lpS ω B x).card := Finset.sum_congr rfl fun x _ => by rw [Finset.card_product, sq]
        _ = ((ctr ω B b).biUnion fun x => lpS ω B x ×ˢ lpS ω B x).card := by
            rw [Finset.card_biUnion]
            intro x _ y _ hxy
            rw [Function.onFun, Finset.disjoint_left]
            intro p hp hp'
            have a := (Finset.mem_filter.1 (Finset.mem_product.1 hp).1).2.1
            have c := (Finset.mem_filter.1 (Finset.mem_product.1 hp').1).2.1
            exact hxy (a.symm.trans c)
        _ ≤ _ := by
            refine Finset.card_le_card fun p hp => ?_
            obtain ⟨x, _, hp⟩ := Finset.mem_biUnion.1 hp
            have a := Finset.mem_filter.1 (Finset.mem_product.1 hp).1
            have c := Finset.mem_filter.1 (Finset.mem_product.1 hp).2
            exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨a.1, c.1⟩, a.2.1.trans c.2.1.symm⟩
    exact_mod_cast this
  have hcs := sq_sum_le_card_mul_sum_sq (s := ctr ω B b) (f := fun x => ((lpS ω B x).card : ℝ))
  rw [← hg2] at hcs
  calc ((B:ℝ)/16)^2 ≤ (good.card:ℝ)^2 := by gcongr
    _ ≤ _ := hcs
    _ ≤ _ := by gcongr

lemma good_prob (B b s : ℕ) (hB : 1 ≤ B) (hb : (b:ℝ) * (2*(10*Real.sqrt B)+1) ≤ B/16) (hs : (s:ℝ) * (60*(B*Real.sqrt B)) ≤ (B/16)^2) :
    fairBits.real {ω | (ctr ω B b).card < s} ≤ 5/6 := by
  classical
  have hB' : (0:ℝ) < B := by exact_mod_cast hB
  have hsq : 0 < Real.sqrt B := Real.sqrt_pos.2 hB'
  have hss : Real.sqrt B ^2 = B := Real.sq_sqrt hB'.le
  have hloop : ∀ i, fairBits.real {ω | ω (2*i) = ω (2*i+1)} = 1/2 := by
    intro i
    have hd : ∀ b, Dep (2*i+1) {ω | ω (2*i) = b} := fun b ω ω' h hx => by simp only [Set.mem_setOf_eq] at *; rw [← h _ (by omega)]; exact hx
    have e : {ω : ℕ → Bool | ω (2*i) = ω (2*i+1)} = ({ω | ω (2*i) = true} ∩ {ω | ω (2*i+1) = true}) ∪ ({ω | ω (2*i) = false} ∩ {ω | ω (2*i+1) = false}) := by
      ext ω; simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff]; cases ω (2*i) <;> cases ω (2*i+1) <;> simp
    have hu : ∀ b, fairBits.real {ω | ω (2*i) = b} = 1/2 := fun b => by
      have h1 := step_real (n := 2*i) (A := Set.univ) (fun _ _ _ _ => trivial) b
      rw [Set.univ_inter] at h1; rw [h1]; simp
    have hdd : Dep (2*i+2) ({ω : ℕ → Bool | ω (2*i) = false} ∩ {ω | ω (2*i+1) = false}) := fun ω ω' h hx => by
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff] at *; rw [← h _ (by omega), ← h _ (by omega)]; exact hx
    rw [e, MeasureTheory.measureReal_union _ (dep_meas hdd), step_real (hd _), step_real (hd _), hu, hu]; · norm_num
    rw [Set.disjoint_left]; rintro ω ⟨h1, _⟩ ⟨h2, _⟩; simp only [Set.mem_setOf_eq] at h1 h2; rw [h1] at h2; simp at h2
  have m1 := markov_count (Finset.range B) (fun i => {ω | ω (2*i) = ω (2*i+1)}) (fun i _ => dep_meas (n := 2*i+2) (fun ω ω' h hx => by
    simp only [Set.mem_setOf_eq] at *; rw [← h _ (by omega), ← h _ (by omega)]; exact hx)) (fun _ => 1) (fun _ => zero_le_one) (3/4*B) (by positivity)
  have m2 := markov_count (Finset.range B ×ˢ Finset.range B) (fun p => {ω | position ω (2*p.1) = position ω (2*p.2)}) (fun p _ => dep_meas (n := 2*p.1+2*p.2) (fun ω ω' h hx => by
    simp only [Set.mem_setOf_eq] at *; rw [← pos_congr ω ω' _ (fun i hi => h i (by omega)), ← pos_congr ω ω' _ (fun i hi => h i (by omega))]; exact hx)) (fun _ => 1) (fun _ => zero_le_one) (60*(B*Real.sqrt B)) (by positivity)
  have m3 := markov_count (Finset.range B) (fun i => {ω | 10*Real.sqrt B ≤ |(position ω (2*i) : ℝ)|}) (fun i _ => dep_meas (n := 2*i) (fun ω ω' h hx => by
    simp only [Set.mem_setOf_eq] at *; rw [← pos_congr ω ω' _ (fun i hi => h i (by omega))]; exact hx)) (fun _ => 1) (fun _ => zero_le_one) (B/8) (by positivity)
  simp only [one_mul, Set.indicator_apply, Set.mem_setOf_eq, Finset.sum_boole] at m1 m2 m3
  have m1' : (∑ i ∈ Finset.range B, fairBits.real {ω | ω (2*i) = ω (2*i+1)}) / (3/4*B) ≤ 2/3 := by
    simp only [hloop, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [div_le_iff₀ (by positivity)]; linarith
  have m2' : (∑ p ∈ Finset.range B ×ˢ Finset.range B, fairBits.real {ω | position ω (2*p.1) = position ω (2*p.2)}) / (60*(B*Real.sqrt B)) ≤ 1/12 := by
    rw [Finset.sum_product, div_le_iff₀ (by positivity)]
    have := pair_sum B
    nlinarith [mul_pos hB' hsq]
  have m3' : (∑ i ∈ Finset.range B, fairBits.real {ω | 10*Real.sqrt B ≤ |(position ω (2*i) : ℝ)|}) / (B/8) ≤ 1/12 := by
    rw [div_le_iff₀ (by positivity)]
    have : ∀ i ∈ Finset.range B, fairBits.real {ω | 10*Real.sqrt B ≤ |(position ω (2*i) : ℝ)|} ≤ (i:ℝ)/(50*B) := fun i _ => by
      refine (cheb (2*i) _ (by positivity)).trans (le_of_eq ?_)
      rw [mul_pow, hss]; push_cast; field_simp; ring
    refine (Finset.sum_le_sum this).trans ?_
    rw [← Finset.sum_div]
    have hg : ∑ i ∈ Finset.range B, (i:ℝ) ≤ B*B/2 := by
      have := Finset.sum_range_id_mul_two B
      have h' : (∑ i ∈ Finset.range B, (i:ℝ)) * 2 = B * (B-1:ℕ) := by
        have h9 := congrArg (Nat.cast : ℕ → ℝ) this
        simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat] using h9
      have h'' : ((B-1:ℕ):ℝ) ≤ B := by exact_mod_cast Nat.sub_le _ _
      nlinarith
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hsub : {ω | (ctr ω B b).card < s} ⊆ {ω | 3/4*(B:ℝ) ≤ (((Finset.range B).filter fun i => ω (2*i) = ω (2*i+1)).card : ℝ)} ∪
     ({ω | 60*(B*Real.sqrt B) ≤ (((Finset.range B ×ˢ Finset.range B).filter fun p => position ω (2*p.1) = position ω (2*p.2)).card : ℝ)} ∪
      {ω | (B:ℝ)/8 ≤ (((Finset.range B).filter fun i => 10*Real.sqrt B ≤ |(position ω (2*i) : ℝ)|).card : ℝ)}) := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_union, not_or, Set.mem_setOf_eq, not_le] at hcon hω
    have := good_det ω B b _ _ (by positivity) hb hcon.1 hcon.2.1 hcon.2.2
    have h1 : ((ctr ω B b).card:ℝ) < s := by exact_mod_cast hω
    have h2 : 0 < 60*(B*Real.sqrt B) := by positivity
    nlinarith
  have a1 := (MeasureTheory.measureReal_mono (μ := fairBits) hsub (MeasureTheory.measure_ne_top _ _)).trans (MeasureTheory.measureReal_union_le _ _)
  have a2 := MeasureTheory.measureReal_union_le (μ := fairBits) {ω | 60*(B*Real.sqrt B) ≤ (((Finset.range B ×ˢ Finset.range B).filter fun p => position ω (2*p.1) = position ω (2*p.2)).card : ℝ)}
      {ω | (B:ℝ)/8 ≤ (((Finset.range B).filter fun i => 10*Real.sqrt B ≤ |(position ω (2*i) : ℝ)|).card : ℝ)}
  linarith

/-- A depends only on coordinates in S -/
def DepS (S : Finset ℕ) (A : Set (ℕ → Bool)) : Prop := ∀ ω ω' : ℕ → Bool, (∀ i ∈ S, ω i = ω' i) → (ω ∈ A → ω' ∈ A)

lemma depS_dep {S : Finset ℕ} {A : Set (ℕ → Bool)} (h : DepS S A) : Dep (S.sup id + 1) A := fun ω ω' h' hx =>
  h ω ω' (fun i hi => h' i (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))) hx

lemma depS_meas {S : Finset ℕ} {A : Set (ℕ → Bool)} (h : DepS S A) : MeasurableSet A := dep_meas (depS_dep h)

lemma depS_mono {S S' : Finset ℕ} {A : Set (ℕ → Bool)} (h : DepS S A) (hs : S ⊆ S') : DepS S' A :=
  fun ω ω' h' => h ω ω' fun i hi => h' i (hs hi)

lemma indep_real {S S' : Finset ℕ} {A A' : Set (ℕ → Bool)} (hS : Disjoint S S') (hA : DepS S A) (hA' : DepS S' A') :
    fairBits.real (A ∩ A') = fairBits.real A * fairBits.real A' := by
  have hind : ProbabilityTheory.iIndepFun (fun (i : ℕ) (ω : ℕ → Bool) => ω i) fairBits := by
    unfold fairBits
    exact ProbabilityTheory.iIndepFun_infinitePi (X := fun (_ : ℕ) (b : Bool) => b) (fun _ => measurable_id)
  have h := hind.indepFun_finset S S' hS (fun i => measurable_pi_apply i)
  have key : ∀ {S : Finset ℕ} {A : Set (ℕ → Bool)}, DepS S A → A = (fun (ω : ℕ → Bool) (i : S) => ω i) ⁻¹' ((fun (ω : ℕ → Bool) (i : S) => ω i) '' A) := by
    intro S A hA
    ext ω; constructor
    · intro h; exact ⟨ω, h, rfl⟩
    · rintro ⟨ω', h1, h2⟩
      exact hA ω' ω (fun i hi => congrFun h2 ⟨i, hi⟩) h1
  have := h.measure_inter_preimage_eq_mul ((fun (ω : ℕ → Bool) (i : S) => ω i) '' A) ((fun (ω : ℕ → Bool) (i : S') => ω i) '' A')
    (Set.toFinite _).measurableSet (Set.toFinite _).measurableSet
  rw [← key hA, ← key hA'] at this
  rw [MeasureTheory.measureReal_def, this, ENNReal.toReal_mul]; rfl


/-- number of true hidden bits at centre x -/
def YY (I : ℤ → Finset ℕ) (a : ℕ → Bool) (x : ℤ) : ℕ := ((I x).filter fun i => a i = true).card

def hit (I : ℤ → Finset ℕ) (u : ℤ → ℕ) (G : Finset ℤ) (r : ℕ) : Set (ℕ → Bool) := {a | ∃ x ∈ G, u x + YY I a x = r}

lemma YY_congr (I : ℤ → Finset ℕ) (a a' : ℕ → Bool) (x : ℤ) (h : ∀ i ∈ I x, a i = a' i) : YY I a x = YY I a' x := by
  unfold YY; congr 1; exact Finset.filter_congr fun i hi => by rw [h i hi]

lemma hit_dep (I : ℤ → Finset ℕ) (u : ℤ → ℕ) (G : Finset ℤ) (r : ℕ) : DepS (G.biUnion I) (hit I u G r) := by
  rintro a a' h ⟨x, hx, h1⟩
  exact ⟨x, hx, by rw [← YY_congr I a a' x fun i hi => h i (Finset.mem_biUnion.2 ⟨x, hx, hi⟩)]; exact h1⟩

lemma bi_disj {I : ℤ → Finset ℕ} {X : Finset ℤ} (hI : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint (I x) (I y)) {G G' : Finset ℤ} (hG : G ⊆ X) (hG' : G' ⊆ X)
    (h : Disjoint G G') : Disjoint (G.biUnion I) (G'.biUnion I) := by
  rw [Finset.disjoint_biUnion_left]; intro x hx
  rw [Finset.disjoint_biUnion_right]; intro y hy
  exact hI x (hG hx) y (hG' hy) (fun e => Finset.disjoint_left.1 h hx (e ▸ hy))

/-- hypotheses packaged: point probabilities between c and C for targets r in J and x in X -/
lemma hit_upper (I : ℤ → Finset ℕ) (u : ℤ → ℕ) (G : Finset ℤ) (r : ℕ) (C : ℝ) (hC : ∀ x ∈ G, fairBits.real (hit I u {x} r) ≤ C) :
    fairBits.real (hit I u G r) ≤ G.card * C := by
  have : hit I u G r ⊆ ⋃ x ∈ G, hit I u {x} r := by
    rintro a ⟨x, hx, h⟩; simp only [Set.mem_iUnion]; exact ⟨x, hx, x, Finset.mem_singleton_self x, h⟩
  refine (MeasureTheory.measureReal_mono this (MeasureTheory.measure_ne_top _ _)).trans ((MeasureTheory.measureReal_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ C hC).trans (by simp)

lemma real_union_inter (A B : Set (ℕ → Bool)) (hB : MeasurableSet B) : fairBits.real (A ∪ B) = fairBits.real A + fairBits.real B - fairBits.real (A ∩ B) := by
  have := MeasureTheory.measureReal_union_add_inter (μ := fairBits) (s := A) hB
  linarith

lemma hit_lower (I : ℤ → Finset ℕ) (u : ℤ → ℕ) (X : Finset ℤ) (hI : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint (I x) (I y)) (r : ℕ) (c C : ℝ) (hc0 : 0 ≤ c)
    (hC : ∀ x ∈ X, fairBits.real (hit I u {x} r) ≤ C) (hc : ∀ x ∈ X, c ≤ fairBits.real (hit I u {x} r)) (G : Finset ℤ) (hG : G ⊆ X) (h1 : (G.card:ℝ) * C ≤ 1) (hC0 : 0 ≤ C) :
    G.card * c * (1 - G.card * C) ≤ fairBits.real (hit I u G r) := by
  classical
  induction G using Finset.induction_on with
  | empty => simp
  | insert x G hx ih =>
    have hxX := hG (Finset.mem_insert_self x G)
    have hGX : G ⊆ X := fun y hy => hG (Finset.mem_insert_of_mem hy)
    rw [Finset.card_insert_of_notMem hx] at h1 ⊢
    push_cast at h1 ⊢
    have h1' : (G.card:ℝ) * C ≤ 1 := by linarith
    have ih' := ih hGX h1'
    have hU : hit I u (insert x G) r = hit I u {x} r ∪ hit I u G r := by
      ext a; simp [hit]
    have hdis : Disjoint ({x} : Finset ℤ) G := Finset.disjoint_singleton_left.2 hx
    rw [hU, real_union_inter _ _ (depS_meas (hit_dep _ _ _ _)), indep_real (bi_disj hI (Finset.singleton_subset_iff.2 hxX) hGX hdis) (hit_dep _ _ _ _) (hit_dep _ _ _ _)]
    have hu := hit_upper I u G r C (fun y hy => hC y (hGX hy))
    have hp := hc x hxX
    set p := fairBits.real (hit I u {x} r)
    set h := fairBits.real (hit I u G r)
    have hg : (0:ℝ) ≤ G.card := by positivity
    have e1 : c * (1 - G.card*C) ≤ p * (1 - h) := mul_le_mul hp (by linarith) (by linarith) (hc0.trans hp)
    nlinarith [mul_nonneg (mul_nonneg hg hc0) hC0, mul_nonneg hc0 hC0]

lemma hit_two (I : ℤ → Finset ℕ) (u : ℤ → ℕ) (X : Finset ℤ) (hI : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint (I x) (I y)) (r r' : ℕ) (hr : r ≠ r') (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ x ∈ X, fairBits.real (hit I u {x} r) ≤ C) (hC' : ∀ x ∈ X, fairBits.real (hit I u {x} r') ≤ C) (G : Finset ℤ) (hG : G ⊆ X) :
    fairBits.real (hit I u G r ∩ hit I u G r') ≤ (G.card * C)^2 := by
  have : hit I u G r ∩ hit I u G r' ⊆ ⋃ p ∈ G ×ˢ G, (hit I u {p.1} r ∩ hit I u {p.2} r') := by
    rintro a ⟨⟨x, hx, h⟩, ⟨y, hy, h'⟩⟩; simp only [Set.mem_iUnion]
    exact ⟨(x, y), Finset.mem_product.2 ⟨hx, hy⟩, ⟨x, Finset.mem_singleton_self x, h⟩, ⟨y, Finset.mem_singleton_self y, h'⟩⟩
  refine (MeasureTheory.measureReal_mono this (MeasureTheory.measure_ne_top _ _)).trans ((MeasureTheory.measureReal_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ (C*C) fun p hp => ?_).trans (by rw [Finset.card_product, nsmul_eq_mul]; push_cast; exact le_of_eq (by ring))
  have hp' := Finset.mem_product.1 hp
  by_cases h : p.1 = p.2
  · have : hit I u {p.1} r ∩ hit I u {p.2} r' = ∅ := by
      ext a; simp only [hit, h, Finset.mem_singleton, exists_eq_left, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2⟩; exact hr (h1.symm.trans h2)
    rw [this, MeasureTheory.measureReal_empty]; positivity
  · rw [indep_real (bi_disj hI (Finset.singleton_subset_iff.2 (hG hp'.1)) (Finset.singleton_subset_iff.2 (hG hp'.2)) (by simpa using h)) (hit_dep _ _ _ _) (hit_dep _ _ _ _)]
    exact mul_le_mul (hC _ (hG hp'.1)) (hC' _ (hG hp'.2)) MeasureTheory.measureReal_nonneg hC0

/-- r is attained at least k times in G -/
def many (I : ℤ → Finset ℕ) (u : ℤ → ℕ) (k : ℕ) (G : Finset ℤ) (r : ℕ) : Set (ℕ → Bool) := {a | k ≤ (G.filter fun x => u x + YY I a x = r).card}

/-- subblock events: there are A_r ⊆ many with product bounds -/
lemma blocks (I : ℤ → Finset ℕ) (u : ℤ → ℕ) (X : Finset ℤ) (hI : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint (I x) (I y)) (J : Finset ℕ) (c C : ℝ) (hc0 : 0 ≤ c) (hC0 : 0 ≤ C)
    (hC : ∀ r ∈ J, ∀ x ∈ X, fairBits.real (hit I u {x} r) ≤ C) (hc : ∀ r ∈ J, ∀ x ∈ X, c ≤ fairBits.real (hit I u {x} r)) (s : ℕ) (hs : (s:ℝ) * C ≤ 1/2) (k : ℕ) :
    ∀ G ⊆ X, G.card = k * s → ∃ A : ℕ → Set (ℕ → Bool), (∀ r, DepS (G.biUnion I) (A r)) ∧ (∀ r, A r ⊆ many I u k G r) ∧
      (∀ r ∈ J, (s*c/2)^k ≤ fairBits.real (A r)) ∧ (∀ r ∈ J, ∀ r' ∈ J, r ≠ r' → fairBits.real (A r ∩ A r') ≤ ((s*C)^2)^k) := by
  classical
  induction k with
  | zero =>
    intro G _ _
    exact ⟨fun _ => Set.univ, fun _ _ _ _ _ => trivial, fun _ _ _ => Nat.zero_le _, fun _ _ => by simp, fun _ _ _ _ _ => by simp⟩
  | succ k ih =>
    intro G hG hcard
    obtain ⟨G1, hG1, hc1⟩ := Finset.exists_subset_card_eq (s := G) (n := s) (by rw [hcard]; nlinarith)
    have hc2 : (G \ G1).card = k * s := by rw [Finset.card_sdiff_of_subset hG1, hcard, hc1, add_mul, one_mul]; omega
    obtain ⟨A, a1, a2, a3, a4⟩ := ih (G \ G1) (Finset.sdiff_subset.trans hG) hc2
    have hdis := bi_disj hI (hG1.trans hG) (Finset.sdiff_subset.trans hG) Finset.disjoint_sdiff
    have dint : ∀ {S : Finset ℕ} {P Q : Set (ℕ → Bool)}, DepS S P → DepS S Q → DepS S (P ∩ Q) := fun hP hQ ω ω' h hx => ⟨hP ω ω' h hx.1, hQ ω ω' h hx.2⟩
    refine ⟨fun r => hit I u G1 r ∩ A r, fun r => dint (depS_mono (hit_dep _ _ _ _) (Finset.biUnion_subset_biUnion_of_subset_left _ hG1)) (depS_mono (a1 r) (Finset.biUnion_subset_biUnion_of_subset_left _ Finset.sdiff_subset)), ?_, ?_, ?_⟩
    · rintro r a ⟨⟨x, hx, h1⟩, h2⟩
      have h3 := a2 r h2
      unfold many at h3 ⊢
      simp only [Set.mem_setOf_eq] at h3 ⊢
      have hsub : insert x ((G \ G1).filter fun x => u x + YY I a x = r) ⊆ G.filter fun x => u x + YY I a x = r := by
        intro y hy
        rcases Finset.mem_insert.1 hy with rfl | hy
        · exact Finset.mem_filter.2 ⟨hG1 hx, h1⟩
        · have := Finset.mem_filter.1 hy; exact Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 this.1).1, this.2⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (fun h => (Finset.mem_sdiff.1 (Finset.mem_filter.1 h).1).2 hx)] at this
      omega
    · intro r hr
      rw [indep_real hdis (hit_dep _ _ _ _) (a1 r), pow_succ']
      have := hit_lower I u X hI r c C hc0 (hC r hr) (hc r hr) G1 (hG1.trans hG) (by rw [hc1]; linarith) hC0
      rw [hc1] at this
      have h0 : 0 ≤ (s:ℝ)*c := by positivity
      exact mul_le_mul (by nlinarith) (a3 r hr) (by positivity) MeasureTheory.measureReal_nonneg
    · intro r hr r' hr' hrr
      have e : (hit I u G1 r ∩ A r) ∩ (hit I u G1 r' ∩ A r') = (hit I u G1 r ∩ hit I u G1 r') ∩ (A r ∩ A r') := by
        ext a; simp only [Set.mem_inter_iff]; tauto
      simp only
      rw [e, indep_real hdis (dint (hit_dep _ _ _ _) (hit_dep _ _ _ _)) (dint (a1 r) (a1 r')), pow_succ']
      have := hit_two I u X hI r r' hrr C hC0 (hC r hr) (hC r' hr') G1 (hG1.trans hG)
      rw [hc1] at this
      exact mul_le_mul this (a4 r hr r' hr' hrr) MeasureTheory.measureReal_nonneg (by positivity)

lemma bonf (J : Finset ℕ) (A : ℕ → Set (ℕ → Bool)) (hm : ∀ r, MeasurableSet (A r)) (p B : ℝ) (hB : 0 ≤ B) (h1 : ∀ r ∈ J, p ≤ fairBits.real (A r))
    (h2 : ∀ r ∈ J, ∀ r' ∈ J, r ≠ r' → fairBits.real (A r ∩ A r') ≤ B) : J.card * p - J.card^2 * B ≤ fairBits.real (⋃ r ∈ J, A r) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert x J hx ih =>
    have ih' := ih (fun r hr => h1 r (Finset.mem_insert_of_mem hr)) (fun r hr r' hr' => h2 r (Finset.mem_insert_of_mem hr) r' (Finset.mem_insert_of_mem hr'))
    rw [Finset.set_biUnion_insert, Set.union_comm, real_union_inter _ _ (hm x), Finset.card_insert_of_notMem hx]
    have h3 : fairBits.real ((⋃ r ∈ J, A r) ∩ A x) ≤ J.card * B := by
      rw [Set.iUnion₂_inter]
      refine (MeasureTheory.measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ B fun r hr => ?_).trans (by simp))
      exact h2 r (Finset.mem_insert_of_mem hr) x (Finset.mem_insert_self _ _) (fun e => hx (e ▸ hr))
    have h4 := h1 x (Finset.mem_insert_self _ _)
    push_cast
    have : (0:ℝ) ≤ J.card := by positivity
    nlinarith [mul_nonneg this hB]

/-- main conditional estimate, by pulling out groups one at a time -/
lemma groups (I : ℤ → Finset ℕ) (u : ℤ → ℕ) (b q V s k : ℕ) (hV : 1 ≤ V) (hsk : 1 ≤ k * s) (tgt : ℕ → Finset ℕ) (htq : ∀ v, (tgt v).card = q) (ht1 : ∀ v, ∀ r ∈ tgt v, 1 ≤ r) (c C : ℝ) (hc0 : 0 ≤ c) (hC0 : 0 ≤ C)
    (hs : (s:ℝ) * C ≤ 1/2) (X0 : Finset ℤ) (hI : ∀ x ∈ X0, ∀ y ∈ X0, x ≠ y → Disjoint (I x) (I y)) (w : ℤ → ℕ) (hw : ∀ x ∈ X0, w x < V)
    (hC : ∀ x ∈ X0, ∀ r ∈ tgt (w x), fairBits.real (hit I u {x} r) ≤ C) (hc : ∀ x ∈ X0, ∀ r ∈ tgt (w x), c ≤ fairBits.real (hit I u {x} r))
    (D : ℕ) : ∀ X ⊆ X0, D * (k*s) + V * (k*s) ≤ X.card →
      fairBits.real {a | ∀ r, 1 ≤ r → (X.filter fun x => u x + YY I a x = r).card < k} ≤ Real.exp (-(D * (q * (s*c/2)^k - q^2 * ((s*C)^2)^k))) := by
  classical
  induction D with
  | zero => intro X _ _; simp only [Nat.cast_zero, zero_mul, neg_zero, Real.exp_zero]; exact MeasureTheory.measureReal_le_one
  | succ D ih =>
    intro X hX hcard
    have hpig : ∃ v ∈ Finset.range V, k*s ≤ (X.filter fun x => w x = v).card :=
      Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to (fun x hx => Finset.mem_range.2 (hw x (hX hx))) ⟨0, Finset.mem_range.2 hV⟩ (by rw [Finset.card_range]; nlinarith)
    obtain ⟨v, _, hv⟩ := hpig
    obtain ⟨G, hG, hGc⟩ := Finset.exists_subset_card_eq hv
    have hGX : G ⊆ X := hG.trans (Finset.filter_subset _ _)
    have hGw : ∀ x ∈ G, w x = v := fun x hx => (Finset.mem_filter.1 (hG hx)).2
    obtain ⟨A, a1, a2, a3, a4⟩ := blocks I u G (fun x hx y hy => hI x (hX (hGX hx)) y (hX (hGX hy))) (tgt v) c C hc0 hC0
      (fun r hr x hx => hC x (hX (hGX hx)) r (by rw [hGw x hx]; exact hr)) (fun r hr x hx => hc x (hX (hGX hx)) r (by rw [hGw x hx]; exact hr)) s hs k G subset_rfl hGc
    have hb := bonf (tgt v) A (fun r => depS_meas (a1 r)) _ _ (by positivity) a3 a4
    rw [htq] at hb
    set π := (q:ℝ) * (s*c/2)^k - q^2 * ((s*C)^2)^k with hπ
    set UU := ⋃ r ∈ tgt v, A r with hUU
    have hUd : DepS (G.biUnion I) UUᶜ := by
      intro ω ω' h hx hx'
      apply hx
      simp only [hUU, Set.mem_iUnion] at hx' ⊢
      obtain ⟨r, hr, h1⟩ := hx'
      exact ⟨r, hr, a1 r ω' ω (fun i hi => (h i hi).symm) h1⟩
    have hRd : DepS ((X \ G).biUnion I) {a | ∀ r, 1 ≤ r → ((X \ G).filter fun x => u x + YY I a x = r).card < k} := by
      intro ω ω' h hx r hr1
      have := hx r hr1
      rwa [Finset.filter_congr (q := fun x => u x + YY I ω' x = r)] at this
      intro x hx'
      rw [YY_congr I ω ω' x fun i hi => h i (Finset.mem_biUnion.2 ⟨x, hx', hi⟩)]
    have hsub : {a | ∀ r, 1 ≤ r → (X.filter fun x => u x + YY I a x = r).card < k} ⊆ UUᶜ ∩ {a | ∀ r, 1 ≤ r → ((X \ G).filter fun x => u x + YY I a x = r).card < k} := by
      intro a ha
      refine ⟨fun hx => ?_, fun r hr1 => lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)) (ha r hr1)⟩
      simp only [hUU, Set.mem_iUnion] at hx
      obtain ⟨r, hr, h1⟩ := hx
      have h2 := a2 r h1
      have h3 := ha r (ht1 v r hr)
      have h4 := Finset.card_le_card (Finset.filter_subset_filter (fun x => u x + YY I a x = r) hGX)
      unfold many at h2; simp only [Set.mem_setOf_eq] at h2; omega
    have hXG : (X \ G).card = X.card - k*s := by rw [Finset.card_sdiff_of_subset hGX, hGc]
    have ih' := ih (X \ G) (Finset.sdiff_subset.trans hX) (by rw [hXG]; rw [add_mul, one_mul] at hcard; omega)
    have hUm : MeasurableSet UU := by
      have := (depS_meas hUd).compl; rwa [compl_compl] at this
    have hcomp : fairBits.real UUᶜ ≤ Real.exp (-π) := by
      rw [MeasureTheory.probReal_compl_eq_one_sub hUm]
      linarith [Real.add_one_le_exp (-π)]
    calc _ ≤ _ := MeasureTheory.measureReal_mono hsub (MeasureTheory.measure_ne_top _ _)
      _ = fairBits.real UUᶜ * fairBits.real {a | ∀ r, 1 ≤ r → ((X \ G).filter fun x => u x + YY I a x = r).card < k} :=
          indep_real (bi_disj hI (hGX.trans hX) (Finset.sdiff_subset.trans hX) Finset.disjoint_sdiff) hUd hRd
      _ ≤ Real.exp (-π) * Real.exp (-(D * π)) := mul_le_mul hcomp ih' MeasureTheory.measureReal_nonneg (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; push_cast; ring

lemma YY_binom (S : Finset ℕ) (y : ℕ) : fairBits.real {a : ℕ → Bool | (S.filter fun i => a i = true).card = y} = (S.card.choose y : ℝ) * (1/2)^S.card := by
  classical
  induction S using Finset.induction_on generalizing y with
  | empty =>
    rcases y with _ | y
    · simp
    · have : {a : ℕ → Bool | ((∅ : Finset ℕ).filter fun i => a i = true).card = y+1} = ∅ := by ext a; simp
      rw [this]; simp
  | insert x S hx ih =>
    have hd : ∀ y, DepS S {a : ℕ → Bool | (S.filter fun i => a i = true).card = y} := fun y ω ω' h h1 => by
      simp only [Set.mem_setOf_eq] at *
      rw [← h1]; congr 1; exact Finset.filter_congr fun i hi => by rw [h i hi]
    have hx1 : ∀ b, DepS {x} {a : ℕ → Bool | a x = b} := fun b ω ω' h h1 => by
      simp only [Set.mem_setOf_eq] at *; rw [← h x (Finset.mem_singleton_self x)]; exact h1
    have hu : ∀ b, fairBits.real {ω : ℕ → Bool | ω x = b} = 1/2 := fun b => by
      have h1 := step_real (n := x) (A := Set.univ) (fun _ _ _ _ => trivial) b
      rw [Set.univ_inter] at h1; rw [h1]; simp
    have hdis : Disjoint S {x} := Finset.disjoint_singleton_right.2 hx
    rw [Finset.card_insert_of_notMem hx]
    rcases y with _ | y
    · have e : {a : ℕ → Bool | ((insert x S).filter fun i => a i = true).card = 0} = {a | (S.filter fun i => a i = true).card = 0} ∩ {a | a x = false} := by
        ext a; simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Finset.filter_insert]
        cases h : a x <;> simp [hx]
      rw [e, indep_real hdis (hd 0) (hx1 _), ih, hu]; simp [pow_succ]
    · have e : {a : ℕ → Bool | ((insert x S).filter fun i => a i = true).card = y+1} = ({a | (S.filter fun i => a i = true).card = y+1} ∩ {a | a x = false}) ∪ ({a | (S.filter fun i => a i = true).card = y} ∩ {a | a x = true}) := by
        ext a; simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_union, Finset.filter_insert]
        cases h : a x <;> simp [hx]
      rw [e, MeasureTheory.measureReal_union, indep_real hdis (hd _) (hx1 _), indep_real hdis (hd _) (hx1 _), ih, ih, hu, hu, Nat.choose_succ_succ]
      · push_cast; ring
      · rw [Set.disjoint_left]; rintro ω ⟨_, h1⟩ ⟨_, h2⟩; simp only [Set.mem_setOf_eq] at h1 h2; rw [h1] at h2; simp at h2
      · exact (depS_meas (hd _)).inter (depS_meas (hx1 _))

lemma cb_low (j : ℕ) (hj : 1 ≤ j) : 16^j ≤ (j.centralBinom)^2 * (4*j) := by
  induction j, hj using Nat.le_induction with
  | base => simp [Nat.centralBinom]
  | succ n hn ih =>
    have h := Nat.succ_mul_centralBinom_succ n
    have : (n+1)^2 * 16^(n+1) ≤ (n+1)^2 * ((n+1).centralBinom^2 * (4*(n+1))) := by
      calc (n+1)^2 * 16^(n+1) = 16^n * (16*(n+1)^2) := by ring
        _ ≤ (n.centralBinom^2 * (4*n)) * (16*(n+1)^2) := Nat.mul_le_mul_right _ ih
        _ = (n.centralBinom^2 * (n+1)) * (4*(4*n*(n+1)) *4) := by ring
        _ ≤ (n.centralBinom^2 * (n+1)) * (4*((2*n+1)^2)*4) := by gcongr; nlinarith
        _ = ((n+1) * (n+1).centralBinom)^2 * (4*(n+1)) := by rw [h]; ring
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left this (by positivity)

lemma choose_near (β t : ℕ) (hβ : 1 ≤ β) (ht : t ≤ β) : (1 - (t:ℝ)^2/β) * β.centralBinom ≤ ((2*β).choose (β+t) : ℝ) := by
  have hβ' : (0:ℝ) < β := by exact_mod_cast hβ
  induction t with
  | zero => simp [Nat.centralBinom]
  | succ t ih =>
    have ih' := ih (by omega)
    have h := Nat.choose_succ_right_eq (2*β) (β+t)
    have h' : ((2*β).choose (β+t+1) : ℝ) * (β+t+1) = ((2*β).choose (β+t) : ℝ) * (β-t) := by
      rw [show 2*β-(β+t) = β - t by omega] at h
      have : (((β - t : ℕ)):ℝ) = β - t := Nat.cast_sub (by omega)
      rw [← this]; exact_mod_cast h
    have ht' : (t:ℝ)+1 ≤ β := by exact_mod_cast ht
    set P := ((2*β).choose (β+t) : ℝ) with hP
    set Q := ((2*β).choose (β+t+1) : ℝ)
    have hP0 : 0 ≤ P := by positivity
    have hP1 : P ≤ β.centralBinom := by rw [hP, Nat.centralBinom]; exact_mod_cast Nat.choose_le_centralBinom _ _
    have hs : P - Q ≤ P * ((2*t+1)/β) := by
      have e : (P - Q) * (β+t+1) = P*(2*t+1) := by linear_combination -h'
      have hle : P - Q = P*(2*t+1)/(β+t+1) := by rw [eq_div_iff (by positivity)]; exact e
      rw [hle, mul_div_assoc]; gcongr; linarith
    have h2 : P * ((2*t+1)/β) ≤ β.centralBinom * ((2*t+1)/β) := by gcongr
    rw [← add_assoc]
    have e3 : (1 - ((t+1:ℕ):ℝ)^2/β) * β.centralBinom = (1 - (t:ℝ)^2/β) * β.centralBinom - β.centralBinom * ((2*t+1)/β) := by push_cast; field_simp; ring
    rw [e3]; linarith

/-- point probabilities near the centre -/
lemma point_prob (β q : ℕ) (hβ : 1 ≤ β) (hq : 2*q^2 ≤ β) (S : Finset ℕ) (hS : S.card = 2*β) (y : ℕ) (h1 : β ≤ y + q) (h2 : y ≤ β + q) :
    1/(4*Real.sqrt β) ≤ fairBits.real {a : ℕ → Bool | (S.filter fun i => a i = true).card = y} ∧
    fairBits.real {a : ℕ → Bool | (S.filter fun i => a i = true).card = y} ≤ 1/Real.sqrt β := by
  have hβ' : (0:ℝ) < β := by exact_mod_cast hβ
  have hsq : 0 < Real.sqrt β := Real.sqrt_pos.2 hβ'
  have e4 : ((1/2:ℝ))^(2*β) = (1/4)^β := by rw [pow_mul]; norm_num
  rw [YY_binom, hS, e4]
  have hqβ : q ≤ β := by nlinarith
  constructor
  · have hc : 1/(2*Real.sqrt β) ≤ (β.centralBinom:ℝ) * (1/4)^β := by
      rw [div_le_iff₀ (by positivity)]
      refine le_of_sq_le_sq ?_ (by positivity) |> fun h => h
      have h := cb_low β hβ
      have h' : (16:ℝ)^β ≤ (β.centralBinom:ℝ)^2*(4*β) := by exact_mod_cast h
      calc (1:ℝ)^2 = 16^β * (1/16)^β := by rw [← mul_pow]; norm_num
        _ ≤ ((β.centralBinom:ℝ)^2*(4*β)) * (1/16)^β := by gcongr
        _ = ((β.centralBinom:ℝ) * (1/4)^β * (2*Real.sqrt β))^2 := by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hβ'.le, ← pow_mul, mul_comm β 2, pow_mul]; norm_num; ring
    have hn : (1/2) * (β.centralBinom:ℝ) ≤ ((2*β).choose y : ℝ) := by
      have key : ∀ t ≤ q, (1/2) * (β.centralBinom:ℝ) ≤ ((2*β).choose (β+t) : ℝ) := by
        intro t ht
        refine le_trans ?_ (choose_near β t hβ (ht.trans hqβ))
        have : (t:ℝ)^2/β ≤ 1/2 := by
          rw [div_le_iff₀ hβ']
          have : (2:ℝ)*q^2 ≤ β := by exact_mod_cast hq
          have : (t:ℝ) ≤ q := by exact_mod_cast ht
          nlinarith [(by positivity : (0:ℝ) ≤ t)]
        gcongr; linarith
      rcases le_total β y with h | h
      · have := key (y-β) (by omega); rwa [show β + (y-β) = y by omega] at this
      · have := key (β-y) (by omega)
        rwa [← Nat.choose_symm (by omega : β+(β-y) ≤ 2*β), show 2*β - (β+(β-y)) = y by omega] at this
    calc 1/(4*Real.sqrt β) = (1/2) * (1/(2*Real.sqrt β)) := by field_simp; norm_num
      _ ≤ (1/2) * ((β.centralBinom:ℝ) * (1/4)^β) := by gcongr
      _ = ((1/2) * (β.centralBinom:ℝ)) * (1/4)^β := by ring
      _ ≤ _ := by gcongr
  · have h := p0_upper β
    rw [p0_even] at h
    calc _ ≤ (β.centralBinom:ℝ) * (1/4)^β := by gcongr; exact_mod_cast Nat.choose_le_centralBinom _ _
      _ ≤ _ := h
      _ ≤ _ := by apply one_div_le_one_div_of_le hsq; apply Real.sqrt_le_sqrt; linarith

/-- rerandomise orientations of hidden blocks -/
def phi (H : Finset ℕ) (ω a : ℕ → Bool) : ℕ → Bool := fun j => if j/2 ∈ H then (if j % 2 = 0 then a (j/2) else !(a (j/2))) else ω j

lemma phi_even (H : Finset ℕ) (ω a : ℕ → Bool) (i : ℕ) : phi H ω a (2*i) = if i ∈ H then a i else ω (2*i) := by
  unfold phi; rw [show 2*i/2 = i by omega, show 2*i%2 = 0 by omega]; simp
lemma phi_odd (H : Finset ℕ) (ω a : ℕ → Bool) (i : ℕ) : phi H ω a (2*i+1) = if i ∈ H then !(a i) else ω (2*i+1) := by
  unfold phi; rw [show (2*i+1)/2 = i by omega, show (2*i+1)%2 = 1 by omega]; simp

lemma phi_pos (H : Finset ℕ) (ω a : ℕ → Bool) (hH : ∀ i ∈ H, ω (2*i) ≠ ω (2*i+1)) (i : ℕ) : position (phi H ω a) (2*i) = position ω (2*i) := by
  induction i with
  | zero => simp [pos_zero]
  | succ i ih =>
    rw [show 2*(i+1) = 2*i+1+1 by ring, pos_succ, pos_succ, ih, pos_succ, pos_succ, phi_even, phi_odd]
    by_cases h : i ∈ H
    · have := hH i h
      rw [if_pos h, if_pos h]; revert this
      cases ω (2*i) <;> cases ω (2*i+1) <;> cases a i <;> simp
    · rw [if_neg h, if_neg h]

/-- skeleton: even positions and loop indicators -/
def skel (ω : ℕ → Bool) : (ℕ → ℤ) × (ℕ → Bool) := (fun i => position ω (2*i), fun i => decide (ω (2*i) ≠ ω (2*i+1)))

lemma phi_skel (H : Finset ℕ) (ω a : ℕ → Bool) (hH : ∀ i ∈ H, ω (2*i) ≠ ω (2*i+1)) : skel (phi H ω a) = skel ω := by
  unfold skel; congr 1
  · funext i; exact phi_pos H ω a hH i
  · funext i; rw [phi_even, phi_odd]
    by_cases h : i ∈ H
    · have := hH i h; simp [h, this]
    · simp [h]

lemma rerand (n : ℕ) (Sel : (ℕ → ℤ) × (ℕ → Bool) → Finset ℕ) (h1 : ∀ ω, ∀ i ∈ Sel (skel ω), 2*i+1 < n ∧ ω (2*i) ≠ ω (2*i+1))
    (Bad : Set (ℕ → Bool)) (hB : Dep n Bad) (δ : ℝ) (h : ∀ ω, fairBits.real {a | phi (Sel (skel ω)) ω a ∈ Bad} ≤ δ) : fairBits.real Bad ≤ δ := by
  classical
  let res : (ℕ → Bool) → (Fin n → Bool) := fun ω i => ω i
  have hres : ∀ ω, ∀ i < n, ext0 (res ω) i = ω i := fun ω i hi => by simp [ext0, res, hi]
  let Ψ : (Fin n → Bool) × (Fin n → Bool) → (Fin n → Bool) × (Fin n → Bool) := fun p =>
    (res (phi (Sel (skel (ext0 p.1))) (ext0 p.1) (ext0 p.2)), res (fun i => if i ∈ Sel (skel (ext0 p.1)) then ext0 p.1 (2*i) else ext0 p.2 i))
  have hext : ∀ w v : Fin n → Bool, ext0 (res (phi (Sel (skel (ext0 w))) (ext0 w) (ext0 v))) = phi (Sel (skel (ext0 w))) (ext0 w) (ext0 v) := by
    intro w v; funext j
    by_cases hj : j < n
    · exact hres _ j hj
    · have h2 : ¬ j/2 ∈ Sel (skel (ext0 w)) := fun hh => by have := (h1 _ _ hh).1; omega
      simp [ext0, hj, phi, h2]
  have hΨ1 : ∀ p, ext0 (Ψ p).1 = phi (Sel (skel (ext0 p.1))) (ext0 p.1) (ext0 p.2) := fun p => hext p.1 p.2
  have hΨ2 : ∀ p, ∀ j < n, ext0 (Ψ p).2 j = if j ∈ Sel (skel (ext0 p.1)) then ext0 p.1 (2*j) else ext0 p.2 j := fun p j hj =>
    hres (fun i => if i ∈ Sel (skel (ext0 p.1)) then ext0 p.1 (2*i) else ext0 p.2 i) j hj
  have hinv : Function.Involutive Ψ := by
    rintro ⟨w, v⟩
    have hsk : skel (ext0 (Ψ (w, v)).1) = skel (ext0 w) := by
      rw [hΨ1]; exact phi_skel _ _ _ fun i hi => (h1 _ i hi).2
    have e1 : ext0 (Ψ (w, v)).1 = phi (Sel (skel (ext0 w))) (ext0 w) (ext0 v) := hext w v
    have key : ∀ j < n, ext0 (Ψ (w,v)).2 j = if j ∈ Sel (skel (ext0 w)) then ext0 w (2*j) else ext0 v j := fun j hj => hΨ2 (w,v) j hj
    refine Prod.ext ?_ ?_
    · funext j
      change phi (Sel (skel (ext0 (Ψ (w,v)).1))) (ext0 (Ψ (w,v)).1) (ext0 (Ψ (w,v)).2) j = w j
      rw [hsk, e1]
      have hw : ext0 w j = w j := by simp [ext0]
      by_cases hj : (j:ℕ)/2 ∈ Sel (skel (ext0 w))
      · have hl := h1 _ _ hj
        rcases Nat.even_or_odd' (j:ℕ) with ⟨i, hi | hi⟩
        · rw [hi] at hj hl hw ⊢; rw [show 2*i/2 = i by omega] at hj hl
          rw [phi_even, if_pos hj, key i (by omega), if_pos hj, hw]
        · rw [hi] at hj hl hw ⊢; rw [show (2*i+1)/2 = i by omega] at hj hl
          rw [phi_odd, if_pos hj, key i (by omega), if_pos hj, ← hw]
          have := hl.2; revert this; cases ext0 w (2*i) <;> cases ext0 w (2*i+1) <;> simp
      · simp only [phi, hj, if_false]; exact hw
    · funext j
      change (if (j:ℕ) ∈ Sel (skel (ext0 (Ψ (w,v)).1)) then ext0 (Ψ (w,v)).1 (2*j) else ext0 (Ψ (w,v)).2 j) = v j
      have hv : ext0 v j = v j := by simp [ext0]
      rw [hsk, e1, key j j.2]
      by_cases hj : (j:ℕ) ∈ Sel (skel (ext0 w))
      · rw [if_pos hj, phi_even, if_pos hj, hv]
      · rw [if_neg hj, if_neg hj, hv]
  have hcount : (Finset.univ.filter fun p : (Fin n → Bool) × (Fin n → Bool) => ext0 p.1 ∈ Bad).card =
      (Finset.univ.filter fun p : (Fin n → Bool) × (Fin n → Bool) => phi (Sel (skel (ext0 p.1))) (ext0 p.1) (ext0 p.2) ∈ Bad).card := by
    refine Finset.card_bij (fun p _ => Ψ p) ?_ (fun a _ b _ hab => hinv.injective hab) ?_
    · intro p hp
      have hp' := (Finset.mem_filter.1 hp).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      have : ext0 (Ψ (Ψ p)).1 ∈ Bad := by rw [hinv p]; exact hp'
      rwa [hΨ1] at this
    · intro p hp
      refine ⟨Ψ p, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, hinv p⟩
      rw [hΨ1]; exact (Finset.mem_filter.1 hp).2
  have hL : ((Finset.univ.filter fun p : (Fin n → Bool) × (Fin n → Bool) => ext0 p.1 ∈ Bad).card : ℝ) = (WW n Bad).card * 2^n := by
    have : (Finset.univ.filter fun p : (Fin n → Bool) × (Fin n → Bool) => ext0 p.1 ∈ Bad) = (WW n Bad) ×ˢ Finset.univ := by
      ext p; simp [WW]
    rw [this, Finset.card_product]; simp
  have hR : ((Finset.univ.filter fun p : (Fin n → Bool) × (Fin n → Bool) => phi (Sel (skel (ext0 p.1))) (ext0 p.1) (ext0 p.2) ∈ Bad).card : ℝ) ≤ 2^n * (δ * 2^n) := by
    have : (Finset.univ.filter fun p : (Fin n → Bool) × (Fin n → Bool) => phi (Sel (skel (ext0 p.1))) (ext0 p.1) (ext0 p.2) ∈ Bad).card =
        ∑ w : Fin n → Bool, (WW n {a | phi (Sel (skel (ext0 w))) (ext0 w) a ∈ Bad}).card := by
      rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Finset.card_filter]; rfl
    rw [this]; push_cast
    refine (Finset.sum_le_card_nsmul _ _ (δ*2^n) fun w _ => ?_).trans (by simp)
    have hd : Dep n {a | phi (Sel (skel (ext0 w))) (ext0 w) a ∈ Bad} := by
      intro a a' haa hx
      refine hB _ _ (fun j hj => ?_) hx
      unfold phi; rw [haa (j/2) (by omega)]
    have := h (ext0 w)
    rw [dep_real hd, one_div, inv_pow] at this
    rwa [← div_eq_mul_inv, div_le_iff₀ (by positivity)] at this
  rw [dep_real hB, one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  rw [← hcount, hL] at hR
  have h2n : (0:ℝ) < 2^n := by positivity
  nlinarith

/-- local time at the odd neighbour of a selected centre -/
lemma lt_phi (ω a : ℕ → Bool) (X : Finset ℤ) (I : ℤ → Finset ℕ) (n : ℕ) (hI : ∀ x ∈ X, ∀ i ∈ I x, position ω (2*i) = x ∧ ω (2*i) ≠ ω (2*i+1) ∧ 2*i+1 ≤ n)
    (h4 : ∀ x ∈ X, ∀ y ∈ X, (x - y) % 4 = 0) (x : ℤ) (hx : x ∈ X) :
    localTime (phi (X.biUnion I) ω a) n (x+1) = localTime (phi (X.biUnion I) ω (fun _ => false)) n (x+1) + YY I a x := by
  classical
  have hH : ∀ i ∈ X.biUnion I, ω (2*i) ≠ ω (2*i+1) := fun i hi => by obtain ⟨y, hy, h⟩ := Finset.mem_biUnion.1 hi; exact (hI y hy i h).2.1
  have hodd : ∀ a i, position (phi (X.biUnion I) ω a) (2*i+1) = position ω (2*i) + if (if i ∈ X.biUnion I then a i else ω (2*i)) = true then 1 else -1 := fun a i => by
    rw [pos_succ, phi_pos _ _ _ hH, phi_even]
  unfold localTime YY
  rw [← Finset.card_image_of_injective ((I x).filter fun i => a i = true) (f := fun i => 2*i+1) (fun i j h => by simp only at h; omega), ← Finset.card_union_of_disjoint]
  · congr 1; ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]
    rcases Nat.even_or_odd' j with ⟨i, hi | hi⟩
    · subst hi; rw [phi_pos _ _ _ hH, phi_pos _ _ _ hH]
      constructor
      · intro h; exact Or.inl h
      · rintro (h | ⟨i', _, h⟩); · exact h
        · omega
    · subst hi; rw [hodd, hodd]
      by_cases hiH : i ∈ X.biUnion I
      · obtain ⟨y, hy, hiy⟩ := Finset.mem_biUnion.1 hiH
        have h1 := hI y hy i hiy
        have h2 := h4 x hx y hy
        simp only [hiH, if_true, h1.1]
        constructor
        · rintro ⟨h3, h5⟩
          right
          cases ha : a i <;> simp [ha] at h5
          · omega
          · exact ⟨i, ⟨by rw [← h5]; exact hiy, ha⟩, rfl⟩
        · rintro (⟨_, h5⟩ | ⟨i', ⟨h5, h6⟩, h7⟩)
          · simp at h5; omega
          · have : i' = i := by omega
            subst this
            have := (hI x hx i' h5).1
            refine ⟨⟨by omega, h1.2.2⟩, ?_⟩
            rw [h6, if_pos rfl]; omega
      · simp only [hiH, if_false]
        constructor
        · intro h; exact Or.inl h
        · rintro (h | ⟨i', ⟨h5, h6⟩, h7⟩); · exact h
          · have : i' = i := by omega
            subst this; exact absurd (Finset.mem_biUnion.2 ⟨x, hx, h5⟩) hiH
  · rw [Finset.disjoint_left]
    intro j hj hj'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj'
    have hi' := (Finset.mem_filter.1 hi).1
    have h1 := (Finset.mem_filter.1 hj).2
    have h2 := (hI x hx i hi').1
    rw [hodd, if_pos (Finset.mem_biUnion.2 ⟨x, hx, hi'⟩), h2] at h1
    simp at h1

def PSel (B M b s0 : ℕ) (sk : (ℕ → ℤ) × (ℕ → Bool)) (XI : Finset ℤ × (ℤ → Finset ℕ)) : Prop :=
  s0 ≤ 2 * XI.1.card ∧ (∀ x ∈ XI.1, (XI.2 x).card = b ∧ ∀ i ∈ XI.2 x, sk.1 i = x ∧ sk.2 i = true ∧ i < B * M) ∧ ∀ x ∈ XI.1, ∀ y ∈ XI.1, (x - y) % 4 = 0

def Good (B M b s0 : ℕ) : Set (ℕ → Bool) := {ω | ∃ p < M, s0 ≤ (ctr (sh (2*B*p) ω) B b).card}

lemma ctr_congr (ω ω' : ℕ → Bool) (B b : ℕ) (h : ∀ i < 2*B, ω i = ω' i) : ctr ω B b = ctr ω' B b := by
  have h1 : ∀ i ∈ Finset.range B, position ω (2*i) = position ω' (2*i) := fun i hi => pos_congr _ _ _ fun j hj => h j (by have := Finset.mem_range.1 hi; omega)
  have h2 : ∀ x, lpS ω B x = lpS ω' B x := fun x => by
    unfold lpS
    refine Finset.filter_congr fun i hi => ?_
    have := Finset.mem_range.1 hi
    rw [h1 i hi, h _ (by omega), h _ (by omega)]
  unfold ctr
  rw [Finset.image_congr (fun i hi => h1 i hi)]
  exact Finset.filter_congr fun x _ => by rw [h2]

lemma good_dep (B M b s0 n : ℕ) (hn : 2*(B*M) ≤ n) : Dep n (Good B M b s0) := by
  rintro ω ω' h ⟨p, hp, h1⟩
  refine ⟨p, hp, ?_⟩
  rwa [← ctr_congr (sh (2*B*p) ω) (sh (2*B*p) ω')]
  intro i hi
  unfold sh; apply h
  have : B*(p+1) ≤ B*M := Nat.mul_le_mul_left _ hp
  nlinarith

lemma not_good (B b s0 : ℕ) (hg : fairBits.real {ω | (ctr ω B b).card < s0} ≤ 5/6) (M : ℕ) : fairBits.real (Good B M b s0)ᶜ ≤ (5/6)^M := by
  induction M with
  | zero => simp only [pow_zero]; exact MeasureTheory.measureReal_le_one
  | succ M ih =>
    have hs : (Good B (M+1) b s0)ᶜ ⊆ (Good B M b s0)ᶜ ∩ {ω | sh (2*B*M) ω ∈ {ω | (ctr ω B b).card < s0}} := by
      intro ω hω
      refine ⟨fun ⟨p, hp, h⟩ => hω ⟨p, by omega, h⟩, ?_⟩
      by_contra h
      exact hω ⟨M, by omega, by simpa using h⟩
    have d1 : Dep (2*B*M) (Good B M b s0)ᶜ := fun ω ω' h hx hx' => hx (good_dep B M b s0 _ (by rw [mul_assoc]) ω' ω (fun i hi => (h i hi).symm) hx')
    have d2 : Dep (2*B) {ω | (ctr ω B b).card < s0} := fun ω ω' h hx => by
      simp only [Set.mem_setOf_eq] at *; rwa [← ctr_congr ω ω' B b h]
    refine (MeasureTheory.measureReal_mono hs (MeasureTheory.measure_ne_top _ _)).trans ?_
    rw [fair_shift d1 d2, pow_succ]
    exact mul_le_mul ih hg MeasureTheory.measureReal_nonneg (by positivity)

lemma good_sel (B M b s0 : ℕ) (ω : ℕ → Bool) (h : ω ∈ Good B M b s0) : ∃ XI, PSel B M b s0 (skel ω) XI := by
  classical
  obtain ⟨p, hp, h1⟩ := h
  set ω' := sh (2*B*p) ω with hω'
  set base := position ω (2*B*p) with hbase
  have heven : ∀ y ∈ ctr ω' B b, y % 4 = 0 ∨ y % 4 = 2 := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hy).1
    have := pos_parity ω' (2*i); push_cast at this; omega
  have hsplit := Finset.card_filter_add_card_filter_not (s := ctr ω' B b) (fun y => y % 4 = 0)
  obtain ⟨Y, hY, hYc, hY4⟩ : ∃ Y ⊆ ctr ω' B b, s0 ≤ 2 * Y.card ∧ ∀ x ∈ Y, ∀ y ∈ Y, (x - y) % 4 = 0 := by
    by_cases hc : s0 ≤ 2 * ((ctr ω' B b).filter fun y => y % 4 = 0).card
    · refine ⟨_, Finset.filter_subset _ _, hc, fun x hx y hy => ?_⟩
      have := (Finset.mem_filter.1 hx).2; have := (Finset.mem_filter.1 hy).2; omega
    · refine ⟨(ctr ω' B b).filter fun y => ¬ y % 4 = 0, Finset.filter_subset _ _, by omega, fun x hx y hy => ?_⟩
      have a := Finset.mem_filter.1 hx; have c := Finset.mem_filter.1 hy
      have := heven x a.1; have := heven y c.1; omega
  have hch : ∀ y : ℤ, ∃ S : Finset ℕ, y ∈ Y → S ⊆ lpS ω' B y ∧ S.card = b := by
    intro y
    by_cases hy : y ∈ Y
    · obtain ⟨S, h1, h2⟩ := Finset.exists_subset_card_eq (Finset.mem_filter.1 (hY hy)).2
      exact ⟨S, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨∅, fun h => absurd h hy⟩
  choose S hS using hch
  refine ⟨(Y.image (fun y => base + y), fun x => (S (x - base)).image (fun i => B*p + i)), ?_, ?_, ?_⟩
  · simp only; rwa [Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    simp only [add_sub_cancel_left]
    refine ⟨by rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h)]; exact (hS y hy).2, fun i hi => ?_⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
    have hj' := Finset.mem_filter.1 ((hS y hy).1 hj)
    have hjB := Finset.mem_range.1 hj'.1
    have e := pos_shift ω (2*B*p) (2*j)
    have e2 : 2*(B*p+j) = 2*B*p + 2*j := by ring
    refine ⟨?_, ?_, ?_⟩
    · unfold skel; simp only; rw [e2, e, ← hω', hj'.2.1]
    · unfold skel; simp only [decide_eq_true_eq]; rw [e2]; have := hj'.2.2; rw [hω'] at this; unfold sh at this; rwa [← add_assoc] at this
    · have : B*(p+1) ≤ B*M := Nat.mul_le_mul_left _ hp
      nlinarith
  · intro x hx y hy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hy
    have := hY4 x' hx' y' hy'
    rw [show base + x' - (base + y') = x' - y' by ring]; exact this

lemma maxMult_dep (n k : ℕ) : Dep n {ω | maxMultiplicity ω n < k} := by
  intro ω ω' h hx
  have : maxMultiplicity ω' n = maxMultiplicity ω n := by
    unfold maxMultiplicity
    have e1 : (Finset.Icc 1 n).image (position ω') = (Finset.Icc 1 n).image (position ω) :=
      Finset.image_congr fun j hj => (pos_congr ω ω' j fun i hi => h i (lt_of_lt_of_le hi (Finset.mem_Icc.1 (Finset.mem_coe.1 hj)).2)).symm
    simp only [e1, lt_congr ω ω' n _ h]
  simp only [Set.mem_setOf_eq] at *; rwa [this]

lemma lower_core (n B M β q V s k s0 : ℕ) (h1 : 2*(B*M) ≤ n) (h2 : 4*n ≤ s0*(q*V)) (h3 : 8*(V*(k*s)) ≤ s0) (hk : 1 ≤ k) (hs : 1 ≤ s) (hV : 1 ≤ V) (hβ : 1 ≤ β) (hq : 1 ≤ q)
    (hqβ : 2*q^2 ≤ β) (hsβ : (s:ℝ) * (1/Real.sqrt β) ≤ 1/2) :
    fairBits.real (Good B M (2*β) s0 ∩ {ω | maxMultiplicity ω n < k}) ≤
      Real.exp (-(V * (q * (s*(1/(4*Real.sqrt β))/2)^k - q^2 * ((s*(1/Real.sqrt β))^2)^k))) := by
  classical
  let Sel : (ℕ → ℤ) × (ℕ → Bool) → Finset ℕ := fun sk => if h : ∃ XI, PSel B M (2*β) s0 sk XI then h.choose.1.biUnion h.choose.2 else ∅
  refine rerand n Sel ?_ _ ?_ _ ?_
  · intro ω i hi
    simp only [Sel] at hi
    split_ifs at hi with h
    · obtain ⟨x, hx, hi⟩ := Finset.mem_biUnion.1 hi
      have := (h.choose_spec.2.1 x hx).2 i hi
      exact ⟨by omega, by simpa [skel] using this.2.1⟩
    · simp at hi
  · intro ω ω' h hx
    exact ⟨good_dep B M _ s0 n h1 ω ω' h hx.1, maxMult_dep n k ω ω' h hx.2⟩
  intro ω
  by_cases h : ∃ XI, PSel B M (2*β) s0 (skel ω) XI
  swap
  · have hS : Sel (skel ω) = ∅ := by simp only [Sel]; rw [dif_neg h]
    have : {a | phi (Sel (skel ω)) ω a ∈ Good B M (2*β) s0 ∩ {ω | maxMultiplicity ω n < k}} = ∅ := by
      ext a; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hg, _⟩
      have := good_sel _ _ _ _ _ hg
      rw [phi_skel _ _ _ (by rw [hS]; simp)] at this; exact h this
    rw [this, MeasureTheory.measureReal_empty]; exact (Real.exp_pos _).le
  have hSel : Sel (skel ω) = h.choose.1.biUnion h.choose.2 := by simp only [Sel]; rw [dif_pos h]
  obtain ⟨c1, c2, c3⟩ := h.choose_spec
  rw [hSel]
  set X := h.choose.1
  set I := h.choose.2
  have hI : ∀ x ∈ X, ∀ i ∈ I x, position ω (2*i) = x ∧ ω (2*i) ≠ ω (2*i+1) ∧ 2*i+1 ≤ n := fun x hx i hi => by
    have := (c2 x hx).2 i hi
    exact ⟨this.1, by simpa [skel] using this.2.1, by omega⟩
  set u : ℤ → ℕ := fun x => localTime (phi (X.biUnion I) ω (fun _ => false)) n (x+1) with hu
  set X' := X.filter fun x => u x < q*V with hX'
  have hX'X : X' ⊆ X := Finset.filter_subset _ _
  have hqV : 0 < q*V := by positivity
  have hdrop : 4 * (X.filter fun x => ¬ u x < q*V).card ≤ s0 := by
    have a1 : (X.filter fun x => ¬ u x < q*V).card * (q*V) ≤ n := by
      calc _ ≤ ∑ x ∈ X.filter fun x => ¬ u x < q*V, u x := by
            rw [← smul_eq_mul]; exact Finset.card_nsmul_le_sum _ _ _ fun x hx => by have := (Finset.mem_filter.1 hx).2; omega
        _ = ((X.filter fun x => ¬ u x < q*V).biUnion fun x => (Finset.Icc 1 n).filter fun j => position (phi (X.biUnion I) ω (fun _ => false)) j = x+1).card := by
            rw [Finset.card_biUnion]; · rfl
            intro x _ y _ hxy
            rw [Function.onFun, Finset.disjoint_left]
            intro j hj hj'
            have := (Finset.mem_filter.1 hj).2; have := (Finset.mem_filter.1 hj').2; apply hxy; omega
        _ ≤ (Finset.Icc 1 n).card := Finset.card_le_card (Finset.biUnion_subset.2 fun x _ => Finset.filter_subset _ _)
        _ = n := by simp
    have : (4 * (X.filter fun x => ¬ u x < q*V).card) * (q*V) ≤ s0 * (q*V) := by linarith
    exact Nat.le_of_mul_le_mul_right this hqV
  have hcard : V*(k*s) + V*(k*s) ≤ X'.card := by
    have := Finset.card_filter_add_card_filter_not (s := X) (fun x => u x < q*V)
    have e0 : X'.card = (X.filter fun x => u x < q*V).card := rfl
    omega
  let tgt : ℕ → Finset ℕ := fun v => (Finset.range q).image fun j => v*q + β + j
  have hpt : ∀ x ∈ X', ∀ r ∈ tgt (u x / q), 1/(4*Real.sqrt β) ≤ fairBits.real (hit I u {x} r) ∧ fairBits.real (hit I u {x} r) ≤ 1/Real.sqrt β := by
    intro x hx r hr
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hr
    have hj' := Finset.mem_range.1 hj
    have hd := Nat.div_add_mod (u x) q
    have hm := Nat.mod_lt (u x) (by omega : q > 0)
    rw [mul_comm] at hd
    have hqb : q ≤ β := by nlinarith
    have e : hit I u {x} (u x / q * q + β + j) = {a | ((I x).filter fun i => a i = true).card = β + j - u x % q} := by
      ext a; simp only [hit, YY, Finset.mem_singleton, exists_eq_left, Set.mem_setOf_eq]; omega
    rw [e]
    exact point_prob β q hβ hqβ (I x) (c2 x (hX'X hx)).1 _ (by omega) (by omega)
  have hg := groups I u (2*β) q V s k hV (by nlinarith) tgt (fun v => by simp only [tgt]; rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h)]; simp)
    (fun v r hr => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hr; omega) (1/(4*Real.sqrt β)) (1/Real.sqrt β) (by positivity) (by positivity) hsβ X'
    (fun x hx y hy hxy => Finset.disjoint_left.2 fun i hi hi' => hxy ((hI x (hX'X hx) i hi).1.symm.trans (hI y (hX'X hy) i hi').1))
    (fun x => u x / q) (fun x hx => by rw [Nat.div_lt_iff_lt_mul (by omega), mul_comm]; exact (Finset.mem_filter.1 hx).2)
    (fun x hx r hr => (hpt x hx r hr).2) (fun x hx r hr => (hpt x hx r hr).1) V X' subset_rfl hcard
  refine le_trans (MeasureTheory.measureReal_mono ?_ (MeasureTheory.measure_ne_top _ _)) hg
  rintro a ⟨_, ha⟩ r hr1
  refine lt_of_le_of_lt ?_ ha
  by_cases hem : (X'.filter fun x => u x + YY I a x = r) = ∅
  · rw [hem]; simp
  set ψ := phi (X.biUnion I) ω a
  have hlt : ∀ x ∈ X, localTime ψ n (x+1) = u x + YY I a x := fun x hx => lt_phi ω a X I n hI c3 x hx
  have hrn : r ∈ Finset.Icc 1 n := by
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hem
    have hx' := Finset.mem_filter.1 hx
    refine Finset.mem_Icc.2 ⟨hr1, ?_⟩
    rw [← hx'.2, ← hlt x (hX'X hx'.1)]; unfold localTime
    exact (Finset.card_filter_le _ _).trans (by simp)
  unfold maxMultiplicity
  refine le_trans ?_ (Finset.le_sup (f := fun r => (((Finset.Icc 1 n).image (position ψ)).filter fun x => localTime ψ n x = r).card) hrn)
  rw [← Finset.card_image_of_injective _ (add_left_injective (1:ℤ))]
  refine Finset.card_le_card fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
  have hx' := Finset.mem_filter.1 hx
  have hl := hlt x (hX'X hx'.1)
  rw [hx'.2] at hl
  refine Finset.mem_filter.2 ⟨?_, hl⟩
  have : 0 < localTime ψ n (x+1) := by omega
  unfold localTime at this
  obtain ⟨j, hj⟩ := Finset.card_pos.1 this
  exact Finset.mem_image.2 ⟨j, (Finset.mem_filter.1 hj).1, (Finset.mem_filter.1 hj).2⟩

lemma asymL (ε : ℝ) (hε : 0 < ε) : ∀ᶠ x : ℝ in Filter.atTop,
    100 ≤ x ∧ 100 ≤ Real.log x ∧ 10^14 * (50 * Real.log x) ≤ x^(ε/2) ∧ 10^80 * x^9 ≤ Real.exp x ∧ 8*x^2 ≤ Real.exp (ε/4*x)
      ∧ Real.log (Real.log x) ≤ 1/100 * Real.log x ∧ Real.log x ≤ ε/100 * x := by
  have h1 := Real.tendsto_log_atTop.eventually_ge_atTop 100
  have h2 := (isLittleO_log_rpow_atTop (by positivity : 0 < ε/2)).def (by norm_num : (0:ℝ) < 1/(10^14*50))
  have h3 := (isLittleO_pow_exp_pos_mul_atTop (k := 9) one_pos).def (by norm_num : (0:ℝ) < 1/10^80)
  have h4 := (isLittleO_pow_exp_pos_mul_atTop (k := 2) (by positivity : 0 < ε/4)).def (by norm_num : (0:ℝ) < 1/8)
  have h5 := (Real.isLittleO_log_id_atTop.def (by norm_num : (0:ℝ) < 1/100))
  have h5' := Real.tendsto_log_atTop.eventually h5
  have h6 := Real.isLittleO_log_id_atTop.def (by positivity : (0:ℝ) < ε/100)
  filter_upwards [h1, h2, h3, h4, h5', h6, Filter.eventually_ge_atTop 100] with x h1 h2 h3 h4 h5 h6 h7
  have hx : 0 < x := by linarith
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by positivity)] at h2
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h3 h4
  simp only [id] at h5 h6
  rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)), Real.norm_of_nonneg (by linarith)] at h5
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hx.le] at h6
  rw [one_mul] at h3
  exact ⟨h7, h1, by linarith, by linarith, by linarith, h5, h6⟩

lemma lower_num (W : ℝ) (M k : ℕ) (hM : 1 ≤ M) (hk : 1 ≤ k) (hW : 10^16*((M:ℝ)*k) ≤ W) :
    ∃ β q s0 V s : ℕ, 1 ≤ β ∧ 1 ≤ q ∧ 1 ≤ V ∧ 1 ≤ s ∧ (β:ℝ) ≤ W^2/1000 ∧ 2*q^2 ≤ β ∧ (s0:ℝ) ≤ W^2/15360 ∧ (q:ℝ) ≤ W ∧
      32*(M*W^4) ≤ s0*(q*V) ∧ 8*(V*(k*s)) ≤ s0 ∧ (s:ℝ)*(1/Real.sqrt β) ≤ 1/(8*k) ∧ 1/(10^14*(M*k)) ≤ (s:ℝ)*(1/(4*Real.sqrt β))/2 ∧ W^2 ≤ V*q/2 := by
  have hM' : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hMk : 1 ≤ (M:ℝ)*k := one_le_mul_of_one_le_of_one_le hM' hk'
  have hW1 : 10^16 ≤ W := by linarith
  have hW0 : 0 < W := by linarith
  have hWW : 10^16*W ≤ W^2 := by nlinarith
  set β := ⌊W^2/1000⌋₊ with hβ
  have b1 : (β:ℝ) ≤ W^2/1000 := Nat.floor_le (by positivity)
  have b2 : W^2/1000 < β + 1 := Nat.lt_floor_add_one _
  have b3 : W^2/2000 ≤ β := by linarith
  have b0' : (0:ℝ) < β := by linarith
  have b0 : 1 ≤ β := by exact_mod_cast b0'
  set q := Nat.sqrt (β/2) with hq
  have q1 : q^2 ≤ β/2 := Nat.sqrt_le' _
  have q2 : β/2 < (q+1)^2 := Nat.lt_succ_sqrt' _
  have q3 : 2*q^2 ≤ β := by omega
  have q4 : (β:ℝ) ≤ 2*((q:ℝ)+1)^2 + 2 := by exact_mod_cast (by omega : β ≤ 2*(q+1)^2+2)
  have q0 : (0:ℝ) ≤ q := by positivity
  have q5 : W/100 ≤ q := by
    by_contra h
    push Not at h
    have : ((q:ℝ)+1)^2 ≤ (W/100+1)^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    linarith [show (W/100+1)^2 = W^2/10000 + W/50 + 1 by ring]
  have q6 : (q:ℝ) ≤ W := by
    have h : (2:ℝ)*q^2 ≤ β := by exact_mod_cast q3
    refine le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ) ≠ 0) hW0.le ?_
    nlinarith
  have q7 : 1 ≤ q := by
    have : (0:ℝ) < q := by linarith
    exact_mod_cast this
  set s0 := ⌊W^2/15360⌋₊ with hs0
  have s1 : (s0:ℝ) ≤ W^2/15360 := Nat.floor_le (by positivity)
  have s2 : W^2/15360 < s0 + 1 := Nat.lt_floor_add_one _
  have s3 : W^2/20000 ≤ s0 := by linarith
  set V := ⌈10^8*(M*W)⌉₊ with hV
  have hMW : W ≤ M*W := le_mul_of_one_le_left hW0.le hM'
  have v1 : 10^8*(M*W) ≤ V := Nat.le_ceil _
  have v2 : (V:ℝ) < 10^8*(M*W) + 1 := Nat.ceil_lt_add_one (by positivity)
  have v3 : (V:ℝ) ≤ 2*10^8*(M*W) := by linarith
  have v0' : (0:ℝ) < V := by linarith
  have v0 : 1 ≤ V := by exact_mod_cast v0'
  set σ := W^2/(160000*(V*k)) with hσ
  have σ1 : W/(3.2*10^13*(M*k)) ≤ σ := by
    rw [hσ, div_le_div_iff₀ (by positivity) (by positivity)]
    calc W*(160000*(V*k)) ≤ W*(160000*((2*10^8*(M*W))*k)) := by gcongr
      _ = _ := by ring
  have σ2 : σ ≤ W/(1.6*10^13*(M*k)) := by
    rw [hσ, div_le_div_iff₀ (by positivity) (by positivity)]
    calc W^2*(1.6*10^13*(M*k)) = W*(160000*((10^8*(M*W))*k)) := by ring
      _ ≤ _ := by gcongr
  have σ3 : 2 ≤ σ := by
    refine le_trans ?_ σ1
    rw [le_div_iff₀ (by positivity)]; linarith
  set s := ⌊σ⌋₊ with hs
  have t1 : (s:ℝ) ≤ σ := Nat.floor_le (by linarith)
  have t2 : σ < s + 1 := Nat.lt_floor_add_one _
  have t3 : W/(10^14*(M*k)) ≤ s := by
    have : W/(10^14*(M*k)) ≤ W/(3.2*10^13*(M*k))/2 := by
      rw [div_div]; apply div_le_div_of_nonneg_left hW0.le (by positivity); linarith
    linarith
  have t0 : 1 ≤ s := by
    have : (0:ℝ) < s := by linarith
    exact_mod_cast this
  have r1 : W/45 ≤ Real.sqrt β := Real.le_sqrt_of_sq_le (by linarith [show (W/45)^2 = W^2/2025 by ring, sq_nonneg W])
  have r2 : Real.sqrt β ≤ W/31 := Real.sqrt_le_iff.2 ⟨by positivity, by linarith [show (W/31)^2 = W^2/961 by ring, sq_nonneg W]⟩
  have r0 : 0 < Real.sqrt β := by linarith [show 0 < W/45 by positivity]
  refine ⟨β, q, s0, V, s, b0, q7, v0, t0, b1, q3, s1, q6, ?_, ?_, ?_, ?_, ?_⟩
  · calc 32*(M*W^4) ≤ (W^2/20000)*((W/100)*(10^8*(M*W))) := by
          have : (W^2/20000)*((W/100)*(10^8*(M*W))) = 50*(M*W^4) := by ring
          rw [this]; have : 0 ≤ (M:ℝ)*W^4 := by positivity
          linarith
      _ ≤ _ := by gcongr
  · have h : (8:ℝ)*(V*(k*s)) ≤ s0 := by
      calc (8:ℝ)*(V*(k*s)) ≤ 8*(V*(k*σ)) := by gcongr
        _ = W^2/20000 := by rw [hσ]; field_simp; norm_num
        _ ≤ _ := s3
    exact_mod_cast h
  · calc (s:ℝ)*(1/Real.sqrt β) ≤ (W/(1.6*10^13*(M*k)))*(1/(W/45)) := by gcongr; exact t1.trans σ2
      _ = 45/(1.6*10^13*(M*k)) := by field_simp
      _ ≤ 1/(8*k) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (k:ℝ) ≤ M*k := le_mul_of_one_le_left (by linarith) hM'
        linarith
  · calc 1/(10^14*((M:ℝ)*k)) ≤ (W/(10^14*(M*k)))*(1/(4*(W/31)))/2 := by
          have : (W/(10^14*((M:ℝ)*k)))*(1/(4*(W/31)))/2 = (31/8)*(1/(10^14*(M*k))) := by field_simp; norm_num
          rw [this]; have : 0 ≤ 1/(10^14*((M:ℝ)*k)) := by positivity
          linarith
      _ ≤ _ := by gcongr
  · calc W^2 ≤ (10^8*W)*(W/100)/2 := by nlinarith
      _ ≤ (10^8*(M*W))*(W/100)/2 := by gcongr
      _ ≤ _ := by gcongr

set_option maxHeartbeats 4000000 in
lemma lower_level (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1/4) : ∀ᶠ m : ℕ in Filter.atTop, ∃ k : ℕ,
    fairBits.real {ω | ∃ n : ℕ, 2^m ≤ n ∧ n < 2^(m+1) ∧ maxMultiplicity ω n < k} ≤ 1/(m:ℝ)^2 + (1/2)^m ∧
    ∀ n : ℕ, 2^m ≤ n → n < 2^(m+1) → (1/2-ε) * Real.log n < k * Real.log (Real.log n) := by
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have htt : Filter.Tendsto (fun m : ℕ => (m:ℝ) * Real.log 2) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by linarith)
  filter_upwards [htt.eventually (asymL ε hε), Filter.eventually_ge_atTop 3] with m hm hm3
  set x := (m:ℝ) * Real.log 2 with hx
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := hm
  set y := Real.log x with hy
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hm0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hTe : (2:ℝ)^m = Real.exp x := by rw [hx, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hxe : Real.exp y = x := Real.exp_log hx0
  have hyx : y ≤ x := by linarith [Real.log_le_sub_one_of_pos hx0]
  -- M
  have hlm : Real.log m ≤ y + 1 := by
    have e : y = Real.log m + Real.log (Real.log 2) := by rw [hy, hx, Real.log_mul hm0.ne' (by linarith)]
    have : -1 ≤ Real.log (Real.log 2) := by
      rw [Real.le_log_iff_exp_le (by linarith), Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by linarith)]
      have := Real.exp_one_gt_d9
      refine le_trans ?_ this.le
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
    linarith
  have hlm0 : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  set M := ⌈20 * Real.log m⌉₊ with hM
  have hM1 : 20 * Real.log m ≤ M := Nat.le_ceil _
  have hM2 : (M:ℝ) ≤ 50*y := by have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 20 * Real.log m); linarith
  have hM0 : 1 ≤ M := Nat.ceil_pos.2 (by positivity)
  have hM0' : (1:ℝ) ≤ M := by exact_mod_cast hM0
  -- k
  set A := (1/2-ε/2)*x/y with hA
  set k := ⌊A⌋₊ with hk
  have hAy : A * y = (1/2-ε/2)*x := by rw [hA]; field_simp
  have hA0 : 0 ≤ A := by rw [hA]; have : 0 ≤ 1/2-ε/2 := by linarith
                         positivity
  have hk1 : (k:ℝ) ≤ A := Nat.floor_le hA0
  have hk2 : A < k + 1 := Nat.lt_floor_add_one _
  have hky1 : (k:ℝ)*y ≤ (1/2-ε/2)*x := by rw [← hAy]; gcongr
  have hky2 : (1/2-ε/2)*x - y ≤ k*y := by nlinarith
  have hkx : (k:ℝ) ≤ x := by nlinarith
  have hk37 : 36/100*x ≤ k*y := by nlinarith
  have hk0' : (0:ℝ) < k := by
    by_contra h; have : (k:ℝ) ≤ 0 := not_lt.1 h
    nlinarith
  have hk0 : 1 ≤ k := by exact_mod_cast hk0'
  have hk0'' : (1:ℝ) ≤ k := by exact_mod_cast hk0
  -- B, W
  set B := 2^m/(2*M) with hB
  have hBn : B*(2*M) ≤ 2^m := Nat.div_mul_le_self _ _
  have hBn2 : 2^m < B*(2*M) + 2*M := by have := Nat.lt_div_mul_add (a := 2^m) (b := 2*M) (by omega); exact this
  have hB2 : Real.exp x ≤ B*(2*M) + 2*M := by rw [← hTe]; exact_mod_cast hBn2.le
  have hMx : (M:ℝ) ≤ 50*x := by linarith
  have hx9 : x ≤ x^9 := le_self_pow₀ (by linarith) (by norm_num)
  have hB3 : Real.exp x ≤ 4*M*B := by nlinarith
  have hB0' : (0:ℝ) < B := by
    by_contra h; have : (B:ℝ) ≤ 0 := not_lt.1 h
    nlinarith [Real.exp_pos x]
  have hB0 : 1 ≤ B := by exact_mod_cast hB0'
  set W := Real.sqrt (Real.sqrt B) with hW
  have hWs : W^2 = Real.sqrt B := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hW4 : W^4 = B := by rw [show W^4 = (W^2)^2 by ring, hWs, Real.sq_sqrt hB0'.le]
  have hW0 : 0 < W := Real.sqrt_pos.2 (Real.sqrt_pos.2 hB0')
  have hWbig : 10^16*(M*k) ≤ W := by
    have h1 : 10^16*((M:ℝ)*k) ≤ 10^16*(50*x*x) := by gcongr
    refine h1.trans (le_of_pow_le_pow_left₀ (by norm_num : (4:ℕ) ≠ 0) hW0.le ?_)
    rw [hW4]
    have h2 : 10^80*x^9 ≤ 4*(50*x)*B := by refine p4.trans (hB3.trans ?_); gcongr
    have h3 : 10^80*x^8*x ≤ 200*B*x := by linarith [show 10^80*x^8*x = 10^80*x^9 by ring, show 4*(50*x)*(B:ℝ) = 200*B*x by ring]
    have h4 : 10^80*x^8 ≤ 200*B := le_of_mul_le_mul_right h3 hx0
    calc (10^16*(50*x*x))^4 = (10^64*50^4)*x^8 := by ring
      _ ≤ (B:ℝ) := by linarith [pow_pos hx0 8]
  obtain ⟨β, q, s0, V, s, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩ := lower_num W M k hM0 hk0 hWbig
  have hB6 : (0:ℝ) < W^4 := by positivity
  have hgood : fairBits.real (Good B M (2*β) s0)ᶜ ≤ (5/6)^M := by
    refine not_good B (2*β) s0 (good_prob B (2*β) s0 hB0 ?_ ?_) M
    · rw [← hWs, ← hW4]; push_cast
      have hW1 : 1 ≤ W^2 := by
        have : 1 ≤ W := by have := one_le_mul_of_one_le_of_one_le hM0' hk0''; linarith
        exact one_le_pow₀ this
      calc 2*(β:ℝ)*(2*(10*W^2)+1) ≤ 2*(W^2/1000)*(2*(10*W^2)+W^2) := by gcongr
        _ = 42/1000*W^4 := by ring
        _ ≤ _ := by linarith
    · rw [← hWs, ← hW4]
      calc (s0:ℝ)*(60*(W^4*W^2)) ≤ (W^2/15360)*(60*(W^4*W^2)) := by gcongr
        _ = _ := by ring
  set α := (s:ℝ)*(1/(4*Real.sqrt β))/2 with hα
  have hβ0 : (0:ℝ) < Real.sqrt β := Real.sqrt_pos.2 (by exact_mod_cast c1)
  have hg8 : (s:ℝ)*(1/Real.sqrt β) = 8*α := by rw [hα]; field_simp; norm_num
  have hα0 : 0 < α := lt_of_lt_of_le (by positivity) c12
  -- k^k is large
  have hlogk : 97/100*y ≤ Real.log k := by
    have h1 : 36/100*x/y ≤ k := by rw [div_le_iff₀ hy0]; exact hk37
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_div (by positivity) hy0.ne', Real.log_mul (by norm_num) hx0.ne'] at h2
    have h3 : -(2:ℝ) ≤ Real.log (36/100) := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 36/100)
      refine le_trans ?_ this; norm_num
    linarith
  have hkk : 2*(q:ℝ) ≤ (k:ℝ)^k := by
    have e1 : (k:ℝ)^k = Real.exp (k*Real.log k) := by rw [Real.exp_nat_mul, Real.exp_log hk0']
    have e2 : W ≤ Real.exp (x/4) := by
      refine le_of_pow_le_pow_left₀ (by norm_num : (4:ℕ) ≠ 0) (Real.exp_pos _).le ?_
      rw [hW4, ← Real.exp_nat_mul, show ((4:ℕ):ℝ)*(x/4) = x by push_cast; ring, ← hTe]
      exact_mod_cast (Nat.div_le_self _ _)
    have e3 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc 2*(q:ℝ) ≤ Real.exp 1*Real.exp (x/4) := by gcongr; exact c8.trans e2
      _ = Real.exp (1+x/4) := by rw [Real.exp_add]
      _ ≤ _ := by
        rw [e1]; apply Real.exp_le_exp.2
        have : (k:ℝ)*(97/100*y) ≤ k*Real.log k := by gcongr
        linarith
  have hpi : (q:ℝ)*α^k/2 ≤ q*α^k - q^2*((8*α)^2)^k := by
    have e1 : ((8*α)^2)^k = (64*α)^k*α^k := by rw [← mul_pow]; congr 1; ring
    have e2 : (64*α)^k ≤ 1/(k:ℝ)^k := by
      rw [← one_div_pow]; apply pow_le_pow_left₀ (by positivity)
      rw [hg8] at c11
      calc 64*α = 8*(8*α) := by ring
        _ ≤ 8*(1/(8*k)) := by gcongr
        _ = 1/k := by field_simp
    have e3 : (q:ℝ)*(64*α)^k ≤ 1/2 := by
      calc (q:ℝ)*(64*α)^k ≤ q*(1/(k:ℝ)^k) := by gcongr
        _ ≤ 1/2 := by rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
    rw [e1]
    have := mul_le_mul_of_nonneg_left e3 (by positivity : 0 ≤ (q:ℝ)*α^k)
    linarith [show (q:ℝ)^2*((64*α)^k*α^k) = q*α^k*(q*(64*α)^k) by ring]
  have hαk : Real.exp (-((1/2-ε/4)*x)) ≤ α^k := by
    have e1 : Real.exp (-((1+ε/2)*y)) ≤ α := by
      refine le_trans ?_ c12
      rw [Real.exp_neg, ← one_div]
      apply one_div_le_one_div_of_le (by positivity)
      have : Real.exp ((1+ε/2)*y) = x^(ε/2)*x := by
        rw [show (1+ε/2)*y = y*(ε/2)+y by ring, Real.exp_add, hxe, Real.rpow_def_of_pos hx0]
      rw [this]
      calc 10^14*((M:ℝ)*k) = (10^14*M)*k := by ring
        _ ≤ (10^14*(50*y))*x := by gcongr
        _ ≤ _ := by gcongr
    refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le e1 k)
    rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.2
    have := mul_le_mul_of_nonneg_left hky1 (by linarith : 0 ≤ 1+ε/2)
    nlinarith [mul_pos (mul_pos hε hε) hx0]
  have hW2 : Real.exp (x/2)/x ≤ W^2 := by
    refine le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ) ≠ 0) (by positivity) ?_
    rw [← pow_mul, show 2*2 = 4 by norm_num, hW4, div_pow, ← Real.exp_nat_mul, show ((2:ℕ):ℝ)*(x/2) = x by push_cast; ring, div_le_iff₀ (by positivity)]
    refine hB3.trans ?_
    have : 4*(M:ℝ) ≤ x^2 := by nlinarith
    calc 4*(M:ℝ)*B ≤ x^2*B := by gcongr
      _ = _ := by ring
  have hbig : 8*x ≤ V*(q*α^k - q^2*((8*α)^2)^k) := by
    calc 8*x ≤ Real.exp (ε/4*x)/x := by rw [le_div_iff₀ hx0]; linarith [show 8*x*x = 8*x^2 by ring]
      _ = (Real.exp (x/2)/x)*Real.exp (-((1/2-ε/4)*x)) := by
          have e9 : Real.exp (ε/4*x) = Real.exp (x/2)*Real.exp (-((1/2-ε/4)*x)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [e9]; ring
      _ ≤ W^2*α^k := by gcongr
      _ ≤ (V*q/2)*α^k := by gcongr
      _ = V*(q*α^k/2) := by ring
      _ ≤ _ := by gcongr
  refine ⟨k, ?_, ?_⟩
  · have hsub : {ω | ∃ n : ℕ, 2^m ≤ n ∧ n < 2^(m+1) ∧ maxMultiplicity ω n < k} ⊆ (Good B M (2*β) s0)ᶜ ∪
        ⋃ n ∈ Finset.Ico (2^m) (2^(m+1)), (Good B M (2*β) s0 ∩ {ω | maxMultiplicity ω n < k}) := by
      rintro ω ⟨n, h1, h2, h3⟩
      by_cases hg : ω ∈ Good B M (2*β) s0
      · right; simp only [Set.mem_iUnion]; exact ⟨n, Finset.mem_Ico.2 ⟨h1, h2⟩, hg, h3⟩
      · exact Or.inl hg
    refine (MeasureTheory.measureReal_mono hsub (MeasureTheory.measure_ne_top _ _)).trans ((MeasureTheory.measureReal_union_le _ _).trans (add_le_add ?_ ?_))
    · refine hgood.trans ?_
      have e1 : (5/6:ℝ) ≤ Real.exp (-(1/6)) := by linarith [Real.add_one_le_exp (-(1/6:ℝ))]
      calc (5/6:ℝ)^M ≤ (Real.exp (-(1/6)))^M := by gcongr
        _ = Real.exp (M*(-(1/6))) := by rw [Real.exp_nat_mul]
        _ ≤ Real.exp (-((2:ℕ)*Real.log m)) := by apply Real.exp_le_exp.2; push_cast; linarith
        _ = _ := by rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hm0, one_div]
    · refine (MeasureTheory.measureReal_biUnion_finset_le _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ (Real.exp (-(8*x))) fun n hn => ?_).trans ?_
      · obtain ⟨n1, n2⟩ := Finset.mem_Ico.1 hn
        refine (lower_core n B M β q V s k s0 (by linarith [show B*(2*M) = 2*(B*M) by ring]) ?_ c10 hk0 c4 c3 c1 c2 c6 ?_).trans ?_
        · have e1 : (n:ℝ) ≤ 2*2^m := by rw [pow_succ] at n2; exact_mod_cast (by omega : n ≤ 2*2^m)
          rw [hTe] at e1
          have : 4*(n:ℝ) ≤ s0*(q*V) := by
            refine le_trans ?_ c9
            rw [hW4]; linarith [show 32*((M:ℝ)*B) = 8*(4*M*B) by ring]
          exact_mod_cast this
        · refine c11.trans ?_
          apply one_div_le_one_div_of_le (by norm_num); linarith
        · apply Real.exp_le_exp.2; rw [← hα, hg8]; linarith
      · rw [nsmul_eq_mul, Nat.card_Ico, show 2^(m+1) - 2^m = 2^m by rw [pow_succ]; omega]
        push_cast
        rw [hTe, ← Real.exp_add]
        have : (1/2:ℝ)^m = Real.exp (-x) := by rw [Real.exp_neg, ← hTe, one_div, inv_pow]
        rw [this]; apply Real.exp_le_exp.2; linarith
  · intro n h1 h2
    have n1 : Real.exp x ≤ n := by rw [← hTe]; exact_mod_cast h1
    have n2 : (n:ℝ) ≤ Real.exp x*Real.exp 1 := by
      have : (n:ℝ) ≤ 2^m*2 := by rw [pow_succ] at h2; exact_mod_cast h2.le
      rw [hTe] at this
      refine this.trans ?_
      gcongr; linarith [Real.exp_one_gt_d9]
    have n0 : (0:ℝ) < n := lt_of_lt_of_le (Real.exp_pos _) n1
    have n3 : x ≤ Real.log n := (Real.le_log_iff_exp_le n0).2 n1
    have n4 : Real.log n ≤ x+1 := by rw [Real.log_le_iff_le_exp n0, Real.exp_add]; exact n2
    have n5 : y ≤ Real.log (Real.log n) := Real.log_le_log hx0 n3
    calc (1/2-ε)*Real.log n ≤ (1/2-ε)*(x+1) := by gcongr; linarith
      _ < k*y := by nlinarith
      _ ≤ _ := by gcongr

lemma lower_half (ε : ℝ) (hε : 0 < ε) : ∀ᵐ ω ∂fairBits, ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n → (1:ℝ)/2 - ε < scaledMaximum ω n := by
  wlog hε1 : ε ≤ 1/4 generalizing ε
  · filter_upwards [this (1/4) (by norm_num) le_rfl] with ω ⟨N, h1, h2⟩
    push Not at hε1
    exact ⟨N, h1, fun n hn => by linarith [h2 n hn]⟩
  obtain ⟨m0, hm0⟩ := Filter.eventually_atTop.1 (lower_level ε hε hε1)
  choose! k hk using hm0
  let A : ℕ → Set (ℕ → Bool) := fun m => {ω | m0 ≤ m ∧ ∃ n : ℕ, 2^m ≤ n ∧ n < 2^(m+1) ∧ maxMultiplicity ω n < k m}
  have hAb : ∀ m, fairBits.real (A m) ≤ 1/(m:ℝ)^2 + (1/2)^m := by
    intro m
    by_cases h : m0 ≤ m
    · refine (MeasureTheory.measureReal_mono ?_ (MeasureTheory.measure_ne_top _ _)).trans (hk m h).1
      rintro ω ⟨_, h2⟩; exact h2
    · have : A m = ∅ := by ext ω; simp [A, h]
      rw [this, MeasureTheory.measureReal_empty]; positivity
  have hsum : Summable (fun m : ℕ => 1/(m:ℝ)^2 + (1/2:ℝ)^m) :=
    (Real.summable_one_div_nat_pow.2 (by norm_num)).add (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have hne : ∑' m, fairBits (A m) ≠ ⊤ := by
    have h1 : ∀ m, fairBits (A m) ≤ ENNReal.ofReal (1/(m:ℝ)^2 + (1/2:ℝ)^m) := fun m => by
      rw [← ENNReal.ofReal_toReal (MeasureTheory.measure_ne_top fairBits (A m))]
      exact ENNReal.ofReal_le_ofReal (hAb m)
    exact ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum h1)
  filter_upwards [MeasureTheory.ae_eventually_notMem hne] with ω hω
  obtain ⟨m1, hm1⟩ := Filter.eventually_atTop.1 hω
  refine ⟨2^(max (max m0 m1) 2), ?_, fun n hn => ?_⟩
  · calc 3 ≤ 2^2 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  have hn0 : n ≠ 0 := by have := Nat.pos_of_ne_zero (by positivity : 2^(max (max m0 m1) 2) ≠ 0); omega
  set m := Nat.log 2 n
  have h1 : 2^m ≤ n := Nat.pow_log_le_self 2 hn0
  have h2 : n < 2^(m+1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h3 : max (max m0 m1) 2 ≤ m := Nat.le_log_of_pow_le (by norm_num) hn
  have h4 : m0 ≤ m := by omega
  have h5 : m1 ≤ m := by omega
  have h6 := hm1 m h5
  have h7 : k m ≤ maxMultiplicity ω n := by by_contra h; exact h6 ⟨h4, n, h1, h2, by omega⟩
  have h8 := (hk m h4).2 n h1 h2
  have hn3 : 4 ≤ n := by
    calc 4 = 2^2 := by norm_num
      _ ≤ 2^m := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ n := h1
  have hl : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    have : (4:ℝ) ≤ n := by exact_mod_cast hn3
    linarith
  have hll := Real.log_nonneg hl
  unfold scaledMaximum
  rw [lt_div_iff₀ (by linarith)]
  refine h8.trans_le ?_
  gcongr

end Prove2MeErdosReveszLocalTimeHistogram.Proof_liminf_eq_half_almost_surely

open Prove2MeErdosReveszLocalTimeHistogram.Proof_liminf_eq_half_almost_surely

theorem Prove2MeErdosReveszLocalTimeHistogram.liminf_eq_half_almost_surely :
    ∀ᵐ ω ∂fairBits, ∀ ε : ℝ, 0 < ε →
      (∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n → (1 : ℝ) / 2 - ε < scaledMaximum ω n) ∧
      (∀ N : ℕ, 3 ≤ N → ∃ n : ℕ, N ≤ n ∧ scaledMaximum ω n < (1 : ℝ) / 2 + ε) := by
  have h1 : ∀ᵐ ω ∂fairBits, ∀ j : ℕ, ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n → (1:ℝ)/2 - 1/((j:ℝ)+1) < scaledMaximum ω n :=
    MeasureTheory.ae_all_iff.2 fun j => lower_half _ (by positivity)
  have h2 : ∀ᵐ ω ∂fairBits, ∀ j N : ℕ, ∃ n : ℕ, N ≤ n ∧ scaledMaximum ω n < 1/2 + 1/((j:ℝ)+1) :=
    MeasureTheory.ae_all_iff.2 fun j => MeasureTheory.ae_all_iff.2 fun N => upper_half _ (by positivity) N
  filter_upwards [h1, h2] with ω h1 h2 ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  refine ⟨?_, fun N _ => ?_⟩
  · obtain ⟨N, hN, h⟩ := h1 j
    exact ⟨N, hN, fun n hn => by linarith [h n hn]⟩
  · obtain ⟨n, hn, h⟩ := h2 j N
    exact ⟨n, hn, by linarith⟩
