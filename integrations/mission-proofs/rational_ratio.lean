-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeFloorDoubling.Proof_rational_ratio.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeFloorDoubling

open Prove2MeFloorDoubling

open scoped BigOperators

namespace Prove2MeFloorDoubling.Proof_rational_ratio

def xSS (x y : ℕ → ℤ) (N n : ℕ) (a : ℤ) : Prop :=
  ∃ s t : Finset ℕ, s ⊆ Finset.Ico N n ∧ t ⊆ Finset.Ico N n ∧ a = ∑ i ∈ s, x i + ∑ i ∈ t, y i

theorem xSS_add {x y : ℕ → ℤ} {N n n' : ℕ} {a b : ℤ} (h1 : N ≤ n) (h2 : n ≤ n')
    (ha : xSS x y N n a) (hb : xSS x y n n' b) : xSS x y N n' (a+b) := by
  obtain ⟨s, t, hs, ht, rfl⟩ := ha
  obtain ⟨s', t', hs', ht', rfl⟩ := hb
  have key : ∀ u v : Finset ℕ, u ⊆ Finset.Ico N n → v ⊆ Finset.Ico n n' →
      Disjoint u v ∧ u ∪ v ⊆ Finset.Ico N n' := by
    intro u v hu hv
    constructor
    · rw [Finset.disjoint_left]
      intro i hi hi'
      have := Finset.mem_Ico.1 (hu hi)
      have := Finset.mem_Ico.1 (hv hi')
      omega
    · intro i hi
      rcases Finset.mem_union.1 hi with hi | hi
      · have := Finset.mem_Ico.1 (hu hi)
        exact Finset.mem_Ico.2 (by omega)
      · have := Finset.mem_Ico.1 (hv hi)
        exact Finset.mem_Ico.2 (by omega)
  refine ⟨s ∪ s', t ∪ t', (key s s' hs hs').2, (key t t' ht ht').2, ?_⟩
  rw [Finset.sum_union (key s s' hs hs').1, Finset.sum_union (key t t' ht ht').1]
  ring

def bsum (f : ℕ → ℤ) (C E : ℕ) : ℤ := ∑ i ∈ Finset.range C, ((E / 2^i % 2 : ℕ) : ℤ) * f i

theorem bsum_eq (x : ℕ → ℤ) (n C E : ℕ) : ∃ s ⊆ Finset.Ico n (n+C),
    bsum (fun i => x (n+i)) C E = ∑ i ∈ s, x i := by
  refine ⟨((Finset.range C).filter (fun i => E / 2^i % 2 = 1)).image (fun i => n + i), ?_, ?_⟩
  · intro i hi
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hi
    obtain ⟨k, hk, rfl⟩ := hi
    exact Finset.mem_Ico.2 (by omega)
  · rw [Finset.sum_image (by intro a _ b _ h; simpa using h), Finset.sum_filter]
    unfold bsum
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases Nat.mod_two_eq_zero_or_one (E / 2^i) with h | h <;> simp [h]

theorem bsum_SS (x y : ℕ → ℤ) (n C E D : ℕ) :
    xSS x y n (n+C) (bsum (fun i => x (n+i)) C E + bsum (fun i => y (n+i)) C D) := by
  obtain ⟨s, hs, h⟩ := bsum_eq x n C E
  obtain ⟨t, ht, h'⟩ := bsum_eq y n C D
  exact ⟨s, t, hs, ht, by rw [h, h']⟩

theorem bsum_split (f : ℕ → ℤ) (j k E : ℕ) :
    bsum f (j+k) E = bsum f j E + bsum (fun i => f (j+i)) k (E / 2^j) := by
  unfold bsum
  rw [Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.div_div_eq_div_mul, pow_add]

theorem bsum_low (f : ℕ → ℤ) (j E q : ℕ) : bsum f j (E + q * 2^j) = bsum f j E := by
  unfold bsum
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  obtain ⟨k, rfl⟩ : ∃ k, j = i + 1 + k := ⟨j - i - 1, by omega⟩
  have : E + q * 2^(i+1+k) = E + 2^i * (2 * (q * 2^k)) := by ring
  rw [this, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]

theorem bsum_two (f : ℕ → ℤ) (a : ℕ) :
    bsum f 2 a = ((a % 2 : ℕ):ℤ) * f 0 + ((a / 2 % 2 : ℕ):ℤ) * f 1 := by
  simp [bsum, Finset.sum_range_succ]

theorem bsum_y (f : ℕ → ℤ) (j k D p : ℕ) (h : (D + p) / 2^j = D / 2^j) :
    bsum f (j+k) D - bsum f (j+k) (D + p*2^j) - bsum f (j+k) (D+p)
      + bsum f (j+k) (D+p+p*2^j) = 0 := by
  simp only [bsum_split, bsum_low, Nat.add_mul_div_right _ _ (show 0 < 2^j by positivity), h]
  ring

theorem bsum_x (f : ℕ → ℤ) (j k E q a : ℕ) (h : E / 2^j = a) (h' : (E+q) / 2^j = a+1)
    (ha : a % 2 = 0) (haq : (a+1+q) % 4 = 2) :
    bsum f (j+(2+k)) (E+q+q*2^j) - bsum f (j+(2+k)) (E + q) - bsum f (j+(2+k)) (E+q*2^j)
      + bsum f (j+(2+k)) E = f (j+1) - 2 * f j := by
  rw [bsum_split f j, bsum_split f j, bsum_split f j, bsum_split f j]
  simp only [bsum_low, Nat.add_mul_div_right _ _ (show 0 < 2^j by positivity), h, h']
  simp only [bsum_split _ 2 k]
  have e1 : (a+1)/2^2 = a/2^2 := by omega
  have e2 : (a+1+q)/2^2 = (a+q)/2^2 := by omega
  rw [e1, e2]
  have b1 : (a+1+q)%2 = 0 := by omega
  have b2 : (a+1+q)/2%2 = 1 := by omega
  have b3 : (a+q)%2 = 1 := by omega
  have b4 : (a+q)/2%2 = 0 := by omega
  have b5 : (a+1)%2 = 1 := by omega
  have b6 : (a+1)/2 = a/2 := by omega
  simp only [bsum_two, b1, b2, b3, b4, b5, b6, ha]
  push_cast
  ring

theorem bsum_approx (θ : ℝ) (C E : ℕ) (hE : E < 2^C) :
    E * θ - C ≤ (bsum (fun i => ⌊(2:ℝ)^i * θ⌋) C E : ℤ) ∧ ((bsum (fun i => ⌊(2:ℝ)^i * θ⌋) C E : ℤ) : ℝ) ≤ E * θ := by
  induction C generalizing E with
  | zero => simp at hE; subst hE; simp [bsum]
  | succ C ih =>
    have h1 := ih (E % 2^C) (Nat.mod_lt _ (by positivity))
    have h3 : E / 2^C < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]; rw [pow_succ] at hE; linarith
    have h2 : bsum (fun i => ⌊(2:ℝ)^i * θ⌋) (C+1) E = bsum (fun i => ⌊(2:ℝ)^i * θ⌋) C (E % 2^C)
        + ((E / 2^C : ℕ):ℤ) * ⌊(2:ℝ)^C * θ⌋ := by
      have := bsum_low (fun i => ⌊(2:ℝ)^i * θ⌋) C (E % 2^C) (E / 2^C)
      rw [Nat.mod_add_div'] at this
      rw [← this]
      unfold bsum
      rw [Finset.sum_range_succ, Nat.mod_eq_of_lt h3]
    have h4 : (E:ℝ) = (E % 2^C : ℕ) + (E / 2^C : ℕ) * 2^C := by
      exact_mod_cast (Nat.mod_add_div' E (2^C)).symm
    have f1 := Int.floor_le ((2:ℝ)^C * θ)
    have f2 := Int.lt_floor_add_one ((2:ℝ)^C * θ)
    rw [h2, h4]
    generalize E / 2^C = a at *
    generalize E % 2^C = b at *
    have h5 : a = 0 ∨ a = 1 := by omega
    rcases h5 with h5 | h5
    · rw [h5]; push_cast at h1 ⊢; constructor <;> linarith [h1.1, h1.2]
    · rw [h5]; push_cast at h1 ⊢; constructor <;> linarith [h1.1, h1.2]

theorem pick (p q T M r : ℕ) (hp : 0 < p) (hq : 3 ≤ q) (hq2 : q % 2 = 1)
    (hT : 2*p*q < T) (hM : 18*p+2*p*q+2*q+20 ≤ M)
    (h0 : (8*p+q*p+q+1)*T ≤ r) (h1 : r + (10*p+p*q+q+2)*T ≤ (p+q)*M*T) :
    ∃ b : ℕ, 1 ≤ b ∧ (b + q) % 4 = 2 ∧ b + 4 + q + 1 ≤ M ∧
      p*(b+4)*T + q*(p+1)*T + q*p ≤ r ∧ r + p * q ≤ p*b*T + q*(M-1)*T := by
  have hTpos : 0 < T := by omega
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = r / T := ⟨_, rfl⟩
  have r1 : ρ * T ≤ r := by rw [hρ]; exact Nat.div_mul_le_self r T
  have r2 : r < (ρ + 1) * T := by
    rw [hρ]; have := Nat.lt_div_mul_add hTpos (a := r); linarith
  have g0 : 8*p+q*p+q+1 ≤ ρ := by rw [hρ]; exact (Nat.le_div_iff_mul_le hTpos).2 h0
  have g1 : ρ + (10*p+p*q+q+2) ≤ (p+q)*M := by
    have : (ρ + (10*p+p*q+q+2)) * T ≤ (p+q)*M*T := by linarith
    exact Nat.le_of_mul_le_mul_right this hTpos
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  obtain ⟨A, hA⟩ : ∃ A, A = ρ + 2 - q * M' := ⟨_, rfl⟩
  have b1 : p * (A / p) ≤ A := Nat.mul_div_le A p
  have b2 : A < p * (A / p + 1) := Nat.lt_mul_div_succ A hp
  obtain ⟨b, hb, hb', hbq⟩ : ∃ b, A / p + 1 ≤ b ∧ b ≤ A/p + 4 ∧ (b + q) % 4 = 2 := by
    refine ⟨A/p + 1 + ((2 + 4 * q - q - (A/p+1)%4 + 4) % 4), ?_, ?_, ?_⟩ <;> omega
  have c1 : p * b ≤ A + 4 * p := by nlinarith
  have c2 : A < p * b := by nlinarith
  have hqM : M' ≤ q * M' := by nlinarith
  have e1 : p * (b+4) + q*(p+1) + 1 ≤ ρ := by
    have : p * (b+4) + q*(p+1) + 1 = p * b + 4 * p + q * p + q + 1 := by ring
    rw [this]
    have : p * q = q * p := by ring
    have : 2 * p * q = 2 * (q * p) := by ring
    omega
  have e2 : ρ + 2 ≤ p * b + q * M' := by omega
  refine ⟨b, by omega, hbq, ?_, ?_, ?_⟩
  · by_cases hA0 : A = 0
    · rw [hA0] at hb'
      simp at hb'
      omega
    · have : p * (b + 4 + q + 1) ≤ p * (M' + 1) := by
        have i1 : A + q * M' = ρ + 2 := by omega
        nlinarith
      exact Nat.le_of_mul_le_mul_left this hp
  · have := Nat.mul_le_mul_right T e1
    nlinarith
  · have := Nat.mul_le_mul_right T e2
    simp only [Nat.add_sub_cancel]
    nlinarith

theorem pick2 (p q T r b : ℕ) (hp : 0 < p) (hq : 3 ≤ q) (hc : Nat.Coprime p q)
    (hT : 2*p*q < T) (hb : 1 ≤ b) (h3 : p*b*T + q*(p+1)*T + q*p ≤ r)  :
    ∃ E D : ℕ, r = p*E + q*(D+p+p*T) ∧ E < b*T ∧ b * T ≤ E + q := by
  have hqT : q ≤ T := by nlinarith
  obtain ⟨L, hL⟩ : ∃ L, b * T = L + q := ⟨b*T - q, by
    have : q ≤ b * T := by nlinarith
    omega⟩
  obtain ⟨u, hu⟩ : ∃ u : ℤ, (q:ℤ) ∣ 1 - p * u := by
    have := Nat.isCoprime_iff_coprime.2 hc
    obtain ⟨a, b, h⟩ := this
    exact ⟨a, b, by linarith⟩
  have hq0 : (0:ℤ) < q := by exact_mod_cast (by omega : 0 < q)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k:ℤ) = (u * r - L) % q := ⟨((u * r - L) % q).toNat, by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hq0.ne')]⟩
  have hkq : k < q := by
    have := Int.emod_lt_of_pos (u * r - L) hq0
    omega
  have hdvd : (q:ℤ) ∣ r - p * ((L + k : ℕ):ℤ) := by
    have h1 : (q:ℤ) ∣ (u * r - L) - k := by rw [hk]; exact Int.dvd_self_sub_emod
    have h2 := (hu.mul_right (r:ℤ)).add (h1.mul_left (p:ℤ))
    have e : (r:ℤ) - p * ((L + k : ℕ):ℤ) = (1 - p * u) * r + p * ((u * r - L) - k) := by
      push_cast; ring
    rw [e]; exact h2
  obtain ⟨w, hw⟩ := hdvd
  have hle : p * (L + k) + q * (p + p*T) ≤ r := by
    have : p * (L+k) ≤ p * (b * T) := Nat.mul_le_mul_left p (by omega)
    nlinarith
  have hwge : ((p + p * T : ℕ):ℤ) ≤ w := by
    have : (q:ℤ) * ((p + p * T : ℕ):ℤ) ≤ q * w := by
      rw [← hw]
      have : ((p * (L + k) + q * (p + p*T) : ℕ):ℤ) ≤ r := by exact_mod_cast hle
      push_cast at this ⊢
      linarith
    exact le_of_mul_le_mul_left this hq0
  obtain ⟨D, hD⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hwge)
  refine ⟨L + k, D, ?_, by omega, by omega⟩
  have : w = D + (p + p*T : ℕ) := by linarith
  rw [this] at hw
  have : (r:ℤ) = ((p*(L+k) + q*(D+p+p*T) : ℕ):ℤ) := by
    push_cast at hw ⊢
    linarith
  exact_mod_cast this

theorem xSS_one (x y : ℕ → ℤ) (n : ℕ) : xSS x y n (n+1) 0 ∧ xSS x y n (n+1) (x n) ∧
    xSS x y n (n+1) (y n) ∧ xSS x y n (n+1) (x n + y n) := by
  have h : ({n} : Finset ℕ) ⊆ Finset.Ico n (n+1) := by simp
  exact ⟨⟨∅, ∅, by simp, by simp, by simp⟩, ⟨{n}, ∅, h, by simp, by simp⟩,
    ⟨∅, {n}, by simp, h, by simp⟩, ⟨{n}, {n}, h, h, by simp⟩⟩

def xCov (x y : ℕ → ℤ) (N n H c : ℕ) (B lo hi : ℤ) : Prop :=
  ∀ (U : Finset ℤ) (h : ℕ), U ⊆ Finset.Icc (-B) B → H ≤ 2*h + U.card + c →
    ∀ m, lo ≤ m → m ≤ hi → ∃ (a : ℤ) (V : Finset ℤ) (i : ℤ), xSS x y N n a ∧ V ⊆ U ∧ 0 ≤ i ∧ i ≤ h ∧
      m = a + ∑ v ∈ V, v + i

theorem xCov_base (x y : ℕ → ℤ) (N G : ℕ) (B : ℕ) : xCov x y N N (2*G+2*B+1) 0 B 0 G := by
  intro U h hU hH m h0 h1
  have := Finset.card_le_card hU
  rw [Int.card_Icc] at this
  refine ⟨0, ∅, m, ⟨∅, ∅, by simp, by simp, by simp⟩, by simp, h0, by omega, by simp⟩

theorem xCov_free {x y : ℕ → ℤ} {N n H c : ℕ} {B lo hi : ℤ} (hN : N ≤ n)
    (hc : xCov x y N n H c B lo hi) (hx : x n ≤ hi - lo)
    (hy : y n ≤ hi - lo) : xCov x y N (n+1) H c B lo (hi + x n + y n) := by
  intro U h hU hH m h0 h1
  obtain ⟨s0, s1, s2, s3⟩ := xSS_one x y n
  have key : ∀ z, xSS x y n (n+1) z → lo ≤ m - z → m - z ≤ hi → ∃ (a : ℤ) (V : Finset ℤ) (i : ℤ), xSS x y N (n+1) a ∧ V ⊆ U ∧ 0 ≤ i ∧ i ≤ h ∧
      m = a + ∑ v ∈ V, v + i := by
    intro z hz g0 g1
    obtain ⟨a, V, i, ha, hV, hi0, hi1, hm⟩ := hc U h hU hH (m - z) g0 g1
    exact ⟨a + z, V, i, xSS_add hN (by omega) ha hz, hV, hi0, hi1, by linarith⟩
  by_cases c1 : m ≤ hi
  · exact key 0 s0 (by omega) (by omega)
  by_cases c2 : m - x n ≤ hi
  · exact key _ s1 (by omega) (by omega)
  by_cases c3 : m - y n ≤ hi
  · exact key _ s2 (by omega) (by omega)
  · exact key _ s3 (by omega) (by omega)

theorem xCov_win {x y : ℕ → ℤ} {N n n' H c : ℕ} {B lo hi lo' hi' : ℤ} (hN : N ≤ n) (hn : n ≤ n')
    (hc : xCov x y N n H c B lo hi)
    (hw : ∀ m, lo' ≤ m → m ≤ hi' → ∃ S1 S3 e : ℤ, -B ≤ e ∧ e ≤ B ∧
      lo ≤ m - S1 ∧ m - S1 ≤ hi ∧ lo ≤ m - (S3 + e) ∧ m - (S3 + e) ≤ hi ∧
      xSS x y n n' S1 ∧ xSS x y n n' (S1 + e) ∧ xSS x y n n' S3 ∧ xSS x y n n' (S3 + e + 1)) :
    xCov x y N n' H (c+1) B lo' hi' := by
  intro U h hU hH m h0 h1
  obtain ⟨S1, S3, e, he0, he1, g1, g2, g3, g4, w1, w2, w3, w4⟩ := hw m h0 h1
  by_cases heU : e ∈ U
  · have hcard := Finset.card_erase_add_one heU
    obtain ⟨a, V, i, ha, hV, hi0, hi1, hm⟩ := hc (U.erase e) (h+1)
      ((Finset.erase_subset _ _).trans hU) (by omega) _ g3 g4
    have heV : e ∉ V := fun h => by simpa using hV h
    by_cases hi : i ≤ h
    · refine ⟨a + S3, insert e V, i, xSS_add hN hn ha w3, ?_, hi0, hi, ?_⟩
      · exact Finset.insert_subset heU (hV.trans (Finset.erase_subset _ _))
      · rw [Finset.sum_insert heV]; linarith
    · refine ⟨a + (S3 + e + 1), V, i - 1, xSS_add hN hn ha w4,
        hV.trans (Finset.erase_subset _ _), by omega, by push_cast at hi1; omega, by linarith⟩
  · have hcard := Finset.card_insert_of_notMem heU
    obtain ⟨a, V, i, ha, hV, hi0, hi1, hm⟩ := hc (insert e U) h
      (Finset.insert_subset (Finset.mem_Icc.2 ⟨he0, he1⟩) hU) (by omega) _ g1 g2
    by_cases heV : e ∈ V
    · refine ⟨a + (S1 + e), V.erase e, i, xSS_add hN hn ha w2, ?_, hi0, hi1, ?_⟩
      · intro v hv
        have h1 := Finset.mem_erase.1 hv
        exact (Finset.mem_insert.1 (hV h1.2)).resolve_left h1.1
      · have := Finset.add_sum_erase V (fun v => v) heV
        linarith
    · refine ⟨a + S1, V, i, xSS_add hN hn ha w1, ?_, hi0, hi1, by linarith⟩
      intro v hv
      exact (Finset.mem_insert.1 (hV hv)).resolve_left (fun h => heV (h ▸ hv))

theorem pick3a (p q T M r b b' E D : ℕ) (hq : 3 ≤ q) (hq2 : q % 2 = 1)
    (hqT : q ≤ T) (hb3 : b + 4 + q + 1 ≤ M)
    (hb5 : r + p * q ≤ p*b*T + q*(M-1)*T) (g0 : 1 ≤ b) (g1 : b ≤ b') (g2 : b' ≤ b + 4)
    (g3 : (b' + q) % 4 = 2) (hr : r = p*E + q*(D+p+p*T))
    (hE1 : E < b'*T) (hE2 : b'*T ≤ E + q) (hD : (D+p)/T = D/T) :
    ∃ E D a : ℕ, r = p*E + q*(D+p+p*T) ∧ E / T = a ∧ (E+q)/T = a+1 ∧ a % 2 = 0 ∧
      (a+1+q) % 4 = 2 ∧ (D+p)/T = D/T ∧ E+q+q*T < T*M ∧ D+p+p*T < T*M := by
  obtain ⟨a, rfl⟩ : ∃ a, b' = a + 1 := ⟨b' - 1, by omega⟩
  have t1 : (a+1)*T = a*T + T := by ring
  have t2 : (a+1+1)*T = a*T + T + T := by ring
  refine ⟨E, D, a, hr, ?_, ?_, by omega, by omega, hD, ?_, ?_⟩
  · exact Nat.div_eq_of_lt_le (by omega) (by omega)
  · exact Nat.div_eq_of_lt_le (by omega) (by omega)
  · have : (a + 1 + q + 1) * T ≤ M * T := Nat.mul_le_mul_right T (by omega)
    have t3 : (a + 1 + q + 1) * T = a*T + T + q*T + T := by ring
    have t4 : T * M = M * T := by ring
    omega
  · have i0 : b * T ≤ (a+1) * T := Nat.mul_le_mul_right T g1
    have i1 : p * (b * T) ≤ p * (E + q) := Nat.mul_le_mul_left p (by omega)
    obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hb5
    have i2 : p * (b*T) = p*b*T := by ring
    have i3 : q * (T * (M'+1)) = q*M'*T + q*T := by ring
    have i4 : 0 < q * T := Nat.mul_pos (by omega) (by omega)
    have i5 : p * (E+q) = p*E + p*q := by ring
    have : q * (D+p+p*T) < q * (T * (M'+1)) := by omega
    exact lt_of_mul_lt_mul_left this (Nat.zero_le q)

theorem pick3b (p q T r b E D E' D' g g' : ℤ) (hT0 : 0 < T) (hp : 0 < p) (hq : 0 < q)
    (hT : 2*p*q < T) (hr : r = p*E + q*(D+p+p*T)) (hr' : r = p*E' + q*(D'+p+p*T))
    (e2 : E < b*T) (e3 : b*T ≤ E + q) (f2 : E' < (b+4)*T) (f3 : (b+4)*T ≤ E' + q)
    (h1 : D < g*T) (h2 : g*T ≤ D+p) (h1' : D' < g'*T) (h2' : g'*T ≤ D'+p) :
    q * (g' - g) + 4*p = 0 := by
  have a1 := mul_lt_mul_of_pos_left e2 hp
  have a2 := mul_le_mul_of_nonneg_left e3 hp.le
  have a3 := mul_lt_mul_of_pos_left f2 hp
  have a4 := mul_le_mul_of_nonneg_left f3 hp.le
  have b1 := mul_lt_mul_of_pos_left h1 hq
  have b2 := mul_le_mul_of_nonneg_left h2 hq.le
  have b3 := mul_lt_mul_of_pos_left h1' hq
  have b4 := mul_le_mul_of_nonneg_left h2' hq.le
  have k1 : (q * (g' - g) + 4 * p) * T < 1 * T := by linarith
  have k2 : (-1) * T < (q * (g' - g) + 4 * p) * T := by linarith
  have k3 := lt_of_mul_lt_mul_right k1 hT0.le
  have k4 := lt_of_mul_lt_mul_right k2 hT0.le
  omega

theorem pick3 (p q T M r : ℕ) (hp : 0 < p) (hq : 3 ≤ q) (hq2 : q % 2 = 1) (hc : Nat.Coprime p q)
    (hT : 2*p*q < T) (hM : 18*p+2*p*q+2*q+20 ≤ M)
    (h0 : (8*p+q*p+q+1)*T ≤ r) (h1 : r + (10*p+p*q+q+2)*T ≤ (p+q)*M*T) :
    ∃ E D a : ℕ, r = p*E + q*(D+p+p*T) ∧ E / T = a ∧ (E+q)/T = a+1 ∧ a % 2 = 0 ∧
      (a+1+q) % 4 = 2 ∧ (D+p)/T = D/T ∧ E+q+q*T < T*M ∧ D+p+p*T < T*M := by
  have hTpos : 0 < T := by omega
  have hqT : q ≤ T := by nlinarith
  obtain ⟨b, hb1, hb2, hb3, hb4, hb5⟩ := pick p q T M r hp hq hq2 hT hM h0 h1
  obtain ⟨E, D, e1, e2, e3⟩ := pick2 p q T r b hp hq hc hT hb1 (by
    have : p*(b+4)*T = p*b*T + 4*(p*T) := by ring
    omega)
  obtain ⟨E', D', f1, f2, f3⟩ := pick2 p q T r (b+4) hp hq hc hT (by omega) hb4
  by_cases hD : (D+p)/T = D/T
  · exact pick3a p q T M r b b E D hq hq2 hqT hb3 hb5 hb1 le_rfl (by omega) hb2 e1 e2 e3 hD
  by_cases hD' : (D'+p)/T = D'/T
  · exact pick3a p q T M r b (b+4) E' D' hq hq2 hqT hb3 hb5 hb1 (by omega) le_rfl (by omega) f1 f2 f3 hD'
  exfalso
  have cr : ∀ D : ℕ, (D+p)/T ≠ D/T → ∃ g : ℕ, D < g * T ∧ g * T ≤ D + p := by
    intro D hD
    have h1 : D / T ≤ (D+p)/T := Nat.div_le_div_right (by omega)
    refine ⟨(D+p)/T, ?_, Nat.div_mul_le_self _ _⟩
    exact (Nat.div_lt_iff_lt_mul hTpos).1 (by omega)
  obtain ⟨g, hg1, hg2⟩ := cr D hD
  obtain ⟨g', hg1', hg2'⟩ := cr D' hD'
  have k5 := pick3b p q T r b E D E' D' g g' (by exact_mod_cast hTpos) (by exact_mod_cast hp)
    (by omega) (by exact_mod_cast hT) (by exact_mod_cast e1) (by exact_mod_cast f1)
    (by exact_mod_cast e2) (by exact_mod_cast e3) (by exact_mod_cast f2) (by exact_mod_cast f3)
    (by exact_mod_cast hg1) (by exact_mod_cast hg2) (by exact_mod_cast hg1') (by exact_mod_cast hg2')
  have k6 : (q:ℤ) ∣ (4 * p : ℤ) := ⟨g - g', by linarith⟩
  have k7 : q ∣ 4 * p := by exact_mod_cast k6
  have k8 : q ∣ 4 := (Nat.Coprime.symm hc).dvd_of_dvd_mul_right k7
  have := Nat.le_of_dvd (by norm_num) k8
  have hq' : q = 3 := by omega
  rw [hq'] at k8
  omega

theorem win_reps (α β γ : ℝ) (p q j k n r : ℕ) (hα : α = p * γ) (hβ : β = q * γ)
    (hp : 0 < p) (hq : 3 ≤ q) (hq2 : q % 2 = 1) (hc : Nat.Coprime p q)
    (hT : 2*p*q < 2^j) (hM : 18*p+2*p*q+2*q+20 ≤ 2^(2+k))
    (h0 : (8*p+q*p+q+1)*2^j ≤ r) (h1 : r + (10*p+p*q+q+2)*2^j ≤ (p+q)*2^(2+k)*2^j)
    (hd : ⌊(2:ℝ)^(n+(j+1)) * α⌋ = 2 * ⌊(2:ℝ)^(n+j) * α⌋ + 1) (C : ℕ) (hC : C = j + (2+k)) :
    ∃ S1 S3 e : ℤ, -((2*C:ℕ):ℤ) ≤ e ∧ e ≤ ((2*C:ℕ):ℤ) ∧
      r * (2^n*γ) - 2*C ≤ (S1:ℝ) ∧ (S1:ℝ) ≤ r * (2^n*γ) ∧
      r * (2^n*γ) - 4*C ≤ ((S3+e : ℤ):ℝ) ∧ ((S3+e : ℤ):ℝ) ≤ r * (2^n*γ) + 2*C ∧
      (let x := fun i => ⌊(2:ℝ)^i * α⌋
       let y := fun i => ⌊(2:ℝ)^i * β⌋
       xSS x y n (n+C) S1 ∧ xSS x y n (n+C) (S1+e) ∧ xSS x y n (n+C) S3 ∧ xSS x y n (n+C) (S3+e+1)) := by
  obtain ⟨E, D, a, hr, a1, a2, a3, a4, a5, a6, a7⟩ := pick3 p q (2^j) (2^(2+k)) r hp hq hq2 hc hT hM h0 h1
  have hCC : 2^j * 2^(2+k) = 2^C := by rw [hC, pow_add 2 j (2+k)]
  rw [hCC] at a6 a7
  obtain ⟨X, hX⟩ : ∃ X : ℕ → ℤ, X = bsum (fun i => ⌊(2:ℝ)^(n+i) * α⌋) C := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → ℤ, Y = bsum (fun i => ⌊(2:ℝ)^(n+i) * β⌋) C := ⟨_, rfl⟩
  have hSS : ∀ E D, xSS (fun i => ⌊(2:ℝ)^i * α⌋) (fun i => ⌊(2:ℝ)^i * β⌋) n (n+C) (X E + Y D) := by
    intro E D
    rw [hX, hY]
    exact bsum_SS (fun i => ⌊(2:ℝ)^i * α⌋) (fun i => ⌊(2:ℝ)^i * β⌋) n C E D
  have hx2 : X (E+q+q*2^j) - X (E+q) - X (E+q*2^j) + X E = 1 := by
    have := bsum_x (fun i => ⌊(2:ℝ)^(n+i) * α⌋) j k E q a a1 a2 a3 a4
    rw [hX, hC, this, hd]; ring
  have hy2 : Y D - Y (D+p*2^j) - Y (D+p) + Y (D+p+p*2^j) = 0 := by
    rw [hY, hC]
    exact bsum_y _ j (2+k) D p a5
  have hap : ∀ E D : ℕ, E < 2^C → D < 2^C → p * E + q * D = r →
      r * (2^n*γ) - 2*C ≤ ((X E + Y D : ℤ):ℝ) ∧ ((X E + Y D : ℤ):ℝ) ≤ r * (2^n*γ) := by
    intro E D hE hD hED
    have u1 := bsum_approx (2^n*α) C E hE
    have u2 := bsum_approx (2^n*β) C D hD
    have w1 : (fun i => ⌊(2:ℝ)^i * (2^n*α)⌋) = (fun i => ⌊(2:ℝ)^(n+i) * α⌋) := by
      funext i; congr 1; rw [pow_add]; ring
    have w2 : (fun i => ⌊(2:ℝ)^i * (2^n*β)⌋) = (fun i => ⌊(2:ℝ)^(n+i) * β⌋) := by
      funext i; congr 1; rw [pow_add]; ring
    rw [w1, ← hX] at u1
    rw [w2, ← hY] at u2
    have : (r:ℝ) * (2^n*γ) = E * (2^n*α) + D * (2^n*β) := by
      rw [← hED, hα, hβ]; push_cast; ring
    rw [this]
    push_cast
    constructor <;> linarith [u1.1, u1.2, u2.1, u2.2]
  have p1 := hap E (D+p+p*2^j) (by omega) a7 hr.symm
  have p2 := hap (E+q*2^j) (D+p) (by omega) (by omega) (by rw [hr]; ring)
  have p3 := hap (E+q) (D+p*2^j) (by omega) (by omega) (by rw [hr]; ring)
  have s1 := hSS E (D+p+p*2^j)
  have s2 := hSS (E+q*2^j) (D+p)
  have s3 := hSS (E+q) (D+p*2^j)
  have s4 := hSS (E+q+q*2^j) D
  obtain ⟨S1, h1⟩ : ∃ S, S = X E + Y (D+p+p*2^j) := ⟨_, rfl⟩
  obtain ⟨S2, h2⟩ : ∃ S, S = X (E+q*2^j) + Y (D+p) := ⟨_, rfl⟩
  obtain ⟨S3, h3⟩ : ∃ S, S = X (E+q) + Y (D+p*2^j) := ⟨_, rfl⟩
  have h4 : X (E+q+q*2^j) + Y D = S3 + (S2 - S1) + 1 := by linarith
  rw [← h1] at p1 s1
  rw [← h2] at p2 s2
  rw [← h3] at p3 s3
  rw [h4] at s4
  have e1 : ((-((2*C:ℕ):ℤ) : ℤ):ℝ) ≤ ((S2 - S1 : ℤ):ℝ) := by push_cast; linarith [p1.2, p2.1]
  have e2 : ((S2 - S1 : ℤ):ℝ) ≤ (((2*C:ℕ):ℤ):ℝ) := by push_cast; linarith [p1.1, p2.2]
  refine ⟨S1, S3, S2 - S1, by exact_mod_cast e1, by exact_mod_cast e2, p1.1, p1.2, ?_, ?_, s1, ?_, s3, s4⟩
  · push_cast; linarith [p1.1, p1.2, p2.1, p2.2, p3.1, p3.2]
  · push_cast; linarith [p1.1, p1.2, p2.1, p2.2, p3.1, p3.2]
  · have : S1 + (S2 - S1) = S2 := by ring
    rw [this]; exact s2

theorem marks_inf (α : ℝ) (hd : ¬ Dyadic α) (i0 : ℕ) :
    ∃ i ≥ i0, ⌊(2:ℝ)^(i+1) * α⌋ = 2 * ⌊(2:ℝ)^i * α⌋ + 1 := by
  by_contra hcon
  push Not at hcon
  have step : ∀ i ≥ i0, ⌊(2:ℝ)^(i+1) * α⌋ = 2 * ⌊(2:ℝ)^i * α⌋ := by
    intro i hi
    have h := hcon i hi
    have f1 := Int.floor_le ((2:ℝ)^i * α)
    have f2 := Int.lt_floor_add_one ((2:ℝ)^i * α)
    have e : (2:ℝ)^(i+1) * α = 2 * ((2:ℝ)^i * α) := by ring
    have g1 : 2 * ⌊(2:ℝ)^i * α⌋ ≤ ⌊(2:ℝ)^(i+1) * α⌋ := by
      rw [Int.le_floor, e]; push_cast; linarith
    have g2 : ⌊(2:ℝ)^(i+1) * α⌋ < 2 * ⌊(2:ℝ)^i * α⌋ + 2 := by
      rw [Int.floor_lt, e]; push_cast; linarith
    omega
  have it : ∀ k : ℕ, ⌊(2:ℝ)^(i0+k) * α⌋ = 2^k * ⌊(2:ℝ)^i0 * α⌋ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [← add_assoc, step _ (by omega), ih]; ring
  apply hd
  refine ⟨⌊(2:ℝ)^i0 * α⌋, i0, ?_⟩
  rw [eq_div_iff (by positivity)]
  have f1 := Int.floor_le ((2:ℝ)^i0 * α)
  by_contra hne
  have hlt : 0 < (2:ℝ)^i0 * α - ⌊(2:ℝ)^i0 * α⌋ := by
    rcases f1.lt_or_eq with h | h
    · linarith
    · exact absurd (by linarith) hne
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / ((2:ℝ)^i0 * α - ⌊(2:ℝ)^i0 * α⌋)) (one_lt_two)
  rw [div_lt_iff₀ hlt] at hk
  have f2 := Int.lt_floor_add_one ((2:ℝ)^(i0+k) * α)
  rw [it k] at f2
  push_cast at f2
  rw [pow_add] at f2
  linarith

theorem ray_disj (α β γ : ℝ) (p q : ℕ) (hγ : 0 < γ) (hα : α = p * γ) (hβ : β = q * γ)
    (hp2 : p % 2 = 1) (hq2 : q % 2 = 1) (hpq : p ≠ q) :
    ∃ N0, ∀ i ≥ N0, ∀ j ≥ N0, ⌊(2:ℝ)^i * α⌋ ≠ ⌊(2:ℝ)^j * β⌋ := by
  obtain ⟨N0, hN⟩ := pow_unbounded_of_one_lt (1/γ) (one_lt_two (α := ℝ))
  rw [div_lt_iff₀ hγ] at hN
  refine ⟨N0, fun i hi j hj h => ?_⟩
  have f1 := Int.floor_le ((2:ℝ)^i * α)
  have f2 := Int.lt_floor_add_one ((2:ℝ)^i * α)
  have f3 := Int.floor_le ((2:ℝ)^j * β)
  have f4 := Int.lt_floor_add_one ((2:ℝ)^j * β)
  rw [h] at f1 f2
  obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨z, hz⟩ : ∃ z : ℤ, z = 2^i' * p - 2^j' * q := ⟨_, rfl⟩
  have e : (2:ℝ)^(N0+i') * α - (2:ℝ)^(N0+j') * β = z * (2^N0 * γ) := by
    rw [hz, hα, hβ]; push_cast; ring
  have hz0 : z ≠ 0 := by
    intro h0
    have h1 : 2^i' * p = 2^j' * q := by
      have : (2:ℤ)^i' * p = 2^j' * q := by linarith
      exact_mod_cast this
    rcases lt_trichotomy i' j' with h2 | h2 | h2
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h2
      have : 2^i' * p = 2^i' * (2 * (2^k * q)) := by rw [h1]; ring
      have := Nat.eq_of_mul_eq_mul_left (by positivity) this
      omega
    · subst h2
      exact hpq (Nat.eq_of_mul_eq_mul_left (by positivity) h1)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h2
      have : 2^j' * q = 2^j' * (2 * (2^k * p)) := by rw [← h1]; ring
      have := Nat.eq_of_mul_eq_mul_left (by positivity) this
      omega
  rcases lt_or_gt_of_ne hz0 with h1 | h1
  · have : (z:ℝ) ≤ -1 := by exact_mod_cast (by omega : z ≤ -1)
    nlinarith
  · have : (1:ℝ) ≤ z := by exact_mod_cast h1
    nlinarith

theorem win_step (α β γ : ℝ) (p q m j k n N H c : ℕ) (lo hi : ℤ) (hγ : 0 < γ) (hα : α = p * γ) (hβ : β = q * γ)
    (hp : 0 < p) (hq : 3 ≤ q) (hq2 : q % 2 = 1) (hc : Nat.Coprime p q)
    (hm1 : m + 1 ≤ p + q) (hm3 : 3 ≤ m)
    (hT : 2*p*q < 2^j) (hM : 18*p+2*p*q+2*q+20 ≤ 2^(2+k))
    (hd : ⌊(2:ℝ)^(n+(j+1)) * α⌋ = 2 * ⌊(2:ℝ)^(n+j) * α⌋ + 1) (C : ℕ) (hC : C = j + (2+k))
    (hN : N ≤ n)
    (hcov : xCov (fun i => ⌊(2:ℝ)^i * α⌋) (fun i => ⌊(2:ℝ)^i * β⌋) N n H c ((2*C:ℕ):ℤ) lo hi)
    (hbig : 6 * (C:ℝ) + 2 ≤ 2^n*γ) (hlen : (m:ℝ) * (2^n*γ) ≤ hi - lo) :
    ∃ lo' hi' : ℤ, xCov (fun i => ⌊(2:ℝ)^i * α⌋) (fun i => ⌊(2:ℝ)^i * β⌋) N (n+C) H (c+1) ((2*C:ℕ):ℤ) lo' hi' ∧
      (m:ℝ) * (2^(n+C)*γ) ≤ hi' - lo' := by
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 2^n*γ := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  obtain ⟨r0, hr0⟩ : ∃ r0, r0 = (8*p+q*p+q+1)*2^j := ⟨_, rfl⟩
  have hsize : m * 2^C + r0 + (10*p+p*q+q+2)*2^j ≤ (p+q)*2^(2+k)*2^j := by
    have e : 2^C = 2^(2+k) * 2^j := by rw [hC, pow_add 2 j (2+k)]; ring
    rw [hr0, e]
    have h1 : (m + 1) * 2^(2+k) ≤ (p+q) * 2^(2+k) := Nat.mul_le_mul_right _ hm1
    have h2 : m * 2^(2+k) + (8*p+q*p+q+1) + (10*p+p*q+q+2) ≤ (p+q)*2^(2+k) := by nlinarith
    have := Nat.mul_le_mul_right (2^j) h2
    nlinarith
  obtain ⟨r1, hr1⟩ : ∃ r1, r1 + (10*p+p*q+q+2)*2^j = (p+q)*2^(2+k)*2^j :=
    ⟨(p+q)*2^(2+k)*2^j - (10*p+p*q+q+2)*2^j, by omega⟩
  have hr01 : m * 2^C + r0 ≤ r1 := by omega
  rw [← hθ] at hbig hlen
  have hmR : (3:ℝ) ≤ m := by exact_mod_cast hm3
  have hlen3 : 3 * θ ≤ hi - lo := by nlinarith
  refine ⟨⌈(lo:ℝ) + 2*C + r0*θ⌉, ⌊(hi:ℝ) - 4*C + r1*θ⌋, ?_, ?_⟩
  · refine xCov_win hN (by omega) hcov ?_
    intro t ht0 ht1
    rw [Int.ceil_le] at ht0
    rw [Int.le_floor] at ht1
    obtain ⟨r, g0, g1, g2, g3⟩ : ∃ r : ℕ, r0 ≤ r ∧ r ≤ r1 ∧ (r:ℝ)*θ ≤ t - 2*C - lo ∧ t + 4*C - hi ≤ r * θ := by
      have hr01' : r0 ≤ r1 := by omega
      by_cases hcase : (r1:ℝ)*θ ≤ t - 2*C - lo
      · exact ⟨r1, hr01', le_rfl, hcase, by linarith⟩
      · push Not at hcase
        have hnn : 0 ≤ ((t:ℝ) - 2*C - lo) / θ := by
          apply div_nonneg _ hθ0.le
          have : (0:ℝ) ≤ r0 * θ := by positivity
          linarith
        have f1 := Nat.floor_le hnn
        have f2 := Nat.lt_floor_add_one (((t:ℝ) - 2*C - lo) / θ)
        rw [le_div_iff₀ hθ0] at f1
        rw [div_lt_iff₀ hθ0] at f2
        refine ⟨⌊((t:ℝ) - 2*C - lo) / θ⌋₊, ?_, ?_, f1, by linarith⟩
        · rw [Nat.le_floor_iff hnn, le_div_iff₀ hθ0]; linarith
        · have : ((⌊((t:ℝ) - 2*C - lo) / θ⌋₊:ℕ):ℝ) < r1 := lt_of_mul_lt_mul_right (lt_of_le_of_lt f1 hcase) hθ0.le
          exact_mod_cast this.le
    obtain ⟨S1, S3, e, e1, e2, e3, e4, e5, e6, w⟩ := win_reps α β γ p q j k n r hα hβ hp hq hq2 hc hT hM
      (by omega) (by omega) hd C hC
    rw [← hθ] at e3 e4 e5 e6
    have hC0 : (0:ℝ) ≤ C := by positivity
    refine ⟨S1, S3, e, e1, e2, ?_, ?_, ?_, ?_, w⟩
    · have : (lo:ℝ) ≤ ((t - S1 : ℤ):ℝ) := by push_cast; linarith
      exact_mod_cast this
    · have : ((t - S1 : ℤ):ℝ) ≤ hi := by push_cast; linarith
      exact_mod_cast this
    · have : (lo:ℝ) ≤ ((t - (S3+e) : ℤ):ℝ) := by rw [Int.cast_sub]; linarith
      exact_mod_cast this
    · have : ((t - (S3+e) : ℤ):ℝ) ≤ hi := by rw [Int.cast_sub]; linarith
      exact_mod_cast this
  · have f1 := Int.ceil_lt_add_one ((lo:ℝ) + 2*C + r0*θ)
    have f2 := Int.lt_floor_add_one ((hi:ℝ) - 4*C + r1*θ)
    have e : (m:ℝ) * (2^(n+C)*γ) = (m * 2^C) * θ := by rw [hθ, pow_add]; ring
    have h1 : ((m:ℝ) * 2^C + r0) * θ ≤ r1 * θ := by
      apply mul_le_mul_of_nonneg_right _ hθ0.le
      exact_mod_cast hr01
    rw [e]
    linarith

theorem free_steps (α β γ : ℝ) (p q m n N H c : ℕ) (B lo hi : ℤ) (hγ : 0 < γ) (hα : α = p * γ) (hβ : β = q * γ)
    (hm1 : m + 1 ≤ p + q) (hpm : p ≤ m) (hqm : q ≤ m) (hN : N ≤ n)
    (hcov : xCov (fun i => ⌊(2:ℝ)^i * α⌋) (fun i => ⌊(2:ℝ)^i * β⌋) N n H c B lo hi)
    (hbig : 2 ≤ 2^n*γ) (hlen : (m:ℝ) * (2^n*γ) ≤ hi - lo) (d : ℕ) :
    ∃ hi' : ℤ, xCov (fun i => ⌊(2:ℝ)^i * α⌋) (fun i => ⌊(2:ℝ)^i * β⌋) N (n+d) H c B lo hi' ∧
      (m:ℝ) * (2^(n+d)*γ) ≤ hi' - lo := by
  induction d with
  | zero => exact ⟨hi, hcov, hlen⟩
  | succ d ih =>
    obtain ⟨h, h1, h2⟩ := ih
    obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 2^(n+d)*γ := ⟨_, rfl⟩
    have hθ2 : 2 ≤ θ := by
      rw [hθ, pow_add]
      have : (1:ℝ) ≤ 2^d := one_le_pow₀ (by norm_num)
      nlinarith
    have ea : (2:ℝ)^(n+d) * α = p * θ := by rw [hθ, hα]; ring
    have eb : (2:ℝ)^(n+d) * β = q * θ := by rw [hθ, hβ]; ring
    rw [← hθ] at h2
    have hpR : (p:ℝ) ≤ m := by exact_mod_cast hpm
    have hqR : (q:ℝ) ≤ m := by exact_mod_cast hqm
    have hmR : (m:ℝ) + 1 ≤ p + q := by exact_mod_cast hm1
    have a1 := Int.floor_le ((2:ℝ)^(n+d) * α)
    have a2 := Int.lt_floor_add_one ((2:ℝ)^(n+d) * α)
    have b1 := Int.floor_le ((2:ℝ)^(n+d) * β)
    have b2 := Int.lt_floor_add_one ((2:ℝ)^(n+d) * β)
    have c1 : ⌊(2:ℝ)^(n+d) * α⌋ ≤ h - lo := by
      have : ((⌊(2:ℝ)^(n+d) * α⌋ : ℤ):ℝ) ≤ ((h - lo : ℤ):ℝ) := by push_cast; nlinarith
      exact_mod_cast this
    have c2 : ⌊(2:ℝ)^(n+d) * β⌋ ≤ h - lo := by
      have : ((⌊(2:ℝ)^(n+d) * β⌋ : ℤ):ℝ) ≤ ((h - lo : ℤ):ℝ) := by push_cast; nlinarith
      exact_mod_cast this
    have h9 := xCov_free (show N ≤ n + d by omega) h1 c1 c2
    refine ⟨h + ⌊(2:ℝ)^(n+d) * α⌋ + ⌊(2:ℝ)^(n+d) * β⌋, h9, ?_⟩
    have e : (m:ℝ) * (2^(n+(d+1))*γ) = 2 * (m * θ) := by rw [hθ]; ring
    rw [e]
    push_cast
    rw [ea] at a2
    rw [eb] at b2
    rw [ea, eb]
    have := mul_le_mul_of_nonneg_right hmR (by linarith : 0 ≤ θ)
    linarith

theorem core_cov (α β γ : ℝ) (p q : ℕ) (hγ : 0 < γ) (hα : α = p * γ) (hβ : β = q * γ)
    (hp : 0 < p) (hq : 3 ≤ q) (hq2 : q % 2 = 1) (hc : Nat.Coprime p q) (hd : ¬ Dyadic α) (N0 : ℕ) :
    ∃ N ≥ N0, ∃ lo : ℤ, ∀ t ≥ lo, ∃ n, xSS (fun i => ⌊(2:ℝ)^i * α⌋) (fun i => ⌊(2:ℝ)^i * β⌋) N n t := by
  obtain ⟨m, hm1, hpm, hqm⟩ : ∃ m, m + 1 ≤ p + q ∧ p ≤ m ∧ q ≤ m :=
    ⟨max p q, by omega, by omega, by omega⟩
  have hm3 : 3 ≤ m := by omega
  obtain ⟨j, hT⟩ : ∃ j, 2*p*q < 2^j := ⟨_, Nat.lt_two_pow_self⟩
  obtain ⟨k, hM⟩ : ∃ k, 18*p+2*p*q+2*q+20 ≤ 2^(2+k) :=
    ⟨18*p+2*p*q+2*q+20, (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_right (by norm_num) (by omega))⟩
  obtain ⟨C, hC⟩ : ∃ C, C = j + (2+k) := ⟨_, rfl⟩
  obtain ⟨N1, hN1⟩ := pow_unbounded_of_one_lt ((6*(C:ℝ)+2)/γ) (one_lt_two (α := ℝ))
  rw [div_lt_iff₀ hγ] at hN1
  have hbig : ∀ n ≥ N0 + N1, 6*(C:ℝ)+2 ≤ 2^n*γ := by
    intro n hn
    have : (2:ℝ)^N1 ≤ 2^n := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith
  have hbig2 : ∀ n ≥ N0 + N1, 2 ≤ 2^n*γ := by
    intro n hn
    have := hbig n hn
    have : (0:ℝ) ≤ C := by positivity
    linarith
  obtain ⟨N, hN⟩ : ∃ N, N = N0 + N1 := ⟨_, rfl⟩
  rw [← hN] at hbig hbig2
  obtain ⟨G, hG⟩ := exists_nat_ge ((m:ℝ) * (2^N*γ))
  obtain ⟨H, hH⟩ : ∃ H, H = 2*G+2*(2*C)+1 := ⟨_, rfl⟩
  have ind : ∀ c : ℕ, ∃ n ≥ N, ∃ lo hi : ℤ,
      xCov (fun i => ⌊(2:ℝ)^i * α⌋) (fun i => ⌊(2:ℝ)^i * β⌋) N n H c ((2*C:ℕ):ℤ) lo hi ∧
      (m:ℝ) * (2^n*γ) ≤ hi - lo := by
    intro c
    induction c with
    | zero =>
      refine ⟨N, le_rfl, 0, G, ?_, by push_cast; linarith⟩
      rw [hH]; exact xCov_base _ _ N G (2*C)
    | succ c ih =>
      obtain ⟨n, hn, lo, hi, h1, h2⟩ := ih
      obtain ⟨i, hi1, hi2⟩ := marks_inf α hd (n + j)
      obtain ⟨d, rfl⟩ : ∃ d, i = n + d + j := ⟨i - n - j, by omega⟩
      obtain ⟨hi', h3, h4⟩ := free_steps α β γ p q m n N H c _ lo hi hγ hα hβ hm1 hpm hqm hn h1 (hbig2 n hn) h2 d
      obtain ⟨lo2, hi2, h5, h6⟩ := win_step α β γ p q m j k (n+d) N H c lo hi' hγ hα hβ hp hq hq2 hc hm1 hm3 hT hM
        hi2 C hC (by omega) h3 (hbig _ (by omega)) h4
      exact ⟨n+d+C, by omega, lo2, hi2, h5, h6⟩
  obtain ⟨n, hn, lo, hi, h1, h2⟩ := ind H
  refine ⟨N, by omega, lo, fun t ht => ?_⟩
  obtain ⟨d, hd⟩ := pow_unbounded_of_one_lt ((t:ℝ) - lo) (one_lt_two (α := ℝ))
  obtain ⟨hi', h3, h4⟩ := free_steps α β γ p q m n N H H _ lo hi hγ hα hβ hm1 hpm hqm hn h1 (hbig2 n hn) h2 d
  have ht' : t ≤ hi' := by
    have e : (m:ℝ) * (2^(n+d)*γ) = (m * (2^n * γ)) * 2^d := by rw [pow_add]; ring
    have hmR : (3:ℝ) ≤ m := by exact_mod_cast hm3
    have := hbig2 n hn
    have h7 : (1:ℝ) ≤ m * (2^n*γ) := by nlinarith
    have h8 : (0:ℝ) < 2^d := by positivity
    have : (t:ℝ) ≤ hi' := by nlinarith
    exact_mod_cast this
  obtain ⟨a, V, i, ha, hV, hi0, hi1, hm⟩ := h3 ∅ 0 (by simp) (by simp) t ht ht'
  have hV' : V = ∅ := Finset.subset_empty.1 hV
  subst hV'
  have : i = 0 := by push_cast at hi1; omega
  subst this
  refine ⟨n+d, ?_⟩
  rw [hm]; simpa using ha

theorem ray_big (α : ℝ) (hα : 0 < α) (K : ℕ) : ∃ N0, ∀ i ≥ N0, K < ⌊(2:ℝ)^i * α⌋₊ ∧
    ∀ j > i, ⌊(2:ℝ)^i * α⌋₊ < ⌊(2:ℝ)^j * α⌋₊ := by
  obtain ⟨N0, hN⟩ := pow_unbounded_of_one_lt (((K:ℝ)+1)/α) (one_lt_two (α := ℝ))
  rw [div_lt_iff₀ hα] at hN
  refine ⟨N0, fun i hi => ?_⟩
  have h1 : (2:ℝ)^N0 ≤ 2^i := pow_le_pow_right₀ (by norm_num) hi
  have h2 : (K:ℝ) + 1 ≤ 2^i * α := by nlinarith
  constructor
  · have : K + 1 ≤ ⌊(2:ℝ)^i * α⌋₊ := Nat.le_floor (by push_cast; exact h2)
    omega
  · intro j hj
    have h3 : (2:ℝ)^(i+1) ≤ 2^j := pow_le_pow_right₀ (by norm_num) hj
    have h4 : (2:ℝ)^(i+1) * α ≤ 2^j * α := by nlinarith
    have h5 : (2:ℝ)^(i+1) * α = 2^i*α + 2^i*α := by ring
    have h6 := Nat.floor_le (show 0 ≤ (2:ℝ)^i * α by positivity)
    have : ⌊(2:ℝ)^i * α⌋₊ + 1 ≤ ⌊(2:ℝ)^j * α⌋₊ := by
      apply Nat.le_floor
      push_cast
      have : (0:ℝ) ≤ K := by positivity
      linarith
    omega

theorem core_strong (α β γ : ℝ) (p q : ℕ) (hγ : 0 < γ) (hα : α = p * γ) (hβ : β = q * γ)
    (hp : 0 < p) (hq : 3 ≤ q) (hp2 : p % 2 = 1) (hq2 : q % 2 = 1) (hc : Nat.Coprime p q)
    (hpq : p ≠ q) (hd : ¬ Dyadic α) :
    StronglyComplete (rays α β) := by
  have hcc := core_cov α β γ p q hγ hα hβ hp hq hq2 hc hd
  have hα0 : 0 < α := by rw [hα]; positivity
  have hβ0 : 0 < β := by rw [hβ]; have : 0 < q := by omega
                         positivity
  intro F
  obtain ⟨A, hA⟩ := ray_big α hα0 (F.sup id)
  obtain ⟨B, hB⟩ := ray_big β hβ0 (F.sup id)
  obtain ⟨D, hD⟩ := ray_disj α β γ p q hγ hα hβ hp2 hq2 hpq
  obtain ⟨N, hN, lo, h⟩ := hcc (A + B + D)
  refine ⟨lo.toNat, fun m hm => ?_⟩
  obtain ⟨n, s, t, hs, ht, hsum⟩ := h (m:ℤ) (by omega)
  have ca : ∀ i, ((⌊(2:ℝ)^i * α⌋₊ : ℕ):ℤ) = ⌊(2:ℝ)^i * α⌋ := fun i => Int.natCast_floor_eq_floor (by positivity)
  have cb : ∀ i, ((⌊(2:ℝ)^i * β⌋₊ : ℕ):ℤ) = ⌊(2:ℝ)^i * β⌋ := fun i => Int.natCast_floor_eq_floor (by positivity)
  have hs' : ∀ i ∈ s, N ≤ i := fun i hi => (Finset.mem_Ico.1 (hs hi)).1
  have ht' : ∀ i ∈ t, N ≤ i := fun i hi => (Finset.mem_Ico.1 (ht hi)).1
  have hF : ∀ x, F.sup id < x → x ∉ F := fun x hx hxF => by
    have := Finset.le_sup (f := id) hxF
    simp only [id] at this
    omega
  refine ⟨s.image (fun i => ⌊(2:ℝ)^i * α⌋₊) ∪ t.image (fun i => ⌊(2:ℝ)^i * β⌋₊), ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      have := hs' i hi
      have h1 := (hA i (by omega)).1
      exact ⟨⟨by omega, i, Or.inl rfl⟩, hF _ h1⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      have := ht' i hi
      have h1 := (hB i (by omega)).1
      exact ⟨⟨by omega, i, Or.inr rfl⟩, hF _ h1⟩
  · rw [Finset.sum_union, Finset.sum_image, Finset.sum_image]
    · zify
      simp only [ca, cb]
      exact hsum.symm
    · intro i hi j hj hij
      have h1 := ht' i hi
      have h2 := ht' j hj
      simp only at hij
      rcases lt_trichotomy i j with h3 | h3 | h3
      · have := (hB i (by omega)).2 j h3; omega
      · exact h3
      · have := (hB j (by omega)).2 i h3; omega
    · intro i hi j hj hij
      have h1 := hs' i hi
      have h2 := hs' j hj
      simp only at hij
      rcases lt_trichotomy i j with h3 | h3 | h3
      · have := (hA i (by omega)).2 j h3; omega
      · exact h3
      · have := (hA j (by omega)).2 i h3; omega
    · rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨j, hj, hij⟩ := Finset.mem_image.1 hx'
      have h1 := hs' i hi
      have h2 := ht' j hj
      apply hD i (by omega) j (by omega)
      rw [← ca, ← cb]
      exact_mod_cast hij.symm

theorem dy_mul (x : ℝ) (q : ℕ) (h : Dyadic x) : Dyadic (q * x) := by
  obtain ⟨a, b, rfl⟩ := h
  exact ⟨q * a, b, by push_cast; ring⟩

theorem dy_pow (x : ℝ) (k : ℕ) (h : Dyadic (2^k * x)) : Dyadic x := by
  obtain ⟨a, b, h⟩ := h
  refine ⟨a, b + k, ?_⟩
  rw [eq_div_iff (by positivity)] at h ⊢
  rw [pow_add, ← h]; ring

theorem sc_mono (A B : Set ℕ) (h : A ⊆ B) (hA : StronglyComplete A) : StronglyComplete B := by
  intro F
  obtain ⟨N, hN⟩ := hA F
  refine ⟨N, fun m hm => ?_⟩
  obtain ⟨S, h1, h2⟩ := hN m hm
  exact ⟨S, fun x hx => ⟨h (h1 x hx).1, (h1 x hx).2⟩, h2⟩

theorem rays_sub (α β : ℝ) (a b : ℕ) : rays (2^a*α) (2^b*β) ⊆ rays α β := by
  rintro m ⟨h0, n, h | h⟩
  · exact ⟨h0, n + a, Or.inl (by rw [h, pow_add, mul_assoc])⟩
  · exact ⟨h0, n + b, Or.inr (by rw [h, pow_add, mul_assoc])⟩

theorem rays_comm (α β : ℝ) : rays α β ⊆ rays β α := by
  rintro m ⟨h0, n, h | h⟩
  · exact ⟨h0, n, Or.inr h⟩
  · exact ⟨h0, n, Or.inl h⟩

end Prove2MeFloorDoubling.Proof_rational_ratio

open Prove2MeFloorDoubling.Proof_rational_ratio

theorem Prove2MeFloorDoubling.rational_ratio (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hrat : ∃ r : ℚ, α / β = (r : ℝ))
    (hratio : ∀ k : ℤ, α / β ≠ (2 : ℝ)^k) (hdyadic : ¬ (Dyadic α ∧ Dyadic β)) :
    StronglyComplete (rays α β) := by
  have hcs := core_strong
  obtain ⟨r, hr⟩ := hrat
  have hr0 : 0 < r := by
    have : (0:ℝ) < r := by rw [← hr]; positivity
    exact_mod_cast this
  obtain ⟨P, hP⟩ : ∃ P : ℕ, (P:ℤ) = r.num := ⟨r.num.toNat, Int.toNat_of_nonneg (Rat.num_pos.2 hr0).le⟩
  have hP0 : P ≠ 0 := by
    have := Rat.num_pos.2 hr0
    omega
  have hcop : Nat.Coprime P r.den := by
    have := r.reduced
    rwa [← hP, Int.natAbs_natCast] at this
  have hrR : α / β = (P:ℝ) / (r.den:ℝ) := by
    rw [hr, Rat.cast_def, ← hP]; push_cast; rfl
  obtain ⟨a, p, hp, hPp⟩ := Nat.exists_eq_two_pow_mul_odd hP0
  obtain ⟨b, q, hq, hQq⟩ := Nat.exists_eq_two_pow_mul_odd r.den_nz
  rw [hPp, hQq] at hrR hcop
  have hc : Nat.Coprime p q := (Nat.Coprime.coprime_mul_left hcop).coprime_mul_left_right
  have hp2 := Nat.odd_iff.1 hp
  have hq2 := Nat.odd_iff.1 hq
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hq0R : (0:ℝ) < q := by exact_mod_cast hq0
  have hp0R : (0:ℝ) < p := by exact_mod_cast hp0
  push_cast at hrR
  rw [div_eq_div_iff hβ.ne' (by positivity)] at hrR
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = 2^b * α / p := ⟨_, rfl⟩
  have hγ0 : 0 < γ := by rw [hγ]; positivity
  have h1 : 2^b * α = p * γ := by rw [hγ]; field_simp
  have h2 : 2^a * β = q * γ := by
    rw [hγ]; field_simp; linarith
  have hpq : p ≠ q := by
    rintro rfl
    apply hratio ((a:ℤ) - b)
    rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast, div_eq_div_iff hβ.ne' (by positivity)]
    have : (p:ℝ) * (2^b * α) = p * (2^a * β) := by rw [h1, h2]
    have := mul_left_cancel₀ hp0R.ne' this
    linarith
  apply sc_mono _ _ (rays_sub α β b a)
  by_cases hda : Dyadic (2^b * α)
  · have hdb : ¬ Dyadic (2^a * β) := fun h => hdyadic ⟨dy_pow _ _ hda, dy_pow _ _ h⟩
    have hp3 : 3 ≤ p := by
      by_contra hlt
      have : p = 1 := by omega
      subst this
      apply hdb
      rw [h2]
      apply dy_mul
      rw [h1] at hda
      simpa using hda
    exact sc_mono _ _ (rays_comm _ _) (hcs _ _ γ q p hγ0 h2 h1 hq0 hp3 hq2 hp2 hc.symm hpq.symm hdb)
  · by_cases hq3 : 3 ≤ q
    · exact hcs _ _ γ p q hγ0 h1 h2 hp0 hq3 hp2 hq2 hc hpq hda
    · have hq1 : q = 1 := by omega
      subst hq1
      have hdb : ¬ Dyadic (2^a * β) := by
        intro h
        apply hda
        rw [h1]
        apply dy_mul
        rw [h2] at h
        simpa using h
      exact sc_mono _ _ (rays_comm _ _) (hcs _ _ γ 1 p hγ0 h2 h1 hq0 (by omega) hq2 hp2 hc.symm hpq.symm hdb)
