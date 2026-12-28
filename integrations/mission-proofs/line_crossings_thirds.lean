-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeErdosLovaszSimmonsStrausLineCrossings.Proof_line_crossings_thirds.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeErdosLovaszSimmonsStrausLineCrossings

open Prove2MeErdosLovaszSimmonsStrausLineCrossings

namespace Prove2MeErdosLovaszSimmonsStrausLineCrossings.Proof_line_crossings_thirds

theorem arith1 (n p Q K r : ℕ) (hp : 1 ≤ p) (h : 3*n = 6*K+2*Q+r) (hr : r < 6*p+2)
  (hK : (Q=1 ∧ K=p) ∨ (Q=2 ∧ K=2*p) ∨ (3 ≤ Q ∧ 3*p ≤ K ∧ Q ≤ K)) :
  ∃ t1 t2 q : ℕ, t1 % 2 = n % 2 ∧ t2 % 2 = n % 2 ∧ t1 + t2 ≤ n ∧
    2*K + t1 ≤ n ∧ n ≤ 2*K+2*p+t1 ∧ 2*K + t2 ≤ n ∧ n ≤ 2*K+2*p+t2 ∧
    (t1+t2)/2 ≤ q ∧ q ≤ n/2 ∧ K ≤ q ∧ q ≤ K+p ∧ Q + q ≤ n/2+(t1+t2)/2 ∧ (n+1)/2+(t1+t2)/2 ≤ Q+1+q := by
  obtain ⟨a, s, hs, rfl⟩ : ∃ a s, s < 6 ∧ r = 6*a+s := ⟨r/6, r%6, by omega, by omega⟩
  have key : ∀ z1 z2 : ℕ, (∃ w, w + 2*z1+2*z2 = 6*a+s ∧ w ≤ 2*p+2 ∧ z1 ≤ p ∧ z2 ≤ p ∧ 2*K+2*z1 ≤ n ∧ 2*K+2*z2 ≤ n ∧ 2*n ≤ n + 4*K+2*z1+2*z2 ∧ (n-2*K-2*z1 + (n-2*K-2*z2) ≤ 2*Q) ∧ 2*Q ≤ n) → ∃ t1 t2 q : ℕ, t1 % 2 = n % 2 ∧ t2 % 2 = n % 2 ∧ t1 + t2 ≤ n ∧
    2*K + t1 ≤ n ∧ n ≤ 2*K+2*p+t1 ∧ 2*K + t2 ≤ n ∧ n ≤ 2*K+2*p+t2 ∧
    (t1+t2)/2 ≤ q ∧ q ≤ n/2 ∧ K ≤ q ∧ q ≤ K+p ∧ Q + q ≤ n/2+(t1+t2)/2 ∧ (n+1)/2+(t1+t2)/2 ≤ Q+1+q := by
    rintro z1 z2 ⟨w, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    refine ⟨n-2*K-2*z1, n-2*K-2*z2, K + min (w/2) p, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  interval_cases s
  · exact key a a ⟨2*a, by omega⟩
  · exact key a a ⟨2*a+1, by omega⟩
  · exact key a (a+1) ⟨2*a, by omega⟩
  · exact key a (a+1) ⟨2*a+1, by omega⟩
  · exact key a (a+1) ⟨2*a+2, by omega⟩
  · exact key (a+1) (a+1) ⟨2*a+1, by omega⟩

theorem arith2 (n p Q K r : ℕ) (hp : 1 ≤ p) (h : 3*n = 6*K+4*Q+r) (hr : r < 6*p+4)
  (hK : (Q=0 ∧ K = 0 ∧ n = 2*p+1) ∨ (Q=1 ∧ K=p) ∨ (Q=2 ∧ K=2*p) ∨ (3 ≤ Q ∧ 3*p ≤ K ∧ Q ≤ K)) :
  ∃ t1 t2 q1 q2 : ℕ, t1 % 2 = n % 2 ∧ t2 % 2 = n % 2 ∧ t1 + t2 ≤ n ∧
    K + (t1+t2)/2 ≤ n/2 ∧ (n+1)/2 ≤ K+p+(t1+t2)/2 ∧
    (t1+1)/2 ≤ q1 ∧ q1 ≤ n/2 ∧ K ≤ q1 ∧ q1 ≤ K+p ∧ Q + q1 ≤ (n+t1)/2 ∧ (n+t1)/2 ≤ Q+1+q1 ∧
    (t2+1)/2 ≤ q2 ∧ q2 ≤ n/2 ∧ K ≤ q2 ∧ q2 ≤ K+p ∧ Q + q2 ≤ (n+t2)/2 ∧ (n+t2)/2 ≤ Q+1+q2 := by
  obtain ⟨a, s, hs, rfl⟩ : ∃ a s, s < 6 ∧ r = 6*a+s := ⟨r/6, r%6, by omega, by omega⟩
  have key : ∀ z1 z2 : ℕ, (n ≤ 2*K+2*Q+2*z1 ∧ n ≤ 2*K+2*Q+2*z2 ∧ z1 ≤ p+1 ∧ z2 ≤ p+1 ∧ 2*z1+2*z2 ≤ 6*a+s ∧ 6*a+s ≤ 2*p+2*z1+2*z2 ∧ (2*K+2*Q+2*z1-n) + (2*K+2*Q+2*z2-n) ≤ n ∧ (2*K+2*Q+2*z1-n+1)/2 ≤ K + min z1 p ∧ (2*K+2*Q+2*z2-n+1)/2 ≤ K + min z2 p ∧ K + min z1 p ≤ n/2 ∧ K + min z2 p ≤ n/2) → ∃ t1 t2 q1 q2 : ℕ, t1 % 2 = n % 2 ∧ t2 % 2 = n % 2 ∧ t1 + t2 ≤ n ∧
    K + (t1+t2)/2 ≤ n/2 ∧ (n+1)/2 ≤ K+p+(t1+t2)/2 ∧
    (t1+1)/2 ≤ q1 ∧ q1 ≤ n/2 ∧ K ≤ q1 ∧ q1 ≤ K+p ∧ Q + q1 ≤ (n+t1)/2 ∧ (n+t1)/2 ≤ Q+1+q1 ∧
    (t2+1)/2 ≤ q2 ∧ q2 ≤ n/2 ∧ K ≤ q2 ∧ q2 ≤ K+p ∧ Q + q2 ≤ (n+t2)/2 ∧ (n+t2)/2 ≤ Q+1+q2 := by
    rintro z1 z2 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    refine ⟨2*K+2*Q+2*z1-n, 2*K+2*Q+2*z2-n, K + min z1 p, K + min z2 p, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  by_cases e1 : 6*a+s = 6*p+1
  · exact key p (p+1) (by omega)
  by_cases e2 : 6*a+s = 6*p+3
  · exact key (p+1) (p+1) (by omega)
  interval_cases s
  · exact key a a (by omega)
  · exact key a a (by omega)
  · exact key a (a+1) (by omega)
  · exact key a (a+1) (by omega)
  · exact key a (a+1) (by omega)
  · exact key (a+1) (a+1) (by omega)

structure ASeq (n : ℕ) where
  pos : ℕ → Fin n → ℕ
  M : ℕ
  lt : ∀ t i, pos t i < n
  inj : ∀ t i j, pos t i = pos t j → i = j
  step : ∀ t, ∃ a b, pos t b = pos t a + 1 ∧ pos (t+1) a = pos t a + 1 ∧ pos (t+1) b = pos t a ∧
    ∀ i, i ≠ a → i ≠ b → pos (t+1) i = pos t i
  rev : ∀ t i, pos (t+M) i + pos t i + 1 = n
  win : ∀ t t' t'' i j, t ≤ t' → t' ≤ t'' → t'' ≤ t+M → pos t i < pos t j → pos t' j < pos t' i →
    pos t'' j < pos t'' i

def Pcut {n : ℕ} (S : ASeq n) (t k : ℕ) : Finset (Fin n) := Finset.univ.filter (fun i => S.pos t i < k)

theorem mem_Pcut {n : ℕ} (S : ASeq n) (t k : ℕ) (i : Fin n) : i ∈ Pcut S t k ↔ S.pos t i < k := by
  simp [Pcut]

theorem divt (f : ℕ → ℕ) (hf : ∀ k, f (k+1) ≤ f k + 1) (q a b : ℕ) (hab : a ≤ b) (ha : f a ≤ q)
    (hb : q ≤ f b) : ∃ k, a ≤ k ∧ k ≤ b ∧ f k = q := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨a, le_rfl, le_rfl, by omega⟩
  | succ b hab ih =>
    by_cases h : q ≤ f b
    · obtain ⟨k, h1, h2, h3⟩ := ih h
      exact ⟨k, h1, by omega, h3⟩
    · exact ⟨b+1, by omega, le_rfl, by have := hf b; omega⟩

theorem divt' (f : ℕ → ℕ) (hf : ∀ k, f k ≤ f (k+1) + 1) (q a b : ℕ) (hab : a ≤ b) (ha : q ≤ f a)
    (hb : f b ≤ q) : ∃ k, a ≤ k ∧ k ≤ b ∧ f k = q := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨a, le_rfl, le_rfl, by omega⟩
  | succ b hab ih =>
    by_cases h : f b ≤ q
    · obtain ⟨k, h1, h2, h3⟩ := ih h
      exact ⟨k, h1, by omega, h3⟩
    · exact ⟨b+1, by omega, le_rfl, by have := hf b; omega⟩

theorem Pcut_mono {n : ℕ} (S : ASeq n) (t : ℕ) {k k' : ℕ} (h : k ≤ k') : Pcut S t k ⊆ Pcut S t k' := by
  intro i; simp only [mem_Pcut]; omega

theorem Pcut_succ {n : ℕ} (S : ASeq n) (t k : ℕ) :
    Pcut S t (k+1) = Pcut S t k ∨ ∃ c, Pcut S t (k+1) = insert c (Pcut S t k) := by
  by_cases h : ∃ c, S.pos t c = k
  · obtain ⟨c, hc⟩ := h
    right; refine ⟨c, ?_⟩
    ext i
    simp only [mem_Pcut, Finset.mem_insert]
    constructor
    · intro h
      by_cases h' : S.pos t i = k
      · left; exact S.inj t _ _ (by omega)
      · right; omega
    · rintro (rfl | h) <;> omega
  · left; ext i
    simp only [mem_Pcut]
    push Not at h
    have := h i
    omega

theorem ins_inter {n : ℕ} (c : Fin n) (P L : Finset (Fin n)) :
    (insert c P ∩ L).card ≤ (P ∩ L).card + 1 := by
  have : insert c P ∩ L ⊆ insert c (P ∩ L) := by
    intro i; simp only [Finset.mem_inter, Finset.mem_insert]; tauto
  exact (Finset.card_le_card this).trans (Finset.card_insert_le _ _)

theorem ins_sdiff {n : ℕ} (c : Fin n) (P L : Finset (Fin n)) :
    (L \ P).card ≤ (L \ insert c P).card + 1 := by
  have : L \ P ⊆ insert c (L \ insert c P) := by
    intro i; simp only [Finset.mem_sdiff, Finset.mem_insert]; tauto
  exact (Finset.card_le_card this).trans (Finset.card_insert_le _ _)

theorem givt {n : ℕ} (S : ASeq n) (L L' : Finset (Fin n)) (q q' t1 t2 k1 k2 : ℕ) (h12 : t1 ≤ t2)
    (h1 : q ≤ (Pcut S t1 k1 ∩ L).card) (h1' : q' ≤ (L' \ Pcut S t1 k1).card)
    (h2 : (Pcut S t2 k2 ∩ L).card ≤ q) (h2' : (L' \ Pcut S t2 k2).card ≤ q') :
    ∃ t k, t1 ≤ t ∧ t ≤ t2 ∧ (Pcut S t k ∩ L).card = q ∧ (L' \ Pcut S t k).card = q' := by
  have mA : ∀ t k k', k ≤ k' → (Pcut S t k ∩ L).card ≤ (Pcut S t k' ∩ L).card := fun t k k' h =>
    Finset.card_le_card (Finset.inter_subset_inter_right (Pcut_mono S t h))
  have mB : ∀ t k k', k ≤ k' → (L' \ Pcut S t k').card ≤ (L' \ Pcut S t k).card := fun t k k' h =>
    Finset.card_le_card (Finset.sdiff_subset_sdiff le_rfl (Pcut_mono S t h))
  by_cases hQ : ∃ k, q ≤ (Pcut S t2 k ∩ L).card ∧ q' ≤ (L' \ Pcut S t2 k).card
  · obtain ⟨k, hk, hk'⟩ := hQ
    rcases le_total k2 k with h | h
    · obtain ⟨j, j1, j2, j3⟩ := divt (fun k => (Pcut S t2 k ∩ L).card) (by
        intro k
        rcases Pcut_succ S t2 k with e | ⟨c, e⟩ <;> simp only [e]
        · omega
        · exact ins_inter _ _ _) q k2 k h h2 hk
      refine ⟨t2, j, h12, le_rfl, j3, ?_⟩
      have := mB t2 _ _ j1
      have := mB t2 _ _ j2
      omega
    · obtain ⟨j, j1, j2, j3⟩ := divt' (fun k => (L' \ Pcut S t2 k).card) (by
        intro k
        rcases Pcut_succ S t2 k with e | ⟨c, e⟩ <;> simp only [e]
        · omega
        · exact ins_sdiff _ _ _) q' k k2 h hk' h2'
      refine ⟨t2, j, h12, le_rfl, ?_, j3⟩
      have := mA t2 _ _ j1
      have := mA t2 _ _ j2
      omega
  · have : ∃ t, t1 ≤ t ∧ t < t2 ∧ (∃ k, q ≤ (Pcut S t k ∩ L).card ∧ q' ≤ (L' \ Pcut S t k).card) ∧
        ¬ (∃ k, q ≤ (Pcut S (t+1) k ∩ L).card ∧ q' ≤ (L' \ Pcut S (t+1) k).card) := by
      by_contra hcon
      push Not at hcon
      apply hQ
      have : ∀ t, t1 ≤ t → t ≤ t2 → (∃ k, q ≤ (Pcut S t k ∩ L).card ∧ q' ≤ (L' \ Pcut S t k).card) := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base => intro _; exact ⟨k1, h1, h1'⟩
        | succ t ht ih =>
          intro h
          by_contra hc
          push Not at hc
          obtain ⟨k, hk1, hk2⟩ := hcon t ht (by omega) (ih (by omega))
          have := hc k hk1
          omega
      exact this t2 h12 le_rfl
    obtain ⟨t, ht1, ht2, ⟨k, hk, hk'⟩, hn⟩ := this
    refine ⟨t, k, ht1, ht2.le, ?_⟩
    push Not at hn
    obtain ⟨a, b, s1, s2, s3, s4⟩ := S.step t
    have hka : k = S.pos t a + 1 := by
      by_contra hne
      have : Pcut S (t+1) k = Pcut S t k := by
        ext i
        simp only [mem_Pcut]
        by_cases ha : i = a
        · subst ha; omega
        by_cases hb : i = b
        · subst hb; omega
        rw [s4 i ha hb]
      have h := hn k
      rw [this] at h
      have := h hk
      omega
    have e1 : Pcut S (t+1) (k+1) = insert b (Pcut S t k) := by
      ext i
      simp only [mem_Pcut, Finset.mem_insert]
      by_cases ha : i = a
      · subst ha; omega
      by_cases hb : i = b
      · subst hb; simp; omega
      rw [s4 i ha hb]
      have : S.pos t i ≠ S.pos t b := fun h => hb (S.inj _ _ _ h)
      simp [hb]; omega
    have e2 : Pcut S t k = insert a (Pcut S (t+1) (k-1)) := by
      ext i
      simp only [mem_Pcut, Finset.mem_insert]
      by_cases ha : i = a
      · subst ha; simp; omega
      by_cases hb : i = b
      · subst hb; simp [ha]; omega
      rw [s4 i ha hb]
      have : S.pos t i ≠ S.pos t a := fun h => ha (S.inj _ _ _ h)
      simp [ha]; omega
    constructor
    · by_contra hne
      have h3 := ins_inter a (Pcut S (t+1) (k-1)) L
      rw [← e2] at h3
      have h4 := hn (k-1) (by omega)
      have : (L' \ Pcut S t k).card ≤ (L' \ Pcut S (t+1) (k-1)).card := by
        rw [e2]; exact Finset.card_le_card (Finset.sdiff_subset_sdiff le_rfl (Finset.subset_insert _ _))
      omega
    · by_contra hne
      have h3 := ins_sdiff b (Pcut S t k) L'
      rw [← e1] at h3
      have h5 : (Pcut S t k ∩ L).card ≤ (Pcut S (t+1) (k+1) ∩ L).card := by
        rw [e1]; exact Finset.card_le_card (Finset.inter_subset_inter_right (Finset.subset_insert _ _))
      have h4 := hn (k+1) (by omega)
      omega

theorem rows {n : ℕ} (S : ASeq n) (t0 k0 : ℕ) (p : ℕ) : ∀ (A B : Finset (Fin n)) (a b : ℕ → ℕ),
    A ⊆ Pcut S t0 k0 → Disjoint B (Pcut S t0 k0) → A.card = ∑ i ∈ Finset.range (p+1), a i →
    B.card = ∑ i ∈ Finset.range (p+1), b i →
    ∃ (row : Fin n → ℕ) (T K : ℕ → ℕ), (∀ x, row x < p+1) ∧
      (∀ j < p+1, (A.filter (fun x => row x = j)).card = a j) ∧
      (∀ j < p+1, (B.filter (fun x => row x = j)).card = b j) ∧
      ∀ x y, row x ≠ row y → ∃ j ∈ Finset.range p, ¬ (x ∈ Pcut S (T j) (K j) ↔ y ∈ Pcut S (T j) (K j)) := by
  induction p with
  | zero =>
    intro A B a b hA hB ha hb
    refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, by simp, ?_, ?_, by simp⟩
    · intro j hj
      obtain rfl : j = 0 := by omega
      simpa using ha
    · intro j hj
      obtain rfl : j = 0 := by omega
      simpa using hb
  | succ p ih =>
    intro A B a b hA hB ha hb
    rw [Finset.sum_range_succ'] at ha hb
    have eA : Pcut S t0 k0 ∩ A = A := Finset.inter_eq_right.2 hA
    have eB : B \ Pcut S t0 k0 = B := Finset.sdiff_eq_self_of_disjoint hB
    have hrev : ∀ i, i ∈ Pcut S (t0 + S.M) (n - k0) → i ∉ Pcut S t0 k0 := by
      intro i; simp only [mem_Pcut]; have := S.rev t0 i; omega
    have hrev' : ∀ i, i ∉ Pcut S (t0 + S.M) (n - k0) → i ∈ Pcut S t0 k0 := by
      intro i; simp only [mem_Pcut]; have := S.rev t0 i; omega
    obtain ⟨t, k, -, -, h1, h2⟩ := givt S A B (a 0) (B.card - b 0) t0 (t0 + S.M) k0 (n - k0) (by omega)
      (by rw [eA]; omega) (by rw [eB]; omega)
      (by
        have : Pcut S (t0 + S.M) (n - k0) ∩ A = ∅ := by
          ext i; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false]
          rintro ⟨h, h'⟩; exact hrev i h (hA h')
        rw [this]; simp)
      (by
        have : B \ Pcut S (t0 + S.M) (n - k0) = ∅ := by
          ext i; simp only [Finset.mem_sdiff, Finset.notMem_empty, iff_false]
          rintro ⟨h, h'⟩; exact Finset.disjoint_left.1 hB h (hrev' i h')
        rw [this]; simp)
    set R := Pcut S t k with hR
    have cA := Finset.card_sdiff_add_card_inter A R
    have cB := Finset.card_sdiff_add_card_inter B R
    rw [Finset.inter_comm] at cA
    obtain ⟨row, T, K, r1, r2, r3, r4⟩ := ih (A \ R) (B \ R) (fun i => a (i+1)) (fun i => b (i+1))
      (Finset.sdiff_subset.trans hA) (Finset.disjoint_of_subset_left Finset.sdiff_subset hB)
      (by omega) (by omega)
    refine ⟨fun x => if x ∈ R then 0 else row x + 1, fun j => if j = 0 then t else T (j-1),
      fun j => if j = 0 then k else K (j-1), ?_, ?_, ?_, ?_⟩
    · intro x; dsimp only; have := r1 x; split_ifs <;> omega
    · intro j hj
      rcases j with _ | j
      · rw [← h1]; congr 1; ext x; by_cases hx : x ∈ R <;> simp [hx]
      · rw [← r2 j (by omega)]; congr 1; ext x; by_cases hx : x ∈ R <;> simp [hx]
    · intro j hj
      rcases j with _ | j
      · have : (B ∩ R).card = b 0 := by omega
        rw [← this]; congr 1; ext x; by_cases hx : x ∈ R <;> simp [hx]
      · rw [← r3 j (by omega)]; congr 1; ext x; by_cases hx : x ∈ R <;> simp [hx]
    · intro x y hxy
      dsimp only at hxy
      by_cases hx : x ∈ R <;> by_cases hy : y ∈ R
      · simp [hx, hy] at hxy
      · exact ⟨0, by simp, by simp only [if_true]; rw [← hR]; tauto⟩
      · exact ⟨0, by simp, by simp only [if_true]; rw [← hR]; tauto⟩
      · simp only [hx, hy, if_false] at hxy
        obtain ⟨j, hj, h⟩ := r4 x y (by omega)
        exact ⟨j+1, by simp at hj ⊢; omega, by simpa using h⟩

def ind {n : ℕ} (A : Finset (Fin n)) (x : Fin n) : ℤ := if x ∈ A then 1 else 0
def sep {n : ℕ} (X : Finset (Fin n)) (x y : Fin n) : ℤ := if (x ∈ X ↔ y ∈ X) then 0 else 1
def cr {n : ℕ} (E : Finset (Fin n × Fin n)) (X : Finset (Fin n)) : ℤ := ∑ e ∈ E, sep X e.1 e.2
def dl {n : ℕ} (E : Finset (Fin n × Fin n)) (U : Finset (Fin n)) : ℤ := ∑ e ∈ E, (ind U e.1 + ind U e.2)
def pr {n : ℕ} (κ : Fin n → Fin n → ℤ) : ℤ := ∑ x, ∑ y, if x < y then κ x y else 0

theorem sum_ind {n : ℕ} (A : Finset (Fin n)) : ∑ x, ind A x = A.card := by
  simp [ind]

theorem edge_le {n : ℕ} (E : Finset (Fin n × Fin n)) (hE : ∀ e ∈ E, e.1 < e.2) (κ : Fin n → Fin n → ℤ)
    (h : ∀ x y, 0 ≤ κ x y) : ∑ e ∈ E, κ e.1 e.2 ≤ pr κ := by
  unfold pr
  rw [← Finset.sum_product', ← Finset.sum_filter]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro e he; simp [hE e he]
  · intros; exact h _ _

theorem pr_fg {n : ℕ} (f g : Fin n → ℤ) :
    pr (fun x y => f x * g y + g x * f y) = (∑ x, f x) * (∑ x, g x) - ∑ x, f x * g x := by
  have h1 : ∑ x, ∑ y, (if x < y then g x * f y else 0) = ∑ x, ∑ y, (if y < x then f x * g y else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _
    split_ifs <;> ring
  have h2 : ∑ x, f x * g x = ∑ x, ∑ y, (if x = y then f x * g y else 0) := by simp
  have h3 : pr (fun x y => f x * g y + g x * f y) = ∑ x, ∑ y, (if x < y then f x * g y else 0) +
      ∑ x, ∑ y, (if x < y then g x * f y else 0) := by
    unfold pr
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro x _
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro y _
    split_ifs <;> ring
  rw [h3, h1, h2, Finset.sum_mul_sum, eq_sub_iff_add_eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro x _
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro y _
  rcases lt_trichotomy x y with h | h | h
  · simp [h, h.not_gt, h.ne]
  · simp [h]
  · simp [h, h.not_gt, h.ne']

theorem choose2 (a : ℕ) : 2 * (a.choose 2 : ℤ) = a * a - a := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.choose_succ_succ' a 1]; push_cast; simp; linarith

theorem pr_self {n : ℕ} (A : Finset (Fin n)) : pr (fun x y => ind A x * ind A y) = (A.card.choose 2 : ℤ) := by
  have h := pr_fg (ind A) (ind A)
  have h1 : pr (fun x y => ind A x * ind A y + ind A x * ind A y) = 2 * pr (fun x y => ind A x * ind A y) := by
    unfold pr
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _
    split_ifs <;> ring
  have h2 : ∑ x, ind A x * ind A x = A.card := by
    rw [← sum_ind]; apply Finset.sum_congr rfl; intro x _; unfold ind; split_ifs <;> simp
  rw [h1, h2, sum_ind] at h
  have := choose2 A.card
  linarith

theorem pr_disj {n : ℕ} (A B : Finset (Fin n)) (h : Disjoint A B) :
    pr (fun x y => ind A x * ind B y + ind B x * ind A y) = (A.card : ℤ) * B.card := by
  rw [pr_fg, sum_ind, sum_ind]
  have : ∑ x, ind A x * ind B x = 0 := by
    apply Finset.sum_eq_zero; intro x _; unfold ind
    by_cases hx : x ∈ A
    · simp [Finset.disjoint_left.1 h hx]
    · simp [hx]
  rw [this]; ring

theorem pr_add {n : ℕ} (f g : Fin n → Fin n → ℤ) : pr (fun x y => f x y + g x y) = pr f + pr g := by
  unfold pr
  rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro x _
  rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro y _
  split_ifs <;> ring

theorem pr_mul {n : ℕ} (c : ℤ) (f : Fin n → Fin n → ℤ) : pr (fun x y => c * f x y) = c * pr f := by
  unfold pr
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _
  split_ifs <;> ring

theorem pr_sum {n : ℕ} (p : ℕ) (f : ℕ → Fin n → Fin n → ℤ) :
    pr (fun x y => ∑ j ∈ Finset.range p, f j x y) = ∑ j ∈ Finset.range p, pr (f j) := by
  induction p with
  | zero => simp [pr]
  | succ p ih => simp only [Finset.sum_range_succ]; rw [pr_add, ih]

theorem rowsum {n : ℕ} (A : Finset (Fin n)) (row : Fin n → ℕ) (p : ℕ) (x y : Fin n) (hx : row x < p) :
    ∑ j ∈ Finset.range p, ind (A.filter (fun x => row x = j)) x * ind (A.filter (fun x => row x = j)) y =
      if row x = row y then ind A x * ind A y else 0 := by
  rw [Finset.sum_eq_single_of_mem (row x) (by simpa using hx)]
  · by_cases h : row x = row y
    · simp [ind, h]
    · have h' : ¬ row y = row x := fun e => h e.symm
      simp [ind, h, h']
  · intro j _ hj
    have : ¬ row x = j := fun e => hj e.symm
    simp [ind, this]

theorem sizes (p Q q : ℕ) (h1 : p*Q ≤ q) (h2 : q ≤ p*Q+p) : ∃ a : ℕ → ℕ, q = ∑ j ∈ Finset.range p, a j ∧
    ∑ j ∈ Finset.range p, ((a j).choose 2 : ℤ) = p * (Q.choose 2) + Q * (q - p*Q) := by
  have hc : ((Finset.range p).filter (fun j => j < q - p*Q)).card = q - p*Q := by
    have : (Finset.range p).filter (fun j => j < q - p*Q) = Finset.range (q-p*Q) := by
      ext j; simp; omega
    rw [this]; simp
  refine ⟨fun j => Q + if j < q - p*Q then 1 else 0, ?_, ?_⟩
  · rw [Finset.sum_add_distrib, Finset.sum_boole, hc]; simp; omega
  · have : ∀ j, (((Q + if j < q - p*Q then 1 else 0 : ℕ).choose 2 : ℕ) : ℤ) = Q.choose 2 + Q * (if j < q - p*Q then 1 else 0) := by
      intro j; split_ifs
      · rw [Nat.choose_succ_succ' Q 1]; push_cast; simp; ring
      · simp
    simp only [this]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, hc]
    simp [Nat.cast_sub h1]

theorem sep_nonneg {n : ℕ} (X : Finset (Fin n)) (x y : Fin n) : 0 ≤ sep X x y := by
  unfold sep; split_ifs <;> simp

theorem sepsum {n : ℕ} (F : ℕ → Finset (Fin n)) (p : ℕ) (x y : Fin n)
    (h : ∃ j ∈ Finset.range p, ¬ (x ∈ F j ↔ y ∈ F j)) : 1 ≤ ∑ j ∈ Finset.range p, sep (F j) x y := by
  obtain ⟨j, hj, h⟩ := h
  have : sep (F j) x y = 1 := by unfold sep; rw [if_neg h]
  rw [← this]
  exact Finset.single_le_sum (f := fun j => sep (F j) x y) (fun i _ => sep_nonneg _ _ _) hj

theorem LA {n : ℕ} (S : ASeq n) (E : Finset (Fin n × Fin n)) (hE : ∀ e ∈ E, e.1 < e.2) (C : ℤ)
    (hC : ∀ t k, cr E (Pcut S t k) ≤ C) (p Q t1 k1 t2 k2 : ℕ)
    (X Y : Finset (Fin n)) (hX : X = Pcut S t1 k1) (hY : Y = Pcut S t2 k2)
    (ha : (p+1)*Q ≤ (X ∩ Y).card) (ha' : (X ∩ Y).card ≤ (p+1)*Q+(p+1))
    (hb : (p+1)*Q ≤ (Xᶜ ∩ Yᶜ).card) (hb' : (Xᶜ ∩ Yᶜ).card ≤ (p+1)*Q+(p+1)) :
    2*(E.card:ℤ) - dl E (symmDiff X Y) - 2*(2*(p+1)*(Q.choose 2) + Q*((X ∩ Y).card + (Xᶜ ∩ Yᶜ).card - 2*(p+1)*Q)) ≤ 2*(p+1)*C := by
  obtain ⟨a, a1, a2⟩ := sizes _ _ _ ha ha'
  obtain ⟨b, b1, b2⟩ := sizes _ _ _ hb hb'
  obtain ⟨row, T, K, r1, r2, r3, r4⟩ := rows S t1 k1 p (X ∩ Y) (Xᶜ ∩ Yᶜ) a b
    (by rw [← hX]; exact Finset.inter_subset_left)
    (by rw [← hX, Finset.disjoint_left]; intro x; simp; tauto) a1 b1
  set A := X ∩ Y with hA
  set B := Xᶜ ∩ Yᶜ with hB
  let κ : Fin n → Fin n → ℤ := fun x y => 2 * (∑ j ∈ Finset.range (p+1), ind (A.filter (fun x => row x = j)) x * ind (A.filter (fun x => row x = j)) y + ∑ j ∈ Finset.range (p+1), ind (B.filter (fun x => row x = j)) x * ind (B.filter (fun x => row x = j)) y)
  have hκ : pr κ = 2 * (∑ j ∈ Finset.range (p+1), ((a j).choose 2 : ℤ) + ∑ j ∈ Finset.range (p+1), ((b j).choose 2 : ℤ)) := by
    simp only [κ]
    rw [pr_mul, pr_add, pr_sum, pr_sum]
    congr 2
    · apply Finset.sum_congr rfl; intro j hj; rw [pr_self, r2 j (by simpa using hj)]
    · apply Finset.sum_congr rfl; intro j hj; rw [pr_self, r3 j (by simpa using hj)]
  have hpt : ∀ x y, 0 ≤ κ x y ∧ 2 - (ind (symmDiff X Y) x + ind (symmDiff X Y) y) - sep X x y - sep Y x y - 2 * ∑ j ∈ Finset.range p, sep (Pcut S (T j) (K j)) x y ≤ κ x y := by
    intro x y
    simp only [κ]
    rw [rowsum _ _ _ _ _ (r1 x), rowsum _ _ _ _ _ (r1 x)]
    have hs : 0 ≤ ∑ j ∈ Finset.range p, sep (Pcut S (T j) (K j)) x y :=
      Finset.sum_nonneg (fun _ _ => sep_nonneg _ _ _)
    have hs' : row x ≠ row y → 1 ≤ ∑ j ∈ Finset.range p, sep (Pcut S (T j) (K j)) x y :=
      fun h => sepsum (fun j => Pcut S (T j) (K j)) p x y (r4 x y h)
    generalize ∑ j ∈ Finset.range p, sep (Pcut S (T j) (K j)) x y = V at hs hs' ⊢
    by_cases hr : row x = row y
    · simp only [hr, if_true]
      by_cases x1 : x ∈ X <;> by_cases x2 : x ∈ Y <;> by_cases y1 : y ∈ X <;> by_cases y2 : y ∈ Y <;>
        simp [ind, sep, hA, hB, Finset.mem_symmDiff, x1, x2, y1, y2] <;> omega
    · have := hs' hr
      simp only [hr, if_false]
      by_cases x1 : x ∈ X <;> by_cases x2 : x ∈ Y <;> by_cases y1 : y ∈ X <;> by_cases y2 : y ∈ Y <;>
        simp [ind, sep, Finset.mem_symmDiff, x1, x2, y1, y2] <;> omega
  have h1 := edge_le E hE κ (fun x y => (hpt x y).1)
  have h2 : ∑ e ∈ E, (2 - (ind (symmDiff X Y) e.1 + ind (symmDiff X Y) e.2) - sep X e.1 e.2 - sep Y e.1 e.2 - 2 * ∑ j ∈ Finset.range p, sep (Pcut S (T j) (K j)) e.1 e.2) ≤ ∑ e ∈ E, κ e.1 e.2 :=
    Finset.sum_le_sum (fun e _ => (hpt e.1 e.2).2)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm (s := E)] at h2
  have h3 : ∑ j ∈ Finset.range p, ∑ e ∈ E, sep (Pcut S (T j) (K j)) e.1 e.2 ≤ p * C := by
    have := Finset.sum_le_sum (s := Finset.range p) (fun j _ => hC (T j) (K j))
    simpa [cr] using this
  have h4 := hC t1 k1
  have h5 := hC t2 k2
  rw [← hX] at h4; rw [← hY] at h5
  unfold cr at h4 h5
  unfold dl
  rw [hκ, a2, b2] at h1
  simp only [Finset.sum_const, nsmul_eq_mul] at h2
  push_cast at *
  linarith

theorem crossneg (b c b' c' : ℤ) (h1 : 0 ≤ b) (h2 : 0 ≤ b') (h : b = 0 ∨ b' = 0)
    (k1 : c' + b - b' - c ≤ 1) (k2 : -1 ≤ c' + b - b' - c) :
    b * c' + b' * c - b * c - b' * c' ≤ 0 := by
  rcases h with rfl | rfl
  · have : b' = 0 ∨ 1 ≤ b' := by omega
    rcases this with rfl | h
    · simp
    · nlinarith [mul_nonneg h2 (by linarith : 0 ≤ 1 - b' - (c - c')), mul_nonneg h2 (by linarith : 0 ≤ b' - 1)]
  · have : b = 0 ∨ 1 ≤ b := by omega
    rcases this with rfl | h
    · simp
    · nlinarith [mul_nonneg h1 (by linarith : 0 ≤ 1 - b - (c' - c)), mul_nonneg h1 (by linarith : 0 ≤ b - 1)]

set_option maxHeartbeats 1000000 in
theorem ptLB {n : ℕ} (X Y Z : Finset (Fin n)) (x y : Fin n) :
    let W : ℤ := (ind (Z \ (X ∩ Y)) x * ind (Z \ (X ∩ Y)) y + ind ((X ∪ Y) \ Z) x * ind ((X ∪ Y) \ Z) y) + (((ind ((X \ Y) ∩ Z) x * ind ((X \ Y) \ Z) y + ind ((X \ Y) \ Z) x * ind ((X \ Y) ∩ Z) y) + (ind ((Y \ X) \ Z) x * ind ((Y \ X) ∩ Z) y + ind ((Y \ X) ∩ Z) x * ind ((Y \ X) \ Z) y)) + ((-1) * (ind ((X \ Y) ∩ Z) x * ind ((Y \ X) ∩ Z) y + ind ((Y \ X) ∩ Z) x * ind ((X \ Y) ∩ Z) y) + (-1) * (ind ((Y \ X) \ Z) x * ind ((X \ Y) \ Z) y + ind ((X \ Y) \ Z) x * ind ((Y \ X) \ Z) y)))
    let L : ℤ := 2 + (ind (symmDiff X Y) x + ind (symmDiff X Y) y) - sep X x y - sep Y x y - 2 * sep Z x y
    let ρ : ℤ := ind (Z ∩ (X ∪ Y)) x * ind (Z ∩ (X ∪ Y)) y + ind ((Xᶜ ∪ Yᶜ) \ Z) x * ind ((Xᶜ ∪ Yᶜ) \ Z) y
    0 ≤ W ∧ 0 ≤ ρ ∧ L ≤ 2 * (ρ + W) ∧ L - 2 ≤ 2 * W := by
  intro W L ρ
  simp only [W, L, ρ, ind, sep, Finset.mem_symmDiff, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union, Finset.mem_compl]
  by_cases h1 : x ∈ X <;> by_cases h2 : x ∈ Y <;> by_cases h3 : x ∈ Z <;> by_cases h4 : y ∈ X <;> by_cases h5 : y ∈ Y <;> by_cases h6 : y ∈ Z <;>
    simp [h1, h2, h3, h4, h5, h6]

set_option maxHeartbeats 2000000 in
theorem LB {n : ℕ} (S : ASeq n) (E : Finset (Fin n × Fin n)) (hE : ∀ e ∈ E, e.1 < e.2) (C : ℤ)
    (hC : ∀ t k, cr E (Pcut S t k) ≤ C) (p Q t1 k1 t2 k2 q : ℕ) (h12 : t1 ≤ t2) (h12' : t2 ≤ t1 + S.M)
    (X Y : Finset (Fin n)) (hX : X = Pcut S t1 k1) (hY : Y = Pcut S t2 k2)
    (hr1 : X.card ≤ Y.card + 1) (hr2 : Y.card ≤ X.card + 1)
    (ha : (p+1)*Q ≤ q) (ha' : q ≤ (p+1)*Q+(p+1))
    (q1 : (Y \ X).card ≤ q) (q2 : (X \ Y).card ≤ q) (q3 : q ≤ Y.card) (q4 : q ≤ Yᶜ.card)
    (d1 : Q + q ≤ Yᶜ.card + (Y \ X).card) (d1' : Yᶜ.card + (Y \ X).card ≤ Q + 1 + q)
    (d2 : Q + q ≤ Y.card + (X \ Y).card) (d2' : Y.card + (X \ Y).card ≤ Q + 1 + q) :
    2*(E.card:ℤ) + dl E (symmDiff X Y) - 2*((2*(p+1)+2)*(Q.choose 2) + Q*(Yᶜ.card + (Y \ X).card + Y.card + (X \ Y).card - (2*(p+1)+2)*Q)) ≤ 2*(p+2)*C := by
  have hXr : ∀ i, i ∈ Pcut S (t1 + S.M) (n - k1) ↔ i ∉ X := by
    intro i; rw [hX]; simp only [mem_Pcut]; have := S.rev t1 i; omega
  obtain ⟨t, k, ht1, ht2, z1, z2⟩ := givt S (X ∪ Y) (Xᶜ ∪ Yᶜ) q q t2 (t1 + S.M) k2 (n - k1) h12'
    (by rw [← hY]; refine q3.trans (Finset.card_le_card ?_); intro i hi; simp only [Finset.mem_inter, Finset.mem_union]; tauto)
    (by rw [← hY]; refine q4.trans (Finset.card_le_card ?_); intro i hi; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_compl] at hi ⊢; tauto)
    (by refine le_trans (Finset.card_le_card ?_) q1; intro i; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, hXr]; tauto)
    (by refine le_trans (Finset.card_le_card ?_) q2; intro i; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_compl, hXr]; tauto)
  obtain ⟨a, a1, a2⟩ := sizes _ _ _ ha ha'
  obtain ⟨row, T, K, r1, r2, r3, r4⟩ := rows S t k p (Pcut S t k ∩ (X ∪ Y)) ((Xᶜ ∪ Yᶜ) \ Pcut S t k) a a
    Finset.inter_subset_left Finset.sdiff_disjoint (by omega) (by omega)
  have hone : (∀ i, i ∈ Pcut S t k → i ∈ X → i ∈ Y) ∨ (∀ j, j ∉ Pcut S t k → j ∈ Y → j ∈ X) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨i, i1, i2, i3⟩, ⟨j, j1, j2, j3⟩⟩ := hcon
    rw [hX] at i2 j3; rw [hY] at i3 j2
    simp only [mem_Pcut] at i1 i2 i3 j1 j2 j3
    have := S.win t1 t2 t i j h12 ht1 ht2 (by omega) (by omega)
    omega
  have hZ := hC t k
  set Z := Pcut S t k with hZd
  set A := Z ∩ (X ∪ Y) with hA
  set B := (Xᶜ ∪ Yᶜ) \ Z with hB
  let Wp := Z \ (X ∩ Y)
  let Wm := (X ∪ Y) \ Z
  let b1 := (X \ Y) ∩ Z
  let c1 := (Y \ X) ∩ Z
  let b2 := (Y \ X) \ Z
  let c2 := (X \ Y) \ Z
  have cX := Finset.card_sdiff_add_card_inter X Y
  have cY := Finset.card_sdiff_add_card_inter Y X
  rw [Finset.inter_comm] at cY
  have cXY : c2.card + b1.card = (X \ Y).card := Finset.card_sdiff_add_card_inter (X \ Y) Z
  have cYX : b2.card + c1.card = (Y \ X).card := Finset.card_sdiff_add_card_inter (Y \ X) Z
  have eWp : Wp.card + q = Yᶜ.card + (Y \ X).card := by
    rw [← z2]; zify; simp only [← sum_ind]; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro x _
    by_cases x1 : x ∈ X <;> by_cases x2 : x ∈ Y <;> by_cases x3 : x ∈ Z <;> simp [ind, Wp, hB, x1, x2, x3]
  have eWm : Wm.card + q = Y.card + (X \ Y).card := by
    rw [← z1]; zify; simp only [← sum_ind]; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro x _
    by_cases x1 : x ∈ X <;> by_cases x2 : x ∈ Y <;> by_cases x3 : x ∈ Z <;> simp [ind, Wm, hA, x1, x2, x3]
  have hcross : (b1.card:ℤ) * c2.card + b2.card * c1.card - b1.card * c1.card - b2.card * c2.card ≤ 0 := by
    apply crossneg _ _ _ _ (by omega) (by omega) _ (by omega) (by omega)
    rcases hone with h | h
    · left
      have : b1.card = 0 := by
        rw [Finset.card_eq_zero]; ext i; simp only [b1, Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty, iff_false]
        rintro ⟨⟨h1, h2⟩, h3⟩; exact h2 (h i h3 h1)
      exact_mod_cast this
    · right
      have : b2.card = 0 := by
        rw [Finset.card_eq_zero]; ext i; simp only [b2, Finset.mem_sdiff, Finset.notMem_empty, iff_false]
        rintro ⟨⟨h1, h2⟩, h3⟩; exact h2 (h i h3 h1)
      exact_mod_cast this
  let κ : Fin n → Fin n → ℤ := fun x y => 2 * ((∑ j ∈ Finset.range (p+1), ind (A.filter (fun x => row x = j)) x * ind (A.filter (fun x => row x = j)) y + ∑ j ∈ Finset.range (p+1), ind (B.filter (fun x => row x = j)) x * ind (B.filter (fun x => row x = j)) y) + ((ind Wp x * ind Wp y + ind Wm x * ind Wm y) + (((ind b1 x * ind c2 y + ind c2 x * ind b1 y) + (ind b2 x * ind c1 y + ind c1 x * ind b2 y)) + ((-1) * (ind b1 x * ind c1 y + ind c1 x * ind b1 y) + (-1) * (ind b2 x * ind c2 y + ind c2 x * ind b2 y)))))
  have hκ : pr κ = 2 * ((∑ j ∈ Finset.range (p+1), ((a j).choose 2 : ℤ) + ∑ j ∈ Finset.range (p+1), ((a j).choose 2 : ℤ)) + (((Wp.card.choose 2 : ℤ) + (Wm.card.choose 2 : ℤ)) + (((b1.card:ℤ) * c2.card + b2.card * c1.card) + ((-1) * (b1.card * c1.card) + (-1) * (b2.card * c2.card))))) := by
    have dj1 : Disjoint b1 c2 := by
      rw [Finset.disjoint_left]; intro x; simp only [b1, c2, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have dj2 : Disjoint b2 c1 := by
      rw [Finset.disjoint_left]; intro x; simp only [b2, c1, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have dj3 : Disjoint b1 c1 := by
      rw [Finset.disjoint_left]; intro x; simp only [b1, c1, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have dj4 : Disjoint b2 c2 := by
      rw [Finset.disjoint_left]; intro x; simp only [b2, c2, Finset.mem_sdiff]; tauto
    rw [← pr_disj _ _ dj1, ← pr_disj _ _ dj2, ← pr_disj _ _ dj3, ← pr_disj _ _ dj4, ← pr_self Wp, ← pr_self Wm]
    have eA : ∑ j ∈ Finset.range (p+1), ((a j).choose 2 : ℤ) = ∑ j ∈ Finset.range (p+1), pr (fun x y => ind (A.filter (fun x => row x = j)) x * ind (A.filter (fun x => row x = j)) y) := by
      apply Finset.sum_congr rfl; intro j hj; rw [pr_self, r2 j (by simpa using hj)]
    have eB : ∑ j ∈ Finset.range (p+1), ((a j).choose 2 : ℤ) = ∑ j ∈ Finset.range (p+1), pr (fun x y => ind (B.filter (fun x => row x = j)) x * ind (B.filter (fun x => row x = j)) y) := by
      apply Finset.sum_congr rfl; intro j hj; rw [pr_self, r3 j (by simpa using hj)]
    conv_rhs => enter [2, 1, 1]; rw [eA]
    conv_rhs => enter [2, 1, 2]; rw [eB]
    simp only [κ]
    simp only [pr_mul, pr_add, pr_sum]
  have hpt : ∀ x y, 0 ≤ κ x y ∧ 2 + (ind (symmDiff X Y) x + ind (symmDiff X Y) y) - sep X x y - sep Y x y - 2 * sep Z x y - 2 * ∑ j ∈ Finset.range p, sep (Pcut S (T j) (K j)) x y ≤ κ x y := by
    intro x y
    simp only [κ]
    rw [rowsum _ _ _ _ _ (r1 x), rowsum _ _ _ _ _ (r1 x)]
    have hs : 0 ≤ ∑ j ∈ Finset.range p, sep (Pcut S (T j) (K j)) x y :=
      Finset.sum_nonneg (fun _ _ => sep_nonneg _ _ _)
    have hs' : row x ≠ row y → 1 ≤ ∑ j ∈ Finset.range p, sep (Pcut S (T j) (K j)) x y :=
      fun h => sepsum (fun j => Pcut S (T j) (K j)) p x y (r4 x y h)
    generalize ∑ j ∈ Finset.range p, sep (Pcut S (T j) (K j)) x y = V at hs hs' ⊢
    obtain ⟨p1, p2, p3, p4⟩ := ptLB X Y Z x y
    by_cases hr : row x = row y
    · simp only [hr, if_true]
      constructor
      · linarith
      · linarith
    · have := hs' hr
      simp only [hr, if_false]
      constructor
      · linarith
      · linarith
  have h1 := edge_le E hE κ (fun x y => (hpt x y).1)
  have h2 : ∑ e ∈ E, (2 + (ind (symmDiff X Y) e.1 + ind (symmDiff X Y) e.2) - sep X e.1 e.2 - sep Y e.1 e.2 - 2 * sep Z e.1 e.2 - 2 * ∑ j ∈ Finset.range p, sep (Pcut S (T j) (K j)) e.1 e.2) ≤ ∑ e ∈ E, κ e.1 e.2 :=
    Finset.sum_le_sum (fun e _ => (hpt e.1 e.2).2)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm (s := E)] at h2
  have h3 : ∑ j ∈ Finset.range p, ∑ e ∈ E, sep (Pcut S (T j) (K j)) e.1 e.2 ≤ p * C := by
    have := Finset.sum_le_sum (s := Finset.range p) (fun j _ => hC (T j) (K j))
    simpa [cr] using this
  have h4 := hC t1 k1
  have h5 := hC t2 k2
  rw [← hX] at h4; rw [← hY] at h5
  unfold cr at h4 h5 hZ
  unfold dl
  have lin : ∀ D : ℕ, Q ≤ D → D ≤ Q + 1 → (D.choose 2 : ℤ) = Q.choose 2 + Q * (D - Q) := by
    intro D h h'
    obtain rfl | rfl : D = Q ∨ D = Q + 1 := by omega
    · simp
    · rw [Nat.choose_succ_succ' Q 1]; push_cast; simp; ring
  rw [hκ, a2, lin Wp.card (by omega) (by omega), lin Wm.card (by omega) (by omega)] at h1
  simp only [Finset.sum_const, nsmul_eq_mul] at h2
  have e1 : (Wp.card : ℤ) = Yᶜ.card + (Y \ X).card - q := by omega
  have e2 : (Wm.card : ℤ) = Y.card + (X \ Y).card - q := by omega
  rw [e1, e2] at h1
  push_cast at *
  linarith

def wt {n : ℕ} (S : ASeq n) (t : ℕ) (i : Fin n) : ℤ :=
  (if S.pos t i < n/2 then 1 else 0) + (if S.pos t i < (n+1)/2 then 1 else 0)
def Dd {n : ℕ} (S : ASeq n) (t s : ℕ) : ℤ := ∑ i, max (wt S t i - wt S s i) 0

theorem card_Pcut {n : ℕ} (S : ASeq n) (t k : ℕ) (hk : k ≤ n) : (Pcut S t k).card = k := by
  have h1 : Finset.univ.image (S.pos t) = Finset.range n := by
    apply Finset.eq_of_subset_of_card_le
    · intro x; simp only [Finset.mem_image, Finset.mem_range]; rintro ⟨i, _, rfl⟩; exact S.lt t i
    · rw [Finset.card_image_of_injective _ (fun i j h => S.inj t i j h)]; simp
  have h2 : (Pcut S t k).image (S.pos t) = Finset.range k := by
    ext x
    simp only [Finset.mem_image, mem_Pcut, Finset.mem_range]
    constructor
    · rintro ⟨i, h, rfl⟩; exact h
    · intro h
      have : x ∈ Finset.univ.image (S.pos t) := by rw [h1]; simp; omega
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 this
      exact ⟨i, h, rfl⟩
  rw [← Finset.card_image_of_injective _ (fun i j h => S.inj t i j h), h2]; simp

theorem wt_rev {n : ℕ} (S : ASeq n) (t : ℕ) (i : Fin n) : wt S (t + S.M) i = 2 - wt S t i := by
  unfold wt; have := S.rev t i; split_ifs <;> omega

theorem sum_pos_lt {n : ℕ} (S : ASeq n) (t k : ℕ) (hk : k ≤ n) :
    ∑ i, (if S.pos t i < k then (1:ℤ) else 0) = k := by
  have := card_Pcut S t k hk
  unfold Pcut at this
  rw [Finset.sum_boole, this]

theorem sum_wt {n : ℕ} (S : ASeq n) (t : ℕ) : ∑ i, wt S t i = n := by
  unfold wt; rw [Finset.sum_add_distrib, sum_pos_lt _ _ _ (by omega), sum_pos_lt _ _ _ (by omega)]; omega

theorem Dsymm {n : ℕ} (S : ASeq n) (t s : ℕ) : Dd S t s = Dd S s t := by
  have h : Dd S t s - Dd S s t = 0 := by
    unfold Dd
    rw [← Finset.sum_sub_distrib]
    have : ∀ i, max (wt S t i - wt S s i) 0 - max (wt S s i - wt S t i) 0 = wt S t i - wt S s i := by
      intro i; omega
    simp only [this]
    rw [Finset.sum_sub_distrib, sum_wt, sum_wt]; ring
  linarith

theorem Dshift {n : ℕ} (S : ASeq n) (t s : ℕ) : Dd S (t+S.M) (s+S.M) = Dd S t s := by
  rw [Dsymm S t s]; unfold Dd; simp only [wt_rev]
  apply Finset.sum_congr rfl; intro i _; congr 1; ring

theorem Dself {n : ℕ} (S : ASeq n) (t : ℕ) : Dd S t t = 0 := by simp [Dd]

theorem Dtop {n : ℕ} (S : ASeq n) (t : ℕ) : Dd S t (t+S.M) = 2*((n/2 : ℕ):ℤ) := by
  unfold Dd; rw [← sum_pos_lt S t (n/2) (by omega), Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; rw [wt_rev]; unfold wt; split_ifs <;> omega

theorem wt_bd {n : ℕ} (S : ASeq n) (t : ℕ) (i : Fin n) : 0 ≤ wt S t i ∧ wt S t i ≤ 2 ∧ (n%2=0 → wt S t i = 0 ∨ wt S t i = 2) := by
  unfold wt; split_ifs <;> omega

theorem Dpar {n : ℕ} (S : ASeq n) (t s : ℕ) (h : n%2=0) : Dd S t s % 2 = 0 := by
  apply Int.emod_eq_zero_of_dvd
  apply Finset.dvd_sum; intro i _
  have := (wt_bd S t i).2.2 h
  have := (wt_bd S s i).2.2 h
  omega

theorem wstep {n : ℕ} (S : ASeq n) (t : ℕ) : ∃ a b, a ≠ b ∧ S.pos t a < S.pos t b ∧ S.pos (t+1) b < S.pos (t+1) a ∧
    wt S (t+1) a = wt S t b ∧ wt S (t+1) b = wt S t a ∧ wt S t b ≤ wt S t a ∧ wt S t a - wt S t b ≤ 2 - ((n%2:ℕ):ℤ) ∧
    ∀ i, i ≠ a → i ≠ b → wt S (t+1) i = wt S t i := by
  obtain ⟨a, b, h1, h2, h3, h4⟩ := S.step t
  refine ⟨a, b, by rintro rfl; omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · unfold wt; rw [h2, h1]
  · unfold wt; rw [h3]
  · unfold wt; split_ifs <;> omega
  · unfold wt; split_ifs <;> omega
  · intro i h h'; unfold wt; rw [h4 i h h']

theorem Ddiff {n : ℕ} (f g : Fin n → ℤ) (a b : Fin n) (hab : a ≠ b) (h : ∀ i, i ≠ a → i ≠ b → f i = g i) :
    ∑ i, f i - ∑ i, g i = (f a - g a) + (f b - g b) := by
  rw [← Finset.sum_sub_distrib]
  exact Fintype.sum_eq_add a b hab (fun i hi => by rw [h i hi.1 hi.2]; ring)

theorem Ds {n : ℕ} (S : ASeq n) (t s : ℕ) (h : t ≤ s) (h' : s < t + S.M) :
    Dd S t s ≤ Dd S t (s+1) ∧ Dd S t (s+1) ≤ Dd S t s + (2 - ((n%2:ℕ):ℤ)) := by
  obtain ⟨a, b, hab, p1, p2, w1, w2, w3, w4, w5⟩ := wstep S s
  have hw : wt S t b ≤ wt S t a := by
    have : S.pos t a < S.pos t b := by
      by_contra hc
      have h3 : S.pos t a ≠ S.pos t b := fun e => hab (S.inj _ _ _ e)
      have := S.win t s (s+1) b a h (by omega) (by omega) (by omega) p1
      omega
    unfold wt; split_ifs <;> omega
  have := Ddiff (fun i => max (wt S t i - wt S (s+1) i) 0) (fun i => max (wt S t i - wt S s i) 0) a b hab
    (fun i h1 h2 => by simp only [w5 i h1 h2])
  try dsimp only at this
  rw [w1, w2] at this
  unfold Dd
  constructor <;> omega

theorem Dt {n : ℕ} (S : ASeq n) (t s : ℕ) (h : t + 1 ≤ s) (h' : s ≤ t + S.M) :
    Dd S (t+1) s ≤ Dd S t s ∧ Dd S t s ≤ Dd S (t+1) s + (2 - ((n%2:ℕ):ℤ)) := by
  obtain ⟨a, b, hab, p1, p2, w1, w2, w3, w4, w5⟩ := wstep S t
  have hw : wt S s a ≤ wt S s b := by
    have := S.win t (t+1) s a b (by omega) h h' p1 p2
    unfold wt; split_ifs <;> omega
  have := Ddiff (fun i => max (wt S (t+1) i - wt S s i) 0) (fun i => max (wt S t i - wt S s i) 0) a b hab
    (fun i h1 h2 => by simp only [w5 i h1 h2])
  try dsimp only at this
  rw [w1, w2] at this
  unfold Dd
  constructor <;> omega

theorem Dsmono {n : ℕ} (S : ASeq n) (t s s' : ℕ) (h : t ≤ s) (h1 : s ≤ s') (h' : s' ≤ t + S.M) :
    Dd S t s ≤ Dd S t s' := by
  induction s', h1 using Nat.le_induction with
  | base => exact le_rfl
  | succ s' h1 ih => exact (ih (by omega)).trans (Ds S t s' (by omega) (by omega)).1

theorem Dtmono {n : ℕ} (S : ASeq n) (t t' s : ℕ) (h1 : t ≤ t') (h : t' ≤ s) (h' : s ≤ t + S.M) :
    Dd S t' s ≤ Dd S t s := by
  induction t', h1 using Nat.le_induction with
  | base => exact le_rfl
  | succ t' h1 ih => exact (Dt S t' s (by omega) (by omega)).1.trans (ih (by omega))

theorem Dkey {n : ℕ} (S : ASeq n) (r t : ℕ) : 2*((n/2:ℕ):ℤ) ≤ Dd S t (r+S.M) + Dd S r t := by
  rw [← sum_pos_lt S r (n/2) (by omega), Finset.mul_sum]
  unfold Dd
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro i _
  rw [wt_rev]
  have := wt_bd S t i
  unfold wt at *; split_ifs at * <;> omega

theorem mid {n : ℕ} (S : ASeq n) (t : ℕ) (i : Fin n) (h : wt S t i = 1) : S.pos t i = n/2 ∧ n%2=1 := by
  unfold wt at h; split_ifs at h <;> omega

theorem midu {n : ℕ} (S : ASeq n) (t : ℕ) (i j : Fin n) (h : wt S t i = 1) (h' : wt S t j = 1) : i = j :=
  S.inj t _ _ (by rw [(mid S t i h).1, (mid S t j h').1])

def Val {n : ℕ} (S : ASeq n) (t1 t2 r t s : ℕ) : Prop :=
  r ≤ t ∧ t ≤ s ∧ s ≤ r + S.M ∧ Dd S r t = t1 ∧ Dd S t s = t2
def PosS {n : ℕ} (S : ASeq n) (r t s : ℕ) : Prop := ∃ x, wt S r x < wt S t x ∧ wt S s x < wt S t x
def NegS {n : ℕ} (S : ASeq n) (r t s : ℕ) : Prop := ∃ x, wt S t x < wt S r x ∧ wt S t x < wt S s x

theorem sltr {n : ℕ} (S : ASeq n) (t1 t2 r t s : ℕ) (e1 : t1%2=n%2) (e2 : t2%2=n%2) (e3 : t1+t2 ≤ n)
    (v : Val S t1 t2 r t s) (x : Fin n) (h1 : wt S r x < wt S t x) (h2 : wt S s x < wt S t x) :
    r < t ∧ t < s ∧ s < r + S.M := by
  obtain ⟨v1, v2, v3, v4, v5⟩ := v
  refine ⟨lt_of_le_of_ne v1 (by rintro rfl; omega), lt_of_le_of_ne v2 (by rintro rfl; omega), lt_of_le_of_ne v3 ?_⟩
  rintro rfl
  rw [wt_rev] at h2
  have b1 := wt_bd S t x
  have b2 := wt_bd S r x
  have hr : wt S r x = 1 := by omega
  have ht : wt S t x = 2 := by omega
  have : (n:ℤ) ≤ Dd S t (r+S.M) + Dd S r t := by
    rw [← sum_wt S r]
    unfold Dd
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro i _
    rw [wt_rev]
    have b1 := wt_bd S t i
    have b2 := wt_bd S r i
    by_cases h : wt S r i = 1
    · have := midu S r i x h hr
      subst this; omega
    · omega
  have := (mid S r x hr).2
  omega

theorem Ord1 {n : ℕ} (S : ASeq n) (t t' : ℕ) (x y : Fin n) (hxy : x ≠ y) (ht : t' = t ∨ t' = t+1)
    (h1 : 1 ≤ wt S t x) (h2 : wt S t' y ≤ 1) : S.pos t x < S.pos t y ∨ S.pos t' x < S.pos t' y := by
  by_contra hc
  push Not at hc
  have i1 : S.pos t x ≠ S.pos t y := fun e => hxy (S.inj _ _ _ e)
  have i2 : S.pos t' x ≠ S.pos t' y := fun e => hxy (S.inj _ _ _ e)
  have k1 : S.pos t x < (n+1)/2 := by unfold wt at h1; split_ifs at h1 <;> omega
  have k2 : n/2 ≤ S.pos t' y := by unfold wt at h2; split_ifs at h2 <;> omega
  rcases ht with rfl | rfl
  · omega
  · obtain ⟨a, b, s1, s2, s3, s4⟩ := S.step t
    by_cases ya : y = a
    · subst ya
      by_cases xb : x = b
      · subst xb; omega
      · have := s4 x hxy xb
        have : S.pos t x ≠ S.pos t b := fun e => xb (S.inj _ _ _ e)
        omega
    · by_cases yb : y = b
      · subst yb; omega
      · have := s4 y ya yb; omega

theorem Ord2 {n : ℕ} (S : ASeq n) (t t' : ℕ) (x y : Fin n) (hxy : x ≠ y) (ht : t' = t ∨ t' = t+1)
    (h1 : wt S t x ≤ 1) (h2 : 1 ≤ wt S t' y) : S.pos t y < S.pos t x ∨ S.pos t' y < S.pos t' x := by
  by_contra hc
  push Not at hc
  have i1 : S.pos t x ≠ S.pos t y := fun e => hxy (S.inj _ _ _ e)
  have i2 : S.pos t' x ≠ S.pos t' y := fun e => hxy (S.inj _ _ _ e)
  have k1 : n/2 ≤ S.pos t x := by unfold wt at h1; split_ifs at h1 <;> omega
  have k2 : S.pos t' y < (n+1)/2 := by unfold wt at h2; split_ifs at h2 <;> omega
  rcases ht with rfl | rfl
  · omega
  · obtain ⟨a, b, s1, s2, s3, s4⟩ := S.step t
    by_cases yb : y = b
    · subst yb
      by_cases xa : x = a
      · subst xa; omega
      · have := s4 x xa hxy
        have : S.pos t x ≠ S.pos t a := fun e => xa (S.inj _ _ _ e)
        omega
    · by_cases ya : y = a
      · subst ya; omega
      · have := s4 y ya yb; omega

set_option maxHeartbeats 1000000 in
theorem NE {n : ℕ} (S : ASeq n) (t1 t2 r t s r' t' s' : ℕ) (e1 : t1%2=n%2) (e2 : t2%2=n%2) (e3 : t1+t2 ≤ n)
    (v : Val S t1 t2 r t s) (hr : r' = r ∨ r' = r+1) (ht : t' = t ∨ t' = t+1)
    (hs : s' = s ∨ s' = s+1) (x y : Fin n) (hxy : x ≠ y)
    (h1 : wt S r x < wt S t x) (h2 : wt S s x < wt S t x) (h3 : wt S t' y < wt S r' y) (h4 : wt S t' y < wt S s' y) : False := by
  obtain ⟨l1, l2, l3⟩ := sltr S t1 t2 r t s e1 e2 e3 v x h1 h2
  have b1 := wt_bd S t x
  have b2 := wt_bd S r x
  have b3 := wt_bd S s x
  have b4 := wt_bd S t' y
  have b5 := wt_bd S r' y
  have b6 := wt_bd S s' y
  have key : ∀ a b c, a ≤ b → b ≤ c → c ≤ a + S.M → S.pos a y < S.pos a x → S.pos b x < S.pos b y → S.pos c y < S.pos c x → False := by
    intro a b c h1 h2 h3 h4 h5 h6
    have := S.win a b c y x h1 h2 h3 h4 h5
    omega
  obtain ⟨a, ha, o1⟩ : ∃ a, (a = r ∨ a = r') ∧ S.pos a y < S.pos a x := by
    rcases Ord2 S r r' x y hxy hr (by omega) (by omega) with o | o
    · exact ⟨r, Or.inl rfl, o⟩
    · exact ⟨r', Or.inr rfl, o⟩
  obtain ⟨b, hb, o2⟩ : ∃ b, (b = t ∨ b = t') ∧ S.pos b x < S.pos b y := by
    rcases Ord1 S t t' x y hxy ht (by omega) (by omega) with o | o
    · exact ⟨t, Or.inl rfl, o⟩
    · exact ⟨t', Or.inr rfl, o⟩
  obtain ⟨c, hc, o3⟩ : ∃ c, (c = s ∨ c = s') ∧ S.pos c y < S.pos c x := by
    rcases Ord2 S s s' x y hxy hs (by omega) (by omega) with o | o
    · exact ⟨s, Or.inl rfl, o⟩
    · exact ⟨s', Or.inr rfl, o⟩
  clear h1 h2 h3 h4 b1 b2 b3 b4 b5 b6 v e1 e2 e3
  exact key a b c (by omega) (by omega) (by omega) o1 o2 o3

theorem wbd {n : ℕ} (S : ASeq n) (t t' : ℕ) (ht : t' = t ∨ t' = t+1) (x : Fin n) :
    wt S t' x ≤ wt S t x + (2 - ((n%2:ℕ):ℤ)) ∧ wt S t x ≤ wt S t' x + (2 - ((n%2:ℕ):ℤ)) := by
  rcases ht with rfl | rfl
  · omega
  · obtain ⟨a, b, hab, p1, p2, w1, w2, w3, w4, w5⟩ := wstep S t
    by_cases xa : x = a
    · subst xa; omega
    by_cases xb : x = b
    · subst xb; omega
    rw [w5 x xa xb]; omega

set_option maxHeartbeats 1000000 in
theorem StepPos {n : ℕ} (S : ASeq n) (t1 t2 r t s r' t' s' : ℕ) (e1 : t1%2=n%2) (e2 : t2%2=n%2) (e3 : t1+t2 ≤ n)
    (nz : ∀ r t s, Val S t1 t2 r t s → PosS S r t s ∨ NegS S r t s)
    (v : Val S t1 t2 r t s) (v' : Val S t1 t2 r' t' s') (hr : r' = r ∨ r' = r+1) (ht : t' = t ∨ t' = t+1)
    (hs : s' = s ∨ s' = s+1) (hp : PosS S r t s) : PosS S r' t' s' := by
  rcases nz _ _ _ v' with h | ⟨y, y1, y2⟩
  · exact h
  exfalso
  obtain ⟨x, x1, x2⟩ := hp
  by_cases hxy : x = y
  swap
  · exact NE S t1 t2 r t s r' t' s' e1 e2 e3 v hr ht hs x y hxy x1 x2 y1 y2
  subst hxy
  obtain ⟨l1, l2, l3⟩ := sltr S t1 t2 r t s e1 e2 e3 v x x1 x2
  have b1 := wt_bd S t x
  have b3 := wt_bd S s x
  have b4 := wt_bd S t' x
  have b6 := wt_bd S s' x
  have c1 := wbd S t t' ht x
  have c2 := wbd S s s' hs x
  have hge : wt S t x ≤ wt S s' x := by omega
  obtain rfl : s' = s+1 := by
    rcases hs with rfl | h
    · omega
    · exact h
  have hD : Dd S t (s+1) = t2 := by
    obtain ⟨v1, v2, v3, v4, v5⟩ := v
    have h1 := (Ds S t s v2 (by omega)).1
    obtain ⟨a, b, hab, p1, p2, w1, w2, w3, w4, w5⟩ := wstep S s
    have xb : x = b := by
      by_contra xb
      by_cases xa : x = a
      · subst xa; omega
      · have := w5 x xa xb; omega
    subst xb
    have := Ddiff (fun i => max (wt S t i - wt S (s+1) i) 0) (fun i => max (wt S t i - wt S s i) 0) a x hab
      (fun i h1 h2 => by simp only [w5 i h1 h2])
    try dsimp only at this
    rw [w1, w2] at this
    have ba := wt_bd S s a
    have : Dd S t (s+1) - Dd S t s ≤ 0 := by
      unfold Dd; omega
    omega
  have v'' : Val S t1 t2 r t (s+1) := ⟨v.1, by omega, by omega, v.2.2.2.1, hD⟩
  rcases nz _ _ _ v'' with ⟨z, z1, z2⟩ | ⟨z, z1, z2⟩
  · exact NE S t1 t2 r t (s+1) r' t' (s+1) e1 e2 e3 v'' hr ht (Or.inl rfl) z x (by rintro rfl; omega) z1 z2 y1 y2
  · exact NE S t1 t2 r t s r t (s+1) e1 e2 e3 v (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) x z (by rintro rfl; omega) x1 x2 z1 z2

def Can {n : ℕ} (S : ASeq n) (t1 t2 r t s : ℕ) : Prop :=
  Val S t1 t2 r t s ∧ (s < t + S.M → (t2:ℤ) < Dd S t (s+1)) ∧ (r < t → Dd S (r+1) t < (t1:ℤ))

theorem lastst (f : ℕ → ℤ) (c : ℤ) (a b : ℕ) (hab : a ≤ b) (ha : f a ≤ c) :
    ∃ s, a ≤ s ∧ s ≤ b ∧ f s ≤ c ∧ (s < b → c < f (s+1)) := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨a, le_rfl, le_rfl, ha, by omega⟩
  | succ b hab ih =>
    by_cases h : f (b+1) ≤ c
    · exact ⟨b+1, by omega, le_rfl, h, by omega⟩
    · obtain ⟨s, h1, h2, h3, h4⟩ := ih
      refine ⟨s, h1, by omega, h3, fun _ => ?_⟩
      by_cases hs : s = b
      · subst hs; omega
      · exact h4 (by omega)

theorem canex {n : ℕ} (S : ASeq n) (t1 t2 : ℕ) (e1 : t1%2=n%2) (e2 : t2%2=n%2) (e3 : t1+t2 ≤ n)
    (t : ℕ) (ht : S.M ≤ t) : ∃ r s, Can S t1 t2 r t s := by
  obtain ⟨s, s1, s2, s3, s4⟩ := lastst (fun s => Dd S t s) t2 t (t+S.M) (by omega) (by rw [Dself]; omega)
  have top1 := Dtop S (t - S.M)
  rw [show t - S.M + S.M = t by omega] at top1
  obtain ⟨r, r1, r2, r3, r4⟩ := lastst (fun r => - Dd S r t) (-t1) (t-S.M) t (by omega) (by rw [top1]; omega)
  have top2 := Dtop S t
  have hs : Dd S t s = t2 := by
    by_cases h : s < t + S.M
    · have := s4 h
      have := (Ds S t s s1 h).2
      by_cases hn : n%2=0
      · have := Dpar S t s hn; have := Dpar S t (s+1) hn; omega
      · omega
    · obtain rfl : s = t + S.M := by omega
      omega
  have hr : Dd S r t = t1 := by
    by_cases h : r < t
    · have := r4 h
      have := (Dt S r t (by omega) (by omega)).2
      by_cases hn : n%2=0
      · have := Dpar S r t hn; have := Dpar S (r+1) t hn; omega
      · omega
    · obtain rfl : r = t := by omega
      rw [Dself] at *; omega
  refine ⟨r, s, ⟨r2, s1, ?_, hr, hs⟩, s4, fun h => by have := r4 h; omega⟩
  by_contra hc
  have := r4 (by omega)
  have h1 := Dkey S (r+1) t
  have h2 := Dsmono S t (r+1+S.M) s (by omega) (by omega) s2
  omega

theorem Pclimb {n : ℕ} (S : ASeq n) (t1 t2 : ℕ) (e1 : t1%2=n%2) (e2 : t2%2=n%2) (e3 : t1+t2 ≤ n)
    (nz : ∀ r t s, Val S t1 t2 r t s → PosS S r t s ∨ NegS S r t s) (r t s r' s' : ℕ)
    (v : Val S t1 t2 r t s) (hp : PosS S r t s) (c : Can S t1 t2 r' t s') : PosS S r' t s' := by
  obtain ⟨⟨c1, c2, c3, c4, c5⟩, c6, c7⟩ := c
  have v0 := v
  obtain ⟨v1, v2, v3, v4, v5⟩ := v
  have hr : r ≤ r' := by
    by_contra h
    have := Dtmono S (r'+1) r t (by omega) (by omega) (by omega)
    have := c7 (by omega)
    omega
  have hs : s ≤ s' := by
    by_contra h
    have := Dsmono S t (s'+1) s (by omega) (by omega) (by omega)
    have := c6 (by omega)
    omega
  have h1 : ∀ q, r ≤ q → q ≤ r' → Val S t1 t2 q t s ∧ PosS S q t s := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base => intro _; exact ⟨v0, hp⟩
    | succ q hq ih =>
      intro h
      obtain ⟨i1, i2⟩ := ih (by omega)
      have a1 := Dtmono S r (q+1) t (by omega) (by omega) (by omega)
      have a2 := Dtmono S (q+1) r' t (by omega) (by omega) (by omega)
      have i3 : Val S t1 t2 (q+1) t s := ⟨by omega, v2, by omega, by omega, v5⟩
      exact ⟨i3, StepPos S t1 t2 _ _ _ _ _ _ e1 e2 e3 nz i1 i3 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) i2⟩
  have h2 : ∀ q, s ≤ q → q ≤ s' → Val S t1 t2 r' t q ∧ PosS S r' t q := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base => intro _; exact h1 r' hr le_rfl
    | succ q hq ih =>
      intro h
      obtain ⟨i1, i2⟩ := ih (by omega)
      have a1 := Dsmono S t s (q+1) (by omega) (by omega) (by omega)
      have a2 := Dsmono S t (q+1) s' (by omega) (by omega) (by omega)
      have i3 : Val S t1 t2 r' t (q+1) := ⟨by omega, by omega, by omega, c4, by omega⟩
      exact ⟨i3, StepPos S t1 t2 _ _ _ _ _ _ e1 e2 e3 nz i1 i3 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) i2⟩
  exact (h2 s' hs le_rfl).2

theorem Pdiag {n : ℕ} (S : ASeq n) (t1 t2 : ℕ) (e1 : t1%2=n%2) (e2 : t2%2=n%2) (e3 : t1+t2 ≤ n) (r t s : ℕ)
    (c : Can S t1 t2 r t s) : ∃ r' s', (r' = r ∨ r' = r+1) ∧ (s' = s ∨ s' = s+1) ∧ Val S t1 t2 r' (t+1) s' := by
  obtain ⟨⟨v1, v2, v3, v4, v5⟩, c6, c7⟩ := c
  have pr : ∀ a b, n%2=0 → Dd S a b % 2 = 0 := fun a b h => Dpar S a b h
  have hr : ∃ r', (r' = r ∨ r' = r+1) ∧ r' ≤ t+1 ∧ t + 1 ≤ r' + S.M ∧ Dd S r' (t+1) = t1 ∧ (r' = r ∨ Dd S r (t+1) ≠ t1 ∨ r + S.M = t) := by
    by_cases h0 : r + S.M = t
    · refine ⟨r+1, Or.inr rfl, by omega, by omega, ?_, Or.inr (Or.inr h0)⟩
      have h1 := Dtop S r
      have h2 := Dtop S (r+1)
      rw [h0] at h1
      rw [show r + 1 + S.M = t+1 by omega] at h2
      omega
    by_cases h1 : Dd S r (t+1) = t1
    · exact ⟨r, Or.inl rfl, by omega, by omega, h1, Or.inl rfl⟩
    refine ⟨r+1, Or.inr rfl, by omega, by omega, ?_, Or.inr (Or.inl h1)⟩
    by_cases h2 : r = t
    · subst h2; rw [Dself] at *; exact v4
    have a1 := c7 (by omega)
    have a2 := Ds S r t v1 (by omega)
    have a3 := Ds S (r+1) t (by omega) (by omega)
    have a4 := Dt S r (t+1) (by omega) (by omega)
    by_cases hn : n%2=0
    · have := pr r (t+1) hn; have := pr (r+1) t hn; omega
    · omega
  have hs : ∃ s', (s' = s ∨ s' = s+1) ∧ t+1 ≤ s' ∧ Dd S (t+1) s' = t2 ∧ (s' = s ∨ s = t ∨ Dd S (t+1) s < t2) := by
    by_cases h0 : s = t
    · subst h0; exact ⟨s+1, Or.inr rfl, le_rfl, by rw [Dself] at *; exact v5, Or.inr (Or.inl rfl)⟩
    have a1 := Dt S t s (by omega) (by omega)
    by_cases h1 : Dd S (t+1) s = t2
    · exact ⟨s, Or.inl rfl, by omega, h1, Or.inl rfl⟩
    refine ⟨s+1, Or.inr rfl, by omega, ?_, Or.inr (Or.inr (by omega))⟩
    by_cases h2 : s = t + S.M
    · have h3 := Dtop S t
      have h4 := Dtop S (t+1)
      rw [← h2] at h3
      rw [show t + 1 + S.M = s+1 by omega] at h4
      omega
    have a2 := c6 (by omega)
    have a3 := Dt S t (s+1) (by omega) (by omega)
    have a4 := Ds S (t+1) s (by omega) (by omega)
    by_cases hn : n%2=0
    · have := pr t (s+1) hn; have := pr (t+1) s hn; omega
    · omega
  obtain ⟨r', r1, r2, r3, r4, r5⟩ := hr
  obtain ⟨s', s1, s2, s3, s4⟩ := hs
  refine ⟨r', s', r1, s1, r2, s2, ?_, r4, s3⟩
  by_contra hc
  obtain rfl : r' = r := by omega
  obtain rfl : s' = s+1 := by omega
  have hsr : s = r' + S.M := by omega
  have h1 : Dd S (t+1) s < t2 := by omega
  have h2 := Dkey S r' (t+1)
  rw [← hsr] at h2
  by_cases hn : n%2=0
  · have := pr (t+1) s hn; omega
  · omega

theorem Pall {n : ℕ} (S : ASeq n) (t1 t2 : ℕ) (e1 : t1%2=n%2) (e2 : t2%2=n%2) (e3 : t1+t2 ≤ n)
    (nz : ∀ r t s, Val S t1 t2 r t s → PosS S r t s ∨ NegS S r t s) (r t s : ℕ) (hM : S.M ≤ t)
    (c : Can S t1 t2 r t s) (hp : PosS S r t s) (t' : ℕ) (h : t ≤ t') :
    ∀ r' s', Can S t1 t2 r' t' s' → PosS S r' t' s' := by
  induction t', h using Nat.le_induction with
  | base => intro r' s' c'; exact Pclimb S t1 t2 e1 e2 e3 nz r t s r' s' c.1 hp c'
  | succ t' h ih =>
    intro r' s' c'
    obtain ⟨r0, s0, c0⟩ := canex S t1 t2 e1 e2 e3 t' (by omega)
    obtain ⟨r1, s1, h1, h2, v⟩ := Pdiag S t1 t2 e1 e2 e3 r0 t' s0 c0
    exact Pclimb S t1 t2 e1 e2 e3 nz r1 (t'+1) s1 r' s' v
      (StepPos S t1 t2 _ _ _ _ _ _ e1 e2 e3 nz c0.1 v h1 (Or.inr rfl) h2 (ih r0 s0 c0)) c'

theorem canshift {n : ℕ} (S : ASeq n) (t1 t2 r t s : ℕ) (c : Can S t1 t2 r t s) :
    Can S t1 t2 (r+S.M) (t+S.M) (s+S.M) := by
  obtain ⟨⟨v1, v2, v3, v4, v5⟩, c6, c7⟩ := c
  refine ⟨⟨by omega, by omega, by omega, by rw [Dshift]; exact v4, by rw [Dshift]; exact v5⟩, ?_, ?_⟩
  · intro h; rw [show s + S.M + 1 = s+1+S.M by omega, Dshift]; exact c6 (by omega)
  · intro h; rw [show r + S.M + 1 = r+1+S.M by omega, Dshift]; exact c7 (by omega)

theorem zeroex {n : ℕ} (S : ASeq n) (t1 t2 : ℕ) (e1 : t1%2=n%2) (e2 : t2%2=n%2) (e3 : t1+t2 ≤ n) :
    ∃ r t s, Val S t1 t2 r t s ∧ ¬ PosS S r t s ∧ ¬ NegS S r t s := by
  by_contra hcon
  have nz : ∀ r t s, Val S t1 t2 r t s → PosS S r t s ∨ NegS S r t s := by
    intro r t s v; by_contra h; push Not at h; exact hcon ⟨r, t, s, v, h⟩
  obtain ⟨r, s, c⟩ := canex S t1 t2 e1 e2 e3 S.M le_rfl
  have c1 := canshift S _ _ _ _ _ c
  have c2 := canshift S _ _ _ _ _ c1
  have both : PosS S r S.M s → NegS S r S.M s → False := by
    rintro ⟨x, x1, x2⟩ ⟨y, y1, y2⟩
    exact NE S t1 t2 r S.M s r S.M s e1 e2 e3 c.1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) x y (by rintro rfl; omega) x1 x2 y1 y2
  rcases nz _ _ _ c.1 with h | h
  · have := Pall S t1 t2 e1 e2 e3 nz _ _ _ le_rfl c h (S.M+S.M) (by omega) _ _ c1
    apply both h
    obtain ⟨x, x1, x2⟩ := this
    simp only [wt_rev] at x1 x2
    exact ⟨x, by omega, by omega⟩
  · have p1 : PosS S (r+S.M) (S.M+S.M) (s+S.M) := by
      obtain ⟨x, x1, x2⟩ := h
      exact ⟨x, by simp only [wt_rev]; omega, by simp only [wt_rev]; omega⟩
    have := Pall S t1 t2 e1 e2 e3 nz _ _ _ (by omega) c1 p1 (S.M+S.M+S.M) (by omega) _ _ c2
    apply both _ h
    obtain ⟨x, x1, x2⟩ := this
    simp only [wt_rev] at x1 x2
    exact ⟨x, by omega, by omega⟩

theorem rnd {n : ℕ} (S : ASeq n) (t1 r t : ℕ) (e1 : t1%2=n%2) (h : Dd S r t = t1) :
    2 * (Pcut S t (n/2) \ Pcut S r ((n+1)/2)).card + n%2 = t1 ∧ ∀ i, ¬ (wt S r i = 1 ∧ wt S t i = 1) := by
  rw [Dsymm] at h
  let e : Fin n → ℤ := fun i => if (wt S t i = 2 ∧ wt S r i = 1) ∨ (wt S t i = 1 ∧ wt S r i = 0) then 1 else 0
  have h1 : Dd S t r = 2 * (Pcut S t (n/2) \ Pcut S r ((n+1)/2)).card + ∑ i, e i := by
    rw [← sum_ind, Finset.mul_sum, ← Finset.sum_add_distrib]
    unfold Dd
    apply Finset.sum_congr rfl; intro i _
    simp only [e, ind, Finset.mem_sdiff, mem_Pcut]
    unfold wt; split_ifs <;> omega
  have h2 : 0 ≤ ∑ i, e i := Finset.sum_nonneg (fun i _ => by simp only [e]; split_ifs <;> simp)
  have hm : ∀ t, ∑ i, (wt S t i - 2 * (if S.pos t i < n/2 then (1:ℤ) else 0)) = ((n%2 : ℕ):ℤ) := by
    intro t; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_wt, sum_pos_lt _ _ _ (by omega)]; omega
  have h3 : ∑ i, e i ≤ ((n%2 : ℕ):ℤ) + ((n%2 : ℕ):ℤ) := by
    rw [← hm t]; nth_rw 2 [hm t]; rw [← hm r, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro i _
    simp only [e]; unfold wt; split_ifs <;> omega
  constructor
  · omega
  · rintro i ⟨i1, i2⟩
    have : ∑ i, e i = 0 := by
      apply Finset.sum_eq_zero; intro j _
      simp only [e]; rw [if_neg]
      rintro (⟨a, b⟩ | ⟨a, b⟩)
      · have := midu S r i j i1 b; subst this; omega
      · have := midu S t i j i2 a; subst this; omega
    have := (mid S r i i1).2
    omega

theorem lemma3 {n : ℕ} (S : ASeq n) (t1 t2 : ℕ) (e1 : t1%2=n%2) (e2 : t2%2=n%2) (e3 : t1+t2 ≤ n) :
    ∃ r t s, r ≤ t ∧ t ≤ s ∧ s ≤ r + S.M ∧
      2 * (Pcut S t (n/2) \ Pcut S r ((n+1)/2)).card + n%2 = t1 ∧
      2 * (Pcut S t (n/2) \ Pcut S s ((n+1)/2)).card + n%2 = t2 ∧
      ∀ i, (i ∈ Pcut S r ((n+1)/2) ↔ i ∈ Pcut S t (n/2)) ∨ (i ∈ Pcut S t (n/2) ↔ i ∈ Pcut S s ((n+1)/2)) := by
  obtain ⟨r, t, s, ⟨v1, v2, v3, v4, v5⟩, np, nn⟩ := zeroex S t1 t2 e1 e2 e3
  obtain ⟨a1, a2⟩ := rnd S t1 r t e1 v4
  obtain ⟨b1, b2⟩ := rnd S t2 s t e2 (by rw [Dsymm]; exact v5)
  refine ⟨r, t, s, v1, v2, v3, a1, b1, ?_⟩
  intro i
  have a3 := a2 i
  have b3 := b2 i
  have c1 : ¬ (wt S r i < wt S t i ∧ wt S s i < wt S t i) := fun h => np ⟨i, h⟩
  have c2 : ¬ (wt S t i < wt S r i ∧ wt S t i < wt S s i) := fun h => nn ⟨i, h⟩
  simp only [mem_Pcut]
  unfold wt at *
  split_ifs at * <;> omega

def Nn (M t r : ℕ) : ℕ := (t + M - 1 - r) / M
def abv {n : ℕ} (X : Fin n → ℝ) (rk : Fin n → Fin n → ℕ) (M t : ℕ) (i j : Fin n) : Prop :=
  (X j < X i ∧ Even (Nn M t (rk i j))) ∨ (X i < X j ∧ ¬ Even (Nn M t (rk j i)))
def Rk {n : ℕ} (X Y : Fin n → ℝ) (rk : Fin n → Fin n → ℕ) (M : ℕ) : Prop :=
  0 < M ∧ (∀ i j, X j < X i → rk i j < M) ∧ (∀ τ < M, ∃ a b, X b < X a ∧ rk a b = τ) ∧
  (∀ i j i' j', X j < X i → X j' < X i' → rk i j = rk i' j' → i = i' ∧ j = j') ∧
  (∀ i j i' j', X j < X i → X j' < X i' → rk i j ≤ rk i' j' → (Y i - Y j)/(X i - X j) ≤ (Y i' - Y j')/(X i' - X j'))

theorem rkex {n : ℕ} (X Y : Fin n → ℝ) (hn : 2 ≤ n) (hX : Function.Injective X) : ∃ rk M, Rk X Y rk M := by
  classical
  let P := {p : Fin n × Fin n // X p.2 < X p.1}
  let sl : P → ℝ := fun p => (Y p.1.1 - Y p.1.2)/(X p.1.1 - X p.1.2)
  let e : Fin (Fintype.card P) ≃ P := (Fintype.equivFin P).symm
  let q : Fin (Fintype.card P) ≃ P := (Tuple.sort (sl ∘ e)).trans e
  have hq : Monotone (sl ∘ q) := Tuple.monotone_sort (sl ∘ e)
  have hP : Nonempty P := by
    have : X ⟨0, by omega⟩ ≠ X ⟨1, by omega⟩ := fun h => by simpa using hX h
    rcases lt_or_gt_of_ne this with h | h
    · exact ⟨⟨(⟨1, by omega⟩, ⟨0, by omega⟩), h⟩⟩
    · exact ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), h⟩⟩
  refine ⟨fun i j => if h : X j < X i then (q.symm ⟨(i, j), h⟩).val else 0, Fintype.card P, Fintype.card_pos, ?_, ?_, ?_, ?_⟩
  · intro i j h; simp only [h, dif_pos]; exact (q.symm ⟨(i, j), h⟩).isLt
  · intro τ hτ
    obtain ⟨⟨⟨a, b⟩, hab⟩, hh⟩ : ∃ p, q ⟨τ, hτ⟩ = p := ⟨_, rfl⟩
    refine ⟨a, b, hab, ?_⟩
    have hab' : X b < X a := hab
    simp only [hab', dif_pos]
    rw [← hh]; simp
  · intro i j i' j' h h' he
    simp only [h, h', dif_pos] at he
    have := congrArg Subtype.val (q.symm.injective (Fin.ext he))
    simpa using this
  · intro i j i' j' h h' he
    simp only [h, h', dif_pos] at he
    have := hq (Fin.le_def.2 he)
    simpa [sl] using this

theorem Nn_add (M t r : ℕ) (hM : 0 < M) (hr : r < M) : Nn M (t+M) r = Nn M t r + 1 := by
  unfold Nn; rw [show t + M + M - 1 - r = (t + M - 1 - r) + M by omega, Nat.add_div_right _ hM]

theorem Nn_mono (M t t' r : ℕ) (h : t ≤ t') : Nn M t r ≤ Nn M t' r :=
  Nat.div_le_div_right (by omega)

theorem Nn_small (M t r : ℕ) (ht : t < M) (hr : r < M) : (t ≤ r → Nn M t r = 0) ∧ (r < t → Nn M t r = 1) := by
  unfold Nn
  constructor
  · intro h; exact Nat.div_eq_of_lt (by omega)
  · intro h; rw [show t + M - 1 - r = (t - 1 - r) + M by omega, Nat.add_div_right _ (by omega), Nat.div_eq_of_lt (by omega)]

theorem Nn_succ (M t r : ℕ) (hM : 0 < M) (hr : r < M) :
    (r = t % M → Nn M (t+1) r = Nn M t r + 1) ∧ (r ≠ t % M → Nn M (t+1) r = Nn M t r) := by
  have ht := Nat.div_add_mod t M
  have hlt := Nat.mod_lt t hM
  set τ := t % M
  set c := t / M
  unfold Nn
  constructor
  · intro h
    rw [show t + 1 + M - 1 - r = 0 + M * (c + 1) by rw [Nat.mul_add]; omega, show t + M - 1 - r = (M - 1) + M * c by omega,
      Nat.add_mul_div_left _ _ hM, Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt (by omega : 0 < M), Nat.div_eq_of_lt (by omega : M - 1 < M)]
    omega
  · intro h
    rcases lt_or_gt_of_ne h with h | h
    · rw [show t + 1 + M - 1 - r = (τ - r) + M * (c + 1) by rw [Nat.mul_add]; omega, show t + M - 1 - r = (τ - r - 1) + M * (c+1) by rw [Nat.mul_add]; omega,
        Nat.add_mul_div_left _ _ hM, Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt (by omega : τ - r < M), Nat.div_eq_of_lt (by omega : τ - r - 1 < M)]
    · rw [show t + 1 + M - 1 - r = (τ + M - r) + M * c by omega, show t + M - 1 - r = (τ + M - r - 1) + M * c by omega,
        Nat.add_mul_div_left _ _ hM, Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt (by omega : τ + M - r < M), Nat.div_eq_of_lt (by omega : τ + M - r - 1 < M)]

theorem abv_tot {n : ℕ} (X : Fin n → ℝ) (hX : Function.Injective X) (rk : Fin n → Fin n → ℕ) (M t : ℕ) (i j : Fin n)
    (hij : i ≠ j) : abv X rk M t i j ↔ ¬ abv X rk M t j i := by
  have : X i ≠ X j := fun h => hij (hX h)
  unfold abv
  rcases lt_or_gt_of_ne this with h | h
  · simp [h, h.not_gt]
  · simp [h, h.not_gt]

theorem abv_irr {n : ℕ} (X : Fin n → ℝ) (rk : Fin n → Fin n → ℕ) (M t : ℕ) (i : Fin n) : ¬ abv X rk M t i i := by
  unfold abv; simp

theorem abv_rev {n : ℕ} (X Y : Fin n → ℝ) (rk : Fin n → Fin n → ℕ) (M t : ℕ) (R : Rk X Y rk M) (i j : Fin n) :
    abv X rk M (t+M) i j ↔ abv X rk M t j i := by
  obtain ⟨h0, h1, -⟩ := R
  unfold abv
  constructor
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    · rw [Nn_add _ _ _ h0 (h1 _ _ h), Nat.even_add_one] at h'; exact Or.inr ⟨h, h'⟩
    · rw [Nn_add _ _ _ h0 (h1 _ _ h), Nat.even_add_one, not_not] at h'; exact Or.inl ⟨h, h'⟩
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    · right; rw [Nn_add _ _ _ h0 (h1 _ _ h), Nat.even_add_one, not_not]; exact ⟨h, h'⟩
    · left; rw [Nn_add _ _ _ h0 (h1 _ _ h), Nat.even_add_one]; exact ⟨h, h'⟩

theorem abv_dir {n : ℕ} (X Y : Fin n → ℝ) (rk : Fin n → Fin n → ℕ) (M : ℕ) (R : Rk X Y rk M) (t : ℕ) :
    ∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧ ∀ i j, abv X rk M t i j → α * X j + β * Y j ≤ α * X i + β * Y i := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < M
    · obtain ⟨h0, h1, h2, h3, h4⟩ := R
      obtain ⟨a, b, hab, hr⟩ := h2 t ht
      set θ := (Y a - Y b)/(X a - X b) with hθ
      refine ⟨-θ, 1, Or.inr one_ne_zero, ?_⟩
      rintro i j (⟨h, h'⟩ | ⟨h, h'⟩)
      · have : t ≤ rk i j := by
          by_contra hc
          rw [(Nn_small M t _ ht (h1 _ _ h)).2 (by omega)] at h'
          exact absurd h' (by decide)
        have := h4 a b i j hab h (by omega)
        rw [← hθ, le_div_iff₀ (by linarith)] at this
        linarith
      · have : rk j i ≤ t := by
          by_contra hc
          rw [(Nn_small M t _ ht (h1 _ _ h)).1 (by omega)] at h'
          exact h' (by decide)
        have := h4 j i a b h hab (by omega)
        rw [← hθ, div_le_iff₀ (by linarith)] at this
        linarith
    · obtain ⟨α, β, h, h'⟩ := ih (t - M) (by have := R.1; omega)
      refine ⟨-α, -β, by simpa using h, ?_⟩
      intro i j hij
      rw [show t = t - M + M by omega, abv_rev X Y rk M _ R] at hij
      have := h' _ _ hij
      linarith

def NoCol {n : ℕ} (X Y : Fin n → ℝ) : Prop := ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
  (X j - X i) * (Y k - Y i) ≠ (Y j - Y i) * (X k - X i)

theorem no3 {n : ℕ} (X Y : Fin n → ℝ) (hc : NoCol X Y) (α β : ℝ) (h : α ≠ 0 ∨ β ≠ 0) (i j k : Fin n)
    (h1 : i ≠ j) (h2 : j ≠ k) (h3 : i ≠ k) (e1 : α * X i + β * Y i = α * X j + β * Y j)
    (e2 : α * X i + β * Y i = α * X k + β * Y k) : False := by
  apply hc i j k h1 h2 h3
  rcases h with h | h
  · apply mul_left_cancel₀ h
    linear_combination (-(Y k - Y i)) * e1 + (Y j - Y i) * e2
  · apply mul_left_cancel₀ h
    linear_combination (X k - X i) * e1 - (X j - X i) * e2

theorem abv_trans {n : ℕ} (X Y : Fin n → ℝ) (hX : Function.Injective X) (hc : NoCol X Y)
    (rk : Fin n → Fin n → ℕ) (M : ℕ) (R : Rk X Y rk M) (t : ℕ) (i j k : Fin n)
    (h1 : abv X rk M t i j) (h2 : abv X rk M t j k) : abv X rk M t i k := by
  have hij : i ≠ j := by rintro rfl; exact abv_irr _ _ _ _ _ h1
  have hjk : j ≠ k := by rintro rfl; exact abv_irr _ _ _ _ _ h2
  have hik : i ≠ k := by rintro rfl; exact (abv_tot X hX rk M t _ _ hij).1 h1 h2
  rw [abv_tot X hX rk M t _ _ hik]
  intro h3
  obtain ⟨α, β, h, h'⟩ := abv_dir X Y rk M R t
  have a1 := h' _ _ h1
  have a2 := h' _ _ h2
  have a3 := h' _ _ h3
  exact no3 X Y hc α β h i j k hij hjk hik (by linarith) (by linarith)

theorem abv_step {n : ℕ} (X Y : Fin n → ℝ) (hX : Function.Injective X)
    (rk : Fin n → Fin n → ℕ) (M : ℕ) (R : Rk X Y rk M) (t : ℕ) :
    ∃ a b, a ≠ b ∧ abv X rk M t a b ∧ abv X rk M (t+1) b a ∧
      ∀ i j, ¬ (i = a ∧ j = b) → ¬ (i = b ∧ j = a) → (abv X rk M (t+1) i j ↔ abv X rk M t i j) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := R
  obtain ⟨a, b, hab, hr⟩ := h2 (t % M) (Nat.mod_lt _ h0)
  have hne : a ≠ b := by rintro rfl; exact lt_irrefl _ hab
  have hN := (Nn_succ M t (rk a b) h0 (h1 _ _ hab)).1 hr
  have same : ∀ i j, ¬ (i = a ∧ j = b) → ¬ (i = b ∧ j = a) → (abv X rk M (t+1) i j ↔ abv X rk M t i j) := by
    intro i j n1 n2
    unfold abv
    have k1 : X j < X i → Nn M (t+1) (rk i j) = Nn M t (rk i j) := fun h =>
      (Nn_succ M t _ h0 (h1 _ _ h)).2 (fun e => n1 (h3 _ _ _ _ h hab (by omega)))
    have k2 : X i < X j → Nn M (t+1) (rk j i) = Nn M t (rk j i) := fun h =>
      (Nn_succ M t _ h0 (h1 _ _ h)).2 (fun e => n2 (h3 _ _ _ _ h hab (by omega)).symm)
    constructor
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
      · rw [k1 h] at h'; exact Or.inl ⟨h, h'⟩
      · rw [k2 h] at h'; exact Or.inr ⟨h, h'⟩
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
      · rw [← k1 h] at h'; exact Or.inl ⟨h, h'⟩
      · rw [← k2 h] at h'; exact Or.inr ⟨h, h'⟩
  by_cases he : Even (Nn M t (rk a b))
  · refine ⟨a, b, hne, Or.inl ⟨hab, he⟩, Or.inr ⟨hab, ?_⟩, same⟩
    rw [hN, Nat.even_add_one, not_not]; exact he
  · refine ⟨b, a, hne.symm, Or.inr ⟨hab, he⟩, Or.inl ⟨hab, ?_⟩, fun i j x y => same i j y x⟩
    rw [hN, Nat.even_add_one]; exact he

theorem abv_win {n : ℕ} (X Y : Fin n → ℝ)
    (rk : Fin n → Fin n → ℕ) (M : ℕ) (R : Rk X Y rk M) (t t' t'' : ℕ) (i j : Fin n) (l1 : t ≤ t') (l2 : t' ≤ t'')
    (l3 : t'' ≤ t + M) (h1 : abv X rk M t i j) (h2 : abv X rk M t' j i) : abv X rk M t'' j i := by
  obtain ⟨h0, hr, -⟩ := R
  have key : ∀ r < M, ¬ (Even (Nn M t r) ↔ Even (Nn M t' r)) → Nn M t'' r = Nn M t' r := by
    intro r hr h
    have a1 := Nn_mono M _ _ r l1
    have a2 := Nn_mono M _ _ r l2
    have a3 := Nn_mono M _ _ r l3
    rw [Nn_add _ _ _ h0 hr] at a3
    have : Nn M t r ≠ Nn M t' r := fun e => h (by rw [e])
    omega
  unfold abv at *
  rcases h1 with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rcases h2 with ⟨g, g'⟩ | ⟨g, g'⟩
  · exact absurd h g.not_gt
  · right; rw [key _ (hr _ _ h) (by tauto)]; exact ⟨g, g'⟩
  · left; rw [key _ (hr _ _ h) (by tauto)]; exact ⟨g, g'⟩
  · exact absurd h g.not_gt

theorem epsex {n : ℕ} (F g : Fin n → ℝ) : ∃ ε : ℝ, 0 < ε ∧ ∀ i, (0 < F i → 0 < F i + ε * g i) ∧ (F i < 0 → F i + ε * g i < 0) := by
  have h : ∀ i, ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), (0 < F i → 0 < F i + ε * g i) ∧ (F i < 0 → F i + ε * g i < 0) := by
    intro i
    have ht : Filter.Tendsto (fun ε : ℝ => F i + ε * g i) (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds (F i)) := by
      have : Continuous (fun ε : ℝ => F i + ε * g i) := by fun_prop
      have h := this.tendsto 0
      simp only [zero_mul, add_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    rcases lt_trichotomy (F i) 0 with h | h | h
    · filter_upwards [ht.eventually (gt_mem_nhds h)] with ε hε
      exact ⟨fun h' => absurd h h'.not_gt, fun _ => hε⟩
    · exact Filter.Eventually.of_forall (fun ε => ⟨fun h' => absurd h h'.ne', fun h' => absurd h h'.ne⟩)
    · filter_upwards [ht.eventually (lt_mem_nhds h)] with ε hε
      exact ⟨fun _ => hε, fun h' => absurd h h'.not_gt⟩
  obtain ⟨ε, h1, h2⟩ := ((Filter.eventually_all.2 h).and self_mem_nhdsWithin).exists
  exact ⟨ε, h2, h1⟩

theorem mkSeq {n : ℕ} (X Y : Fin n → ℝ) (hn : 2 ≤ n) (hX : Function.Injective X) (hc : NoCol X Y) :
    ∃ S : ASeq n, ∀ t k, ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ i, (S.pos t i < k → 0 < a * X i + b * Y i + c) ∧
      (k ≤ S.pos t i → a * X i + b * Y i + c < 0) := by
  classical
  obtain ⟨rk, M, R⟩ := rkex X Y hn hX
  let pos : ℕ → Fin n → ℕ := fun t i => (Finset.univ.filter (fun j => abv X rk M t j i)).card
  have plt : ∀ t i j, abv X rk M t i j → pos t i < pos t j := by
    intro t i j h
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨i, by simpa using h, by simpa using abv_irr X rk M t i⟩
    · intro k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro hk; exact abv_trans X Y hX hc rk M R t k i j hk h
  have pinj : ∀ t i j, pos t i = pos t j → i = j := by
    intro t i j h
    by_contra hij
    by_cases h' : abv X rk M t i j
    · have := plt t i j h'; omega
    · have := plt t j i (by rw [abv_tot X hX rk M t j i (Ne.symm hij)]; exact h'); omega
  have plt' : ∀ t i j, pos t i < pos t j → abv X rk M t i j := by
    intro t i j h
    have hij : i ≠ j := by rintro rfl; omega
    rw [abv_tot X hX rk M t i j hij]
    intro h'; have := plt t j i h'; omega
  have pn : ∀ t i, pos t i < n := by
    intro t i
    have := Finset.card_lt_univ_of_notMem (s := Finset.univ.filter (fun j => abv X rk M t j i)) (x := i) (by simpa using abv_irr X rk M t i)
    simpa using this
  let S : ASeq n := {
    pos := pos
    M := M
    lt := pn
    inj := pinj
    step := by
      intro t
      obtain ⟨a, b, hab, h1, h2, h3⟩ := abv_step X Y hX rk M R t
      have pa : pos (t+1) a = pos t a + 1 := by
        have : Finset.univ.filter (fun j => abv X rk M (t+1) j a) = insert b (Finset.univ.filter (fun j => abv X rk M t j a)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          by_cases hj : j = b
          · subst hj; simp [h2]
          · rw [h3 j a (by tauto) (by tauto)]; simp [hj]
        simp only [pos]
        rw [this, Finset.card_insert_of_notMem]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (abv_tot X hX rk M t a b hab).1 h1
      have pb : pos t b = pos (t+1) b + 1 := by
        have : Finset.univ.filter (fun j => abv X rk M t j b) = insert a (Finset.univ.filter (fun j => abv X rk M (t+1) j b)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          by_cases hj : j = a
          · subst hj; simp [h1]
          · rw [h3 j b (by tauto) (by tauto)]; simp [hj]
        simp only [pos]
        rw [this, Finset.card_insert_of_notMem]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (abv_tot X hX rk M (t+1) b a hab.symm).1 h2
      have q1 := plt _ _ _ h1
      have q2 := plt _ _ _ h2
      refine ⟨a, b, by omega, pa, by omega, ?_⟩
      intro i ia ib
      simp only [pos]; congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact h3 j i (by tauto) (by tauto)
    rev := by
      intro t i
      have h1 : ∑ j : Fin n, ((if abv X rk M (t+M) j i then 1 else 0) + (if abv X rk M t j i then 1 else 0) + (if j = i then 1 else 0)) = n := by
        have : ∀ j, ((if abv X rk M (t+M) j i then 1 else 0) + (if abv X rk M t j i then 1 else 0) + (if j = i then 1 else 0)) = 1 := by
          intro j
          rw [if_congr (abv_rev X Y rk M t R j i) rfl rfl]
          by_cases hj : j = i
          · subst hj; simp [abv_irr]
          · have := abv_tot X hX rk M t i j (Ne.symm hj)
            by_cases h : abv X rk M t j i
            · have h' : ¬ abv X rk M t i j := fun h' => this.1 h' h
              simp [h, h', hj]
            · have h' : abv X rk M t i j := this.2 h
              simp [h, h', hj]
        simp [this]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
      simp only [pos, Finset.card_filter]
      simpa using h1
    win := by
      intro t t' t'' i j l1 l2 l3 h1 h2
      exact plt _ _ _ (abv_win X Y rk M R t t' t'' i j l1 l2 l3 (plt' _ _ _ h1) (plt' _ _ _ h2)) }
  refine ⟨S, ?_⟩
  intro t k
  change ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ i, (pos t i < k → 0 < a * X i + b * Y i + c) ∧
      (k ≤ pos t i → a * X i + b * Y i + c < 0)
  obtain ⟨α, β, hne, hd⟩ := abv_dir X Y rk M R t
  have hB : ∀ i, |α * X i + β * Y i| < ∑ i, |α * X i + β * Y i| + 1 := by
    intro i
    have := Finset.single_le_sum (f := fun i => |α * X i + β * Y i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
    try dsimp only at this
    linarith
  by_cases k0 : k = 0
  · refine ⟨α, β, -(∑ i, |α * X i + β * Y i| + 1), hne, fun i => ⟨fun h => by omega, fun _ => ?_⟩⟩
    have := (abs_lt.1 (hB i)).2
    linarith
  by_cases kn : n ≤ k
  · refine ⟨α, β, (∑ i, |α * X i + β * Y i| + 1), hne, fun i => ⟨fun _ => ?_, fun h => by have := pn t i; omega⟩⟩
    have := (abs_lt.1 (hB i)).1
    linarith
  have hsurj : ∀ m < n, ∃ i, pos t i = m := by
    intro m hm
    have hf : Function.Injective (fun i : Fin n => (⟨pos t i, pn t i⟩ : Fin n)) := by
      intro i j h; exact pinj t i j (by simpa using h)
    obtain ⟨i, hi⟩ := (Finite.injective_iff_surjective.1 hf) ⟨m, hm⟩
    exact ⟨i, by simpa using hi⟩
  obtain ⟨u, hu⟩ := hsurj (k-1) (by omega)
  obtain ⟨w, hw⟩ := hsurj k (by omega)
  have huw : u ≠ w := by rintro rfl; omega
  have fup : ∀ i, pos t i < k → α * X u + β * Y u ≤ α * X i + β * Y i := by
    intro i hi
    by_cases h : i = u
    · subst h; exact le_rfl
    · have : pos t i ≠ pos t u := fun e => h (pinj _ _ _ e)
      exact hd _ _ (plt' t _ _ (by omega))
  have fdn : ∀ i, k ≤ pos t i → α * X i + β * Y i ≤ α * X w + β * Y w := by
    intro i hi
    by_cases h : i = w
    · subst h; exact le_rfl
    · have : pos t i ≠ pos t w := fun e => h (pinj _ _ _ e)
      exact hd _ _ (plt' t _ _ (by omega))
  have fuw := fdn u |> fun _ => hd u w (plt' t _ _ (by omega))
  rcases lt_or_eq_of_le fuw with h | h
  · refine ⟨α, β, -((α * X u + β * Y u) + (α * X w + β * Y w))/2, hne, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
    · have := fup i hi; linarith
    · have := fdn i hi; linarith
  · let F : Fin n → ℝ := fun i => α * X i + β * Y i - (α * X u + β * Y u)
    let g : Fin n → ℝ := fun i => (X u - X w) * (X i - (X u + X w)/2) + (Y u - Y w) * (Y i - (Y u + Y w)/2)
    obtain ⟨ε, he, hF⟩ := epsex F g
    have hpos : 0 < (X u - X w)^2 := by
      have : X u - X w ≠ 0 := fun e => huw (hX (by linarith))
      positivity
    have gu : 0 < g u := by simp only [g]; nlinarith [sq_nonneg (Y u - Y w)]
    have gw : g w < 0 := by simp only [g]; nlinarith [sq_nonneg (Y u - Y w)]
    have sgn : ∀ i, (pos t i < k → 0 < F i + ε * g i) ∧ (k ≤ pos t i → F i + ε * g i < 0) := by
      intro i
      constructor
      · intro hi
        by_cases iu : i = u
        · subst iu
          have : F i = 0 := by simp [F]
          rw [this]; have := mul_pos he gu; linarith
        · apply (hF i).1
          have h1 := fup i hi
          rcases lt_or_eq_of_le h1 with h2 | h2
          · simp only [F]; linarith
          · exact (no3 X Y hc α β hne u i w (Ne.symm iu) (by rintro rfl; omega) huw h2 h.symm).elim
      · intro hi
        by_cases iw : i = w
        · subst iw
          have : F i = 0 := by simp only [F]; linarith
          rw [this]; have := mul_neg_of_pos_of_neg he gw; linarith
        · apply (hF i).2
          have h1 := fdn i hi
          rcases lt_or_eq_of_le h1 with h2 | h2
          · simp only [F]; linarith
          · exact (no3 X Y hc α β hne u i w (by rintro rfl; omega) iw huw (by linarith) h.symm).elim
    have expand : ∀ i, (α + ε * (X u - X w)) * X i + (β + ε * (Y u - Y w)) * Y i + (-(α * X u + β * Y u) - ε * ((X u - X w) * ((X u + X w)/2) + (Y u - Y w) * ((Y u + Y w)/2))) = F i + ε * g i := by
      intro i; simp only [F, g]; ring
    refine ⟨α + ε * (X u - X w), β + ε * (Y u - Y w), -(α * X u + β * Y u) - ε * ((X u - X w) * ((X u + X w)/2) + (Y u - Y w) * ((Y u + Y w)/2)), ?_, fun i => by rw [expand]; exact sgn i⟩
    by_contra hcon
    push Not at hcon
    have a1 := (sgn u).1 (by omega)
    have a2 := (sgn w).2 (by omega)
    rw [← expand, hcon.1, hcon.2] at a1 a2
    linarith

theorem shear {n : ℕ} (v : Fin n → ℝ × ℝ) (hv : InGeneralPosition v) : ∃ ε : ℝ,
    Function.Injective (fun i => (v i).1 + ε * (v i).2) ∧ NoCol (fun i => (v i).1 + ε * (v i).2) (fun i => (v i).2) := by
  classical
  obtain ⟨hinj, hcol⟩ := hv
  obtain ⟨ε, hε⟩ := Infinite.exists_notMem_finset ((Finset.univ : Finset (Fin n × Fin n)).image (fun p => -((v p.1).1 - (v p.2).1)/((v p.1).2 - (v p.2).2)))
  refine ⟨ε, ?_, ?_⟩
  · intro i j h
    dsimp only at h
    by_contra hij
    by_cases hy : (v i).2 = (v j).2
    · apply hij; apply hinj
      rw [hy] at h
      exact Prod.ext (by linarith) hy
    · apply hε
      rw [Finset.mem_image]
      refine ⟨(i, j), Finset.mem_univ _, ?_⟩
      have : (v i).2 - (v j).2 ≠ 0 := sub_ne_zero.2 hy
      dsimp only
      rw [div_eq_iff this]; linarith
  · intro i j k h1 h2 h3 e
    dsimp only at e
    rcases lt_or_gt_of_ne h1 with a | a <;> rcases lt_or_gt_of_ne h2 with b | b <;> rcases lt_or_gt_of_ne h3 with c | c
    · exact hcol i j k a b (by linear_combination e)
    · exact absurd (a.trans b) c.not_gt
    · exact hcol i k j c b (by linear_combination -e)
    · exact hcol k i j c a (by linear_combination e)
    · exact hcol j i k a c (by linear_combination -e)
    · exact hcol j k i b c (by linear_combination e)
    · exact absurd (b.trans a) c.not_gt
    · exact hcol k j i b a (by linear_combination -e)

theorem cost_eq (N m : ℕ) (hm : 0 < m) : (equitablePairCost N m : ℤ) = m * ((N/m).choose 2 : ℕ) + (N/m : ℕ) * (N - m * (N/m : ℕ)) := by
  have h1 := Nat.div_add_mod N m
  have h2 := Nat.mod_lt N hm
  unfold equitablePairCost
  dsimp only
  have h3 : (N:ℤ) - m * (N/m : ℕ) = (N % m : ℕ) := by
    have : ((m * (N/m) + N % m : ℕ) : ℤ) = N := by rw [h1]
    rw [Nat.cast_add, Nat.cast_mul] at this
    linarith
  rw [h3]
  generalize N / m = q at *
  generalize N % m = r at *
  rw [Nat.choose_succ_succ' q 1, Nat.cast_add, Nat.cast_mul, Nat.cast_sub h2.le]
  push_cast
  simp only [Nat.choose_one_right]
  ring

theorem cards {n : ℕ} (X Y : Finset (Fin n)) : (X \ Y).card + (X ∩ Y).card = X.card ∧ (Y \ X).card + (X ∩ Y).card = Y.card ∧
    (Xᶜ ∩ Yᶜ).card + X.card + (Y \ X).card = n ∧ Yᶜ.card + Y.card = n := by
  refine ⟨Finset.card_sdiff_add_card_inter X Y, ?_, ?_, ?_⟩
  · rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter Y X
  · have h : (((Xᶜ ∩ Yᶜ).card + X.card + (Y \ X).card : ℕ) : ℤ) = ∑ i : Fin n, 1 := by
      push_cast
      rw [← sum_ind, ← sum_ind, ← sum_ind, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      by_cases h1 : i ∈ X <;> by_cases h2 : i ∈ Y <;> simp [ind, h1, h2]
    simp at h; omega
  · have := Finset.card_compl Y
    have h2 := Finset.card_le_univ Y
    simp at this h2; omega

theorem cr_nonneg {n : ℕ} (E : Finset (Fin n × Fin n)) (X : Finset (Fin n)) : 0 ≤ cr E X :=
  Finset.sum_nonneg (fun _ _ => sep_nonneg _ _ _)

theorem common3 {n : ℕ} (E : Finset (Fin n × Fin n)) (X Y Z : Finset (Fin n)) (h : ∀ i, (i ∈ X ↔ i ∈ Y) ∨ (i ∈ Y ↔ i ∈ Z)) :
    dl E (symmDiff X Z) = dl E (symmDiff X Y) + dl E (symmDiff Y Z) ∧ (X \ Z).card = (X \ Y).card + (Y \ Z).card ∧
      (Z \ X).card = (Z \ Y).card + (Y \ X).card := by
  refine ⟨?_, ?_, ?_⟩
  · have : ∀ i, ind (symmDiff X Z) i = ind (symmDiff X Y) i + ind (symmDiff Y Z) i := by
      intro i; have := h i
      by_cases h1 : i ∈ X <;> by_cases h2 : i ∈ Y <;> by_cases h3 : i ∈ Z <;> simp [ind, Finset.mem_symmDiff, h1, h2, h3] at this ⊢
    unfold dl; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro e _
    rw [this, this]; ring
  · zify; rw [← sum_ind, ← sum_ind, ← sum_ind, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; have := h i
    by_cases h1 : i ∈ X <;> by_cases h2 : i ∈ Y <;> by_cases h3 : i ∈ Z <;> simp [ind, h1, h2, h3] at this ⊢
  · zify; rw [← sum_ind, ← sum_ind, ← sum_ind, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; have := h i
    by_cases h1 : i ∈ X <;> by_cases h2 : i ∈ Y <;> by_cases h3 : i ∈ Z <;> simp [ind, h1, h2, h3] at this ⊢

theorem combin1 {n : ℕ} (S : ASeq n) (E : Finset (Fin n × Fin n)) (hE : ∀ e ∈ E, e.1 < e.2) (C : ℤ)
    (hC : ∀ t k, cr E (Pcut S t k) ≤ C) (p' Q K t1 t2 q : ℕ) (hK : K = (p'+1)*Q)
    (a1 : t1 % 2 = n % 2) (a2 : t2 % 2 = n % 2) (a3 : t1 + t2 ≤ n)
    (a4 : 2*K + t1 ≤ n) (a5 : n ≤ 2*K+2*(p'+1)+t1) (a6 : 2*K + t2 ≤ n) (a7 : n ≤ 2*K+2*(p'+1)+t2)
    (a8 : (t1+t2)/2 ≤ q) (a9 : q ≤ n/2) (a10 : K ≤ q) (a11 : q ≤ K+(p'+1)) (a12 : Q + q ≤ n/2+(t1+t2)/2) (a13 : (n+1)/2+(t1+t2)/2 ≤ Q+1+q) :
    3 * (E.card:ℤ) ≤ (3*(p'+1)+1)*C + ((6*(p'+1)+2*1) * (Q.choose 2:ℕ) + Q*(3*n - (6*(p'+1)+2*1)*Q)) := by
  obtain ⟨u, v, w, l1, l2, l3, b1, b2, b3⟩ := lemma3 S t1 t2 a1 a2 a3
  have x1 := card_Pcut S u ((n+1)/2) (by omega)
  have x2 := card_Pcut S v (n/2) (by omega)
  have x3 := card_Pcut S w ((n+1)/2) (by omega)
  obtain ⟨m1, m2, m3⟩ := common3 E _ _ _ b3
  obtain ⟨c1, c2, c3, c4⟩ := cards (Pcut S u ((n+1)/2)) (Pcut S v (n/2))
  obtain ⟨f1, f2, f3, f4⟩ := cards (Pcut S v (n/2)) (Pcut S w ((n+1)/2))
  obtain ⟨g1, g2, g3, g4⟩ := cards (Pcut S u ((n+1)/2)) (Pcut S w ((n+1)/2))
  have L1 := fun h1 h2 h3 h4 => LA S E hE C hC p' Q u ((n+1)/2) v (n/2) _ _ rfl rfl h1 h2 h3 h4
  have L2 := fun h1 h2 h3 h4 => LA S E hE C hC p' Q v (n/2) w ((n+1)/2) _ _ rfl rfl h1 h2 h3 h4
  have L3 := fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 => LB S E hE C hC p' Q u ((n+1)/2) w ((n+1)/2) q h0 l3 _ _ rfl rfl h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  rw [← hK] at L1 L2 L3
  revert L1 L2 L3
  rw [m1]
  clear m1 hC hE b3
  generalize dl E (symmDiff (Pcut S u ((n+1)/2)) (Pcut S v (n/2))) = D1
  generalize dl E (symmDiff (Pcut S v (n/2)) (Pcut S w ((n+1)/2))) = D2
  generalize Pcut S u ((n+1)/2) = X at *
  generalize Pcut S v (n/2) = Y at *
  generalize Pcut S w ((n+1)/2) = Z at *
  have sX : 2 * (X \ Z).card = t1 + t2 := by clear * - a1 a2 b1 b2 x1 x2 x3 c1 c2 f1 f2 m2; omega
  have sZ : 2 * (Z \ X).card = t1 + t2 := by clear * - a1 a2 b1 b2 x1 x2 x3 c1 c2 f1 f2 m3; omega
  have y1 : ((X ∩ Y).card : ℤ) + (Xᶜ ∩ Yᶜ).card = n - t1 := by clear * - c1 c2 c3 c4 x1 x2 b1 a1 a2 a3; omega
  have y2 : ((Y ∩ Z).card : ℤ) + (Yᶜ ∩ Zᶜ).card = n - t2 := by clear * - f1 f2 f3 f4 x2 x3 b2 a1 a2 a3; omega
  have y3 : (Zᶜ.card : ℤ) + (Z \ X).card + Z.card + (X \ Z).card = n + t1 + t2 := by clear * - g1 g2 g3 g4 x1 x3 sX sZ a1 a2 a3; omega
  rw [y1, y2, y3]
  intro L1 L2 L3
  replace L1 := L1 (by clear * - c1 c2 c3 c4 x1 x2 b1 a1 a3 a4 a5; omega) (by clear * - c1 c2 c3 c4 x1 x2 b1 a1 a3 a4 a5; omega) (by clear * - c1 c2 c3 c4 x1 x2 b1 a1 a3 a4 a5; omega) (by clear * - c1 c2 c3 c4 x1 x2 b1 a1 a3 a4 a5; omega)
  replace L2 := L2 (by clear * - f1 f2 f3 f4 x2 x3 b2 a2 a3 a6 a7; omega) (by clear * - f1 f2 f3 f4 x2 x3 b2 a2 a3 a6 a7; omega) (by clear * - f1 f2 f3 f4 x2 x3 b2 a2 a3 a6 a7; omega) (by clear * - f1 f2 f3 f4 x2 x3 b2 a2 a3 a6 a7; omega)
  replace L3 := L3 (by clear * - l1 l2 l3; omega) (by clear * - g1 g2 g3 g4 x1 x3 sX sZ a8 a9 a10 a11 a12 a13; omega) (by clear * - g1 g2 g3 g4 x1 x3 sX sZ a8 a9 a10 a11 a12 a13; omega) (by clear * - g1 g2 g3 g4 x1 x3 sX sZ a8 a9 a10 a11 a12 a13; omega) (by clear * - g1 g2 g3 g4 x1 x3 sX sZ a8 a9 a10 a11 a12 a13; omega) (by clear * - g1 g2 g3 g4 x1 x3 sX sZ a8 a9 a10 a11 a12 a13; omega) (by clear * - g1 g2 g3 g4 x1 x3 sX sZ a8 a9 a10 a11 a12 a13; omega) (by clear * - g1 g2 g3 g4 x1 x3 sX sZ a8 a9 a10 a11 a12 a13; omega) (by clear * - g1 g2 g3 g4 x1 x3 sX sZ a8 a9 a10 a11 a12 a13; omega) (by clear * - g1 g2 g3 g4 x1 x3 sX sZ a8 a9 a10 a11 a12 a13; omega) (by clear * - g1 g2 g3 g4 x1 x3 sX sZ a8 a9 a10 a11 a12 a13; omega) (by clear * - g1 g2 g3 g4 x1 x3 sX sZ a8 a9 a10 a11 a12 a13; omega) (by clear * - g1 g2 g3 g4 x1 x3 sX sZ a8 a9 a10 a11 a12 a13; omega)
  clear * - L1 L2 L3
  push_cast at *
  linarith

theorem combin2 {n : ℕ} (S : ASeq n) (E : Finset (Fin n × Fin n)) (hE : ∀ e ∈ E, e.1 < e.2) (C : ℤ)
    (hC : ∀ t k, cr E (Pcut S t k) ≤ C) (p' Q K t1 t2 q1 q2 : ℕ) (hK : K = (p'+1)*Q)
    (a1 : t1 % 2 = n % 2) (a2 : t2 % 2 = n % 2) (a3 : t1 + t2 ≤ n)
    (a4 : K + (t1+t2)/2 ≤ n/2) (a5 : (n+1)/2 ≤ K+(p'+1)+(t1+t2)/2)
    (a6 : (t1+1)/2 ≤ q1) (a7 : q1 ≤ n/2) (a8 : K ≤ q1) (a9 : q1 ≤ K+(p'+1)) (a10 : Q + q1 ≤ (n+t1)/2) (a11 : (n+t1)/2 ≤ Q+1+q1)
    (a12 : (t2+1)/2 ≤ q2) (a13 : q2 ≤ n/2) (a14 : K ≤ q2) (a15 : q2 ≤ K+(p'+1)) (a16 : Q + q2 ≤ (n+t2)/2) (a17 : (n+t2)/2 ≤ Q+1+q2) :
    3 * (E.card:ℤ) ≤ (3*(p'+1)+2)*C + ((6*(p'+1)+2*2) * (Q.choose 2:ℕ) + Q*(3*n - (6*(p'+1)+2*2)*Q)) := by
  obtain ⟨u, v, w, l1, l2, l3, b1, b2, b3⟩ := lemma3 S t1 t2 a1 a2 a3
  have x1 := card_Pcut S u ((n+1)/2) (by omega)
  have x2 := card_Pcut S v (n/2) (by omega)
  have x3 := card_Pcut S w ((n+1)/2) (by omega)
  obtain ⟨m1, m2, m3⟩ := common3 E _ _ _ b3
  obtain ⟨c1, c2, c3, c4⟩ := cards (Pcut S u ((n+1)/2)) (Pcut S v (n/2))
  obtain ⟨f1, f2, f3, f4⟩ := cards (Pcut S v (n/2)) (Pcut S w ((n+1)/2))
  obtain ⟨g1, g2, g3, g4⟩ := cards (Pcut S u ((n+1)/2)) (Pcut S w ((n+1)/2))
  have L1 := fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 => LB S E hE C hC p' Q u ((n+1)/2) v (n/2) q1 l1 h0 _ _ rfl rfl h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  have L2 := fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 => LB S E hE C hC p' Q v (n/2) w ((n+1)/2) q2 l2 h0 _ _ rfl rfl h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  have L3 := fun h1 h2 h3 h4 => LA S E hE C hC p' Q u ((n+1)/2) w ((n+1)/2) _ _ rfl rfl h1 h2 h3 h4
  rw [← hK] at L1 L2 L3
  revert L1 L2 L3
  rw [m1]
  clear m1 hC hE b3
  generalize dl E (symmDiff (Pcut S u ((n+1)/2)) (Pcut S v (n/2))) = D1
  generalize dl E (symmDiff (Pcut S v (n/2)) (Pcut S w ((n+1)/2))) = D2
  generalize Pcut S u ((n+1)/2) = X at *
  generalize Pcut S v (n/2) = Y at *
  generalize Pcut S w ((n+1)/2) = Z at *
  have sX : 2 * (X \ Z).card = t1 + t2 := by clear * - a1 a2 b1 b2 x1 x2 x3 c1 c2 f1 f2 m2; omega
  have sZ : 2 * (Z \ X).card = t1 + t2 := by clear * - a1 a2 b1 b2 x1 x2 x3 c1 c2 f1 f2 m3; omega
  have y1 : (Yᶜ.card : ℤ) + (Y \ X).card + Y.card + (X \ Y).card = n + t1 := by clear * - c1 c2 c3 c4 x1 x2 b1 a1 a2 a3; omega
  have y2 : (Zᶜ.card : ℤ) + (Z \ Y).card + Z.card + (Y \ Z).card = n + t2 := by clear * - f1 f2 f3 f4 x2 x3 b2 a1 a2 a3; omega
  have y3 : ((X ∩ Z).card : ℤ) + (Xᶜ ∩ Zᶜ).card = n - t1 - t2 := by clear * - g1 g2 g3 g4 x1 x3 sX sZ a1 a2 a3; omega
  rw [y1, y2, y3]
  intro L1 L2 L3
  replace L1 := L1 (by clear * - l1 l2 l3; omega) (by clear * - c1 c2 c3 c4 x1 x2 b1 a1 a6 a7 a8 a9 a10 a11; omega) (by clear * - c1 c2 c3 c4 x1 x2 b1 a1 a6 a7 a8 a9 a10 a11; omega) (by clear * - c1 c2 c3 c4 x1 x2 b1 a1 a6 a7 a8 a9 a10 a11; omega) (by clear * - c1 c2 c3 c4 x1 x2 b1 a1 a6 a7 a8 a9 a10 a11; omega) (by clear * - c1 c2 c3 c4 x1 x2 b1 a1 a6 a7 a8 a9 a10 a11; omega) (by clear * - c1 c2 c3 c4 x1 x2 b1 a1 a6 a7 a8 a9 a10 a11; omega) (by clear * - c1 c2 c3 c4 x1 x2 b1 a1 a6 a7 a8 a9 a10 a11; omega) (by clear * - c1 c2 c3 c4 x1 x2 b1 a1 a6 a7 a8 a9 a10 a11; omega) (by clear * - c1 c2 c3 c4 x1 x2 b1 a1 a6 a7 a8 a9 a10 a11; omega) (by clear * - c1 c2 c3 c4 x1 x2 b1 a1 a6 a7 a8 a9 a10 a11; omega) (by clear * - c1 c2 c3 c4 x1 x2 b1 a1 a6 a7 a8 a9 a10 a11; omega) (by clear * - c1 c2 c3 c4 x1 x2 b1 a1 a6 a7 a8 a9 a10 a11; omega)
  replace L2 := L2 (by clear * - l1 l2 l3; omega) (by clear * - f1 f2 f3 f4 x2 x3 b2 a2 a12 a13 a14 a15 a16 a17; omega) (by clear * - f1 f2 f3 f4 x2 x3 b2 a2 a12 a13 a14 a15 a16 a17; omega) (by clear * - f1 f2 f3 f4 x2 x3 b2 a2 a12 a13 a14 a15 a16 a17; omega) (by clear * - f1 f2 f3 f4 x2 x3 b2 a2 a12 a13 a14 a15 a16 a17; omega) (by clear * - f1 f2 f3 f4 x2 x3 b2 a2 a12 a13 a14 a15 a16 a17; omega) (by clear * - f1 f2 f3 f4 x2 x3 b2 a2 a12 a13 a14 a15 a16 a17; omega) (by clear * - f1 f2 f3 f4 x2 x3 b2 a2 a12 a13 a14 a15 a16 a17; omega) (by clear * - f1 f2 f3 f4 x2 x3 b2 a2 a12 a13 a14 a15 a16 a17; omega) (by clear * - f1 f2 f3 f4 x2 x3 b2 a2 a12 a13 a14 a15 a16 a17; omega) (by clear * - f1 f2 f3 f4 x2 x3 b2 a2 a12 a13 a14 a15 a16 a17; omega) (by clear * - f1 f2 f3 f4 x2 x3 b2 a2 a12 a13 a14 a15 a16 a17; omega) (by clear * - f1 f2 f3 f4 x2 x3 b2 a2 a12 a13 a14 a15 a16 a17; omega)
  replace L3 := L3 (by clear * - g1 g2 g3 g4 x1 x3 sX sZ a4 a5; omega) (by clear * - g1 g2 g3 g4 x1 x3 sX sZ a4 a5; omega) (by clear * - g1 g2 g3 g4 x1 x3 sX sZ a4 a5; omega) (by clear * - g1 g2 g3 g4 x1 x3 sX sZ a4 a5; omega)
  clear * - L1 L2 L3
  push_cast at *
  linarith

set_option maxHeartbeats 400000 in
theorem combin {n : ℕ} (S : ASeq n) (E : Finset (Fin n × Fin n)) (hE : ∀ e ∈ E, e.1 < e.2) (C : ℤ)
    (hC : ∀ t k, cr E (Pcut S t k) ≤ C) (p d : ℕ) (hp : 1 ≤ p) (hd : d = 1 ∨ d = 2) :
    3 * (E.card : ℤ) ≤ (3 * p + d) * C + (equitablePairCost (3*n) (6*p+2*d) : ℤ) := by
  have hC0 : 0 ≤ C := (cr_nonneg E _).trans (hC 0 0)
  obtain ⟨p', rfl⟩ : ∃ p', p = p'+1 := ⟨p-1, by omega⟩
  by_cases hsmall : n ≤ 2*(p'+1)
  · have hc := card_Pcut S 0 (n/2) (by omega)
    obtain ⟨c1, c2, c3, c4⟩ := cards (Pcut S 0 (n/2)) (Pcut S 0 (n/2))
    have c5 : (Pcut S 0 (n/2) \ Pcut S 0 (n/2)).card = 0 := by simp
    have h := LA S E hE C hC p' 0 0 (n/2) 0 (n/2) _ _ rfl rfl (by omega) (by omega) (by omega) (by omega)
    have h0 : dl E (symmDiff (Pcut S 0 (n/2)) (Pcut S 0 (n/2))) = 0 := by simp [dl, ind]
    rw [h0] at h
    simp at h
    have h1 : (0:ℤ) ≤ (equitablePairCost (3*n) (6*(p'+1)+2*d) : ℤ) := by positivity
    have h2 : (0:ℤ) ≤ d * C := by positivity
    push_cast
    linarith
  rw [cost_eq _ _ (by omega)]
  have hdm := Nat.div_add_mod (3*n) (6*(p'+1)+2*d)
  have hml := Nat.mod_lt (3*n) (show 0 < 6*(p'+1)+2*d by omega)
  generalize 3*n / (6*(p'+1)+2*d) = Q at *
  generalize 3*n % (6*(p'+1)+2*d) = r at *
  obtain ⟨K, hK⟩ : ∃ K, K = (p'+1)*Q := ⟨_, rfl⟩
  have hKQ : Q = 0 ∧ K = 0 ∨ Q = 1 ∧ K = p'+1 ∨ Q = 2 ∧ K = 2*(p'+1) ∨ 3 ≤ Q ∧ 3*(p'+1) ≤ K ∧ Q ≤ K := by
    have : Q = 0 ∨ Q = 1 ∨ Q = 2 ∨ 3 ≤ Q := by omega
    rcases this with h | h | h | h
    · left; rw [hK, h]; simp
    · right; left; rw [hK, h]; simp
    · right; right; left; rw [hK, h]; exact ⟨rfl, by ring⟩
    · right; right; right; refine ⟨h, ?_, ?_⟩
      · rw [hK, mul_comm 3]; exact Nat.mul_le_mul_left _ h
      · rw [hK]; exact Nat.le_mul_of_pos_left _ (by omega)
  rcases hd with rfl | rfl
  · have e0 : 3*n = 6*K+2*Q+r := by rw [← hdm, hK]; ring
    clear hdm
    obtain ⟨t1, t2, q, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := arith1 n (p'+1) Q K r (by omega) e0 (by omega) (by omega)
    have := combin1 S E hE C hC p' Q K t1 t2 q hK a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
    push_cast at this ⊢
    linarith
  · have e0 : 3*n = 6*K+4*Q+r := by rw [← hdm, hK]; ring
    clear hdm
    obtain ⟨t1, t2, q1, q2, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17⟩ := arith2 n (p'+1) Q K r (by omega) e0 (by omega) (by omega)
    have := combin2 S E hE C hC p' Q K t1 t2 q1 q2 hK a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17
    push_cast at this ⊢
    linarith

end Prove2MeErdosLovaszSimmonsStrausLineCrossings.Proof_line_crossings_thirds

open Prove2MeErdosLovaszSimmonsStrausLineCrossings.Proof_line_crossings_thirds

theorem Prove2MeErdosLovaszSimmonsStrausLineCrossings.line_crossings_thirds :
    ∀ n p d : ℕ, 1 ≤ n → 1 ≤ p → (d = 1 ∨ d = 2) →
    ∀ v : Fin n → ℝ × ℝ, InGeneralPosition v →
    ∀ E : Finset (Fin n × Fin n), (∀ e ∈ E, e.1 < e.2) →
    ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      (∀ i : Fin n, lineValue a b c (v i) ≠ 0) ∧
      3 * E.card ≤ (3 * p + d) * crossingCount v E a b c +
        equitablePairCost (3 * n) (6 * p + 2 * d) := by
  classical
  intro n p d hn hp hd v hv E hE
  by_cases hn2 : n = 1
  · subst hn2
    have : E = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      have := hE e he
      rw [Subsingleton.elim e.1 e.2] at this
      exact lt_irrefl _ this
    refine ⟨1, 0, 1 - (v 0).1, Or.inl one_ne_zero, ?_, by rw [this]; simp⟩
    intro i
    rw [Subsingleton.elim i 0]; unfold lineValue
    simp
  obtain ⟨ε, hX, hcol⟩ := shear v hv
  obtain ⟨S, hS⟩ := mkSeq _ _ (by omega) hX hcol
  obtain ⟨P, hP, hmax⟩ := Finset.exists_max_image (Finset.univ.filter (fun P : Finset (Fin n) => ∃ t k, P = Pcut S t k)) (cr E)
    ⟨Pcut S 0 0, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨0, 0, rfl⟩⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP hmax
  obtain ⟨t, k, rfl⟩ := hP
  have main := combin S E hE (cr E (Pcut S t k)) (fun t' k' => hmax _ ⟨t', k', rfl⟩) p d hp hd
  obtain ⟨a, b, c, hab, h⟩ := hS t k
  have hval : ∀ i, lineValue a (a * ε + b) c (v i) = a * ((v i).1 + ε * (v i).2) + b * (v i).2 + c := by
    intro i; unfold lineValue; ring
  have hs : ∀ i, (i ∈ Pcut S t k → 0 < lineValue a (a * ε + b) c (v i)) ∧ (i ∉ Pcut S t k → lineValue a (a * ε + b) c (v i) < 0) := by
    intro i; rw [hval, mem_Pcut]
    exact ⟨(h i).1, fun h' => (h i).2 (by omega)⟩
  refine ⟨a, a * ε + b, c, ?_, ?_, ?_⟩
  · by_cases ha : a = 0
    · right; rw [ha]; simpa [ha] using hab
    · exact Or.inl ha
  · intro i
    by_cases hi : i ∈ Pcut S t k
    · exact ((hs i).1 hi).ne'
    · exact ((hs i).2 hi).ne
  · have hcr : (crossingCount v E a (a * ε + b) c : ℤ) = cr E (Pcut S t k) := by
      unfold crossingCount cr
      rw [Finset.card_filter]; push_cast
      apply Finset.sum_congr rfl; intro e _
      unfold sep
      by_cases h1 : e.1 ∈ Pcut S t k <;> by_cases h2 : e.2 ∈ Pcut S t k
      · have := mul_pos ((hs _).1 h1) ((hs _).1 h2)
        simp [h1, h2, this.le]
      · have := mul_neg_of_pos_of_neg ((hs _).1 h1) ((hs _).2 h2)
        simp [h1, h2, this]
      · have := mul_neg_of_neg_of_pos ((hs _).2 h1) ((hs _).1 h2)
        simp [h1, h2, this]
      · have := mul_pos_of_neg_of_neg ((hs _).2 h1) ((hs _).2 h2)
        simp [h1, h2, this.le]
    rw [← hcr] at main
    exact_mod_cast main
