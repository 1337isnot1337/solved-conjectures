-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeSeparableDerangements.Proof_slower_than_every_power.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeSeparableDerangements

open Prove2MeSeparableDerangements

open scoped BigOperators

namespace Prove2MeSeparableDerangements.Proof_slower_than_every_power

theorem sep_iff {n : ℕ} (π : Perm n) : Separable π ↔ ∀ a b c d : Fin n, a < b → b < c → c < d →
    ¬ (π c < π a ∧ π a < π d ∧ π d < π b) ∧ ¬ (π b < π d ∧ π d < π a ∧ π a < π c) := by
  have mk : ∀ a b c d : Fin n, a < b → b < c → c < d → StrictMono ![a,b,c,d] := by
    intro a b c d h1 h2 h3
    rw [Fin.strictMono_iff_lt_succ]
    intro i; fin_cases i
    · exact h1
    · exact h2
    · exact h3
  constructor
  · rintro ⟨h1, h2⟩ a b c d hab hbc hcd
    constructor
    · rintro ⟨x, y, z⟩
      refine h1 ⟨OrderEmbedding.ofStrictMono _ (mk a b c d hab hbc hcd), ?_⟩
      intro i j
      fin_cases i <;> fin_cases j <;> simp [OrderEmbedding.ofStrictMono] <;> omega
    · rintro ⟨x, y, z⟩
      refine h2 ⟨OrderEmbedding.ofStrictMono _ (mk a b c d hab hbc hcd), ?_⟩
      intro i j
      fin_cases i <;> fin_cases j <;> simp [OrderEmbedding.ofStrictMono] <;> omega
  · intro h
    constructor
    · rintro ⟨p, hp⟩
      have := (h (p 0) (p 1) (p 2) (p 3) (p.strictMono (by decide)) (p.strictMono (by decide))
        (p.strictMono (by decide))).1
      exact this ⟨(hp 2 0).2 (by simp), (hp 0 3).2 (by simp), (hp 3 1).2 (by simp)⟩
    · rintro ⟨p, hp⟩
      have := (h (p 0) (p 1) (p 2) (p 3) (p.strictMono (by decide)) (p.strictMono (by decide))
        (p.strictMono (by decide))).2
      exact this ⟨(hp 1 3).2 (by simp), (hp 3 0).2 (by simp), (hp 0 2).2 (by simp)⟩

/-- pattern-avoiding sequences are decomposable -/
theorem decomp_seq (n : ℕ) : ∀ f : ℕ → ℤ, (∀ i j, i < n + 2 → j < n + 2 → f i = f j → i = j) →
    (∀ a b c d, a < b → b < c → c < d → d < n + 2 →
      ¬ (f c < f a ∧ f a < f d ∧ f d < f b) ∧ ¬ (f b < f d ∧ f d < f a ∧ f a < f c)) →
    ∃ k, 0 < k ∧ k < n + 2 ∧ ((∀ i j, i < k → k ≤ j → j < n + 2 → f i < f j) ∨
      (∀ i j, i < k → k ≤ j → j < n + 2 → f j < f i)) := by
  induction n with
  | zero =>
    intro f hf _
    refine ⟨1, by omega, by omega, ?_⟩
    rcases lt_trichotomy (f 0) (f 1) with h | h | h
    · left; intro i j hi hj hj'
      obtain rfl : i = 0 := by omega
      obtain rfl : j = 1 := by omega
      exact h
    · have := hf 0 1 (by omega) (by omega) h; omega
    · right; intro i j hi hj hj'
      obtain rfl : i = 0 := by omega
      obtain rfl : j = 1 := by omega
      exact h
  | succ n ih =>
    -- the key step, for a sum cut of the prefix
    have key : ∀ f : ℕ → ℤ, (∀ i j, i < n + 3 → j < n + 3 → f i = f j → i = j) →
      (∀ a b c d, a < b → b < c → c < d → d < n + 3 →
      ¬ (f b < f d ∧ f d < f a ∧ f a < f c)) →
      ∀ k, 0 < k → k < n + 2 → (∀ i j, i < k → k ≤ j → j < n + 2 → f i < f j) →
      ∃ k, 0 < k ∧ k < n + 3 ∧ ((∀ i j, i < k → k ≤ j → j < n + 3 → f i < f j) ∨
      (∀ i j, i < k → k ≤ j → j < n + 3 → f j < f i)) := by
      intro f hf hav k hk0 hk hcut
      by_cases h1 : ∀ i, i < k → f i < f (n+2)
      · refine ⟨k, hk0, by omega, Or.inl ?_⟩
        intro i j hi hj hj'
        rcases Nat.lt_or_ge j (n+2) with h | h
        · exact hcut i j hi hj h
        · obtain rfl : j = n + 2 := by omega
          exact h1 i hi
      by_cases h2 : ∀ i, i < n + 2 → f (n+2) < f i
      · refine ⟨n+2, by omega, by omega, Or.inr ?_⟩
        intro i j hi hj hj'
        obtain rfl : j = n + 2 := by omega
        exact h2 i hi
      push Not at h1 h2
      obtain ⟨i0, hi0, hi0'⟩ := h1
      obtain ⟨j0, hj0, hj0'⟩ := h2
      have hz : ∀ z, k ≤ z → z < n + 2 → f (n+2) < f z := fun z h h' =>
        lt_of_le_of_lt hi0' (hcut i0 z hi0 h h')
      have ne : ∀ i, i < n + 2 → f i ≠ f (n+2) := fun i hi h => by
        have := hf i (n+2) (by omega) (by omega) h; omega
      -- no big before small
      have hno : ∀ i j, i < j → j < n + 2 → f j < f (n+2) → f i < f (n+2) := by
        intro i j hij hj hjv
        by_contra hc
        have hc' : f (n+2) < f i := lt_of_le_of_ne (not_lt.1 hc) (ne i (by omega)).symm
        have hjk : j < k := by
          by_contra h'
          exact absurd (hz j (by omega) hj) (by omega)
        exact hav i j k (n+2) hij hjk hk (by omega) ⟨hjv, hc', hcut i k (by omega) le_rfl hk⟩
      have hex : ∃ m, f (n+2) ≤ f m := ⟨n+2, le_rfl⟩
      classical
      have hs := Nat.find_spec hex
      have hm : ∀ m, m < Nat.find hex → f m < f (n+2) := fun m h => not_le.1 (Nat.find_min hex h)
      have hle : Nat.find hex ≤ i0 := Nat.find_min' hex hi0'
      refine ⟨Nat.find hex, ?_, by omega, Or.inl ?_⟩
      · rw [Nat.pos_iff_ne_zero]
        intro h0
        rw [h0] at hs
        have hlt : f j0 < f (n+2) := lt_of_le_of_ne hj0' (ne j0 hj0)
        rcases Nat.eq_zero_or_pos j0 with h | h
        · subst h; omega
        · have := hno 0 j0 h hj0 hlt; omega
      · intro i j hi hj hj'
        refine lt_of_lt_of_le (hm i hi) ?_
        by_contra hc
        push Not at hc
        have hj2 : j < n + 2 := by
          rcases Nat.lt_or_ge j (n+2) with h | h
          · exact h
          · obtain rfl : j = n + 2 := by omega
            omega
        rcases Nat.lt_or_ge (Nat.find hex) j with h | h
        · have := hno _ j h hj2 hc; omega
        · have : Nat.find hex = j := by omega
          rw [this] at hs; omega
    intro f hf hav
    obtain ⟨k, hk0, hk, hk'⟩ := ih f (fun i j hi hj => hf i j (by omega) (by omega))
      (fun a b c d h1 h2 h3 h4 => hav a b c d h1 h2 h3 (by omega))
    rcases hk' with hk' | hk'
    · exact key f hf (fun a b c d h1 h2 h3 h4 => (hav a b c d h1 h2 h3 h4).2) k hk0 hk hk'
    · obtain ⟨m, hm0, hm, hm'⟩ := key (fun i => - f i) (fun i j hi hj h => hf i j hi hj (by simpa using h))
        (fun a b c d h1 h2 h3 h4 => by
          have := (hav a b c d h1 h2 h3 h4).1
          simp only [neg_lt_neg_iff]
          tauto) k hk0 hk (fun i j h1 h2 h3 => by
          have := hk' i j h1 h2 h3
          simpa using this)
      refine ⟨m, hm0, hm, ?_⟩
      rcases hm' with h | h
      · right; intro i j h1 h2 h3; simpa using h i j h1 h2 h3
      · left; intro i j h1 h2 h3; simpa using h i j h1 h2 h3

def Av {n : ℕ} (d : ℤ) (π : Perm n) : Prop := ∀ i : Fin n, ((π i : ℕ) : ℤ) - ((i : ℕ) : ℤ) ≠ d
def SCut {n : ℕ} (π : Perm n) (a : ℕ) : Prop := 0 < a ∧ a < n ∧ ∀ i : Fin n, (i : ℕ) < a → (π i : ℕ) < a
def KCut {n : ℕ} (π : Perm n) (a : ℕ) : Prop := 0 < a ∧ a < n ∧ ∀ i : Fin n, (i : ℕ) < a → n - a ≤ (π i : ℕ)

theorem card_low (n a : ℕ) (h : a ≤ n) : (Finset.univ.filter (fun i : Fin n => (i : ℕ) < a)).card = a := by
  have : (Finset.univ.filter (fun i : Fin n => (i : ℕ) < a)) = Finset.univ.map (Fin.castLEEmb h) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hi; exact ⟨⟨i, hi⟩, by ext; simp⟩
    · rintro ⟨j, rfl⟩; simp
  rw [this]; simp

theorem card_high (n a : ℕ) (h : a ≤ n) : (Finset.univ.filter (fun i : Fin n => n - a ≤ (i : ℕ))).card = a := by
  have h1 := card_low n (n - a) (by omega)
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i : Fin n => (i : ℕ) < n - a)
  simp only [not_lt, Finset.card_univ, Fintype.card_fin] at h2
  omega

theorem scut_iff {n : ℕ} (π : Perm n) (a : ℕ) (h : SCut π a) (i : Fin n) : (i : ℕ) < a ↔ (π i : ℕ) < a := by
  refine ⟨h.2.2 i, fun hi => ?_⟩
  have hsub : (Finset.univ.filter (fun i : Fin n => (i : ℕ) < a)).map π.toEmbedding ⊆
      Finset.univ.filter (fun i : Fin n => (i : ℕ) < a) := by
    intro x hx
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    obtain ⟨y, hy, rfl⟩ := hx
    exact h.2.2 y hy
  have heq := Finset.eq_of_subset_of_card_le hsub (by simp)
  have : π i ∈ (Finset.univ.filter (fun i : Fin n => (i : ℕ) < a)) := by simpa using hi
  rw [← heq] at this
  simpa using this

theorem kcut_iff {n : ℕ} (π : Perm n) (a : ℕ) (h : KCut π a) (i : Fin n) : (i : ℕ) < a ↔ n - a ≤ (π i : ℕ) := by
  refine ⟨h.2.2 i, fun hi => ?_⟩
  have hsub : (Finset.univ.filter (fun i : Fin n => (i : ℕ) < a)).map π.toEmbedding ⊆
      Finset.univ.filter (fun i : Fin n => n - a ≤ (i : ℕ)) := by
    intro x hx
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    obtain ⟨y, hy, rfl⟩ := hx
    exact h.2.2 y hy
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_map, card_low n a h.2.1.le, card_high n a h.2.1.le])
  have : π i ∈ (Finset.univ.filter (fun i : Fin n => n - a ≤ (i : ℕ))) := by simpa using hi
  rw [← heq] at this
  simpa using this

theorem not_both {n : ℕ} (π : Perm n) (a b : ℕ) (h : SCut π a) (h' : KCut π b) : False := by
  have hn : 0 < n := by have := h.2.1; omega
  have h1 := (scut_iff π a h ⟨0, hn⟩).1 h.1
  have h2 := (kcut_iff π b h' ⟨0, hn⟩).1 h'.1
  have h3 := mt (scut_iff π a h ⟨n-1, by omega⟩).2 (by have := h.2.1; simp; omega)
  have h4 := mt (kcut_iff π b h' ⟨n-1, by omega⟩).2 (by have := h'.2.1; simp; omega)
  omega

theorem dichotomy {n : ℕ} (π : Perm (n+2)) (h : Separable π) : (∃ a, SCut π a) ∨ ∃ a, KCut π a := by
  rw [sep_iff] at h
  obtain ⟨k, hk0, hk, hk'⟩ := decomp_seq n (fun i => if hi : i < n + 2 then ((π ⟨i, hi⟩ : ℕ) : ℤ) else 0)
    (by
      intro i j hi hj hij
      simp only [hi, hj, dif_pos] at hij
      have : π ⟨i, hi⟩ = π ⟨j, hj⟩ := by ext; exact_mod_cast hij
      simpa using π.injective this)
    (by
      intro a b c d h1 h2 h3 h4
      have := h ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩ ⟨d, by omega⟩ h1 h2 h3
      simp only [show a < n + 2 by omega, show b < n + 2 by omega, show c < n + 2 by omega, h4, dif_pos]
      simp only [Fin.lt_def] at this
      exact_mod_cast this)
  rcases hk' with hk' | hk'
  · left
    refine ⟨k, hk0, hk, fun i hi => ?_⟩
    by_contra hc
    have hsub : (Finset.univ.filter (fun i : Fin (n+2) => (n + 2) - (n + 2 - k) ≤ (i : ℕ))).map π.toEmbedding ⊆
        (Finset.univ.filter (fun i : Fin (n+2) => (n + 2) - (n + 2 - k) ≤ (i : ℕ))).erase (π i) := by
      intro x hx
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hx ⊢
      obtain ⟨y, hy, rfl⟩ := hx
      have := hk' i y hi (by omega) y.2
      simp only [i.2, y.2, dif_pos, Fin.eta] at this
      have h2 : (π i : ℕ) < π y := by exact_mod_cast this
      refine ⟨fun h => ?_, ?_⟩
      · simp at h; subst h; omega
      · simp; omega
    have := Finset.card_le_card hsub
    rw [Finset.card_map, Finset.card_erase_of_mem (by simp; omega), card_high _ _ (by omega)] at this
    omega
  · right
    refine ⟨k, hk0, hk, fun i hi => ?_⟩
    by_contra hc
    have hsub : (Finset.univ.filter (fun i : Fin (n+2) => (n + 2) - (n + 2 - k) ≤ (i : ℕ))).map π.toEmbedding ⊆
        (Finset.univ.filter (fun i : Fin (n+2) => (i : ℕ) < n + 2 - k)).erase (π i) := by
      intro x hx
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hx ⊢
      obtain ⟨y, hy, rfl⟩ := hx
      have := hk' i y hi (by omega) y.2
      simp only [i.2, y.2, dif_pos, Fin.eta] at this
      have h2 : (π y : ℕ) < π i := by exact_mod_cast this
      refine ⟨fun h => ?_, ?_⟩
      · simp at h; subst h; omega
      · simp; omega
    have := Finset.card_le_card hsub
    rw [Finset.card_map, Finset.card_erase_of_mem (by simp; omega), card_high _ _ (by omega),
      card_low _ _ (by omega)] at this
    omega

def sj {a b : ℕ} (σ : Perm a) (τ : Perm b) : Perm (a + b) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr σ τ).trans finSumFinEquiv)
def kj {a b : ℕ} (σ : Perm a) (τ : Perm b) : Perm (a + b) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr σ τ).trans ((Equiv.sumComm _ _).trans
    (finSumFinEquiv.trans (finCongr (Nat.add_comm b a)))))

@[simp] theorem sj_l {a b : ℕ} (σ : Perm a) (τ : Perm b) (i : Fin a) :
    ((sj σ τ (Fin.castAdd b i) : Fin (a+b)) : ℕ) = σ i := by simp [sj]
@[simp] theorem sj_r {a b : ℕ} (σ : Perm a) (τ : Perm b) (i : Fin b) :
    ((sj σ τ (Fin.natAdd a i) : Fin (a+b)) : ℕ) = a + τ i := by simp [sj]
@[simp] theorem kj_l {a b : ℕ} (σ : Perm a) (τ : Perm b) (i : Fin a) :
    ((kj σ τ (Fin.castAdd b i) : Fin (a+b)) : ℕ) = b + σ i := by simp [kj, Nat.add_comm]
@[simp] theorem kj_r {a b : ℕ} (σ : Perm a) (τ : Perm b) (i : Fin b) :
    ((kj σ τ (Fin.natAdd a i) : Fin (a+b)) : ℕ) = τ i := by simp [kj]

theorem fin_cases_add {a b : ℕ} (x : Fin (a+b)) :
    (∃ i : Fin a, x = Fin.castAdd b i) ∨ ∃ i : Fin b, x = Fin.natAdd a i := by
  refine Fin.addCases (fun i => Or.inl ⟨i, rfl⟩) (fun i => Or.inr ⟨i, rfl⟩) x

theorem sep_sj {a b : ℕ} (σ : Perm a) (τ : Perm b) : Separable (sj σ τ) ↔ Separable σ ∧ Separable τ := by
  simp only [sep_iff, Fin.lt_def]
  constructor
  · intro h
    constructor
    · intro x y z w h1 h2 h3
      simpa using h (Fin.castAdd b x) (Fin.castAdd b y) (Fin.castAdd b z) (Fin.castAdd b w) h1 h2 h3
    · intro x y z w h1 h2 h3
      simpa using h (Fin.natAdd a x) (Fin.natAdd a y) (Fin.natAdd a z) (Fin.natAdd a w)
        (by simpa using h1) (by simpa using h2) (by simpa using h3)
  · rintro ⟨h, h'⟩ x y z w h1 h2 h3
    rcases fin_cases_add x with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> rcases fin_cases_add y with ⟨y, rfl⟩ | ⟨y, rfl⟩ <;>
    rcases fin_cases_add z with ⟨z, rfl⟩ | ⟨z, rfl⟩ <;> rcases fin_cases_add w with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;>
    simp only [sj_l, sj_r, Fin.val_castAdd, Fin.val_natAdd] at h1 h2 h3 ⊢
    all_goals first
      | exact h x y z w h1 h2 h3
      | (have := h' x y z w (by omega) (by omega) (by omega); omega)
      | (have := x.2; have := y.2; have := z.2; have := w.2; omega)
      | (have := (σ x).2; omega)
      | (have := (σ x).2; have := (σ y).2; omega)
      | (have := (σ x).2; have := (σ y).2; have := (σ z).2; omega)

theorem sep_kj {a b : ℕ} (σ : Perm a) (τ : Perm b) : Separable (kj σ τ) ↔ Separable σ ∧ Separable τ := by
  simp only [sep_iff, Fin.lt_def]
  constructor
  · intro h
    constructor
    · intro x y z w h1 h2 h3
      simpa using h (Fin.castAdd b x) (Fin.castAdd b y) (Fin.castAdd b z) (Fin.castAdd b w) h1 h2 h3
    · intro x y z w h1 h2 h3
      simpa using h (Fin.natAdd a x) (Fin.natAdd a y) (Fin.natAdd a z) (Fin.natAdd a w)
        (by simpa using h1) (by simpa using h2) (by simpa using h3)
  · rintro ⟨h, h'⟩ x y z w h1 h2 h3
    rcases fin_cases_add x with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> rcases fin_cases_add y with ⟨y, rfl⟩ | ⟨y, rfl⟩ <;>
    rcases fin_cases_add z with ⟨z, rfl⟩ | ⟨z, rfl⟩ <;> rcases fin_cases_add w with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;>
    simp only [kj_l, kj_r, Fin.val_castAdd, Fin.val_natAdd] at h1 h2 h3 ⊢
    all_goals first
      | (have := h x y z w h1 h2 h3; omega)
      | (have := h' x y z w (by omega) (by omega) (by omega); omega)
      | (have := x.2; have := y.2; have := z.2; have := w.2; omega)
      | (have := (τ w).2; omega)
      | (have := (τ w).2; have := (τ z).2; omega)
      | (have := (τ w).2; have := (τ y).2; have := (τ z).2; omega)

theorem av_sj {a b : ℕ} (σ : Perm a) (τ : Perm b) (d : ℤ) : Av d (sj σ τ) ↔ Av d σ ∧ Av d τ := by
  unfold Av
  constructor
  · intro h
    refine ⟨fun i => by simpa using h (Fin.castAdd b i), fun i => ?_⟩
    have := h (Fin.natAdd a i)
    simp only [sj_r, Fin.val_natAdd] at this
    push_cast at this; omega
  · rintro ⟨h, h'⟩ x
    rcases fin_cases_add x with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · simpa using h x
    · have := h' x
      simp only [sj_r, Fin.val_natAdd]
      push_cast; omega

theorem av_kj {a b : ℕ} (σ : Perm a) (τ : Perm b) (d : ℤ) : Av d (kj σ τ) ↔ Av (d - b) σ ∧ Av (d + a) τ := by
  unfold Av
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have := h (Fin.castAdd b i)
      simp only [kj_l, Fin.val_castAdd] at this
      push_cast at this; omega
    · have := h (Fin.natAdd a i)
      simp only [kj_r, Fin.val_natAdd] at this
      push_cast at this; omega
  · rintro ⟨h, h'⟩ x
    rcases fin_cases_add x with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · have := h x
      simp only [kj_l, Fin.val_castAdd]
      push_cast; omega
    · have := h' x
      simp only [kj_r, Fin.val_natAdd]
      push_cast; omega

theorem scut_sj {a b : ℕ} (σ : Perm a) (τ : Perm b) (c : ℕ) (hc : c < a) : SCut (sj σ τ) c ↔ SCut σ c := by
  unfold SCut
  constructor
  · rintro ⟨h0, h1, h⟩
    exact ⟨h0, hc, fun i hi => by simpa using h (Fin.castAdd b i) hi⟩
  · rintro ⟨h0, h1, h⟩
    refine ⟨h0, by omega, fun x hi => ?_⟩
    rcases fin_cases_add x with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · simpa using h x hi
    · simp at hi; omega

theorem kcut_kj {a b : ℕ} (σ : Perm a) (τ : Perm b) (c : ℕ) (hc : c < a) : KCut (kj σ τ) c ↔ KCut σ c := by
  unfold KCut
  constructor
  · rintro ⟨h0, h1, h⟩
    refine ⟨h0, hc, fun i hi => ?_⟩
    have := h (Fin.castAdd b i) hi
    simp only [kj_l] at this; omega
  · rintro ⟨h0, h1, h⟩
    refine ⟨h0, by omega, fun x hi => ?_⟩
    rcases fin_cases_add x with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · have := h x hi
      simp only [kj_l]; omega
    · simp at hi; omega

theorem scut_self {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (σ : Perm a) (τ : Perm b) : SCut (sj σ τ) a := by
  refine ⟨ha, by omega, fun x hi => ?_⟩
  rcases fin_cases_add x with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · simp
  · simp at hi

theorem kcut_self {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (σ : Perm a) (τ : Perm b) : KCut (kj σ τ) a := by
  refine ⟨ha, by omega, fun x hi => ?_⟩
  rcases fin_cases_add x with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · simp
  · simp at hi

theorem scut_split {a b : ℕ} (π : Perm (a+b)) (h : SCut π a) : ∃ (σ : Perm a) (τ : Perm b), sj σ τ = π := by
  have hi := scut_iff π a h
  have h1 : ∀ i : Fin a, (π (Fin.castAdd b i) : ℕ) < a := fun i => (hi _).1 (by simp)
  have h2 : ∀ i : Fin b, a ≤ (π (Fin.natAdd a i) : ℕ) := fun i => by
    by_contra hc
    have := (hi (Fin.natAdd a i)).2 (by omega)
    simp at this
  let σ : Perm a := Equiv.ofBijective (fun i => ⟨π (Fin.castAdd b i), h1 i⟩)
    (Finite.injective_iff_bijective.1 (by
      intro i j hij
      simp only [Fin.mk.injEq] at hij
      simpa using π.injective (Fin.ext hij)))
  let τ : Perm b := Equiv.ofBijective (fun i => ⟨π (Fin.natAdd a i) - a, by have := (π (Fin.natAdd a i)).2; have := h2 i; have := i.2; omega⟩)
    (Finite.injective_iff_bijective.1 (by
      intro i j hij
      simp only [Fin.mk.injEq] at hij
      have := h2 i; have := h2 j
      simpa using π.injective (Fin.ext (by omega : (π (Fin.natAdd a i) : ℕ) = π (Fin.natAdd a j)))))
  refine ⟨σ, τ, ?_⟩
  ext x
  rcases fin_cases_add x with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · simp [σ]
  · have := h2 x
    simp [τ]; omega

theorem kcut_split {a b : ℕ} (π : Perm (a+b)) (h : KCut π a) : ∃ (σ : Perm a) (τ : Perm b), kj σ τ = π := by
  have hi := kcut_iff π a h
  have h1 : ∀ i : Fin a, b ≤ (π (Fin.castAdd b i) : ℕ) := fun i => by
    have := (hi (Fin.castAdd b i)).1 (by simp); omega
  have h2 : ∀ i : Fin b, (π (Fin.natAdd a i) : ℕ) < b := fun i => by
    by_contra hc
    have := (hi (Fin.natAdd a i)).2 (by omega)
    simp at this
  let τ : Perm b := Equiv.ofBijective (fun i => ⟨π (Fin.natAdd a i), h2 i⟩)
    (Finite.injective_iff_bijective.1 (by
      intro i j hij
      simp only [Fin.mk.injEq] at hij
      simpa using π.injective (Fin.ext hij)))
  let σ : Perm a := Equiv.ofBijective (fun i => ⟨π (Fin.castAdd b i) - b, by have := (π (Fin.castAdd b i)).2; have := h1 i; have := i.2; omega⟩)
    (Finite.injective_iff_bijective.1 (by
      intro i j hij
      simp only [Fin.mk.injEq] at hij
      have := h1 i; have := h1 j
      simpa using π.injective (Fin.ext (by omega : (π (Fin.castAdd b i) : ℕ) = π (Fin.castAdd b j)))))
  refine ⟨σ, τ, ?_⟩
  ext x
  rcases fin_cases_add x with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · have := h1 x
    simp [σ]; omega
  · simp [τ]

theorem sj_inj {a b : ℕ} (σ σ' : Perm a) (τ τ' : Perm b) (h : sj σ τ = sj σ' τ') : σ = σ' ∧ τ = τ' := by
  constructor
  · ext i
    have := congrArg (fun π : Perm (a+b) => ((π (Fin.castAdd b i) : Fin (a+b)) : ℕ)) h
    simpa using this
  · ext i
    have := congrArg (fun π : Perm (a+b) => ((π (Fin.natAdd a i) : Fin (a+b)) : ℕ)) h
    simpa using this

theorem kj_inj {a b : ℕ} (σ σ' : Perm a) (τ τ' : Perm b) (h : kj σ τ = kj σ' τ') : σ = σ' ∧ τ = τ' := by
  constructor
  · ext i
    have := congrArg (fun π : Perm (a+b) => ((π (Fin.castAdd b i) : Fin (a+b)) : ℕ)) h
    simpa using this
  · ext i
    have := congrArg (fun π : Perm (a+b) => ((π (Fin.natAdd a i) : Fin (a+b)) : ℕ)) h
    simpa using this

open Classical in
noncomputable def cA (n : ℕ) (d : ℤ) : ℕ := (Finset.univ.filter (fun π : Perm n => Separable π ∧ Av d π)).card
open Classical in
noncomputable def cM (n : ℕ) (d : ℤ) : ℕ :=
  (Finset.univ.filter (fun π : Perm n => (Separable π ∧ Av d π) ∧ ∀ a, ¬ SCut π a)).card
open Classical in
noncomputable def cP (n : ℕ) (d : ℤ) : ℕ :=
  (Finset.univ.filter (fun π : Perm n => (Separable π ∧ Av d π) ∧ ∀ a, ¬ KCut π a)).card

open Classical in
theorem fib_s (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (d : ℤ) :
    (Finset.univ.filter (fun π : Perm (a+b) => (Separable π ∧ Av d π) ∧ SCut π a ∧ ∀ c, c < a → ¬ SCut π c)).card
      = cM a d * cA b d := by
  unfold cM cA
  rw [← Finset.card_product]
  symm
  refine Finset.card_nbij (fun p => sj p.1 p.2) ?_ ?_ ?_
  · rintro ⟨σ, τ⟩ h
    simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_prod, Set.mem_setOf_eq,
      Finset.mem_product, Finset.mem_filter] at h ⊢
    refine ⟨⟨(sep_sj _ _).2 ⟨h.1.1.1, h.2.1⟩, (av_sj _ _ _).2 ⟨h.1.1.2, h.2.2⟩⟩, scut_self ha hb _ _, ?_⟩
    intro c hc
    rw [scut_sj _ _ _ hc]; exact h.1.2 c
  · rintro ⟨σ, τ⟩ _ ⟨σ', τ'⟩ _ h
    have := sj_inj σ σ' τ τ' h
    exact Prod.ext this.1 this.2
  · intro π h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at h
    obtain ⟨σ, τ, rfl⟩ := scut_split π h.2.1
    refine ⟨(σ, τ), ?_, rfl⟩
    simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_prod, Set.mem_setOf_eq]
    have h1 := (sep_sj _ _).1 h.1.1
    have h2 := (av_sj _ _ _).1 h.1.2
    refine ⟨⟨⟨h1.1, h2.1⟩, fun c hc => ?_⟩, h1.2, h2.2⟩
    exact h.2.2 c hc.2.1 ((scut_sj _ _ _ hc.2.1).2 hc)

open Classical in
theorem fib_k (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (d : ℤ) :
    (Finset.univ.filter (fun π : Perm (a+b) => (Separable π ∧ Av d π) ∧ KCut π a ∧ ∀ c, c < a → ¬ KCut π c)).card
      = cP a (d - b) * cA b (d + a) := by
  unfold cP cA
  rw [← Finset.card_product]
  symm
  refine Finset.card_nbij (fun p => kj p.1 p.2) ?_ ?_ ?_
  · rintro ⟨σ, τ⟩ h
    simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_prod, Set.mem_setOf_eq,
      Finset.mem_product, Finset.mem_filter] at h ⊢
    refine ⟨⟨(sep_kj _ _).2 ⟨h.1.1.1, h.2.1⟩, (av_kj _ _ _).2 ⟨h.1.1.2, h.2.2⟩⟩, kcut_self ha hb _ _, ?_⟩
    intro c hc
    rw [kcut_kj _ _ _ hc]; exact h.1.2 c
  · rintro ⟨σ, τ⟩ _ ⟨σ', τ'⟩ _ h
    have := kj_inj σ σ' τ τ' h
    exact Prod.ext this.1 this.2
  · intro π h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at h
    obtain ⟨σ, τ, rfl⟩ := kcut_split π h.2.1
    refine ⟨(σ, τ), ?_, rfl⟩
    simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_prod, Set.mem_setOf_eq]
    have h1 := (sep_kj _ _).1 h.1.1
    have h2 := (av_kj _ _ _).1 h.1.2
    refine ⟨⟨⟨h1.1, h2.1⟩, fun c hc => ?_⟩, h1.2, h2.2⟩
    exact h.2.2 c hc.2.1 ((kcut_kj _ _ _ hc.2.1).2 hc)

open Classical in
theorem min_partition {α : Type*} [Fintype α] (n : ℕ) (Q : α → Prop) (C : α → ℕ → Prop)
    (hC : ∀ x a, C x a → 0 < a ∧ a < n) :
    (Finset.univ.filter (fun x => Q x ∧ ∃ a, C x a)).card =
      ∑ a ∈ Finset.Ioo 0 n, (Finset.univ.filter (fun x => Q x ∧ C x a ∧ ∀ c, c < a → ¬ C x c)).card := by
  rw [← Finset.card_biUnion]
  · congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Ioo]
    constructor
    · rintro ⟨h, hex⟩
      exact ⟨Nat.find hex, hC _ _ (Nat.find_spec hex), h, Nat.find_spec hex, fun c hc => Nat.find_min hex hc⟩
    · rintro ⟨a, _, h, h', _⟩
      exact ⟨h, a, h'⟩
  · intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    rcases lt_trichotomy a b with h | h | h
    · exact hy.2.2 a h hx.2.1
    · exact hab h
    · exact hx.2.2 b h hy.2.1

theorem cP_rec (n : ℕ) (hn : 2 ≤ n) (d : ℤ) : cP n d = ∑ a ∈ Finset.Ioo 0 n, cM a d * cA (n - a) d := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 : cP (m+2) d = (Finset.univ.filter (fun π : Perm (m+2) => (Separable π ∧ Av d π) ∧ ∃ a, SCut π a)).card := by
    unfold cP
    congr 1
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h, h'⟩
      refine ⟨h, ?_⟩
      rcases dichotomy π h.1 with h2 | ⟨a, h2⟩
      · exact h2
      · exact absurd h2 (h' a)
    · rintro ⟨h, a, h'⟩
      exact ⟨h, fun b hb => not_both π a b h' hb⟩
  rw [h1]
  refine Eq.trans (Eq.trans ?_ (min_partition (m+2) (fun π : Perm (m+2) => Separable π ∧ Av d π) (fun π a => SCut π a) (fun π a h => ⟨h.1, h.2.1⟩))) ?_
  · congr!
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_Ioo] at ha
  obtain ⟨b, hb⟩ : ∃ b, m + 2 = a + b := ⟨m + 2 - a, by omega⟩
  rw [hb, Nat.add_sub_cancel_left]
  refine Eq.trans ?_ (fib_s a b ha.1 (by omega) d)
  congr!

theorem cM_rec (n : ℕ) (hn : 2 ≤ n) (d : ℤ) :
    cM n d = ∑ a ∈ Finset.Ioo 0 n, cP a (d - ((n - a : ℕ) : ℤ)) * cA (n - a) (d + a) := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 : cM (m+2) d = (Finset.univ.filter (fun π : Perm (m+2) => (Separable π ∧ Av d π) ∧ ∃ a, KCut π a)).card := by
    unfold cM
    congr 1
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h, h'⟩
      refine ⟨h, ?_⟩
      rcases dichotomy π h.1 with ⟨a, h2⟩ | h2
      · exact absurd h2 (h' a)
      · exact h2
    · rintro ⟨h, a, h'⟩
      exact ⟨h, fun b hb => not_both π b a hb h'⟩
  rw [h1]
  refine Eq.trans (Eq.trans ?_ (min_partition (m+2) (fun π : Perm (m+2) => Separable π ∧ Av d π) (fun π a => KCut π a) (fun π a h => ⟨h.1, h.2.1⟩))) ?_
  · congr!
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_Ioo] at ha
  obtain ⟨b, hb⟩ : ∃ b, m + 2 = a + b := ⟨m + 2 - a, by omega⟩
  rw [hb, Nat.add_sub_cancel_left]
  refine Eq.trans ?_ (fib_k a b ha.1 (by omega) d)
  congr!

theorem cA_rec (n : ℕ) (hn : 2 ≤ n) (d : ℤ) : cA n d = cM n d + cP n d := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 : cP (m+2) d = (Finset.univ.filter (fun π : Perm (m+2) => (Separable π ∧ Av d π) ∧ ¬ ∀ a, ¬ SCut π a)).card := by
    unfold cP
    congr 1
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not]
    constructor
    · rintro ⟨h, h'⟩
      refine ⟨h, ?_⟩
      rcases dichotomy π h.1 with h2 | ⟨a, h2⟩
      · exact h2
      · exact absurd h2 (h' a)
    · rintro ⟨h, a, h'⟩
      exact ⟨h, fun b hb => not_both π a b h' hb⟩
  rw [h1]
  unfold cA cM
  have h2 := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (fun π : Perm (m+2) => Separable π ∧ Av d π)) (fun π => ∀ a, ¬ SCut π a)
  rw [Finset.filter_filter, Finset.filter_filter] at h2
  exact h2.symm

theorem sep_one (π : Perm 1) : Separable π := by
  rw [sep_iff]; intro a b c d h; omega

theorem c_one (d : ℤ) : cA 1 d = (if d = 0 then 0 else 1) ∧ cM 1 d = cA 1 d ∧ cP 1 d = cA 1 d := by
  classical
  have h2 : ∀ π : Perm 1, ∀ a, ¬ SCut π a := fun π a h => by have := h.1; have := h.2.1; omega
  have h3 : ∀ π : Perm 1, ∀ a, ¬ KCut π a := fun π a h => by have := h.1; have := h.2.1; omega
  refine ⟨?_, ?_, ?_⟩
  · unfold cA
    have : ∀ π : Perm 1, (Separable π ∧ Av d π) ↔ d ≠ 0 := by
      intro π
      simp only [sep_one, true_and, Av]
      constructor
      · intro h; have := h 0; simp at this; omega
      · intro h i; have h4 : π i = i := Subsingleton.elim _ _
        rw [h4]; omega
    simp only [this]
    split_ifs with h <;> simp [h, Finset.card_univ, Fintype.card_perm]
  · unfold cM cA; simp [h2]
  · unfold cP cA; simp [h3]

/-- total number of separable permutations -/
noncomputable def cS (n : ℕ) : ℕ := cA n n

theorem av_big {n : ℕ} (d : ℤ) (hd : (n : ℤ) ≤ |d|) (π : Perm n) : Av d π := by
  intro i h
  have := i.2; have := (π i).2
  rcases abs_cases d with h1 | h1 <;> omega

theorem cA_big (n : ℕ) (d : ℤ) (hd : (n : ℤ) ≤ |d|) : cA n d = cS n := by
  classical
  unfold cS cA
  simp [av_big d hd, av_big (n : ℤ) (by simp : (n : ℤ) ≤ |(n : ℤ)|)]

theorem proportion_eq (n : ℕ) : proportion n = (cA n 0 : ℝ) / cS n := by
  classical
  unfold proportion cS cA
  simp only [Finset.filter_filter]
  congr 2
  · congr 1
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine and_congr Iff.rfl (forall_congr' fun i => ?_)
    rw [Ne, Ne, Fin.ext_iff]; omega
  · congr 1
    ext π
    simp [av_big (n : ℤ) (by simp : (n : ℤ) ≤ |(n : ℤ)|)]

/-- number of indecomposables -/
noncomputable def cI (n : ℕ) : ℕ := cM n n

theorem cM_big (n : ℕ) (d : ℤ) (hd : (n : ℤ) ≤ |d|) : cM n d = cI n := by
  classical
  unfold cI cM
  simp [av_big d hd, av_big (n : ℤ) (by simp : (n : ℤ) ≤ |(n : ℤ)|)]

theorem cP_big' (n : ℕ) (d : ℤ) (hd : (n : ℤ) ≤ |d|) : cP n d = cP n n := by
  classical
  unfold cP
  simp [av_big d hd, av_big (n : ℤ) (by simp : (n : ℤ) ≤ |(n : ℤ)|)]

theorem c_zero (d : ℤ) : cA 0 d = 1 ∧ cM 0 d = 1 ∧ cP 0 d = 1 := by
  classical
  have h1 : ∀ π : Perm 0, Separable π := fun π => by rw [sep_iff]; intro a; exact a.elim0
  have h2 : ∀ π : Perm 0, Av d π := fun π a => a.elim0
  have h3 : ∀ π : Perm 0, ∀ a, ¬ SCut π a := fun π a h => by have := h.1; have := h.2.1; omega
  have h4 : ∀ π : Perm 0, ∀ a, ¬ KCut π a := fun π a h => by have := h.1; have := h.2.1; omega
  unfold cA cM cP
  simp [h1, h2, h3, h4]

theorem cP_tot (n : ℕ) : cP n n = cI n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n
      · have := c_zero 0; unfold cI; simp [this]
      · have := c_one 1; unfold cI; simp only [Nat.cast_one]; rw [this.2.1, this.2.2]
    · unfold cI
      rw [cP_rec n h, cM_rec n h]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mem_Ioo] at ha
      have e1 : ((n:ℤ) - ((n - a : ℕ) : ℤ)) = a := by omega
      rw [e1, ih a ha.2, cM_big a n (by rw [abs_of_nonneg] <;> omega),
        cA_big (n-a) n (by rw [abs_of_nonneg] <;> omega), cA_big (n-a) (n+a) (by rw [abs_of_nonneg] <;> omega)]

theorem cP_big (n : ℕ) (d : ℤ) (hd : (n : ℤ) ≤ |d|) : cP n d = cI n := by
  rw [cP_big' n d hd, cP_tot]

theorem cI_rec (n : ℕ) (hn : 2 ≤ n) : cI n = ∑ a ∈ Finset.Ioo 0 n, cI a * cS (n - a) := by
  rw [← cP_tot, cP_rec n hn]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_Ioo] at ha
  rw [cM_big a n (by rw [abs_of_nonneg] <;> omega), cA_big (n-a) n (by rw [abs_of_nonneg] <;> omega)]

theorem cS_two (n : ℕ) (hn : 2 ≤ n) : cS n = 2 * cI n := by
  unfold cS; rw [cA_rec n hn, cP_tot]; unfold cI; ring

theorem cS_zero : cS 0 = 1 := (c_zero _).1
theorem cS_one : cS 1 = 1 := by unfold cS; rw [(c_one _).1]; simp
theorem cI_one : cI 1 = 1 := by unfold cI; rw [(c_one _).2.1, (c_one _).1]; simp

theorem cS_quad (n : ℕ) (hn : 2 ≤ n) : (cS n : ℝ) =
    ∑ a ∈ Finset.Ioo 0 n, (cS a : ℝ) * cS (n - a) + cS (n - 1) := by
  have h : (cS n : ℝ) = ∑ a ∈ Finset.Ioo 0 n, (2 * (cI a : ℝ)) * cS (n - a) := by
    rw [cS_two n hn, cI_rec n hn]; push_cast; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have h1 : ∀ a ∈ Finset.Ioo 0 n, (2 * (cI a : ℝ)) * cS (n - a) =
      (cS a : ℝ) * cS (n - a) + if a = 1 then (cS (n-1) : ℝ) else 0 := by
    intro a ha
    rw [Finset.mem_Ioo] at ha
    split_ifs with h1
    · subst h1; rw [cI_one, cS_one]; push_cast; ring
    · rw [cS_two a (by omega)]; push_cast; ring
  rw [h, Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_ite_eq' _ 1 (fun _ => (cS (n-1) : ℝ))]
  rw [if_pos (by simp; omega)]

noncomputable def FF : PowerSeries ℝ := PowerSeries.mk fun n => (cS n : ℝ)

theorem FF_quad : FF ^ 2 = 3 * FF - 2 - PowerSeries.X * FF := by
  have h3 : (3 : PowerSeries ℝ) = PowerSeries.C 3 := (map_ofNat PowerSeries.C 3).symm
  have h2 : (2 : PowerSeries ℝ) = PowerSeries.C 2 := (map_ofNat PowerSeries.C 2).symm
  ext n
  rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, h3, h2]
  simp only [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C, FF, PowerSeries.coeff_mk]
  rcases n with _ | _ | n
  · simp [cS_zero]; norm_num
  · simp [cS_zero, cS_one, Finset.sum_range_succ, PowerSeries.coeff_succ_X_mul]; norm_num
  · have hs : Finset.range (n+1+1+1) = insert 0 (insert (n+2) (Finset.Ioo 0 (n+2))) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
    have hq := cS_quad (n+2) (by omega)
    rw [show n + 1 + 1 = n + 2 from rfl] at *
    rw [hs, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    rw [show PowerSeries.coeff (n+2) (PowerSeries.X * PowerSeries.mk fun n => (cS n : ℝ)) = (cS (n+1) : ℝ) from by
      rw [show n + 2 = (n+1) + 1 from rfl, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]]
    simp only [Nat.sub_zero, Nat.sub_self, cS_zero, show n + 2 - 1 = n + 1 from rfl] at *
    rw [if_neg (by omega)]
    push_cast
    linarith

theorem FF_ode : (1 - 6 * PowerSeries.X + PowerSeries.X ^ 2) * PowerSeries.derivative ℝ FF =
    4 - (3 - PowerSeries.X) * FF := by
  have h := congrArg (PowerSeries.derivative ℝ) FF_quad
  have h3 : (PowerSeries.derivative ℝ) (3 * FF) = 3 * PowerSeries.derivative ℝ FF := by
    have : (3 : PowerSeries ℝ) = ((3 : ℕ) : PowerSeries ℝ) := by norm_num
    rw [this, Derivation.leibniz, Derivation.map_natCast]; simp
  have h2 : (PowerSeries.derivative ℝ) (2 : PowerSeries ℝ) = 0 := by
    have : (2 : PowerSeries ℝ) = ((2 : ℕ) : PowerSeries ℝ) := by norm_num
    rw [this, Derivation.map_natCast]
  rw [pow_two, map_sub, map_sub, h3, h2, Derivation.leibniz, Derivation.leibniz, PowerSeries.derivative_X] at h
  simp only [smul_eq_mul, mul_one] at h
  have hq := FF_quad
  have hD : (2 * FF - 3 + PowerSeries.X) * PowerSeries.derivative ℝ FF = - FF := by linear_combination h
  linear_combination (2 * FF - 3 + PowerSeries.X) * hD - (4 * PowerSeries.derivative ℝ FF + 2) * hq

theorem cS_hol (n : ℕ) : ((n : ℝ) + 3) * cS (n + 3) = (6 * n + 9) * cS (n + 2) - n * cS (n + 1) := by
  have h := congrArg (PowerSeries.coeff (n+2)) FF_ode
  have e1 : (1 - 6 * PowerSeries.X + PowerSeries.X ^ 2) * PowerSeries.derivative ℝ FF =
    PowerSeries.derivative ℝ FF - PowerSeries.C 6 * (PowerSeries.X * PowerSeries.derivative ℝ FF)
     + PowerSeries.X * (PowerSeries.X * PowerSeries.derivative ℝ FF) := by
    rw [show PowerSeries.C (6:ℝ) = 6 from map_ofNat PowerSeries.C 6]; ring
  have e2 : 4 - (3 - PowerSeries.X) * FF = PowerSeries.C 4 - PowerSeries.C 3 * FF + PowerSeries.X * FF := by
    rw [show PowerSeries.C (4:ℝ) = 4 from map_ofNat PowerSeries.C 4, show PowerSeries.C (3:ℝ) = 3 from map_ofNat PowerSeries.C 3]; ring
  rw [e1, e2] at h
  simp only [map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C] at h
  rw [show n + 2 = (n+1) + 1 from rfl] at h
  simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, FF, PowerSeries.coeff_mk] at h
  rw [if_neg (by omega)] at h
  push_cast at h
  linear_combination h

noncomputable def rh : ℝ := 3 - 2 * Real.sqrt 2
theorem rh_sq : rh ^ 2 = 6 * rh - 1 := by
  have := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  unfold rh; nlinarith
theorem rh_lo : 0.171 < rh := by
  have : Real.sqrt 2 < 1.4145 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  unfold rh; linarith
theorem rh_hi : rh < 0.172 := by
  have : 1.414 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  unfold rh; linarith
theorem rh_pos : 0 < rh := lt_trans (by norm_num) rh_lo

noncomputable def ss (n : ℕ) : ℝ := (cS n : ℝ) * rh ^ n
noncomputable def ii (n : ℕ) : ℝ := (cI n : ℝ) * rh ^ n

theorem cS_pos (n : ℕ) : 0 < cS n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n
      · rw [cS_zero]; norm_num
      · rw [cS_one]; norm_num
    · have h1 := cS_quad n h
      have h2 : (0:ℝ) < cS (n-1) := by exact_mod_cast ih (n-1) (by omega)
      have h3 : (0:ℝ) ≤ ∑ a ∈ Finset.Ioo 0 n, (cS a : ℝ) * cS (n - a) := Finset.sum_nonneg fun _ _ => by positivity
      have : (0:ℝ) < cS n := by linarith
      exact_mod_cast this

theorem cI_pos (n : ℕ) : 0 < cI n := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n
    · unfold cI; rw [(c_zero _).2.1]; norm_num
    · rw [cI_one]; norm_num
  · have := cS_two n h; have := cS_pos n; omega

theorem ss_pos (n : ℕ) : 0 < ss n := mul_pos (by exact_mod_cast cS_pos n) (pow_pos rh_pos n)
theorem ii_pos (n : ℕ) : 0 < ii n := mul_pos (by exact_mod_cast cI_pos n) (pow_pos rh_pos n)
theorem ss_ii (n : ℕ) (hn : 2 ≤ n) : ss n = 2 * ii n := by
  unfold ss ii; rw [cS_two n hn]; push_cast; ring

theorem ss_hol (n : ℕ) : ((n : ℝ) + 3) * ss (n + 3) = (6 * n + 9) * rh * ss (n + 2) - n * rh ^ 2 * ss (n + 1) := by
  have := cS_hol n
  unfold ss
  linear_combination rh ^ (n+3) * this

theorem ratio_bd (n : ℕ) : ((n:ℝ) + 5/2) * ss (n+3) ≤ (n + 4) * ss (n+4) ∧
    ((n:ℝ) + 17/4) * ss (n+4) ≤ (n + 11/4) * ss (n+3) := by
  have hr := rh_sq; have hl := rh_lo; have hh := rh_hi
  induction n with
  | zero =>
    have h2 : cS 2 = 2 := by rw [cS_two 2 le_rfl, cI_rec 2 le_rfl]; simp [show Finset.Ioo 0 2 = {1} by decide, cI_one, cS_one]
    have h3 := cS_hol 0
    have h4 := cS_hol 1
    simp only [zero_add] at h3
    rw [h2] at h3
    norm_num at h3 h4
    have h3' : (cS 3 : ℝ) = 6 := by linarith
    rw [h2, h3'] at h4
    have h4' : (cS 4 : ℝ) = 22 := by push_cast at h4; linarith
    have hp : 0 < rh ^ 3 := pow_pos rh_pos 3
    unfold ss
    simp only [zero_add, h3', h4', Nat.cast_zero]
    constructor
    · have : 0 ≤ rh ^ 3 * (88 * rh - 15) := mul_nonneg hp.le (by linarith)
      nlinarith
    · have : 0 ≤ rh ^ 3 * (33/2 - 187/2 * rh) := mul_nonneg hp.le (by linarith)
      nlinarith
  | succ n ih =>
    have h := ss_hol (n+2)
    rw [show n + 2 + 3 = n + 5 from rfl, show n + 2 + 2 = n + 4 from rfl, show n + 2 + 1 = n + 3 from rfl] at h
    rw [show n + 1 + 3 = n + 4 from rfl, show n + 1 + 4 = n + 5 from rfl]
    push_cast at h ⊢
    have p3 := ss_pos (n+3); have p4 := ss_pos (n+4); have p5 := ss_pos (n+5)
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    obtain ⟨h1, h2⟩ := ih
    generalize ss (n+3) = x at *
    generalize ss (n+4) = y at *
    generalize ss (n+5) = z at *
    generalize (n:ℝ) = t at *
    have hr2 : 0 < rh ^ 2 := pow_pos rh_pos 2
    constructor
    · have k1 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (t+2) * rh^2 by positivity)
      have k2 : (t + 5/2) * ((t+5) * z) ≥ (t+5/2) * ((t + 7/2) * y) := by
        have e : (t + 5/2) * ((t+5) * z) = (t+5/2) * ((6*t+21) * rh * y) - (t+2) * rh^2 * ((t+5/2) * x) := by
          linear_combination (t + 5/2) * h
        rw [e]
        have : 0 ≤ (4.5 * rh - 0.75) * y := mul_nonneg (by linarith) p4.le
        have e2 : (t+5/2) * ((6*t+21) * rh * y) - (t+2) * rh^2 * ((t+4) * y) - (t+5/2) * ((t + 7/2) * y) = (4.5 * rh - 0.75) * y := by
          rw [hr]; ring
        linarith
      have := le_of_mul_le_mul_left k2 (by linarith)
      linarith
    · have k1 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (t+2) * rh^2 by positivity)
      have e : (t + 11/4) * ((t+5) * z) = (t+11/4) * ((6*t+21) * rh * y) - (t+2) * rh^2 * ((t+11/4) * x) := by
          linear_combination (t + 11/4) * h
      have e2 : (t+11/4) * ((6*t+21) * rh * y) - (t+2) * rh^2 * ((t+17/4) * y) =
         (6.75 * rh + (t+4)^2 - 1.75 * (t+4) - 0.5) * y := by rw [hr]; ring
      have k2 : (t + 11/4) * ((t+5) * z) ≤ (1.161 + (t+4)^2 - 1.75 * (t+4) - 0.5) * y := by
        have : 0 ≤ (1.161 - 6.75 * rh) * y := mul_nonneg (by linarith) p4.le
        linarith
      have k3 : (t+21/4) * ((1.161 + (t+4)^2 - 1.75 * (t+4) - 0.5) * y) ≤ (t+11/4) * (t+5) * ((t+15/4) * y) := by
        have : 0 ≤ ((t+11/4) * (t+5) * (t+15/4) - (t+21/4) * (1.161 + (t+4)^2 - 1.75 * (t+4) - 0.5)) * y :=
          mul_nonneg (by nlinarith) p4.le
        linarith
      have k4 : ((t+11/4) * (t+5)) * ((t+21/4) * z) ≤ ((t+11/4) * (t+5)) * ((t+15/4) * y) := by
        have := mul_le_mul_of_nonneg_left k2 (show 0 ≤ t + 21/4 by linarith)
        linarith
      have := le_of_mul_le_mul_left k4 (by positivity)
      linarith

theorem ss_asymp : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n → c ≤ ss n ^ 2 * (n:ℝ)^3 ∧ ss n ^ 2 * (n:ℝ)^3 ≤ C := by
  have lo : ∀ n : ℕ, ss 3 ^ 2 * 8 ≤ ss (n+3) ^ 2 * ((n:ℝ)+2)^3 := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      refine ih.trans ?_
      have h := (ratio_bd n).1
      have p3 := ss_pos (n+3); have p4 := ss_pos (n+4)
      have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
      rw [show n + 1 + 3 = n + 4 from rfl]; push_cast
      generalize ss (n+3) = x at *
      generalize ss (n+4) = y at *
      generalize (n:ℝ) = t at *
      have h2 := pow_le_pow_left₀ (by positivity) h 2
      have h3 : (t+4)^2 * (x^2 * (t+2)^3) ≤ (t+4)^2 * (y^2 * (t+1+2)^3) := by
        have a1 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ (t+3)^3 by positivity)
        have a2 : 0 ≤ ((t+5/2)^2 * (t+3)^3 - (t+4)^2 * (t+2)^3) * x^2 := mul_nonneg (by ring_nf; positivity) (by positivity)
        nlinarith
      exact le_of_mul_le_mul_left h3 (by positivity)
  have hi : ∀ n : ℕ, ss (n+3) ^ 2 * ((n:ℝ)+3)^3 ≤ ss 3 ^ 2 * 27 := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      refine le_trans ?_ ih
      have h := (ratio_bd n).2
      have p3 := ss_pos (n+3); have p4 := ss_pos (n+4)
      have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
      rw [show n + 1 + 3 = n + 4 from rfl]; push_cast
      generalize ss (n+3) = x at *
      generalize ss (n+4) = y at *
      generalize (n:ℝ) = t at *
      have h2 := pow_le_pow_left₀ (by positivity) h 2
      have h3 : (t+17/4)^2 * (y^2 * (t+1+3)^3) ≤ (t+17/4)^2 * (x^2 * (t+3)^3) := by
        have a1 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ (t+4)^3 by positivity)
        have a2 : 0 ≤ ((t+17/4)^2 * (t+3)^3 - (t+11/4)^2 * (t+4)^3) * x^2 := mul_nonneg (by ring_nf; positivity) (by positivity)
        nlinarith
      exact le_of_mul_le_mul_left h3 (by positivity)
  have p1 := ss_pos 1; have p2 := ss_pos 2; have p3 := ss_pos 3
  refine ⟨min (ss 1 ^ 2) (min (ss 2 ^ 2) (ss 3 ^ 2 * 8)), ss 1 ^ 2 + 8 * ss 2 ^ 2 + 27 * ss 3 ^ 2, by positivity, by positivity, ?_⟩
  intro n hn
  have q1 := sq_nonneg (ss 1); have q2 := sq_nonneg (ss 2); have q3 := sq_nonneg (ss 3)
  rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | h
  · refine ⟨(min_le_left _ _).trans (by norm_num), by norm_num; linarith⟩
  · refine ⟨((min_le_right _ _).trans (min_le_left _ _)).trans (by norm_num; linarith), by norm_num; linarith⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
    refine ⟨((min_le_right _ _).trans (min_le_right _ _)).trans ((lo k).trans ?_), le_trans (le_of_eq (by push_cast; ring)) ((hi k).trans (by linarith))⟩
    push_cast
    gcongr
    norm_num

/-! Jensen step -/
theorem jensen {ι : Type*} (s : Finset ι) (w x : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1)
    (hx : ∀ i ∈ s, 0 < x i) : - Real.log (∑ i ∈ s, w i * x i) ≤ ∑ i ∈ s, w i * (- Real.log (x i)) := by
  have := strictConcaveOn_log_Ioi.concaveOn.le_map_sum hw h1 (fun i hi => hx i hi)
  simp only [smul_eq_mul] at this
  simp only [mul_neg, Finset.sum_neg_distrib]
  linarith

noncomputable def lA (n : ℕ) (d : ℤ) : ℝ := - Real.log ((cA n d : ℝ) / cS n)
noncomputable def lM (n : ℕ) (d : ℤ) : ℝ := - Real.log ((cM n d : ℝ) / cI n)
noncomputable def lP (n : ℕ) (d : ℤ) : ℝ := - Real.log ((cP n d : ℝ) / cI n)
noncomputable def ww (n a : ℕ) : ℝ := (cI a : ℝ) * cS (n - a) / cI n

theorem ww_nonneg (n a : ℕ) : 0 ≤ ww n a := by unfold ww; positivity
theorem ww_sum (n : ℕ) (hn : 2 ≤ n) : ∑ a ∈ Finset.Ioo 0 n, ww n a = 1 := by
  unfold ww
  rw [← Finset.sum_div, div_eq_one_iff_eq (by exact_mod_cast (cI_pos n).ne')]
  exact_mod_cast (cI_rec n hn).symm

theorem lP_le (n : ℕ) (hn : 2 ≤ n) (d : ℤ) (h : ∀ a ∈ Finset.Ioo 0 n, 0 < cM a d ∧ 0 < cA (n-a) d) :
    lP n d ≤ ∑ a ∈ Finset.Ioo 0 n, ww n a * (lM a d + lA (n-a) d) := by
  have key := jensen (Finset.Ioo 0 n) (ww n) (fun a => ((cM a d : ℝ) / cI a) * ((cA (n-a) d : ℝ) / cS (n-a)))
    (fun a _ => ww_nonneg n a) (ww_sum n hn) (fun a ha => by
      have := h a ha; have := cI_pos a; have := cS_pos (n-a)
      have h1 : (0:ℝ) < cM a d := by exact_mod_cast (h a ha).1
      have h2 : (0:ℝ) < cA (n-a) d := by exact_mod_cast (h a ha).2
      positivity)
  have e : (cP n d : ℝ) / cI n = ∑ a ∈ Finset.Ioo 0 n, ww n a * (((cM a d : ℝ) / cI a) * ((cA (n-a) d : ℝ) / cS (n-a))) := by
    rw [cP_rec n hn d]; push_cast; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 : (cI a : ℝ) ≠ 0 := by exact_mod_cast (cI_pos a).ne'
    have h2 : (cS (n-a) : ℝ) ≠ 0 := by exact_mod_cast (cS_pos (n-a)).ne'
    have h3 : (cI n : ℝ) ≠ 0 := by exact_mod_cast (cI_pos n).ne'
    unfold ww; field_simp
  unfold lP
  rw [e]
  refine key.trans (le_of_eq (Finset.sum_congr rfl fun a ha => ?_))
  have h1 : (0:ℝ) < cM a d := by exact_mod_cast (h a ha).1
  have h2 : (0:ℝ) < cA (n-a) d := by exact_mod_cast (h a ha).2
  have h3 : (0:ℝ) < cI a := by exact_mod_cast cI_pos a
  have h4 : (0:ℝ) < cS (n-a) := by exact_mod_cast cS_pos (n-a)
  rw [Real.log_mul (by positivity) (by positivity)]
  unfold lM lA; ring

theorem lM_le (n : ℕ) (hn : 2 ≤ n) (d : ℤ)
    (h : ∀ a ∈ Finset.Ioo 0 n, 0 < cP a (d - ((n - a : ℕ) : ℤ)) ∧ 0 < cA (n-a) (d + a)) :
    lM n d ≤ ∑ a ∈ Finset.Ioo 0 n, ww n a * (lP a (d - ((n - a : ℕ) : ℤ)) + lA (n-a) (d + a)) := by
  have key := jensen (Finset.Ioo 0 n) (ww n)
    (fun a => ((cP a (d - ((n - a : ℕ) : ℤ)) : ℝ) / cI a) * ((cA (n-a) (d + a) : ℝ) / cS (n-a)))
    (fun a _ => ww_nonneg n a) (ww_sum n hn) (fun a ha => by
      have := cI_pos a; have := cS_pos (n-a)
      have h1 : (0:ℝ) < cP a (d - ((n - a : ℕ) : ℤ)) := by exact_mod_cast (h a ha).1
      have h2 : (0:ℝ) < cA (n-a) (d + a) := by exact_mod_cast (h a ha).2
      positivity)
  have e : (cM n d : ℝ) / cI n = ∑ a ∈ Finset.Ioo 0 n, ww n a *
      (((cP a (d - ((n - a : ℕ) : ℤ)) : ℝ) / cI a) * ((cA (n-a) (d + a) : ℝ) / cS (n-a))) := by
    rw [cM_rec n hn d]; push_cast; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 : (cI a : ℝ) ≠ 0 := by exact_mod_cast (cI_pos a).ne'
    have h2 : (cS (n-a) : ℝ) ≠ 0 := by exact_mod_cast (cS_pos (n-a)).ne'
    have h3 : (cI n : ℝ) ≠ 0 := by exact_mod_cast (cI_pos n).ne'
    unfold ww; field_simp
  unfold lM
  rw [e]
  refine key.trans (le_of_eq (Finset.sum_congr rfl fun a ha => ?_))
  have h1 : (0:ℝ) < cP a (d - ((n - a : ℕ) : ℤ)) := by exact_mod_cast (h a ha).1
  have h2 : (0:ℝ) < cA (n-a) (d + a) := by exact_mod_cast (h a ha).2
  have h3 : (0:ℝ) < cI a := by exact_mod_cast cI_pos a
  have h4 : (0:ℝ) < cS (n-a) := by exact_mod_cast cS_pos (n-a)
  rw [Real.log_mul (by positivity) (by positivity)]
  unfold lP lA; ring

theorem lA_le (n : ℕ) (hn : 2 ≤ n) (d : ℤ) (h1 : 0 < cM n d) (h2 : 0 < cP n d) :
    lA n d ≤ (lM n d + lP n d) / 2 := by
  have a1 : (0:ℝ) < cM n d := by exact_mod_cast h1
  have a2 : (0:ℝ) < cP n d := by exact_mod_cast h2
  have a3 : (0:ℝ) < cI n := by exact_mod_cast cI_pos n
  have key := jensen (Finset.univ : Finset Bool) (fun _ => (1/2:ℝ))
    (fun b => if b then (cM n d : ℝ) / cI n else (cP n d : ℝ) / cI n) (fun _ _ => by norm_num) (by simp)
    (fun b _ => by cases b <;> simp <;> positivity)
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false] at key
  have e : (cA n d : ℝ) / cS n = 1/2 * ((cM n d : ℝ) / cI n) + 1/2 * ((cP n d : ℝ) / cI n) := by
    rw [cA_rec n hn, cS_two n hn]; push_cast; field_simp
  unfold lA lM lP; rw [e]; linarith

/-- it suffices to bound `lA n 0` by `ε log n + C` for every `ε` -/
theorem reduce (H : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∃ N : ℕ, ∀ n ≥ N, 0 < cA n 0 ∧ lA n 0 ≤ ε * Real.log n + C)
    (ε : ℝ) (hε : 0 < ε) :
    Filter.Tendsto (fun n : ℕ => (n : ℝ)^ε * proportion n) Filter.atTop Filter.atTop := by
  obtain ⟨C, N, h⟩ := H (ε/2) (by linarith)
  have h1 : Filter.Tendsto (fun n : ℕ => (n:ℝ)^(ε/2) * Real.exp (-C)) Filter.atTop Filter.atTop :=
    ((tendsto_rpow_atTop (by linarith : 0 < ε/2)).comp tendsto_natCast_atTop_atTop).atTop_mul_const (Real.exp_pos _)
  refine Filter.tendsto_atTop_mono' _ ?_ h1
  filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn
  obtain ⟨hp, hl⟩ := h n (le_trans (le_max_left _ _) hn)
  have hn0 : (0:ℝ) < n := by exact_mod_cast lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hn)
  have hq : (0:ℝ) < (cA n 0 : ℝ) / cS n := div_pos (by exact_mod_cast hp) (by exact_mod_cast cS_pos n)
  rw [proportion_eq]
  unfold lA at hl
  have h2 : (n:ℝ)^(-(ε/2)) * Real.exp (-C) ≤ (cA n 0 : ℝ) / cS n := by
    rw [← Real.exp_log hq, Real.rpow_def_of_pos hn0, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  calc (n:ℝ)^(ε/2) * Real.exp (-C) = (n:ℝ)^ε * ((n:ℝ)^(-(ε/2)) * Real.exp (-C)) := by
        rw [← mul_assoc, ← Real.rpow_add hn0]; ring_nf
    _ ≤ _ := by gcongr

/-! coefficientwise order on real power series -/
def NN (f : PowerSeries ℝ) : Prop := ∀ n, 0 ≤ PowerSeries.coeff n f
def LL (f g : PowerSeries ℝ) : Prop := ∀ n, PowerSeries.coeff n f ≤ PowerSeries.coeff n g
noncomputable def PS (f : PowerSeries ℝ) (l : ℕ) : ℝ := ∑ j ∈ Finset.range (l+1), PowerSeries.coeff j f

theorem NN.mul {f g : PowerSeries ℝ} (hf : NN f) (hg : NN g) : NN (f * g) := fun n => by
  rw [PowerSeries.coeff_mul]; exact Finset.sum_nonneg fun p _ => mul_nonneg (hf _) (hg _)
theorem NN.add {f g : PowerSeries ℝ} (hf : NN f) (hg : NN g) : NN (f + g) := fun n => by
  rw [map_add]; exact add_nonneg (hf n) (hg n)
theorem NN.one : NN 1 := fun n => by rw [PowerSeries.coeff_one]; split_ifs <;> norm_num
theorem NN.C {c : ℝ} (hc : 0 ≤ c) : NN (PowerSeries.C c) := fun n => by
  rw [PowerSeries.coeff_C]; split_ifs <;> simp [hc]
theorem NN.pow {f : PowerSeries ℝ} (hf : NN f) (k : ℕ) : NN (f ^ k) := by
  induction k with
  | zero => simpa using NN.one
  | succ k ih => rw [pow_succ]; exact ih.mul hf
theorem LL.refl (f : PowerSeries ℝ) : LL f f := fun _ => le_rfl
theorem LL.trans {f g h : PowerSeries ℝ} (a : LL f g) (b : LL g h) : LL f h := fun n => (a n).trans (b n)
theorem LL.mul_left {f g h : PowerSeries ℝ} (hh : NN h) (a : LL f g) : LL (h * f) (h * g) := fun n => by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (a _) (hh _)
theorem LL.of_sub {f g : PowerSeries ℝ} (h : PowerSeries ℝ) (hh : NN h) (e : g = f + h) : LL f g := fun n => by
  rw [e, map_add]; linarith [hh n]

theorem PS_nonneg {f : PowerSeries ℝ} (hf : NN f) (l : ℕ) : 0 ≤ PS f l := Finset.sum_nonneg fun j _ => hf j
theorem PS_mono {f g : PowerSeries ℝ} (h : LL f g) (l : ℕ) : PS f l ≤ PS g l := Finset.sum_le_sum fun j _ => h j
theorem coeff_le_PS {f : PowerSeries ℝ} (hf : NN f) (j l : ℕ) (h : j ≤ l) : PowerSeries.coeff j f ≤ PS f l :=
  Finset.single_le_sum (f := fun j => PowerSeries.coeff j f) (fun i _ => hf i) (Finset.mem_range.2 (by omega))

theorem PS_mul {f g : PowerSeries ℝ} (hf : NN f) (hg : NN g) (l : ℕ) : PS (f * g) l ≤ PS f l * PS g l := by
  unfold PS
  simp only [PowerSeries.coeff_mul]
  rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.sum_sigma']
  refine le_trans (le_of_eq (Finset.sum_image (s := (Finset.range (l+1)).sigma Finset.HasAntidiagonal.antidiagonal)
    (f := fun p : ℕ × ℕ => PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g) (g := fun x => x.2) ?_).symm) ?_
  rotate_left
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => mul_nonneg (hf _) (hg _))
    intro p hp
    simp only [Finset.mem_image, Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at hp
    obtain ⟨⟨n, q⟩, h, rfl⟩ := hp
    simp only [Finset.mem_product, Finset.mem_range]
    simp only at h
    omega
  · rintro ⟨n, p⟩ h ⟨m, q⟩ h' e
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at h h' e
    subst e
    obtain rfl : n = m := by omega
    rfl

theorem PS_pow_le {f : PowerSeries ℝ} (hf : NN f) (l : ℕ) (k : ℕ) : PS (f ^ k) l ≤ PS f l ^ k := by
  induction k with
  | zero =>
    unfold PS
    rw [pow_zero, pow_zero]
    simp only [PowerSeries.coeff_one]
    rw [Finset.sum_ite_eq' _ 0]; split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (PS_mul (hf.pow k) hf l).trans (mul_le_mul_of_nonneg_right ih (PS_nonneg hf l))

theorem PS_pow_anti {f : PowerSeries ℝ} (hf : NN f) (h1 : ∀ l, PS f l ≤ 1) (l : ℕ) {i j : ℕ} (h : i ≤ j) :
    PS (f ^ j) l ≤ PS (f ^ i) l := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  refine (PS_mul (hf.pow i) (hf.pow k) l).trans ?_
  have : PS (f ^ k) l ≤ 1 := (PS_pow_le hf l k).trans (pow_le_one₀ (PS_nonneg hf l) (h1 l))
  exact mul_le_of_le_one_right (PS_nonneg (hf.pow i) l) this

/-- coefficient of a product bounded by sup times mass -/
theorem coeff_mul_sup {f g : PowerSeries ℝ} (hg : NN g) (l : ℕ) (H M : ℝ) (hH : 0 ≤ H)
    (h1 : ∀ j ≤ l, PowerSeries.coeff j f ≤ H) (h2 : PS g l ≤ M) : PowerSeries.coeff l (f * g) ≤ H * M := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine le_trans (Finset.sum_le_sum (g := fun i => H * PowerSeries.coeff (l - i) g) fun i hi =>
    mul_le_mul_of_nonneg_right (h1 i (by simp at hi; omega)) (hg _)) ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) h2) hH
  unfold PS
  exact Finset.sum_range_reflect (fun j => PowerSeries.coeff j g) (l+1)

theorem coeff_sq_half {u : PowerSeries ℝ} (hu : NN u) (l : ℕ) (H : ℝ)
    (h : ∀ j, l ≤ 2 * j → j ≤ l → PowerSeries.coeff j u ≤ H) : PowerSeries.coeff l (u * u) ≤ 2 * H * PS u l := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hr : ∑ i ∈ Finset.range (l+1), PowerSeries.coeff (l - i) u = PS u l :=
    Finset.sum_range_reflect (fun j => PowerSeries.coeff j u) (l+1)
  have hH : 0 ≤ H := (hu l).trans (h l (by omega) le_rfl)
  calc _ ≤ ∑ i ∈ Finset.range (l+1), (H * PowerSeries.coeff (l-i) u + H * PowerSeries.coeff i u) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Finset.mem_range] at hi
        rcases le_total l (2*i) with h' | h'
        · have := mul_le_mul_of_nonneg_right (h i h' (by omega)) (hu (l-i))
          have := mul_nonneg hH (hu i)
          simp only; linarith
        · have := mul_le_mul_of_nonneg_left (h (l-i) (by omega) (by omega)) (hu i)
          have := mul_nonneg hH (hu (l-i))
          simp only; linarith
    _ = 2 * H * PS u l := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hr]; unfold PS; ring

theorem renewal_exists (f : PowerSeries ℝ) (hf : NN f) (h0 : PowerSeries.constantCoeff f = 0) :
    ∃ U, NN U ∧ (1 - f) * U = 1 := by
  refine ⟨PowerSeries.invOfUnit (1 - f) 1, ?_, PowerSeries.mul_invOfUnit _ _ (by simp [h0])⟩
  have e := PowerSeries.mul_invOfUnit (1 - f) 1 (by simp [h0])
  set U := PowerSeries.invOfUnit (1 - f) 1
  have e' : U = 1 + f * U := by linear_combination e
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [e', map_add]
    refine add_nonneg (NN.one n) ?_
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_nonneg fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rcases Nat.eq_zero_or_pos p.1 with h | h
    · rw [h, PowerSeries.coeff_zero_eq_constantCoeff, h0, zero_mul]
    · exact mul_nonneg (hf _) (ih _ (by omega))

theorem renewal_pow {f U : PowerSeries ℝ} (hf : NN f) (hU : NN U) (e : (1 - f) * U = 1) (k : ℕ) :
    LL (f ^ k * U) U ∧ LL (∑ t ∈ Finset.range k, f ^ t) U := by
  have h : U = ∑ t ∈ Finset.range k, f ^ t + f ^ k * U := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ]
      linear_combination ih + f ^ k * e
  have hs : NN (∑ t ∈ Finset.range k, f ^ t) := fun n => by
    rw [map_sum]; exact Finset.sum_nonneg fun t _ => hf.pow t n
  exact ⟨LL.of_sub _ hs (by rw [add_comm]; exact h), LL.of_sub _ ((hf.pow k).mul hU) h⟩

theorem sum_inv_sqrt (l : ℕ) : ∑ j ∈ Finset.range (l+1), 1 / Real.sqrt ((j:ℝ)+1) ≤ 2 * Real.sqrt ((l:ℝ)+1) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have h1 : 0 < Real.sqrt ((l:ℝ)+1) := Real.sqrt_pos.2 (by positivity)
    have h2 : 0 < Real.sqrt ((l:ℝ)+1+1) := Real.sqrt_pos.2 (by positivity)
    have s1 := Real.sq_sqrt (show (0:ℝ) ≤ (l:ℝ)+1 by positivity)
    have s2 := Real.sq_sqrt (show (0:ℝ) ≤ (l:ℝ)+1+1 by positivity)
    have : 1 / Real.sqrt ((l:ℝ)+1+1) ≤ 2 * Real.sqrt ((l:ℝ)+1+1) - 2 * Real.sqrt ((l:ℝ)+1) := by
      rw [div_le_iff₀ h2]
      nlinarith [sq_nonneg (Real.sqrt ((l:ℝ)+1+1) - Real.sqrt ((l:ℝ)+1))]
    linarith

/-- abstract local bound: `sup f^k ≤ C/k^2` -/
theorem local_bound {f U : PowerSeries ℝ} (hf : NN f) (hU : NN U) (e : (1 - f) * U = 1)
    (h1 : ∀ l, PS f l ≤ 1) (A : ℝ) (hA : 0 < A)
    (hUb : ∀ l : ℕ, PowerSeries.coeff l U ≤ A * (1 / Real.sqrt ((l:ℝ)+1)))
    (hb : ∀ k l : ℕ, 1 ≤ l → PowerSeries.coeff l (f ^ k) * ((l:ℝ) * Real.sqrt l) ≤ A * k)
    (h0 : ∀ k : ℕ, 1 ≤ k → PowerSeries.coeff 0 (f ^ k) = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ k l : ℕ, 1 ≤ k → PowerSeries.coeff l (f ^ k) * (k:ℝ)^2 ≤ C := by
  have hP : ∀ k l : ℕ, (k:ℝ) * PS (f ^ k) l ≤ 2 * A * Real.sqrt ((l:ℝ)+1) := by
    intro k l
    have a1 : (k:ℝ) * PS (f^k) l ≤ ∑ t ∈ Finset.range k, PS (f ^ t) l := by
      have := Finset.card_nsmul_le_sum (Finset.range k) (fun t => PS (f^t) l) (PS (f^k) l)
        (fun t ht => PS_pow_anti hf h1 l (Finset.mem_range.1 ht).le)
      simpa using this
    have a2 : ∑ t ∈ Finset.range k, PS (f ^ t) l = PS (∑ t ∈ Finset.range k, f ^ t) l := by
      unfold PS; rw [Finset.sum_comm]; simp only [map_sum]
    have a3 := PS_mono (renewal_pow hf hU e k).2 l
    have a4 : PS U l ≤ A * (2 * Real.sqrt ((l:ℝ)+1)) := by
      unfold PS
      refine (Finset.sum_le_sum fun j _ => hUb j).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_inv_sqrt l) hA.le
    linarith
  have hsup1 : ∀ k l : ℕ, PowerSeries.coeff l (f^k) ≤ 1 := fun k l =>
    (coeff_le_PS (hf.pow k) l l le_rfl).trans ((PS_pow_le hf l k).trans (pow_le_one₀ (PS_nonneg hf l) (h1 l)))
  -- four blocks
  have h4 : ∀ k l : ℕ, 1 ≤ k → PowerSeries.coeff l (f ^ (4*k)) * (k:ℝ)^2 ≤ 2048 * A^4 := by
    intro k l hk
    have hk' : (0:ℝ) < k := by exact_mod_cast hk
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · rw [h0 _ (by omega)]; simp; positivity
    have hl' : (0:ℝ) < l := by exact_mod_cast hl
    set h := f ^ k with hh
    have hn : NN h := hf.pow k
    set s := Real.sqrt l with hs
    have hs0 : 0 < s := Real.sqrt_pos.2 hl'
    have hs2 : s ^ 2 = l := Real.sq_sqrt hl'.le
    have hH : ∀ j, l ≤ 4 * j → PowerSeries.coeff j h ≤ 8 * A * k / s^3 := by
      intro j hj
      have hj' : (l:ℝ) ≤ 4 * j := by exact_mod_cast hj
      have hj0 : (0:ℝ) < j := by linarith
      have hr : s ≤ 2 * Real.sqrt j := by
        rw [hs, Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hj0.le]; linarith
      have hq := hb k j (by omega)
      have h3 : s^3 / 8 ≤ (j:ℝ) * Real.sqrt j := by
        have e1 : (j:ℝ) * Real.sqrt j = Real.sqrt j ^ 3 := by
          rw [pow_succ, Real.sq_sqrt hj0.le]
        rw [e1]
        have := pow_le_pow_left₀ hs0.le hr 3
        rw [mul_pow] at this; linarith
      rw [le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left h3 (hn j)
      rw [← hh] at hq
      linarith
    have hP' : PS h l ≤ 4 * A * s / k := by
      rw [le_div_iff₀ hk']
      have h2 := hP k l
      have : Real.sqrt ((l:ℝ)+1) ≤ 2 * s := by
        rw [Real.sqrt_le_left (by positivity), mul_pow, hs2]
        have : (1:ℝ) ≤ l := by exact_mod_cast hl
        linarith
      have := mul_le_mul_of_nonneg_left this (show 0 ≤ 2 * A by positivity)
      rw [← hh] at h2
      linarith
    have hp0 := PS_nonneg hn l
    have hw : ∀ j, l ≤ 2 * j → j ≤ l → PowerSeries.coeff j (h * h) ≤ 2 * (8 * A * k / s^3) * PS h l := by
      intro j hj hjl
      refine (coeff_sq_half hn j _ (fun i hi _ => hH i (by omega))).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega)) (fun i _ _ => hn i)
    have hfin := coeff_sq_half (hn.mul hn) l _ hw
    have e4 : f ^ (4*k) = (h*h)*(h*h) := by rw [hh]; ring
    rw [e4]
    have hm := PS_mul hn hn l
    have b1 : PowerSeries.coeff l ((h*h)*(h*h)) ≤ 2 * (2 * (8 * A * k / s^3) * PS h l) * (PS h l * PS h l) :=
      hfin.trans (mul_le_mul_of_nonneg_left hm (by positivity))
    have b2 : 2 * (2 * (8 * A * k / s^3) * PS h l) * (PS h l * PS h l) = 32 * A * k / s^3 * PS h l ^ 3 := by ring
    have b3 : PS h l ^ 3 ≤ (4 * A * s / k)^3 := pow_le_pow_left₀ hp0 hP' 3
    have b4 : 32 * A * k / s^3 * (4 * A * s / k)^3 * (k:ℝ)^2 = 2048 * A^4 := by field_simp; ring
    have b5 := mul_le_mul_of_nonneg_left b3 (show 0 ≤ 32 * A * k / s^3 by positivity)
    have b6 := mul_le_mul_of_nonneg_right ((b1.trans (le_of_eq b2)).trans b5) (show (0:ℝ) ≤ (k:ℝ)^2 by positivity)
    rw [b4] at b6
    exact b6
  refine ⟨16 + 64 * (2048 * A^4), by positivity, fun k l hk => ?_⟩
  have hc0 := hf.pow k l
  rcases Nat.lt_or_ge k 4 with h | h
  · have h2 : (k:ℝ) ≤ 4 := by exact_mod_cast h.le
    have h3 : (k:ℝ)^2 ≤ 16 := by nlinarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    have := mul_le_mul (hsup1 k l) h3 (by positivity) zero_le_one
    have : 0 < A^4 := by positivity
    linarith
  · obtain ⟨m, hm⟩ : ∃ m, m = k / 4 := ⟨_, rfl⟩
    have hm1 : 1 ≤ m := by omega
    have hm0 : (0:ℝ) < m := by exact_mod_cast hm1
    have hm2 : (k:ℝ) ≤ 8 * m := by exact_mod_cast (show k ≤ 8 * m by omega)
    have hc : PowerSeries.coeff l (f ^ k) ≤ (2048 * A^4 / (m:ℝ)^2) * 1 := by
      rw [show f ^ k = f ^ (4*m) * f ^ (k - 4*m) by rw [← pow_add]; congr 1; omega]
      refine coeff_mul_sup (hf.pow _) l _ _ (by positivity) (fun j _ => ?_) ?_
      · rw [le_div_iff₀ (by positivity)]; exact h4 m j hm1
      · exact (PS_pow_le hf l _).trans (pow_le_one₀ (PS_nonneg hf l) (h1 l))
    have h3 : (k:ℝ)^2 ≤ 64 * (m:ℝ)^2 := by nlinarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    have h5 := mul_le_mul hc h3 (by positivity) (by positivity)
    have h6 : (2048 * A^4 / (m:ℝ)^2) * 1 * (64 * (m:ℝ)^2) = 64 * (2048 * A^4) := by field_simp
    linarith

noncomputable def gg : PowerSeries ℝ := PowerSeries.rescale rh FF
theorem gg_coeff (n : ℕ) : PowerSeries.coeff n gg = ss n := by
  unfold gg ss FF; rw [PowerSeries.coeff_rescale, PowerSeries.coeff_mk, mul_comm]
theorem gg_quad : gg ^ 2 = 3 * gg - 2 - PowerSeries.C rh * PowerSeries.X * gg := by
  have h := congrArg (PowerSeries.rescale rh) FF_quad
  simp only [map_pow, map_sub, map_mul, map_ofNat, PowerSeries.rescale_X] at h
  exact h
theorem gg_nn : NN gg := fun n => by rw [gg_coeff]; exact (ss_pos n).le
theorem gg_cc : PowerSeries.constantCoeff gg = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, gg_coeff]; simp [ss, cS_zero]

noncomputable def QQ : PowerSeries ℝ := gg - 1
theorem QQ_coeff (n : ℕ) (hn : 1 ≤ n) : PowerSeries.coeff n QQ = ss n := by
  unfold QQ; rw [map_sub, gg_coeff, PowerSeries.coeff_one, if_neg (by omega), sub_zero]
theorem QQ_cc : PowerSeries.constantCoeff QQ = 0 := by unfold QQ; simp [gg_cc]
theorem QQ_nn : NN QQ := fun n => by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, QQ_cc]
  · rw [QQ_coeff n h]; exact (ss_pos n).le

noncomputable def bb : PowerSeries ℝ := gg ^ 2 - 1
theorem bb_eq : bb = QQ * QQ + 2 * QQ := by unfold bb QQ; ring
theorem two_nn : NN (2 : PowerSeries ℝ) := by
  have : (2 : PowerSeries ℝ) = PowerSeries.C 2 := (map_ofNat PowerSeries.C 2).symm
  rw [this]; exact NN.C (by norm_num)
theorem bb_nn : NN bb := by rw [bb_eq]; exact (QQ_nn.mul QQ_nn).add (two_nn.mul QQ_nn)
theorem bb_cc : PowerSeries.constantCoeff bb = 0 := by unfold bb; simp [gg_cc]

theorem dgg : (2 - gg^2) * PowerSeries.derivative ℝ gg = PowerSeries.C rh * gg ^ 2 := by
  have h := congrArg (PowerSeries.derivative ℝ) gg_quad
  have h3 : (PowerSeries.derivative ℝ) (3 * gg) = 3 * PowerSeries.derivative ℝ gg := by
    have : (3 : PowerSeries ℝ) = ((3 : ℕ) : PowerSeries ℝ) := by norm_num
    rw [this, Derivation.leibniz, Derivation.map_natCast]; simp
  have h2 : (PowerSeries.derivative ℝ) (2 : PowerSeries ℝ) = 0 := by
    have : (2 : PowerSeries ℝ) = ((2 : ℕ) : PowerSeries ℝ) := by norm_num
    rw [this, Derivation.map_natCast]
  have h4 : (PowerSeries.derivative ℝ) (PowerSeries.C rh * PowerSeries.X) = PowerSeries.C rh := by
    rw [Derivation.leibniz, PowerSeries.derivative_X, PowerSeries.derivative_C]; simp
  rw [pow_two, map_sub, map_sub, h3, h2, Derivation.leibniz, Derivation.leibniz, h4] at h
  simp only [smul_eq_mul] at h
  linear_combination (-gg) * h + PowerSeries.derivative ℝ gg * gg_quad

noncomputable def rr : ℝ := Real.sqrt 2 - 1
theorem rr_sq : rr ^ 2 = rh := by
  have := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num); unfold rr rh; nlinarith
theorem rr_pos : 0 < rr := by
  have : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  unfold rr; linarith
theorem rr_eq : rr ^ 2 + 2 * rr = 1 := by
  have := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num); unfold rr; nlinarith

theorem PS_add (f g : PowerSeries ℝ) (l : ℕ) : PS (f + g) l = PS f l + PS g l := by
  unfold PS; rw [← Finset.sum_add_distrib]; simp only [map_add]
theorem PS_C_mul (c : ℝ) (f : PowerSeries ℝ) (l : ℕ) : PS (PowerSeries.C c * f) l = c * PS f l := by
  unfold PS; rw [Finset.mul_sum]; simp only [PowerSeries.coeff_C_mul]
theorem PS_X_mul (f : PowerSeries ℝ) (l : ℕ) : PS (PowerSeries.X * f) (l+1) = PS f l := by
  unfold PS; rw [Finset.sum_range_succ']; simp [PowerSeries.coeff_succ_X_mul]

theorem QQ_mass (l : ℕ) : PS QQ l ≤ rr := by
  have hq : QQ = QQ * QQ + PowerSeries.C rh * (PowerSeries.X * (1 + QQ)) := by
    unfold QQ; linear_combination -gg_quad
  obtain ⟨T, hT⟩ : ∃ T, QQ = PowerSeries.X * T := (PowerSeries.X_dvd_iff.2 QQ_cc)
  have hTn : NN T := fun n => by
    have := QQ_nn (n+1); rwa [hT, PowerSeries.coeff_succ_X_mul] at this
  have hr := rr_pos; have he := rr_eq; have hs := rr_sq
  have h0 : PS QQ 0 = 0 := by
    unfold PS; simp [QQ_cc]
  have h1 : ∀ m, PS (1 + QQ) m = 1 + PS QQ m := by
    intro m; rw [PS_add]; congr 1
    unfold PS; simp only [PowerSeries.coeff_one]; rw [Finset.sum_ite_eq' _ 0]; simp
  induction l with
  | zero => rw [h0]; exact hr.le
  | succ l ih =>
    rw [hq, PS_add, PS_C_mul, PS_X_mul, h1]
    have h2 : PS (QQ * QQ) (l+1) ≤ PS QQ l ^ 2 := by
      rw [show QQ * QQ = PowerSeries.X * (PowerSeries.X * (T * T)) by rw [hT]; ring, PS_X_mul]
      rcases l with _ | l
      · unfold PS; simp; positivity
      · rw [PS_X_mul, hT, PS_X_mul, pow_two]; exact PS_mul hTn hTn l
    have h3 := pow_le_pow_left₀ (PS_nonneg QQ_nn l) ih 2
    have h4 := mul_le_mul_of_nonneg_left ih rh_pos.le
    rw [← hs] at h4 ⊢
    nlinarith

theorem bb_mass (l : ℕ) : PS bb l ≤ 1 := by
  have h2 : (2 : PowerSeries ℝ) = PowerSeries.C 2 := (map_ofNat PowerSeries.C 2).symm
  rw [bb_eq, PS_add, h2, PS_C_mul]
  have h := QQ_mass l
  have := PS_mul QQ_nn QQ_nn l
  have h0 := PS_nonneg QQ_nn l
  have := rr_eq
  nlinarith [mul_le_mul h h h0 rr_pos.le]

noncomputable def qq : PowerSeries ℝ := PowerSeries.C rr⁻¹ * QQ
theorem qq_nn : NN qq := (NN.C (inv_pos.2 rr_pos).le).mul QQ_nn
theorem qq_mass (l : ℕ) : PS qq l ≤ 1 := by
  unfold qq; rw [PS_C_mul, inv_mul_le_iff₀ rr_pos, mul_one]; exact QQ_mass l
theorem qq_cc : PowerSeries.constantCoeff qq = 0 := by unfold qq; simp [QQ_cc]

theorem ss_le : ∃ A : ℝ, 0 < A ∧ ∀ l : ℕ, 1 ≤ l → ss l * ((l:ℝ) * Real.sqrt l) ≤ A := by
  obtain ⟨c, C, hc, hC, h⟩ := ss_asymp
  refine ⟨Real.sqrt C, Real.sqrt_pos.2 hC, fun l hl => ?_⟩
  apply Real.le_sqrt_of_sq_le
  have hs := Real.sq_sqrt (Nat.cast_nonneg l : (0:ℝ) ≤ l)
  calc (ss l * ((l:ℝ) * Real.sqrt l))^2 = ss l ^ 2 * ((l:ℝ)^2 * Real.sqrt l ^ 2) := by ring
    _ = ss l ^ 2 * (l:ℝ)^3 := by rw [hs]; ring
    _ ≤ C := (h l hl).2

/-- common package: derivative domination gives the big-jump bound -/
theorem big_jump {f : PowerSeries ℝ} (K : ℝ)
    (hd : ∀ k : ℕ, LL (f ^ k * PowerSeries.derivative ℝ f) (PowerSeries.C K * PowerSeries.derivative ℝ gg)) :
    ∀ k l : ℕ, 1 ≤ l → PowerSeries.coeff l (f ^ k) ≤ K * k * ss l := by
  intro k l hl
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
  rcases k with _ | k
  · rw [pow_zero, PowerSeries.coeff_one, if_neg (by omega)]; simp
  have h1 := hd k m
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_derivative, gg_coeff] at h1
  have h2 : PowerSeries.derivative ℝ (f ^ (k+1)) = PowerSeries.C ((k:ℝ)+1) * (f ^ k * PowerSeries.derivative ℝ f) := by
    rw [Derivation.leibniz_pow, Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul]
    simp
  have h3 := congrArg (PowerSeries.coeff m) h2
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul] at h3
  have h4 : PowerSeries.coeff (m+1) (f ^ (k+1)) * ((m:ℝ)+1) ≤ (K * ((k:ℝ)+1) * ss (m+1)) * ((m:ℝ)+1) := by
    rw [h3]
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (k:ℝ)+1 by positivity)
    linarith
  push_cast
  exact le_of_mul_le_mul_right h4 (by positivity)

theorem pow_cc {f : PowerSeries ℝ} (h : PowerSeries.constantCoeff f = 0) (k : ℕ) (hk : 1 ≤ k) :
    PowerSeries.coeff 0 (f ^ k) = 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, h, zero_pow (by omega)]

theorem walk_bounds : ∃ C : ℝ, 0 < C ∧
    (∀ k l : ℕ, 1 ≤ l → PowerSeries.coeff l (bb ^ k) ≤ C * k * ss l) ∧
    (∀ k l : ℕ, 1 ≤ l → PowerSeries.coeff l (qq ^ k) ≤ C * k * ss l) ∧
    (∀ k l : ℕ, 1 ≤ k → PowerSeries.coeff l (bb ^ k) * (k:ℝ)^2 ≤ C) ∧
    (∀ k l : ℕ, 1 ≤ k → PowerSeries.coeff l (qq ^ k) * (k:ℝ)^2 ≤ C) := by
  obtain ⟨U, hU, e⟩ := renewal_exists bb bb_nn bb_cc
  have hrp := rr_pos; have hhp := rh_pos
  have hr1 : rr < 1 := by have := rr_eq; nlinarith
  have c2 : PowerSeries.C (2:ℝ) = 2 := map_ofNat PowerSeries.C 2
  have dg : PowerSeries.derivative ℝ gg = PowerSeries.C rh * (2 * U - 1) := by
    have h := dgg
    have h1 : (1 - bb) * PowerSeries.derivative ℝ gg = PowerSeries.C rh * (1 + bb) := by
      unfold bb; linear_combination h
    linear_combination U * h1 - PowerSeries.derivative ℝ gg * e - PowerSeries.C rh * e
  have hg1 : NN (gg ^ 2) := gg_nn.pow 2
  have g2U : gg ^ 2 * U = 2 * U - 1 := by unfold bb at e; linear_combination -e
  -- renewal for q
  obtain ⟨W, hW, eW⟩ := renewal_exists qq qq_nn qq_cc
  have hWU : W = (1 + PowerSeries.C rr * QQ) * U := by
    have k1 : (1 - qq) * (1 + PowerSeries.C rr * QQ) = 1 - bb := by
      rw [bb_eq]; unfold qq
      have i1 : PowerSeries.C rr⁻¹ * PowerSeries.C rr = (1 : PowerSeries ℝ) := by
        rw [← map_mul, inv_mul_cancel₀ hrp.ne', map_one]
      have i2 : PowerSeries.C rr⁻¹ = PowerSeries.C rr + 2 := by
        rw [← c2, ← map_add]; congr 1
        exact inv_eq_of_mul_eq_one_right (by have := rr_eq; nlinarith)
      linear_combination (- QQ * QQ) * i1 - QQ * i2
    linear_combination ((1 + PowerSeries.C rr * QQ) * U) * eW - W * e - W * U * k1
  have hrQ : NN (PowerSeries.C rr * QQ) := (NN.C hrp.le).mul QQ_nn
  have hUW : LL U W := LL.of_sub (PowerSeries.C rr * QQ * U) (hrQ.mul hU) (by rw [hWU]; ring)
  have hWg : LL W (gg ^ 2 * U) := by
    refine LL.of_sub ((PowerSeries.C (1 - rr) * QQ + gg * QQ) * U)
      ((((NN.C (by linarith)).mul QQ_nn).add (gg_nn.mul QQ_nn)).mul hU) ?_
    rw [hWU, map_sub, map_one]; unfold QQ; ring
  -- upper bounds on renewal sequences
  obtain ⟨A, hA, hs⟩ := ss_le
  have hUc : ∀ l : ℕ, PowerSeries.coeff l (gg^2 * U) ≤ (A / rh * 1) * (1 / Real.sqrt ((l:ℝ)+1)) := by
    intro l
    have h1 := congrArg (PowerSeries.coeff l) dg
    rw [← g2U, PowerSeries.coeff_C_mul, PowerSeries.coeff_derivative, gg_coeff] at h1
    have h2 := hs (l+1) (by omega)
    push_cast at h2
    have h3 : 0 < Real.sqrt ((l:ℝ)+1) := Real.sqrt_pos.2 (by positivity)
    rw [mul_one, div_mul_div_comm, mul_one, le_div_iff₀ (by positivity)]
    calc _ = (rh * PowerSeries.coeff l (gg^2 * U)) * Real.sqrt ((l:ℝ)+1) := by ring
      _ = _ := by rw [← h1]
      _ ≤ A := by linarith
  have hUg : LL U (gg^2*U) := hUW.trans hWg
  -- derivative domination for b
  have hdb : ∀ k : ℕ, LL (bb ^ k * PowerSeries.derivative ℝ bb) (PowerSeries.C 4 * PowerSeries.derivative ℝ gg) := by
    intro k
    have h1 : PowerSeries.derivative ℝ bb = 2 * gg * PowerSeries.derivative ℝ gg := by
      unfold bb
      rw [map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero]; simp; ring
    have h2 : LL (bb ^ k * PowerSeries.derivative ℝ bb) (PowerSeries.C (4 * rh) * gg * (bb ^ k * U)) := by
      refine LL.of_sub (PowerSeries.C (2*rh) * gg * bb ^ k)
        (((NN.C (by positivity)).mul gg_nn).mul (bb_nn.pow k)) ?_
      rw [h1, dg, map_mul, map_mul, c2, show PowerSeries.C (4:ℝ) = 4 from map_ofNat PowerSeries.C 4]; ring
    have h3 := LL.mul_left ((NN.C (show 0 ≤ 4 * rh by positivity)).mul gg_nn) (renewal_pow bb_nn hU e k).1
    refine (h2.trans h3).trans ?_
    refine LL.of_sub (PowerSeries.C (4*rh) * (gg * QQ * U)) ((NN.C (by positivity)).mul ((gg_nn.mul QQ_nn).mul hU)) ?_
    rw [dg, ← g2U, map_mul]; unfold QQ; ring
  have hdq : ∀ k : ℕ, LL (qq ^ k * PowerSeries.derivative ℝ qq) (PowerSeries.C (2 * rr⁻¹) * PowerSeries.derivative ℝ gg) := by
    intro k
    have h1 : PowerSeries.derivative ℝ qq = PowerSeries.C rr⁻¹ * PowerSeries.derivative ℝ gg := by
      unfold qq QQ
      rw [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, PowerSeries.derivative_C]; simp
    have hi : 0 ≤ rr⁻¹ := (inv_pos.2 hrp).le
    have h2 : LL (qq ^ k * PowerSeries.derivative ℝ qq) (PowerSeries.C (2 * rr⁻¹ * rh) * (qq ^ k * U)) := by
      refine LL.of_sub (PowerSeries.C (rr⁻¹*rh) * qq ^ k) ((NN.C (by positivity)).mul (qq_nn.pow k)) ?_
      rw [h1, dg, map_mul, map_mul, map_mul, c2]; ring
    have h3 : LL (qq ^ k * U) (gg^2*U) :=
      ((LL.mul_left (qq_nn.pow k) hUW).trans (renewal_pow qq_nn hW eW k).1).trans hWg
    refine (h2.trans (LL.mul_left (NN.C (by positivity)) h3)).trans (fun n => le_of_eq ?_)
    rw [dg, g2U, map_mul (PowerSeries.C (R := ℝ)) _ rh, mul_assoc]
  have jb := big_jump 4 hdb
  have jq := big_jump (2 * rr⁻¹) hdq
  have hi : 0 < rr⁻¹ := inv_pos.2 hrp
  set B : ℝ := A / rh * 1 + (4 + 2 * rr⁻¹) * A with hB
  have hBp : 0 < B := by positivity
  have hAB : A / rh * 1 ≤ B := by rw [hB]; have : 0 < (4 + 2 * rr⁻¹) * A := by positivity
                                  linarith
  have conv : ∀ (K x : ℝ) (k l : ℕ), 0 ≤ K → K ≤ 4 + 2 * rr⁻¹ → 1 ≤ l → x ≤ K * k * ss l →
      x * ((l:ℝ) * Real.sqrt l) ≤ B * k := by
    intro K x k l hK0 hK hl hx
    have h1 := mul_le_mul_of_nonneg_right hx (show 0 ≤ (l:ℝ) * Real.sqrt l by positivity)
    have h2 := mul_le_mul_of_nonneg_left (hs l hl) (show 0 ≤ K * k by positivity)
    have h3 : K * A ≤ B := by
      have := mul_le_mul_of_nonneg_right hK hA.le
      have : 0 < A / rh * 1 := by positivity
      rw [hB]; linarith
    have h4 := mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    calc _ ≤ _ := h1
      _ = K * k * (ss l * ((l:ℝ) * Real.sqrt l)) := by ring
      _ ≤ _ := h2
      _ = K * A * k := by ring
      _ ≤ _ := h4
  obtain ⟨C1, hC1, k1⟩ := local_bound bb_nn hU e bb_mass B hBp
    (fun l => (hUg l).trans ((hUc l).trans (by gcongr)))
    (fun k l hl => conv 4 _ k l (by norm_num) (by linarith) hl (jb k l hl)) (fun k hk => pow_cc bb_cc k hk)
  obtain ⟨C2, hC2, k2⟩ := local_bound qq_nn hW eW qq_mass B hBp
    (fun l => (hWg l).trans ((hUc l).trans (by gcongr)))
    (fun k l hl => conv (2 * rr⁻¹) _ k l (by positivity) (by linarith) hl (jq k l hl)) (fun k hk => pow_cc qq_cc k hk)
  refine ⟨4 + 2 * rr⁻¹ + C1 + C2, by positivity, ?_, ?_, ?_, ?_⟩
  · intro k l hl
    have := ss_pos l
    refine (jb k l hl).trans ?_
    gcongr; linarith
  · intro k l hl
    have := ss_pos l
    refine (jq k l hl).trans ?_
    gcongr; linarith
  · intro k l hk; linarith [k1 k l hk]
  · intro k l hk; linarith [k2 k l hk]

/-- coefficient at size `L`, displacement `e` of `f(xT) g(x/T) h(x)` -/
noncomputable def T3 (f g h : PowerSeries ℝ) (L : ℕ) (e : ℤ) : ℝ :=
  ∑ i ∈ Finset.range (L+1), ∑ j ∈ Finset.range (L+1),
    if ((i:ℤ) - j = e ∧ i + j ≤ L) then
      PowerSeries.coeff i f * PowerSeries.coeff j g * PowerSeries.coeff (L - i - j) h else 0

/-- one-dimensional injective resummation: each row has at most one nonzero entry -/
theorem sum_inj_le {f : PowerSeries ℝ} (hf : NN f) (S : Finset ℕ) (L : ℕ) (P : ℕ → Prop) [DecidablePred P] (φ : ℕ → ℕ)
    (hφ : ∀ j ∈ S, P j → φ j ≤ L) (hinj : ∀ j ∈ S, ∀ j' ∈ S, P j → P j' → φ j = φ j' → j = j') :
    ∑ j ∈ S, (if P j then PowerSeries.coeff (φ j) f else 0) ≤ PS f L := by
  rw [← Finset.sum_filter]
  rw [← Finset.sum_image (f := fun n => PowerSeries.coeff n f) (g := φ) (by
    intro x hx y hy h
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hx hy
    exact hinj x hx.1 y hy.1 hx.2 hy.2 h)]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => hf x)
  intro x hx
  simp only [Finset.mem_image, Finset.mem_filter] at hx
  obtain ⟨j, ⟨h1, h2⟩, rfl⟩ := hx
  exact Finset.mem_range.2 (by have := hφ j h1 h2; omega)

theorem T3_nonneg {f g h : PowerSeries ℝ} (hf : NN f) (hg : NN g) (hh : NN h) (L : ℕ) (e : ℤ) : 0 ≤ T3 f g h L e := by
  unfold T3
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · exact mul_nonneg (mul_nonneg (hf _) (hg _)) (hh _)
  · exact le_rfl

/-- the big-jump bound: `F1,G1,H1` bound the coefficients at indices `≥ L/3`;
  `m*` are masses; `pfg` bounds `Σ_{i-j=e} f_i g_j`; `Hs` bounds all of `h`. -/
theorem T3_big {f g h : PowerSeries ℝ} (hf : NN f) (hg : NN g) (hh : NN h) (L : ℕ) (e : ℤ)
    (F1 G1 H1 Hs mf mg D : ℝ) (hF0 : 0 ≤ F1) (hG0 : 0 ≤ G1) (hH0 : 0 ≤ H1) (hHs0 : 0 ≤ Hs)
    (hF : ∀ i, L ≤ 3 * i → PowerSeries.coeff i f ≤ F1) (hG : ∀ i, L ≤ 3 * i → PowerSeries.coeff i g ≤ G1)
    (hH : ∀ i, L ≤ 3 * i → PowerSeries.coeff i h ≤ H1) (hs : ∀ i, PowerSeries.coeff i h ≤ Hs)
    (hmf : PS f L ≤ mf) (hmg : PS g L ≤ mg)
    (hD : ∑ i ∈ Finset.range (L+1), ∑ j ∈ Finset.range (L+1),
      (if ((i:ℤ) - j = e) then PowerSeries.coeff i f * PowerSeries.coeff j g else 0) ≤ D) :
    T3 f g h L e ≤ F1 * Hs * mg + G1 * Hs * mf + H1 * D := by
  have key : T3 f g h L e ≤ ∑ i ∈ Finset.range (L+1), ∑ j ∈ Finset.range (L+1),
      ((if (i:ℤ) - j = e then F1 * Hs * PowerSeries.coeff j g else 0) +
       (if (i:ℤ) - j = e then G1 * Hs * PowerSeries.coeff i f else 0) +
       H1 * (if ((i:ℤ) - j = e) then PowerSeries.coeff i f * PowerSeries.coeff j g else 0)) := by
    unfold T3
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have fi := hf i; have gj := hg j; have hl := hh (L - i - j)
    by_cases he : (i:ℤ) - j = e
    · simp only [he, true_and, if_true]
      have t1 : 0 ≤ F1 * Hs * PowerSeries.coeff j g := by positivity
      have t2 : 0 ≤ G1 * Hs * PowerSeries.coeff i f := by positivity
      have t3 : 0 ≤ H1 * (PowerSeries.coeff i f * PowerSeries.coeff j g) := by positivity
      split_ifs with hle
      · rcases (show L ≤ 3 * i ∨ L ≤ 3 * j ∨ L ≤ 3 * (L - i - j) by omega) with h1 | h1 | h1
        · have := mul_le_mul (hF i h1) (hs (L-i-j)) hl hF0
          have := mul_le_mul_of_nonneg_right this gj
          linarith
        · have := mul_le_mul (hG j h1) (hs (L-i-j)) hl hG0
          have := mul_le_mul_of_nonneg_right this fi
          linarith
        · have := mul_le_mul_of_nonneg_right (hH _ h1) (mul_nonneg fi gj)
          linarith
      · linarith
    · simp [he]
  refine key.trans ?_
  simp only [Finset.sum_add_distrib]
  have e1 : ∑ i ∈ Finset.range (L+1), ∑ j ∈ Finset.range (L+1),
      (if (i:ℤ) - j = e then F1 * Hs * PowerSeries.coeff j g else 0) ≤ F1 * Hs * mg := by
    rw [Finset.sum_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hmg (by positivity))
    unfold PS; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have := hg j
    calc _ ≤ ∑ i ∈ Finset.range (L+1), if i = (e + j).toNat then F1 * Hs * PowerSeries.coeff j g else 0 := by
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs with h1 h2 h2
          · exact le_rfl
          · omega
          · positivity
          · exact le_rfl
      _ ≤ _ := by rw [Finset.sum_ite_eq']; split_ifs; exacts [le_rfl, by positivity]
  have e2 : ∑ i ∈ Finset.range (L+1), ∑ j ∈ Finset.range (L+1),
      (if (i:ℤ) - j = e then G1 * Hs * PowerSeries.coeff i f else 0) ≤ G1 * Hs * mf := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hmf (by positivity))
    unfold PS; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := hf i
    calc _ ≤ ∑ j ∈ Finset.range (L+1), if j = (i - e).toNat then G1 * Hs * PowerSeries.coeff i f else 0 := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs with h1 h2 h2
          · exact le_rfl
          · omega
          · positivity
          · exact le_rfl
      _ ≤ _ := by rw [Finset.sum_ite_eq']; split_ifs; exacts [le_rfl, by positivity]
  have e3 : ∑ i ∈ Finset.range (L+1), ∑ j ∈ Finset.range (L+1),
      H1 * (if ((i:ℤ) - j = e) then PowerSeries.coeff i f * PowerSeries.coeff j g else 0) ≤ H1 * D := by
    simp only [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hD hH0
  linarith

/-- diagonal sums: sup of one factor times mass of the other -/
theorem diag_le {f g : PowerSeries ℝ} (hf : NN f) (hg : NN g) (L : ℕ) (e : ℤ) (F mg : ℝ) (hF0 : 0 ≤ F)
    (hF : ∀ i, PowerSeries.coeff i f ≤ F) (hmg : PS g L ≤ mg) :
    ∑ i ∈ Finset.range (L+1), ∑ j ∈ Finset.range (L+1),
      (if ((i:ℤ) - j = e) then PowerSeries.coeff i f * PowerSeries.coeff j g else 0) ≤ F * mg := by
  rw [Finset.sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hmg hF0)
  unfold PS; rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have := hg j
  calc _ ≤ ∑ i ∈ Finset.range (L+1), if i = (e + j).toNat then F * PowerSeries.coeff j g else 0 := by
        refine Finset.sum_le_sum fun i _ => ?_
        split_ifs with h1 h2 h2
        · exact mul_le_mul_of_nonneg_right (hF i) this
        · omega
        · positivity
        · exact le_rfl
    _ ≤ _ := by rw [Finset.sum_ite_eq']; split_ifs; exacts [le_rfl, by positivity]

theorem diag_le' {f g : PowerSeries ℝ} (hf : NN f) (hg : NN g) (L : ℕ) (e : ℤ) (G mf : ℝ) (hG0 : 0 ≤ G)
    (hG : ∀ i, PowerSeries.coeff i g ≤ G) (hmf : PS f L ≤ mf) :
    ∑ i ∈ Finset.range (L+1), ∑ j ∈ Finset.range (L+1),
      (if ((i:ℤ) - j = e) then PowerSeries.coeff i f * PowerSeries.coeff j g else 0) ≤ mf * G := by
  rw [Finset.sum_comm]
  refine le_trans (le_of_eq ?_) ((diag_le hg hf L (-e) G mf hG0 hG hmf).trans (le_of_eq (mul_comm _ _)))
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]
  exact if_congr (by omega) rfl rfl

/-- normalised negative step split: `lz = (1+Q)/(1+r)` -/
noncomputable def lz : PowerSeries ℝ := PowerSeries.C (1+rr)⁻¹ * gg
theorem lz_nn : NN lz := (NN.C (inv_pos.2 (by linarith [rr_pos])).le).mul gg_nn
theorem lz_mass (l : ℕ) : PS lz l ≤ 1 := by
  have h1 : PS gg l = 1 + PS QQ l := by
    have : gg = 1 + QQ := by unfold QQ; ring
    rw [this, PS_add]; congr 1
    unfold PS; simp only [PowerSeries.coeff_one]; rw [Finset.sum_ite_eq' _ 0]; simp
  unfold lz; rw [PS_C_mul, inv_mul_le_iff₀ (by linarith [rr_pos]), h1]; linarith [QQ_mass l]

/-- `lz^u * qq^v` is a mixture of `qq^m`, `v ≤ m ≤ u+v` -/
theorem lz_qq_jump (C : ℝ) (hC : 0 < C) (h : ∀ k l : ℕ, 1 ≤ l → PowerSeries.coeff l (qq ^ k) ≤ C * k * ss l) :
    ∀ u v l : ℕ, 1 ≤ l → PowerSeries.coeff l (lz ^ u * qq ^ v) ≤ C * (u + v : ℕ) * ss l := by
  intro u
  have hp := rr_pos
  have e : lz = PowerSeries.C (1+rr)⁻¹ * 1 + PowerSeries.C ((1+rr)⁻¹ * rr) * qq := by
    unfold lz qq
    rw [map_mul, show PowerSeries.C (1+rr)⁻¹ * PowerSeries.C rr * (PowerSeries.C rr⁻¹ * QQ) =
      PowerSeries.C (1+rr)⁻¹ * (PowerSeries.C rr * PowerSeries.C rr⁻¹) * QQ by ring, ← map_mul PowerSeries.C rr,
      mul_inv_cancel₀ hp.ne', map_one]
    unfold QQ; ring
  induction u with
  | zero => intro v l hl; simpa using h v l hl
  | succ u ih =>
    intro v l hl
    have e2 : lz ^ (u+1) * qq ^ v = PowerSeries.C (1+rr)⁻¹ * (lz ^ u * qq ^ v) +
        PowerSeries.C ((1+rr)⁻¹ * rr) * (lz ^ u * qq ^ (v+1)) := by
      rw [pow_succ]; nth_rewrite 2 [e]; ring
    rw [e2, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
    have h1 := ih v l hl
    have h2 := ih (v+1) l hl
    have hs := ss_pos l
    have h1' : PowerSeries.coeff l (lz ^ u * qq ^ v) ≤ C * ((u + 1 + v : ℕ):ℝ) * ss l :=
      h1.trans (by gcongr; omega)
    have h2' : PowerSeries.coeff l (lz ^ u * qq ^ (v+1)) ≤ C * ((u + 1 + v : ℕ):ℝ) * ss l :=
      by rw [show u + 1 + v = u + (v+1) by omega]; exact h2
    have k1 := mul_le_mul_of_nonneg_left h1' (show 0 ≤ (1+rr)⁻¹ by positivity)
    have k2 := mul_le_mul_of_nonneg_left h2' (show 0 ≤ (1+rr)⁻¹ * rr by positivity)
    have k3 : (1+rr)⁻¹ * (C * ((u + 1 + v : ℕ):ℝ) * ss l) + (1+rr)⁻¹ * rr * (C * ((u + 1 + v : ℕ):ℝ) * ss l)
      = C * ((u + 1 + v : ℕ):ℝ) * ss l := by field_simp
    linarith

/-- the `k`-th term `a^k b^k` of the Green function, at size `L`, displacement `e` -/
noncomputable def Tk (k L : ℕ) (e : ℤ) : ℝ :=
  ∑ u ∈ Finset.range (k+1), ((k.choose u : ℝ) * (rr * (1+rr))^u * rr^(k-u)) * T3 (qq ^ u) (lz ^ u * qq ^ (k-u)) (bb ^ k) L e

theorem mix_one (k : ℕ) : ∑ u ∈ Finset.range (k+1), ((k.choose u : ℝ) * (rr * (1+rr))^u * rr^(k-u)) = 1 := by
  have h := add_pow (rr * (1+rr)) rr k
  rw [show rr * (1+rr) + rr = 1 by have := rr_eq; nlinarith, one_pow] at h
  exact Eq.trans (Finset.sum_congr rfl fun u _ => by ring) h.symm

theorem Tk_nonneg (k L : ℕ) (e : ℤ) : 0 ≤ Tk k L e := by
  have := rr_pos
  exact Finset.sum_nonneg fun u _ => mul_nonneg (by positivity)
    (T3_nonneg (qq_nn.pow _) ((lz_nn.pow _).mul (qq_nn.pow _)) (bb_nn.pow _) _ _)

theorem Tk_bound : ∃ C : ℝ, 0 < C ∧ ∀ k L : ℕ, ∀ e : ℤ, 1 ≤ k → 1 ≤ L →
    Tk k L e * (k * ((L:ℝ) * Real.sqrt L)) ≤ C := by
  obtain ⟨C, hC, b1, q1, b2, q2⟩ := walk_bounds
  obtain ⟨A, hA, hs⟩ := ss_le
  refine ⟨(8 * (C * A)) * C + (8 * (C * A)) * C + (8 * (C * A)) * (4*C), by positivity, ?_⟩
  intro k L e hk hL
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  have hrp := rr_pos
  set R : ℝ := (L:ℝ) * Real.sqrt L with hR
  have hR0 : 0 < R := mul_pos hL' (Real.sqrt_pos.2 hL')
  have ssb : ∀ i, L ≤ 3 * i → ss i ≤ 8 * A / R := by
    intro i hi
    have hi1 : 1 ≤ i := by omega
    have hi' : (0:ℝ) < i := by exact_mod_cast hi1
    have hi2 : (L:ℝ) ≤ 4 * i := by
      have : (L:ℝ) ≤ 3 * i := by exact_mod_cast hi
      linarith
    have h1 := hs i hi1
    have h2 : Real.sqrt L ≤ 2 * Real.sqrt i := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hi'.le]; linarith
    have h3 : R ≤ 8 * ((i:ℝ) * Real.sqrt i) := by
      have := mul_le_mul hi2 h2 (Real.sqrt_nonneg _) (by positivity)
      rw [hR]; linarith
    rw [le_div_iff₀ hR0]
    have := mul_le_mul_of_nonneg_left h3 (ss_pos i).le
    linarith
  have jump : ∀ (x : ℝ) (m i : ℕ), m ≤ k → L ≤ 3 * i → x ≤ C * m * ss i → x ≤ 8 * (C * A) * k / R := by
    intro x m i hm hi hx
    have hm' : (m:ℝ) ≤ k := by exact_mod_cast hm
    calc x ≤ C * m * ss i := hx
      _ ≤ C * k * (8 * A / R) := by
          have := ss_pos i
          gcongr
          exact ssb i hi
      _ = _ := by ring
  have each : ∀ u ∈ Finset.range (k+1), T3 (qq ^ u) (lz ^ u * qq ^ (k-u)) (bb ^ k) L e ≤
      ((8 * (C * A)) * C + (8 * (C * A)) * C + (8 * (C * A)) * (4*C)) / (k * R) := by
    intro u hu
    have hu' : u ≤ k := by simpa [Nat.lt_succ_iff] using hu
    have mq : ∀ m, PS (qq ^ m) L ≤ 1 := fun m => (PS_pow_le qq_nn L m).trans (pow_le_one₀ (PS_nonneg qq_nn L) (qq_mass L))
    have ml : ∀ m, PS (lz ^ m) L ≤ 1 := fun m => (PS_pow_le lz_nn L m).trans (pow_le_one₀ (PS_nonneg lz_nn L) (lz_mass L))
    have mlq : PS (lz ^ u * qq ^ (k-u)) L ≤ 1 := (PS_mul (lz_nn.pow _) (qq_nn.pow _) L).trans
      (mul_le_one₀ (ml u) (PS_nonneg (qq_nn.pow _) L) (mq _))
    have hD : ∑ i ∈ Finset.range (L+1), ∑ j ∈ Finset.range (L+1),
      (if ((i:ℤ) - j = e) then PowerSeries.coeff i (qq^u) * PowerSeries.coeff j (lz ^ u * qq ^ (k-u)) else 0) ≤ 4 * C / (k:ℝ)^2 := by
      have half : ∀ m : ℕ, k ≤ 2 * m → ∀ i, PowerSeries.coeff i (qq ^ m) ≤ 4 * C / (k:ℝ)^2 := by
        intro m hm i
        have h1 := q2 m i (by omega)
        have h2 : (k:ℝ) ≤ 2 * m := by exact_mod_cast hm
        rw [le_div_iff₀ (by positivity)]
        have h3 : (k:ℝ)^2 ≤ 4 * (m:ℝ)^2 := by nlinarith
        have := mul_le_mul_of_nonneg_left h3 (qq_nn.pow m i)
        linarith
      rcases (show k ≤ 2 * u ∨ k ≤ 2 * (k-u) by omega) with h | h
      · refine (diag_le (qq_nn.pow _) ((lz_nn.pow _).mul (qq_nn.pow _)) L e _ 1 (by positivity) (half u h) mlq).trans (by simp)
      · refine (diag_le' (qq_nn.pow _) ((lz_nn.pow _).mul (qq_nn.pow _)) L e (4 * C / (k:ℝ)^2) 1 (by positivity) (fun i => ?_) (mq u)).trans (by simp)
        rw [mul_comm]
        refine (coeff_mul_sup (lz_nn.pow _) i _ 1 (by positivity) (fun j _ => half _ h j) ?_).trans (by simp)
        exact (PS_pow_le lz_nn i u).trans (pow_le_one₀ (PS_nonneg lz_nn i) (lz_mass i))
    have t := T3_big (qq_nn.pow u) ((lz_nn.pow u).mul (qq_nn.pow (k-u))) (bb_nn.pow k) L e
      (8 * (C * A) * k / R) (8 * (C * A) * k / R) (8 * (C * A) * k / R) (C / (k:ℝ)^2) 1 1 (4 * C / (k:ℝ)^2)
      (by positivity) (by positivity) (by positivity) (by positivity)
      (fun i hi => jump _ u i hu' hi (q1 u i (by omega)))
      (fun i hi => jump _ (u + (k-u)) i (by omega) hi (lz_qq_jump C hC q1 u (k-u) i (by omega)))
      (fun i hi => jump _ k i le_rfl hi (b1 k i (by omega)))
      (fun i => by rw [le_div_iff₀ (by positivity)]; exact b2 k i hk) (mq u) mlq hD
    refine t.trans (le_of_eq ?_)
    field_simp
  have := Finset.sum_le_sum (fun u hu => mul_le_mul_of_nonneg_left (each u hu)
    (show 0 ≤ (k.choose u : ℝ) * (rr * (1+rr))^u * rr^(k-u) by positivity))
  rw [← Finset.sum_mul, mix_one, one_mul] at this
  rw [← le_div_iff₀ (by positivity)]
  exact this

/-! two-variable (size, displacement) series -/
abbrev RR := PowerSeries (LaurentPolynomial ℝ)
noncomputable def cf (n : ℕ) (d : ℤ) (f : RR) : ℝ := (PowerSeries.coeff n f).coeff d
def N2 (f : RR) : Prop := ∀ n d, 0 ≤ cf n d f
def L2 (f g : RR) : Prop := ∀ n d, cf n d f ≤ cf n d g

theorem cf_add (n : ℕ) (d : ℤ) (f g : RR) : cf n d (f + g) = cf n d f + cf n d g := by
  unfold cf; rw [map_add, AddMonoidAlgebra.coeff_add]; rfl
theorem cf_sub (n : ℕ) (d : ℤ) (f g : RR) : cf n d (f - g) = cf n d f - cf n d g := by
  have := cf_add n d (f - g) g
  rw [sub_add_cancel] at this; linarith
theorem lp_mul_nonneg {f g : LaurentPolynomial ℝ} (hf : ∀ d, 0 ≤ f.coeff d) (hg : ∀ d, 0 ≤ g.coeff d) (d : ℤ) :
    0 ≤ (f * g).coeff d := by
  classical
  rw [AddMonoidAlgebra.coeff_mul]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  dsimp only
  split_ifs
  · exact mul_nonneg (hf _) (hg _)
  · exact le_rfl
theorem lp_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → LaurentPolynomial ℝ) (d : ℤ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add, ← ih]; rfl
theorem N2.mul {f g : RR} (hf : N2 f) (hg : N2 g) : N2 (f * g) := fun n d => by
  unfold cf
  rw [PowerSeries.coeff_mul, lp_sum_coeff]
  exact Finset.sum_nonneg fun p _ => lp_mul_nonneg (hf p.1) (hg p.2) d
theorem N2.add {f g : RR} (hf : N2 f) (hg : N2 g) : N2 (f + g) := fun n d => by
  rw [cf_add]; exact add_nonneg (hf n d) (hg n d)
theorem L2.trans {f g h : RR} (a : L2 f g) (b : L2 g h) : L2 f h := fun n d => (a n d).trans (b n d)
theorem L2.iff {f g : RR} : L2 f g ↔ N2 (g - f) :=
  ⟨fun h n d => by rw [cf_sub]; linarith [h n d], fun h n d => by have := h n d; rw [cf_sub] at this; linarith⟩
theorem L2.mul_left {f g h : RR} (hh : N2 h) (a : L2 f g) : L2 (h * f) (h * g) := by
  rw [L2.iff] at a ⊢; rw [← mul_sub]; exact hh.mul a

/-- `f(x T^s)` -/
noncomputable def io (s : ℤ) : PowerSeries ℝ →+* RR :=
  (PowerSeries.rescale (LaurentPolynomial.T s : LaurentPolynomial ℝ)).comp (PowerSeries.map LaurentPolynomial.C)

theorem io_coeff (s : ℤ) (f : PowerSeries ℝ) (n : ℕ) :
    PowerSeries.coeff n (io s f) = LaurentPolynomial.C (PowerSeries.coeff n f) * LaurentPolynomial.T (n * s) := by
  unfold io
  rw [RingHom.comp_apply, PowerSeries.coeff_rescale, PowerSeries.coeff_map, LaurentPolynomial.T_pow, mul_comm]

theorem CT_coeff (a : ℝ) (m d : ℤ) :
    (LaurentPolynomial.C a * LaurentPolynomial.T m : LaurentPolynomial ℝ).coeff d = if m = d then a else 0 := by
  classical
  rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

theorem io_nn (s : ℤ) {f : PowerSeries ℝ} (hf : NN f) : N2 (io s f) := fun n d => by
  unfold cf; rw [io_coeff, CT_coeff]; split_ifs; exacts [hf n, le_rfl]

theorem CT_mul_coeff (a : ℝ) (m d : ℤ) (f : LaurentPolynomial ℝ) :
    (LaurentPolynomial.C a * LaurentPolynomial.T m * f).coeff d = a * f.coeff (d - m) := by
  classical
  rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_mul, AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (by simp)]
  rw [Finsupp.sum]
  have : ∀ x ∈ f.coeff.support, (if m + x = d then a * f.coeff x else 0) = if x = d - m then a * f.coeff x else 0 :=
    fun x _ => if_congr (by omega) rfl rfl
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.1 h, mul_zero]

theorem cf_io_mul (s : ℤ) (f : PowerSeries ℝ) (g : RR) (n : ℕ) (d : ℤ) :
    cf n d (io s f * g) = ∑ i ∈ Finset.range (n+1), PowerSeries.coeff i f * cf (n - i) (d - i * s) g := by
  unfold cf
  rw [PowerSeries.coeff_mul, lp_sum_coeff, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [io_coeff, CT_mul_coeff]

/-- abstract unrolling -/
theorem unroll (J : PowerSeries ℝ) (hJ : NN J) (hJF : gg = 1 + J * gg) (xM xP cM cP : RR)
    (h1 : L2 xP (cP + xM * io 0 QQ + io 0 J * (xM + xP)))
    (h2 : L2 xM (cM + xP * io 1 QQ + io (-1) J * (xM + xP))) (K : ℕ) :
    L2 xP ((∑ k ∈ Finset.range K, ((io 1 gg * io (-1) gg - 1) * io 0 bb) ^ k) *
        (io 0 gg * cP + io 0 bb * io (-1) gg * cM)
      + ((io 1 gg * io (-1) gg - 1) * io 0 bb) ^ K * xP) := by
  have g0 : io 0 gg = 1 + io 0 J * io 0 gg := by
    conv_lhs => rw [hJF]
    rw [map_add, map_one, map_mul]
  have g1 : io (-1) gg = 1 + io (-1) J * io (-1) gg := by
    conv_lhs => rw [hJF]
    rw [map_add, map_one, map_mul]
  have q0 : io 0 QQ = io 0 gg - 1 := by unfold QQ; rw [map_sub, map_one]
  have q1 : io 1 QQ = io 1 gg - 1 := by unfold QQ; rw [map_sub, map_one]
  have b0 : io 0 bb = io 0 gg ^ 2 - 1 := by unfold bb; rw [map_sub, map_one, map_pow]
  have k1 : L2 xP (io 0 gg * cP + io 0 bb * xM) := by
    have := L2.mul_left (io_nn 0 gg_nn) h1
    rw [L2.iff] at this ⊢
    refine (fun n d => ?_ : N2 _)
    refine (this n d).trans (le_of_eq ?_)
    congr 1
    rw [q0, b0]
    linear_combination (-(xM + xP)) * g0
  have k2 : L2 xM (io (-1) gg * cM + (io 1 gg * io (-1) gg - 1) * xP) := by
    have := L2.mul_left (io_nn (-1) gg_nn) h2
    rw [L2.iff] at this ⊢
    refine (fun n d => ?_ : N2 _)
    refine (this n d).trans (le_of_eq ?_)
    congr 1
    rw [q1]
    linear_combination (-(xM + xP)) * g1
  have hb : N2 (io 0 bb) := io_nn 0 bb_nn
  have ha : N2 (io 1 gg * io (-1) gg - 1) := by
    have e : io 1 gg * io (-1) gg - 1 = io 1 QQ * io (-1) QQ + io 1 QQ + io (-1) QQ := by
      unfold QQ; simp only [map_sub, map_one]; ring
    rw [e]
    exact (((io_nn 1 QQ_nn).mul (io_nn (-1) QQ_nn)).add (io_nn 1 QQ_nn)).add (io_nn (-1) QQ_nn)
  set z := (io 1 gg * io (-1) gg - 1) * io 0 bb with hz
  have hzn : N2 z := ha.mul hb
  have k3 : L2 xP ((io 0 gg * cP + io 0 bb * io (-1) gg * cM) + z * xP) := by
    have h := L2.mul_left hb k2
    intro n d
    have a1 := k1 n d; have a2 := h n d
    rw [cf_add] at a1
    have e : (io 0 gg * cP + io 0 bb * io (-1) gg * cM) + z * xP =
      io 0 gg * cP + io 0 bb * (io (-1) gg * cM + (io 1 gg * io (-1) gg - 1) * xP) := by rw [hz]; ring
    rw [e, cf_add]; linarith
  have hzK : ∀ K, N2 (z ^ K) := by
    intro K
    induction K with
    | zero =>
      rw [pow_zero, ← map_one (io 0)]; exact io_nn 0 NN.one
    | succ K ih => rw [pow_succ]; exact ih.mul hzn
  induction K with
  | zero => intro n d; simp
  | succ K ih =>
    have h := L2.mul_left (hzK K) k3
    intro n d
    have a1 := ih n d; have a2 := h n d
    rw [cf_add] at a1
    have e : (∑ k ∈ Finset.range (K+1), z ^ k) * (io 0 gg * cP + io 0 bb * io (-1) gg * cM) + z ^ (K+1) * xP =
      (∑ k ∈ Finset.range K, z ^ k) * (io 0 gg * cP + io 0 bb * io (-1) gg * cM) +
        z ^ K * ((io 0 gg * cP + io 0 bb * io (-1) gg * cM) + z * xP) := by
      rw [Finset.sum_range_succ, pow_succ]; ring
    rw [e, cf_add]; linarith

/-- coefficient of a triple product, as a `T3` sum -/
theorem cf_triple (f g h : PowerSeries ℝ) (c : RR) (n : ℕ) (d : ℤ) :
    cf n d (io 1 f * (io (-1) g * (io 0 h * c))) =
      ∑ i ∈ Finset.range (n+1), PowerSeries.coeff i f * ∑ j ∈ Finset.range (n-i+1), PowerSeries.coeff j g *
        ∑ l ∈ Finset.range (n-i-j+1), PowerSeries.coeff l h * cf (n-i-j-l) (d - i + j) c := by
  rw [cf_io_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cf_io_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cf_io_mul]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 2; ring

/-- the operator `a^k b^k` expands with the mixture weights of `Tk` -/
theorem ab_expand (k : ℕ) (c : RR) (n : ℕ) (d : ℤ) :
    cf n d (((io 1 gg * io (-1) gg - 1) * io 0 bb) ^ k * c) =
      ∑ u ∈ Finset.range (k+1), ((k.choose u : ℝ) * (rr * (1+rr))^u * rr^(k-u)) *
        cf n d (io 1 (qq ^ u) * (io (-1) (lz ^ u * qq ^ (k-u)) * (io 0 (bb ^ k) * c))) := by
  have hp := rr_pos
  have i1 : PowerSeries.C rr * PowerSeries.C rr⁻¹ = (1 : PowerSeries ℝ) := by
    rw [← map_mul, mul_inv_cancel₀ hp.ne', map_one]
  have i2 : PowerSeries.C (1+rr) * PowerSeries.C (1+rr)⁻¹ = (1 : PowerSeries ℝ) := by
    rw [← map_mul, mul_inv_cancel₀ (by linarith), map_one]
  have hQ : QQ = PowerSeries.C rr * qq := by unfold qq; linear_combination (-QQ) * i1
  have hG : gg = PowerSeries.C (1+rr) * lz := by unfold lz; linear_combination (-gg) * i2
  have e : io 1 gg * io (-1) gg - 1 = io 1 QQ * io (-1) gg + io (-1) QQ := by
    unfold QQ; simp only [map_sub, map_one]; ring
  have cc : ∀ (s : ℤ) (a : ℝ), io s (PowerSeries.C a) = io 0 (PowerSeries.C a) := by
    intro s a; ext1 m
    rw [io_coeff, io_coeff, PowerSeries.coeff_C]
    split_ifs with h
    · subst h; simp
    · simp
  have e3 : ((io 1 gg * io (-1) gg - 1) * io 0 bb) ^ k * c = ∑ u ∈ Finset.range (k+1),
      io 0 (PowerSeries.C ((k.choose u : ℝ) * (rr * (1+rr))^u * rr^(k-u))) *
        (io 1 (qq ^ u) * (io (-1) (lz ^ u * qq ^ (k-u)) * (io 0 (bb ^ k) * c))) := by
    rw [mul_pow, e, add_pow, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    have e4 : io 0 (PowerSeries.C ((k.choose u : ℝ) * (rr * (1+rr))^u * rr^(k-u))) =
        (k.choose u : RR) * (io 0 (PowerSeries.C rr) * io 0 (PowerSeries.C (1+rr)))^u * io 0 (PowerSeries.C rr)^(k-u) := by
      simp only [map_mul, map_pow, map_natCast]
    rw [e4]
    conv_lhs => rw [hQ, hG]
    simp only [map_mul, map_pow, cc 1, cc (-1)]
    ring
  rw [e3]
  unfold cf
  rw [map_sum, lp_sum_coeff]
  refine Finset.sum_congr rfl fun u _ => ?_
  have := cf_io_mul 0 (PowerSeries.C ((k.choose u : ℝ) * (rr * (1+rr))^u * rr^(k-u)))
    (io 1 (qq ^ u) * (io (-1) (lz ^ u * qq ^ (k-u)) * (io 0 (bb ^ k) * c))) n d
  unfold cf at this
  rw [this, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi; rw [PowerSeries.coeff_C, if_neg hi, zero_mul]
  · intro h; simp at h

/-- triple product applied to a source supported in `|e| ≤ S` -/
theorem cf_triple_T3 {f g h : PowerSeries ℝ} (c : RR) (S : ℕ)
    (hc : ∀ m e, (S:ℤ) < |e| → cf m e c = 0) (n : ℕ) (d : ℤ) :
    cf n d (io 1 f * (io (-1) g * (io 0 h * c))) =
      ∑ m ∈ Finset.range (n+1), ∑ e ∈ Finset.Icc (-(S:ℤ)) S, T3 f g h (n-m) (d-e) * cf m e c := by
  rw [cf_triple]
  -- expand the left side over a common index box
  have hl : ∀ i ∈ Finset.range (n+1), PowerSeries.coeff i f * ∑ j ∈ Finset.range (n-i+1), PowerSeries.coeff j g *
        ∑ l ∈ Finset.range (n-i-j+1), PowerSeries.coeff l h * cf (n-i-j-l) (d - i + j) c =
      ∑ j ∈ Finset.range (n+1), ∑ m ∈ Finset.range (n+1), ∑ e ∈ Finset.Icc (-(S:ℤ)) S,
        if ((i:ℤ) - j = d - e ∧ i + j + m ≤ n) then
          PowerSeries.coeff i f * PowerSeries.coeff j g * PowerSeries.coeff (n - m - i - j) h * cf m e c else 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mul_sum]
    have ext1 : ∑ j ∈ Finset.range (n-i+1), PowerSeries.coeff i f * (PowerSeries.coeff j g *
        ∑ l ∈ Finset.range (n-i-j+1), PowerSeries.coeff l h * cf (n-i-j-l) (d - i + j) c) =
        ∑ j ∈ Finset.range (n+1), if i + j ≤ n then PowerSeries.coeff i f * (PowerSeries.coeff j g *
        ∑ l ∈ Finset.range (n-i-j+1), PowerSeries.coeff l h * cf (n-i-j-l) (d - i + j) c) else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext j; simp only [Finset.mem_range, Finset.mem_filter]; omega
    rw [ext1]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hij
    · rw [← Finset.sum_range_reflect, Finset.mul_sum, Finset.mul_sum]
      have ext2 : ∀ φ : ℕ → ℝ, ∑ m ∈ Finset.range (n-i-j+1), φ m = ∑ m ∈ Finset.range (n+1), if i + j + m ≤ n then φ m else 0 := by
        intro φ
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext m; simp only [Finset.mem_range, Finset.mem_filter]; omega
      rw [ext2]
      refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs with hm
      · have e1 : n - i - j + 1 - 1 - m = n - m - i - j := by omega
        have e2 : n - i - j - (n - m - i - j) = m := by omega
        rw [e1, e2]
        have : ∀ e ∈ Finset.Icc (-(S:ℤ)) S, (if ((i:ℤ) - j = d - e ∧ i + j + m ≤ n) then
          PowerSeries.coeff i f * PowerSeries.coeff j g * PowerSeries.coeff (n - m - i - j) h * cf m e c else 0) =
          if e = d - i + j then PowerSeries.coeff i f * PowerSeries.coeff j g * PowerSeries.coeff (n - m - i - j) h * cf m e c else 0 :=
          fun e _ => if_congr (by constructor <;> intro h <;> [omega; exact ⟨by omega, hm⟩]) rfl rfl
        rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
        split_ifs with hs
        · ring
        · rw [hc m (d - i + j) (by
            rw [Finset.mem_Icc] at hs
            by_contra h'
            exact hs (abs_le.1 (not_lt.1 h')))]
          ring
      · symm; refine Finset.sum_eq_zero fun e _ => if_neg (by omega)
    · symm; refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun e _ => if_neg (by omega)
  rw [Finset.sum_congr rfl hl]
  have hr : ∀ m ∈ Finset.range (n+1), ∑ e ∈ Finset.Icc (-(S:ℤ)) S, T3 f g h (n-m) (d-e) * cf m e c =
      ∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n+1), ∑ e ∈ Finset.Icc (-(S:ℤ)) S,
        if ((i:ℤ) - j = d - e ∧ i + j + m ≤ n) then
          PowerSeries.coeff i f * PowerSeries.coeff j g * PowerSeries.coeff (n - m - i - j) h * cf m e c else 0 := by
    intro m hm
    rw [Finset.mem_range] at hm
    have : ∀ e ∈ Finset.Icc (-(S:ℤ)) S, T3 f g h (n-m) (d-e) * cf m e c = ∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n+1),
        if ((i:ℤ) - j = d - e ∧ i + j + m ≤ n) then
          PowerSeries.coeff i f * PowerSeries.coeff j g * PowerSeries.coeff (n - m - i - j) h * cf m e c else 0 := by
      intro e _
      unfold T3
      rw [Finset.sum_mul]
      have sub : Finset.range (n-m+1) ⊆ Finset.range (n+1) := Finset.range_subset_range.2 (by omega)
      rw [← Finset.sum_subset sub (fun i _ hi => Finset.sum_eq_zero fun j _ => if_neg (by
        rw [Finset.mem_range] at hi; omega))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul, ← Finset.sum_subset sub (fun j _ hj => if_neg (by rw [Finset.mem_range] at hj; omega))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ite_mul, zero_mul]
      exact if_congr (by constructor <;> intro h <;> exact ⟨h.1, by omega⟩) rfl rfl
    rw [Finset.sum_congr rfl this, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl hr, Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => Finset.sum_comm) ?_
  rw [Finset.sum_comm]

/-- the Green function term acting on a source -/
theorem cf_ab (k : ℕ) (c : RR) (S : ℕ) (hc : ∀ m e, (S:ℤ) < |e| → cf m e c = 0) (n : ℕ) (d : ℤ) :
    cf n d (((io 1 gg * io (-1) gg - 1) * io 0 bb) ^ k * c) =
      ∑ m ∈ Finset.range (n+1), ∑ e ∈ Finset.Icc (-(S:ℤ)) S, Tk k (n-m) (d-e) * cf m e c := by
  rw [ab_expand]
  unfold Tk
  simp only [cf_triple_T3 c S hc, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun u _ => by ring

theorem bb_pow_low (k l : ℕ) (h : l < k) : PowerSeries.coeff l (bb ^ k) = 0 := by
  have h1 : PowerSeries.X ∣ bb := PowerSeries.X_dvd_iff.2 bb_cc
  exact PowerSeries.X_pow_dvd_iff.1 (pow_dvd_pow_of_dvd h1 k) l h

theorem Tk_zero (k L : ℕ) (e : ℤ) (h : L < k) : Tk k L e = 0 := by
  unfold Tk T3
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [Finset.sum_eq_zero, mul_zero]
  intro i _
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [bb_pow_low k (L-i-j) (by omega), mul_zero, ite_self]

theorem harm_le (L : ℕ) (hL : 1 ≤ L) : ∑ k ∈ Finset.range (L+1), (if k = 0 then 0 else 1 / (k:ℝ)) ≤ 1 + Real.log L := by
  have h := harmonic_le_one_add_log L
  refine le_trans (le_of_eq ?_) h
  rw [Finset.sum_range_succ', if_pos rfl, add_zero]
  unfold harmonic; push_cast
  exact Finset.sum_congr rfl fun k _ => by simp

/-- uniform bound on the full Green function for positive size -/
theorem green_bound : ∃ C : ℝ, 0 < C ∧ ∀ L K : ℕ, ∀ e : ℤ, 1 ≤ L →
    (∑ k ∈ Finset.range K, Tk k L e) * ((L:ℝ) * Real.sqrt L) ≤ C * (1 + Real.log L) := by
  obtain ⟨C, hC, h⟩ := Tk_bound
  refine ⟨C, hC, fun L K e hL => ?_⟩
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  have hR0 : 0 < (L:ℝ) * Real.sqrt L := mul_pos hL' (Real.sqrt_pos.2 hL')
  have h0 : Tk 0 L e = 0 := by
    unfold Tk T3
    refine Finset.sum_eq_zero fun u hu => ?_
    have hu0 : u = 0 := by simpa using hu
    subst hu0
    rw [Finset.sum_eq_zero, mul_zero]
    intro i _
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [pow_zero, Nat.sub_self, mul_one, PowerSeries.coeff_one]
    split_ifs <;> first | omega | simp
  have h1 : ∑ k ∈ Finset.range K, Tk k L e ≤ ∑ k ∈ Finset.range (L+1), Tk k L e := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range K) (fun k => k ≤ L)]
    rw [Finset.sum_eq_zero (s := (Finset.range K).filter (fun k => ¬ k ≤ L)) (fun k hk => Tk_zero k L e (by simp at hk; omega)), add_zero]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun k _ _ => Tk_nonneg k L e)
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
  have h2 : ∀ k ∈ Finset.range (L+1), Tk k L e * ((L:ℝ) * Real.sqrt L) ≤ C * (if k = 0 then 0 else 1 / (k:ℝ)) := by
    intro k _
    split_ifs with hk
    · subst hk; rw [h0]; simp
    · have hk' : (0:ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
      rw [mul_one_div, le_div_iff₀ hk']
      have := h k L e (by omega) hL
      linarith
  calc _ ≤ (∑ k ∈ Finset.range (L+1), Tk k L e) * ((L:ℝ) * Real.sqrt L) := mul_le_mul_of_nonneg_right h1 hR0.le
    _ ≤ ∑ k ∈ Finset.range (L+1), C * (if k = 0 then 0 else 1 / (k:ℝ)) := by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum h2
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (harm_le L hL) hC.le

theorem T3_sum_le {f g h : PowerSeries ℝ} (hf : NN f) (hg : NN g) (hh : NN h) (hm : ∀ l, PS h l ≤ 1) (Λ : ℕ) (e : ℤ) :
    ∑ L ∈ Finset.range (Λ+1), T3 f g h L e ≤ ∑ i ∈ Finset.range (Λ+1), ∑ j ∈ Finset.range (Λ+1),
      (if ((i:ℤ) - j = e) then PowerSeries.coeff i f * PowerSeries.coeff j g else 0) := by
  have h1 : ∀ L ∈ Finset.range (Λ+1), T3 f g h L e = ∑ i ∈ Finset.range (Λ+1), ∑ j ∈ Finset.range (Λ+1),
      if ((i:ℤ) - j = e ∧ i + j ≤ L) then
        PowerSeries.coeff i f * PowerSeries.coeff j g * PowerSeries.coeff (L - i - j) h else 0 := by
    intro L hL
    rw [Finset.mem_range] at hL
    unfold T3
    have sub : Finset.range (L+1) ⊆ Finset.range (Λ+1) := Finset.range_subset_range.2 (by omega)
    rw [← Finset.sum_subset sub (fun i _ hi => Finset.sum_eq_zero fun j _ => if_neg (by
        rw [Finset.mem_range] at hi; omega))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_subset sub (fun j _ hj => if_neg (by rw [Finset.mem_range] at hj; omega))]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  have fi := hf i; have gj := hg j
  split_ifs with he
  · simp only [he, true_and]
    have h2 : ∑ L ∈ Finset.range (Λ+1), (if i + j ≤ L then PowerSeries.coeff (L - i - j) h else 0) ≤ PS h Λ :=
      sum_inj_le hh _ Λ (fun L => i + j ≤ L) (fun L => L - i - j) (fun L hL _ => by rw [Finset.mem_range] at hL; omega)
        (fun L _ L' _ a b c => by omega)
    calc _ = PowerSeries.coeff i f * PowerSeries.coeff j g * ∑ L ∈ Finset.range (Λ+1), (if i + j ≤ L then PowerSeries.coeff (L - i - j) h else 0) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun L _ => by rw [mul_ite, mul_zero]
      _ ≤ PowerSeries.coeff i f * PowerSeries.coeff j g * 1 := mul_le_mul_of_nonneg_left (h2.trans (hm Λ)) (mul_nonneg fi gj)
      _ = _ := mul_one _
  · simp [he]

theorem Tk_sum : ∃ C : ℝ, 0 < C ∧ ∀ k Λ : ℕ, ∀ e : ℤ, 1 ≤ k →
    (∑ L ∈ Finset.range (Λ+1), Tk k L e ≤ C / (k:ℝ)^2) ∧
    (1 ≤ |e| → ∑ L ∈ Finset.range (Λ+1), Tk k L e ≤ C * k / |(e:ℝ)|) := by
  obtain ⟨C, hC, b1, q1, b2, q2⟩ := walk_bounds
  obtain ⟨A, hA, hs⟩ := ss_le
  refine ⟨4 * C + C * A, by positivity, ?_⟩
  intro k Λ e hk
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hrp := rr_pos
  have mb : ∀ l, PS (bb ^ k) l ≤ 1 := fun l => (PS_pow_le bb_nn l k).trans (pow_le_one₀ (PS_nonneg bb_nn l) (bb_mass l))
  have mq : ∀ m, PS (qq ^ m) Λ ≤ 1 := fun m => (PS_pow_le qq_nn Λ m).trans (pow_le_one₀ (PS_nonneg qq_nn Λ) (qq_mass Λ))
  have ml : ∀ m, PS (lz ^ m) Λ ≤ 1 := fun m => (PS_pow_le lz_nn Λ m).trans (pow_le_one₀ (PS_nonneg lz_nn Λ) (lz_mass Λ))
  have mlq : ∀ u v, PS (lz ^ u * qq ^ v) Λ ≤ 1 := fun u v => (PS_mul (lz_nn.pow _) (qq_nn.pow _) Λ).trans
      (mul_le_one₀ (ml u) (PS_nonneg (qq_nn.pow _) Λ) (mq _))
  -- generic reduction
  have red : ∀ B : ℝ, (∀ u ≤ k, ∑ i ∈ Finset.range (Λ+1), ∑ j ∈ Finset.range (Λ+1),
      (if ((i:ℤ) - j = e) then PowerSeries.coeff i (qq^u) * PowerSeries.coeff j (lz ^ u * qq ^ (k-u)) else 0) ≤ B) →
      ∑ L ∈ Finset.range (Λ+1), Tk k L e ≤ B := by
    intro B hB
    unfold Tk
    rw [Finset.sum_comm]
    calc _ ≤ ∑ u ∈ Finset.range (k+1), ((k.choose u : ℝ) * (rr * (1+rr))^u * rr^(k-u)) * B := by
          refine Finset.sum_le_sum fun u hu => ?_
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left ((T3_sum_le (qq_nn.pow u) ((lz_nn.pow u).mul (qq_nn.pow (k-u))) (bb_nn.pow k) mb Λ e).trans
            (hB u (by simpa [Nat.lt_succ_iff] using hu))) (by positivity)
      _ = B := by rw [← Finset.sum_mul, mix_one, one_mul]
  constructor
  · refine red _ fun u hu => ?_
    have half : ∀ m : ℕ, k ≤ 2 * m → ∀ i, PowerSeries.coeff i (qq ^ m) ≤ (4 * C + C * A) / (k:ℝ)^2 := by
      intro m hm i
      have h1 := q2 m i (by omega)
      have h2 : (k:ℝ) ≤ 2 * m := by exact_mod_cast hm
      rw [le_div_iff₀ (by positivity)]
      have h3 : (k:ℝ)^2 ≤ 4 * (m:ℝ)^2 := by nlinarith
      have := mul_le_mul_of_nonneg_left h3 (qq_nn.pow m i)
      have : 0 < C * A := by positivity
      linarith
    rcases (show k ≤ 2 * u ∨ k ≤ 2 * (k-u) by omega) with h | h
    · exact (diag_le (qq_nn.pow _) ((lz_nn.pow _).mul (qq_nn.pow _)) Λ e _ 1 (by positivity) (half u h) (mlq _ _)).trans (by simp)
    · refine (diag_le' (qq_nn.pow _) ((lz_nn.pow _).mul (qq_nn.pow _)) Λ e _ 1 (by positivity) (fun i => ?_) (mq u)).trans (le_of_eq (one_mul _))
      rw [mul_comm]
      refine (coeff_mul_sup (lz_nn.pow _) i _ 1 (by positivity) (fun j _ => half _ h j) ?_).trans (by simp)
      exact (PS_pow_le lz_nn i u).trans (pow_le_one₀ (PS_nonneg lz_nn i) (lz_mass i))
  · intro he
    refine red _ fun u hu => ?_
    have heR : (1:ℝ) ≤ |(e:ℝ)| := by exact_mod_cast he
    have he0 : (0:ℝ) < |(e:ℝ)| := by linarith
    -- a coefficient at index ≥ |e| is small
    have tail : ∀ (x : ℝ) (m i : ℕ), m ≤ k → |e| ≤ (i:ℤ) → x ≤ C * m * ss i → x ≤ (4 * C + C * A) * k / |(e:ℝ)| := by
      intro x m i hm hi hx
      have hi1 : 1 ≤ i := by omega
      have hi1' : (1:ℝ) ≤ i := by exact_mod_cast hi1
      have hi' : |(e:ℝ)| ≤ i := by exact_mod_cast hi
      have h1 := hs i hi1
      have h2 : 1 ≤ Real.sqrt i := Real.one_le_sqrt.2 hi1'
      have sp := ss_pos i
      have h3 : ss i * |(e:ℝ)| ≤ A := by
        have : |(e:ℝ)| ≤ (i:ℝ) * Real.sqrt i := by nlinarith
        exact (mul_le_mul_of_nonneg_left this sp.le).trans h1
      have hm' : (m:ℝ) ≤ k := by exact_mod_cast hm
      rw [le_div_iff₀ he0]
      have h4 : C * m * ss i ≤ C * k * ss i := by gcongr
      have h5 := mul_le_mul_of_nonneg_right (hx.trans h4) he0.le
      have h6 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ C * k by positivity)
      have : 0 < 4 * C * k := by positivity
      linarith
    set B := (4 * C + C * A) * k / |(e:ℝ)| with hB
    have hB0 : 0 ≤ B := by positivity
    rcases le_total 0 e with h0 | h0
    · -- i ≥ e
      rw [Finset.sum_comm]
      refine le_trans ?_ (show B * 1 ≤ B by simp)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (mlq u (k-u)) hB0)
      unfold PS; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have gj := (lz_nn.pow u).mul (qq_nn.pow (k-u)) j
      calc _ ≤ ∑ i ∈ Finset.range (Λ+1), if i = (e + j).toNat then B * PowerSeries.coeff j (lz ^ u * qq ^ (k-u)) else 0 := by
            refine Finset.sum_le_sum fun i _ => ?_
            split_ifs with h1 h2 h2
            · have hi : |e| ≤ (i:ℤ) := by rw [abs_of_nonneg h0]; omega
              exact mul_le_mul_of_nonneg_right (tail _ u i hu hi (q1 u i (by omega))) gj
            · omega
            · positivity
            · exact le_rfl
        _ ≤ _ := by rw [Finset.sum_ite_eq']; split_ifs; exacts [le_rfl, by positivity]
    · refine le_trans ?_ (show B * 1 ≤ B by simp)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (mq u) hB0)
      unfold PS; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have fi := qq_nn.pow u i
      calc _ ≤ ∑ j ∈ Finset.range (Λ+1), if j = (i - e).toNat then B * PowerSeries.coeff i (qq ^ u) else 0 := by
            refine Finset.sum_le_sum fun j _ => ?_
            split_ifs with h1 h2 h2
            · have hj : |e| ≤ (j:ℤ) := by rw [abs_of_nonpos h0]; omega
              rw [mul_comm]
              exact mul_le_mul_of_nonneg_right (tail _ (u + (k-u)) j (by omega) hj (lz_qq_jump C hC q1 u (k-u) j (by omega))) fi
            · omega
            · positivity
            · exact le_rfl
        _ ≤ _ := by rw [Finset.sum_ite_eq']; split_ifs; exacts [le_rfl, by positivity]

/-- the Green function, summed over sizes, is small at large displacement -/
theorem green_small (η : ℝ) (hη : 0 < η) : ∃ E : ℕ, ∀ e : ℤ, (E:ℤ) ≤ |e| → ∀ K Λ : ℕ,
    ∑ k ∈ Finset.Icc 1 K, ∑ L ∈ Finset.range (Λ+1), Tk k L e ≤ η := by
  obtain ⟨C, hC, h⟩ := Tk_sum
  obtain ⟨K0, hK0⟩ := exists_nat_gt (2 * C / η)
  have hK0p : (0:ℝ) < K0 := lt_trans (by positivity) hK0
  obtain ⟨E, hE⟩ := exists_nat_gt (2 * (C * K0 * K0) / η)
  have hEp : (0:ℝ) < E := lt_trans (by positivity) hE
  refine ⟨E, fun e he K Λ => ?_⟩
  have he' : (E:ℝ) ≤ |(e:ℝ)| := by exact_mod_cast he
  have hE1 : 1 ≤ E := by exact_mod_cast hEp
  have hKn : K0 ≠ 0 := by rintro rfl; simp at hK0p
  have s1 : ∑ k ∈ Finset.Icc 1 K0, ∑ L ∈ Finset.range (Λ+1), Tk k L e ≤ η / 2 := by
    calc _ ≤ ∑ k ∈ Finset.Icc 1 K0, C * K0 / E := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_Icc] at hk
          refine ((h k Λ e hk.1).2 (by omega)).trans ?_
          have : (k:ℝ) ≤ K0 := by exact_mod_cast hk.2
          gcongr
      _ = C * K0 * K0 / E := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp; ring
      _ ≤ η / 2 := by
          rw [div_lt_iff₀ hη] at hE
          rw [div_le_iff₀ hEp]; linarith
  have s2 : ∑ k ∈ Finset.Ioc K0 (max K0 K), ∑ L ∈ Finset.range (Λ+1), Tk k L e ≤ η / 2 := by
    calc _ ≤ ∑ k ∈ Finset.Ioc K0 (max K0 K), C * ((k:ℝ)^2)⁻¹ := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_Ioc] at hk
          exact ((h k Λ e (by omega)).1).trans (le_of_eq (div_eq_mul_inv _ _))
      _ ≤ C * ((K0:ℝ)⁻¹ - ((max K0 K : ℕ):ℝ)⁻¹) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_Ioc_inv_sq_le_sub hKn (le_max_left _ _)) hC.le
      _ ≤ C * (K0:ℝ)⁻¹ := by
          have : (0:ℝ) ≤ ((max K0 K : ℕ):ℝ)⁻¹ := by positivity
          exact mul_le_mul_of_nonneg_left (by linarith) hC.le
      _ ≤ η / 2 := by
          rw [div_lt_iff₀ hη] at hK0
          rw [← div_eq_mul_inv, div_le_iff₀ hK0p]; linarith
  have hsub : Finset.Icc 1 K ⊆ Finset.Icc 1 K0 ∪ Finset.Ioc K0 (max K0 K) := by
    intro k hk
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc] at hk ⊢
    omega
  have hn : ∀ k, 0 ≤ ∑ L ∈ Finset.range (Λ+1), Tk k L e := fun k => Finset.sum_nonneg fun L _ => Tk_nonneg k L e
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hn k)).trans ?_
  rw [Finset.sum_union (by
    rw [Finset.disjoint_left]; intro k h1 h2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega)]
  linarith

/-! occupancy -/
noncomputable def JJ : PowerSeries ℝ := PowerSeries.mk fun n => if n = 0 then 0 else ii n
noncomputable def YY : PowerSeries ℝ := PowerSeries.C rh * PowerSeries.X
theorem JJ_nn : NN JJ := fun n => by
  unfold JJ; rw [PowerSeries.coeff_mk]; split_ifs; exacts [le_rfl, (ii_pos n).le]
theorem two_JJ : 2 * JJ = QQ + YY := by
  have h2 : (2 : PowerSeries ℝ) = PowerSeries.C 2 := (map_ofNat PowerSeries.C 2).symm
  ext n
  unfold YY
  rw [h2, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
  unfold JJ; rw [PowerSeries.coeff_mk]
  rcases (show n = 0 ∨ n = 1 ∨ 2 ≤ n by omega) with rfl | rfl | h
  · simp [QQ_cc]
  · rw [QQ_coeff 1 le_rfl]; simp [ii, ss, cI_one, cS_one]; ring
  · rw [QQ_coeff n (by omega), ss_ii n h, if_neg (by omega), if_neg (by omega)]; ring
theorem JJ_gg : gg = 1 + JJ * gg := by
  have h := two_JJ
  have hq := gg_quad
  have h4 : 2 * gg = 2 * (1 + JJ * gg) := by
    unfold QQ YY at h
    linear_combination (-gg) * h - hq
  have h2 : (2 : PowerSeries ℝ) = PowerSeries.C 2 := (map_ofNat PowerSeries.C 2).symm
  ext n
  have := congrArg (PowerSeries.coeff n) h4
  rw [h2, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at this
  linarith

noncomputable def UM (n : ℕ) (d : ℤ) : ℝ := ((cI n : ℝ) - cM n d) * rh ^ n
noncomputable def UP (n : ℕ) (d : ℤ) : ℝ := ((cI n : ℝ) - cP n d) * rh ^ n
noncomputable def UA (n : ℕ) (d : ℤ) : ℝ := ((cS n : ℝ) - cA n d) * rh ^ n

theorem c_le (n : ℕ) (d : ℤ) : cM n d ≤ cI n ∧ cP n d ≤ cI n ∧ cA n d ≤ cS n := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · unfold cI cM; refine Finset.card_le_card fun π h => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    exact ⟨⟨h.1.1, av_big _ (by simp) π⟩, h.2⟩
  · rw [← cP_tot]; unfold cP; refine Finset.card_le_card fun π h => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    exact ⟨⟨h.1.1, av_big _ (by simp) π⟩, h.2⟩
  · unfold cS cA; refine Finset.card_le_card fun π h => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    exact ⟨h.1, av_big _ (by simp) π⟩

theorem UM_nn (n : ℕ) (d : ℤ) : 0 ≤ UM n d := mul_nonneg (by have := (c_le n d).1; rw [sub_nonneg]; exact_mod_cast this) (pow_pos rh_pos n).le
theorem UP_nn (n : ℕ) (d : ℤ) : 0 ≤ UP n d := mul_nonneg (by have := (c_le n d).2.1; rw [sub_nonneg]; exact_mod_cast this) (pow_pos rh_pos n).le
theorem UA_nn (n : ℕ) (d : ℤ) : 0 ≤ UA n d := mul_nonneg (by have := (c_le n d).2.2; rw [sub_nonneg]; exact_mod_cast this) (pow_pos rh_pos n).le
theorem UM_big (n : ℕ) (d : ℤ) (h : (n:ℤ) ≤ |d|) : UM n d = 0 := by unfold UM; rw [cM_big n d h]; ring
theorem UP_big (n : ℕ) (d : ℤ) (h : (n:ℤ) ≤ |d|) : UP n d = 0 := by unfold UP; rw [cP_big n d h]; ring
theorem UA_big (n : ℕ) (d : ℤ) (h : (n:ℤ) ≤ |d|) : UA n d = 0 := by unfold UA; rw [cA_big n d h]; ring

noncomputable def lev (φ : ℕ → ℤ → ℝ) (n : ℕ) : ℝ := ∑ d ∈ Finset.Ioo (-(n:ℤ)) n, φ n d

theorem lev_shift (φ : ℕ → ℤ → ℝ) (h0 : ∀ n d, 0 ≤ φ n d) (hb : ∀ (n : ℕ) (d : ℤ), (n:ℤ) ≤ |d| → φ n d = 0) (n : ℕ) (s : Finset ℤ) (c : ℤ) :
    ∑ d ∈ s, φ n (d + c) ≤ lev φ n := by
  unfold lev
  rw [← Finset.sum_filter_add_sum_filter_not s (fun d => |d + c| < (n:ℤ))]
  rw [Finset.sum_eq_zero (s := s.filter (fun d => ¬ |d + c| < (n:ℤ))) (fun d hd => hb n _ (by simpa using (Finset.mem_filter.1 hd).2)), add_zero]
  rw [← Finset.sum_image (f := fun d => φ n d) (g := fun d => d + c) (fun x _ y _ h => by simpa using h)]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) (fun _ _ _ => h0 _ _)
  simp only [Finset.mem_image, Finset.mem_filter] at hx
  obtain ⟨y, ⟨_, h⟩, rfl⟩ := hx
  rw [abs_lt] at h; exact Finset.mem_Ioo.2 h

noncomputable def OO (n : ℕ) : ℝ := ∑ a ∈ Finset.Ioo 0 n, ∑ d ∈ Finset.Ioo (-(n:ℤ)) n, UM a d * UA (n-a) d
theorem OO_nn (n : ℕ) : 0 ≤ OO n := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (UM_nn _ _) (UA_nn _ _)

theorem UP_rec (n : ℕ) (hn : 2 ≤ n) (d : ℤ) : UP n d =
    ∑ a ∈ Finset.Ioo 0 n, (UM a d * ss (n-a) + ii a * UA (n-a) d - UM a d * UA (n-a) d) := by
  unfold UP
  rw [cP_rec n hn d, cI_rec n hn]; push_cast
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_Ioo] at ha
  unfold UM UA ss ii
  rw [show rh ^ n = rh ^ a * rh ^ (n-a) by rw [← pow_add]; congr 1; omega]; ring

theorem UM_rec (n : ℕ) (hn : 2 ≤ n) (d : ℤ) : UM n d ≤
    ∑ a ∈ Finset.Ioo 0 n, (UP a (d + -((n - a : ℕ) : ℤ)) * ss (n-a) + ii a * UA (n-a) (d + a)) := by
  have e : UM n d = ∑ a ∈ Finset.Ioo 0 n, (UP a (d + -((n - a : ℕ) : ℤ)) * ss (n-a) + ii a * UA (n-a) (d + a)
      - UP a (d + -((n - a : ℕ) : ℤ)) * UA (n-a) (d + a)) := by
    unfold UM
    rw [cM_rec n hn d, cI_rec n hn]; push_cast
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_Ioo] at ha
    unfold UP UA ss ii
    rw [show rh ^ n = rh ^ a * rh ^ (n-a) by rw [← pow_add]; congr 1; omega, ← sub_eq_add_neg]; ring
  rw [e]
  refine Finset.sum_le_sum fun a _ => ?_
  have := mul_nonneg (UP_nn a (d + -((n - a : ℕ) : ℤ))) (UA_nn (n-a) (d+a)); linarith

theorem levP_rec (n : ℕ) (hn : 2 ≤ n) : lev UP n + OO n ≤
    ∑ a ∈ Finset.Ioo 0 n, (lev UM a * ss (n-a) + ii a * lev UA (n-a)) := by
  have h : lev UP n = ∑ a ∈ Finset.Ioo 0 n, ((∑ d ∈ Finset.Ioo (-(n:ℤ)) n, UM a (d+0)) * ss (n-a)
      + ii a * (∑ d ∈ Finset.Ioo (-(n:ℤ)) n, UA (n-a) (d+0))) - OO n := by
    unfold lev OO
    rw [Finset.sum_congr rfl (fun d _ => UP_rec n hn d), Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    simp only [add_zero]
  rw [h, sub_add_cancel]
  refine Finset.sum_le_sum fun a _ => add_le_add ?_ ?_
  · exact mul_le_mul_of_nonneg_right (lev_shift UM UM_nn UM_big a _ 0) (ss_pos _).le
  · exact mul_le_mul_of_nonneg_left (lev_shift UA UA_nn UA_big _ _ 0) (ii_pos _).le

theorem levM_rec (n : ℕ) (hn : 2 ≤ n) : lev UM n ≤
    ∑ a ∈ Finset.Ioo 0 n, (lev UP a * ss (n-a) + ii a * lev UA (n-a)) := by
  have h : lev UM n ≤ ∑ a ∈ Finset.Ioo 0 n, ((∑ d ∈ Finset.Ioo (-(n:ℤ)) n, UP a (d + -((n - a : ℕ) : ℤ))) * ss (n-a)
      + ii a * (∑ d ∈ Finset.Ioo (-(n:ℤ)) n, UA (n-a) (d+a))) := by
    unfold lev
    refine (Finset.sum_le_sum (fun d _ => UM_rec n hn d)).trans (le_of_eq ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine h.trans (Finset.sum_le_sum fun a _ => add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right (lev_shift UP UP_nn UP_big a _ _) (ss_pos _).le
  · exact mul_le_mul_of_nonneg_left (lev_shift UA UA_nn UA_big _ _ _) (ii_pos _).le

theorem lev_one : lev UM 1 = rh ∧ lev UP 1 = rh ∧ lev UA 1 = rh := by
  have hs : Finset.Ioo (-((1:ℕ):ℤ)) ((1:ℕ):ℤ) = {0} := by decide
  have h := c_one 0
  unfold lev
  rw [hs]; simp only [Finset.sum_singleton]
  unfold UM UP UA
  rw [h.2.1, h.2.2, h.1, cI_one, cS_one]; simp
theorem lev_two (n : ℕ) (hn : 2 ≤ n) : lev UA n = lev UM n + lev UP n := by
  unfold lev; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  unfold UM UP UA; rw [cA_rec n hn, cS_two n hn]; push_cast; ring

noncomputable def sm : PowerSeries ℝ := PowerSeries.mk (lev UM)
noncomputable def sp : PowerSeries ℝ := PowerSeries.mk (lev UP)
noncomputable def so : PowerSeries ℝ := PowerSeries.mk OO

theorem lev_zero (φ : ℕ → ℤ → ℝ) : lev φ 0 = 0 := by unfold lev; simp

theorem conv_Ioo (f g : ℕ → ℝ) (hf : f 0 = 0) (hg : g 0 = 0) (n : ℕ) (hn : 1 ≤ n) :
    PowerSeries.coeff n (PowerSeries.mk f * PowerSeries.mk g) = ∑ a ∈ Finset.Ioo 0 n, f a * g (n-a) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_mk]
  symm
  refine Finset.sum_subset (fun a ha => ?_) (fun a h1 h2 => ?_)
  · rw [Finset.mem_Ioo] at ha; exact Finset.mem_range.2 (by omega)
  · rw [Finset.mem_range] at h1; rw [Finset.mem_Ioo] at h2
    rcases (show a = 0 ∨ a = n by omega) with rfl | rfl
    · rw [hf, zero_mul]
    · rw [Nat.sub_self, hg, mul_zero]

theorem QQ_mk : QQ = PowerSeries.mk (fun n => if n = 0 then 0 else ss n) := by
  ext n; rw [PowerSeries.coeff_mk]; split_ifs with h
  · subst h; simp [QQ_cc]
  · exact QQ_coeff n (by omega)

theorem s_system : LL (sp + so) (YY + sm * QQ + JJ * (sm + sp - YY)) ∧ LL sm (YY + sp * QQ + JJ * (sm + sp - YY)) := by
  have hA : sm + sp - YY = PowerSeries.mk (lev UA) := by
    ext n
    unfold sm sp YY
    rw [map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    simp only [PowerSeries.coeff_mk]
    rcases (show n = 0 ∨ n = 1 ∨ 2 ≤ n by omega) with rfl | rfl | h
    · simp [lev_zero]
    · simp [lev_one.1, lev_one.2.1, lev_one.2.2]
    · rw [lev_two n h, if_neg (by omega)]; ring
  have hY : ∀ n, PowerSeries.coeff n YY = if n = 1 then rh else 0 := by
    intro n; unfold YY; rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X]; split_ifs <;> simp
  have e0 : Finset.Ioo 0 1 = (∅ : Finset ℕ) := by decide
  rw [hA, QQ_mk]
  constructor <;> intro n
  · unfold sp so sm JJ
    rcases (show n = 0 ∨ 1 ≤ n by omega) with rfl | hn
    · have hY0 : PowerSeries.constantCoeff YY = 0 := by unfold YY; simp
      simp [lev_zero, OO, hY0]
    rw [map_add, map_add, map_add, conv_Ioo _ _ (lev_zero _) (by simp) n hn, conv_Ioo _ _ (by simp) (lev_zero _) n hn, hY]
    simp only [PowerSeries.coeff_mk]
    rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | h
    · simp [lev_one.2.1, OO, e0]
    · rw [if_neg (by omega), zero_add, ← Finset.sum_add_distrib]
      refine (levP_rec n h).trans (le_of_eq (Finset.sum_congr rfl fun a ha => ?_))
      rw [Finset.mem_Ioo] at ha
      rw [if_neg (by omega), if_neg (by omega)]
  · unfold sp sm JJ
    rcases (show n = 0 ∨ 1 ≤ n by omega) with rfl | hn
    · have hY0 : PowerSeries.constantCoeff YY = 0 := by unfold YY; simp
      simp [lev_zero, hY0]
    rw [map_add, map_add, conv_Ioo _ _ (lev_zero _) (by simp) n hn, conv_Ioo _ _ (by simp) (lev_zero _) n hn, hY]
    simp only [PowerSeries.coeff_mk]
    rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | h
    · simp [lev_one.1, e0]
    · rw [if_neg (by omega), zero_add, ← Finset.sum_add_distrib]
      refine (levM_rec n h).trans (le_of_eq (Finset.sum_congr rfl fun a ha => ?_))
      rw [Finset.mem_Ioo] at ha
      rw [if_neg (by omega), if_neg (by omega)]

theorem LL.iff {f g : PowerSeries ℝ} : LL f g ↔ NN (g - f) :=
  ⟨fun h n => by rw [map_sub]; linarith [h n], fun h n => by have := h n; rw [map_sub] at this; linarith⟩

/-- total overlap is bounded -/
theorem overlap_bdd : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, PS so n ≤ C := by
  obtain ⟨U, hU, e⟩ := renewal_exists bb bb_nn bb_cc
  obtain ⟨h1, h2⟩ := s_system
  obtain ⟨c, C, hc, hC, ha⟩ := ss_asymp
  have hhp := rh_pos
  have c2 : PowerSeries.C (2:ℝ) = 2 := map_ofNat PowerSeries.C 2
  have dg : PowerSeries.derivative ℝ gg = PowerSeries.C rh * (2 * U - 1) := by
    have h := dgg
    have h1 : (1 - bb) * PowerSeries.derivative ℝ gg = PowerSeries.C rh * (1 + bb) := by
      unfold bb; linear_combination h
    linear_combination U * h1 - PowerSeries.derivative ℝ gg * e - PowerSeries.C rh * e
  have hOn : NN so := fun n => by unfold so; rw [PowerSeries.coeff_mk]; exact OO_nn n
  have hsn : NN (sm + sp) := fun n => by
    unfold sm sp; rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    exact add_nonneg (Finset.sum_nonneg fun _ _ => UM_nn _ _) (Finset.sum_nonneg fun _ _ => UP_nn _ _)
  -- V = gg * U inverts 1 - 2 QQ - YY
  have hV : gg * U * (1 - 2 * QQ - YY) = 1 := by
    have hq := gg_quad
    unfold bb at e; unfold QQ YY
    linear_combination e - U * hq
  have h3 : LL (gg * U * so) (2 * YY * U) := by
    rw [LL.iff] at h1 h2 ⊢
    have k := (gg_nn.mul hU).mul (h1.add h2)
    have k' := k.add hsn
    refine (fun n => ?_ : NN _)
    refine (k' n).trans (le_of_eq ?_)
    congr 1
    linear_combination (sm + sp) * (gg * U * two_JJ - hV) + (2 * YY * U) * JJ_gg
  have h4 : LL (U * so) (gg * U * so) := LL.of_sub (QQ * (U * so)) (QQ_nn.mul (hU.mul hOn)) (by unfold QQ; ring)
  have h5 := h4.trans h3
  refine ⟨(4 * rh * Real.sqrt C + 4 * rh^2) / Real.sqrt c, by positivity, fun n => ?_⟩
  -- lower bound for U
  have hUl : ∀ l, PowerSeries.coeff l U * (2 * rh) = ((l:ℝ)+1) * ss (l+1) + if l = 0 then rh else 0 := by
    intro l
    have := congrArg (PowerSeries.coeff l) dg
    rw [PowerSeries.coeff_derivative, gg_coeff, PowerSeries.coeff_C_mul, map_sub, ← c2, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_one] at this
    split_ifs at this ⊢ <;> linarith
  have sq : ∀ m : ℕ, 1 ≤ m → Real.sqrt c ≤ (m * ss m) * Real.sqrt m ∧ (m * ss m) * Real.sqrt m ≤ Real.sqrt C := by
    intro m hm
    have hp := ss_pos m
    have e1 : ((m * ss m) * Real.sqrt m)^2 = ss m ^2 * (m:ℝ)^3 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]; ring
    have h0 : 0 ≤ (m * ss m) * Real.sqrt m := by positivity
    constructor
    · rw [Real.sqrt_le_left h0, e1]; exact (ha m hm).1
    · apply Real.le_sqrt_of_sq_le; rw [e1]; exact (ha m hm).2
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have hsC : 0 < Real.sqrt C := Real.sqrt_pos.2 hC
  set t := Real.sqrt ((n:ℝ)+1) with ht
  have ht0 : 0 < t := Real.sqrt_pos.2 (by positivity)
  have low : ∀ l ≤ n, Real.sqrt c / (2 * rh * t) ≤ PowerSeries.coeff l U := by
    intro l hl
    have h6 := (sq (l+1) (by omega)).1
    have h7 : Real.sqrt ((l+1:ℕ):ℝ) ≤ t := by
      have : (l:ℝ) ≤ n := by exact_mod_cast hl
      exact Real.sqrt_le_sqrt (by push_cast; linarith)
    have hp := ss_pos (l+1)
    rw [div_le_iff₀ (by positivity)]
    have h8 : ((l:ℝ)+1) * ss (l+1) ≤ PowerSeries.coeff l U * (2 * rh) := by rw [hUl]; split_ifs <;> linarith
    have h9 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ ((l+1:ℕ):ℝ) * ss (l+1) by positivity)
    have h10 := mul_le_mul_of_nonneg_right h8 ht0.le
    push_cast at h6 h9
    linarith
  have hPn := PS_nonneg hOn n
  rcases (show n = 0 ∨ 1 ≤ n by omega) with rfl | hn
  · have : PS so 0 = 0 := by unfold PS so OO; simp
    rw [this]; positivity
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h6 := h5 (m+1)
  have h7 : PowerSeries.coeff (m+1) (2 * YY * U) = ((m:ℝ)+1) * ss (m+1) + if m = 0 then rh else 0 := by
    rw [show 2 * YY * U = PowerSeries.C (2 * rh) * (PowerSeries.X * U) by unfold YY; rw [map_mul, c2]; ring,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, mul_comm, hUl]
  rw [h7] at h6
  have h8 : Real.sqrt c / (2 * rh * t) * PS so (m+1) ≤ PowerSeries.coeff (m+1) (U * so) := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    unfold PS
    rw [← Finset.sum_range_reflect, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [show m + 1 + 1 - 1 - i = m + 1 - i by omega]
    exact mul_le_mul_of_nonneg_right (low i (by omega)) (hOn _)
  have h9 := h8.trans h6
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h9
  rw [le_div_iff₀ hsc]
  have h10 := (sq (m+1) (by omega)).2
  have h11 : t ≤ 2 * Real.sqrt ((m+1:ℕ):ℝ) := by
    rw [ht, Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast
    have : (0:ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hp := ss_pos (m+1)
  have h12 : ((m:ℝ)+1) * ss (m+1) * t ≤ 2 * Real.sqrt C := by
    have := mul_le_mul_of_nonneg_left h11 (show 0 ≤ ((m+1:ℕ):ℝ) * ss (m+1) by positivity)
    push_cast at this h10 ⊢; linarith
  have h13 : (if m = 0 then rh else 0) * t ≤ 2 * rh := by
    split_ifs with h0
    · subst h0
      have : t ≤ 2 := by simpa using h11
      nlinarith
    · rw [zero_mul]; positivity
  have h14 := mul_le_mul_of_nonneg_left (add_le_add h12 h13) (show 0 ≤ 2 * rh by positivity)
  linarith

theorem sp_le : LL sp (YY + bb * sm) := by
  obtain ⟨h1, _⟩ := s_system
  have hOn : NN so := fun n => by unfold so; rw [PowerSeries.coeff_mk]; exact OO_nn n
  have h2 : LL sp (YY + sm * QQ + JJ * (sm + sp - YY)) := (LL.of_sub so hOn rfl).trans h1
  rw [LL.iff] at h2 ⊢
  have k := gg_nn.mul h2
  refine (fun n => ?_ : NN _)
  refine (k n).trans (le_of_eq ?_)
  congr 1
  unfold bb QQ
  linear_combination (-(sm + sp - YY)) * JJ_gg

theorem PS_succ_le {f : PowerSeries ℝ} (hf : NN f) {a b : ℕ} (h : a ≤ b) : PS f a ≤ PS f b :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega)) (fun i _ _ => hf i)

theorem PS_split (f : PowerSeries ℝ) {a b : ℕ} (h : a ≤ b) : PS f b = PS f a + ∑ i ∈ Finset.Ioc a b, PowerSeries.coeff i f := by
  unfold PS
  rw [← Finset.sum_union (by
    rw [Finset.disjoint_left]; intro k h1 h2
    simp only [Finset.mem_range, Finset.mem_Ioc] at h1 h2; omega)]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]; omega

theorem sm_nn : NN sm := fun n => by
  unfold sm; rw [PowerSeries.coeff_mk]; exact Finset.sum_nonneg fun _ _ => UM_nn _ _
theorem so_nn : NN so := fun n => by unfold so; rw [PowerSeries.coeff_mk]; exact OO_nn n

theorem block (M : ℕ) (hM : 1 ≤ M) : (∑ a ∈ Finset.Ioc M (2*M), lev UM a)^2 ≤ 4 * M * (PS so (4*M) - PS so (2*M)) := by
  set D := Finset.Ioo (-((2*M:ℕ):ℤ)) ((2*M:ℕ):ℤ) with hD
  set I := Finset.Ioc M (2*M) with hI
  have e1 : ∑ a ∈ I, lev UM a ≤ ∑ d ∈ D, ∑ a ∈ I, UM a d := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun a ha => ?_
    rw [hI, Finset.mem_Ioc] at ha
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioo_subset_Ioo (by omega) (by omega)) (fun _ _ _ => UM_nn _ _)
  have e0 : 0 ≤ ∑ a ∈ I, lev UM a := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun _ _ => UM_nn _ _
  have e2 : (∑ d ∈ D, ∑ a ∈ I, UM a d)^2 ≤ D.card * ∑ d ∈ D, (∑ a ∈ I, UM a d)^2 := sq_sum_le_card_mul_sum_sq
  have e3 : (D.card : ℝ) ≤ 4 * M := by
    have : D.card ≤ 4 * M := by rw [hD, Int.card_Ioo]; omega
    exact_mod_cast this
  have e4 : ∑ d ∈ D, (∑ a ∈ I, UM a d)^2 ≤ PS so (4*M) - PS so (2*M) := by
    rw [PS_split so (show 2*M ≤ 4*M by omega), add_sub_cancel_left]
    unfold so; simp only [PowerSeries.coeff_mk]; unfold OO
    -- expand the square
    have x1 : ∑ d ∈ D, (∑ a ∈ I, UM a d)^2 ≤ ∑ p ∈ I ×ˢ I, ∑ d ∈ D, UM p.1 d * UA p.2 d := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun d _ => ?_
      rw [pow_two, Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_le_sum fun p hp => ?_
      rw [Finset.mem_product, hI, Finset.mem_Ioc, Finset.mem_Ioc] at hp
      refine mul_le_mul_of_nonneg_left ?_ (UM_nn _ _)
      have h2 : UA p.2 d = UM p.2 d + UP p.2 d := by
        unfold UM UP UA; rw [cA_rec _ (by omega), cS_two _ (by omega)]; push_cast; ring
      have := UP_nn p.2 d; linarith
    refine x1.trans ?_
    have x2 : ∀ G : ℕ → ℕ → ℝ, ∑ m ∈ Finset.Ioc (2*M) (4*M), ∑ a ∈ Finset.Ioo 0 m, G m a =
        ∑ x ∈ (Finset.Ioc (2*M) (4*M)).sigma (fun m => Finset.Ioo 0 m), G x.1 x.2 := fun G => Finset.sum_sigma' _ _ _
    rw [x2 (fun m a => ∑ d ∈ Finset.Ioo (-(m:ℤ)) m, UM a d * UA (m-a) d)]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (s := (I ×ˢ I).image (fun p : ℕ × ℕ => (⟨p.1 + p.2, p.1⟩ : (_ : ℕ) × ℕ))) ?_ ?_)
    · rw [Finset.sum_image (fun p _ q _ h => by
        simp only [Sigma.mk.injEq, heq_eq_eq] at h; ext <;> omega)]
      refine Finset.sum_le_sum fun p hp => ?_
      simp only [Nat.add_sub_cancel_left]
      rw [Finset.mem_product, hI, Finset.mem_Ioc, Finset.mem_Ioc] at hp
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioo_subset_Ioo (by push_cast; omega) (by push_cast; omega))
        (fun _ _ _ => mul_nonneg (UM_nn _ _) (UA_nn _ _))
    · intro x hx
      simp only [Finset.mem_image, Finset.mem_product, hI, Finset.mem_Ioc] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      simp only [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_Ioo]; omega
    · intro x _ _
      exact Finset.sum_nonneg fun _ _ => mul_nonneg (UM_nn _ _) (UA_nn _ _)
  have e5 : 0 ≤ ∑ d ∈ D, (∑ a ∈ I, UM a d)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc _ ≤ (∑ d ∈ D, ∑ a ∈ I, UM a d)^2 := pow_le_pow_left₀ e0 e1 2
    _ ≤ _ := e2
    _ ≤ 4 * M * ∑ d ∈ D, (∑ a ∈ I, UM a d)^2 := mul_le_mul_of_nonneg_right e3 e5
    _ ≤ _ := mul_le_mul_of_nonneg_left e4 (by positivity)

/-- vanishing occupancy: `Σ_{a ≤ N} rho^a Σ_d (hit counts) = o(√N)` -/
theorem occupancy (η : ℝ) (hη : 0 < η) : ∃ N0 : ℕ, ∀ N ≥ N0, PS sm N + PS sp N ≤ η * Real.sqrt N := by
  obtain ⟨C, hC, hb⟩ := overlap_bdd
  have hmono : Monotone (PS so) := fun a b h => PS_succ_le so_nn h
  have hconv := tendsto_atTop_ciSup hmono ⟨C, by rintro _ ⟨n, rfl⟩; exact hb n⟩
  set S := ⨆ i, PS so i
  have hS : ∀ n, PS so n ≤ S := fun n => le_ciSup ⟨C, by rintro _ ⟨n, rfl⟩; exact hb n⟩ n
  set δ := η / 48 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨M0, hM0⟩ := (hconv.eventually (lt_mem_nhds (show S - δ^2 < S by have := pow_pos hδ0 2; linarith))).exists_forall_of_atTop
  have hY : ∀ M, M0 ≤ M → 1 ≤ M → ∑ a ∈ Finset.Ioc M (2*M), lev UM a ≤ 2 * δ * Real.sqrt M := by
    intro M h1 h2
    have := block M h2
    have h3 := hM0 (2*M) (by omega)
    have h4 := hS (4*M)
    have h5 : (∑ a ∈ Finset.Ioc M (2*M), lev UM a)^2 ≤ (2 * δ * Real.sqrt M)^2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg M)]
      refine this.trans ?_
      have : (4:ℝ) * M * (PS so (4*M) - PS so (2*M)) ≤ 4 * M * δ^2 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    exact le_of_sq_le_sq h5 (by positivity) |> fun h => h
  set K := PS sm (2 * M0 + 3) with hK
  have hKn : 0 ≤ K := PS_nonneg sm_nn _
  have main : ∀ N, PS sm N ≤ K + 10 * δ * Real.sqrt N := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      rcases Nat.lt_or_ge (2*M0+3) N with h | h
      · set M := (N+1)/2 with hM
        have hM1 : M < N := by omega
        have h1 := ih M hM1
        have h2 := hY M (by omega) (by omega)
        have h3 : PS sm N ≤ PS sm M + ∑ a ∈ Finset.Ioc M (2*M), lev UM a := by
          refine (PS_succ_le sm_nn (show N ≤ 2*M by omega)).trans (le_of_eq ?_)
          rw [PS_split sm (show M ≤ 2*M by omega)]
          congr 1
          exact Finset.sum_congr rfl fun a _ => by unfold sm; rw [PowerSeries.coeff_mk]
        have h4 : 12 * Real.sqrt M ≤ 10 * Real.sqrt N := by
          have s1 := Real.sq_sqrt (Nat.cast_nonneg M : (0:ℝ) ≤ M)
          have s2 := Real.sq_sqrt (Nat.cast_nonneg N : (0:ℝ) ≤ N)
          have hh : 2 * (M:ℝ) ≤ N + 1 := by exact_mod_cast (show 2 * M ≤ N + 1 by omega)
          have hN : (4:ℝ) ≤ N := by exact_mod_cast (show 4 ≤ N by omega)
          refine le_of_sq_le_sq ?_ (by positivity)
          rw [mul_pow, mul_pow, s1, s2]; linarith
        have h5 := mul_le_mul_of_nonneg_left h4 hδ0.le
        linarith
      · have := PS_succ_le sm_nn h
        have : 0 ≤ 10 * δ * Real.sqrt N := by positivity
        linarith
  obtain ⟨N1, hN1⟩ := exists_nat_gt (((2 * K + rh) / (η/2))^2)
  refine ⟨N1, fun N hN => ?_⟩
  have h1 := main N
  have h2 : PS sp N ≤ rh + PS sm N := by
    refine (PS_mono sp_le N).trans ?_
    rw [PS_add]
    have a1 : PS YY N ≤ rh := by
      unfold YY; rw [PS_C_mul]
      have : PS PowerSeries.X N ≤ 1 := by
        unfold PS; simp only [PowerSeries.coeff_X]; rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
      exact mul_le_of_le_one_right rh_pos.le this
    have a2 := PS_mul bb_nn sm_nn N
    have a3 := mul_le_of_le_one_left (PS_nonneg sm_nn N) (bb_mass N)
    linarith
  have h3 : (2 * K + rh) / (η/2) ≤ Real.sqrt N := by
    apply Real.le_sqrt_of_sq_le
    have : (N1:ℝ) ≤ N := by exact_mod_cast hN
    linarith
  rw [div_le_iff₀ (by positivity)] at h3
  have h4 : 20 * δ * Real.sqrt N ≤ η / 2 * Real.sqrt N := mul_le_mul_of_nonneg_right (by rw [hδ]; linarith) (Real.sqrt_nonneg _)
  linarith

/-! positivity and relocation -/
theorem cP_ge (n a : ℕ) (ha : 0 < a) (hn : a < n) (d : ℤ) : cM a d * cA (n-a) d ≤ cP n d := by
  rw [cP_rec n (by omega) d]
  exact Finset.single_le_sum (f := fun a => cM a d * cA (n-a) d) (fun _ _ => Nat.zero_le _) (Finset.mem_Ioo.2 ⟨ha, hn⟩)
theorem cM_ge (n a : ℕ) (ha : 0 < a) (hn : a < n) (d : ℤ) : cP a (d - ((n - a : ℕ) : ℤ)) * cA (n - a) (d + a) ≤ cM n d := by
  rw [cM_rec n (by omega) d]
  exact Finset.single_le_sum (f := fun a : ℕ => cP a (d - ((n - a : ℕ) : ℤ)) * cA (n - a) (d + a)) (fun _ _ => Nat.zero_le _) (Finset.mem_Ioo.2 ⟨ha, hn⟩)

theorem pos_ne (n : ℕ) (hn : 1 ≤ n) (d : ℤ) (hd : d ≠ 0) : 0 < cP n d ∧ 0 < cA n d := by
  have h1 := c_one d
  rw [if_neg hd] at h1
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | h
    · rw [zero_add, h1.2.2, h1.1]; exact ⟨one_pos, one_pos⟩
    · have h2 := ih h
      have h3 := cP_ge (n+1) 1 one_pos (by omega) d
      rw [h1.2.1, h1.1, one_mul, Nat.add_sub_cancel] at h3
      have h4 := cA_rec (n+1) (by omega) d
      constructor <;> omega

theorem posA (n : ℕ) (hn : 1 ≤ n) (d : ℤ) (h : 2 ≤ n ∨ d ≠ 0) : 0 < cA n d := by
  by_cases hd : d = 0
  · subst hd
    have hn2 : 2 ≤ n := by omega
    have h3 := cM_ge n 1 one_pos (by omega) 0
    have p1 := (pos_ne 1 le_rfl (0 - ((n-1:ℕ):ℤ)) (by omega)).1
    have p2 := (pos_ne (n-1) (by omega) (0 + ((1:ℕ):ℤ)) (by omega)).2
    have h4 := cA_rec n hn2 0
    have := Nat.mul_pos p1 p2
    omega
  · exact (pos_ne n hn d hd).2

theorem posM (n : ℕ) (hn : 1 ≤ n) (d : ℤ) (h : 3 ≤ n ∨ 2 ≤ |d|) : 0 < cM n d := by
  rcases le_or_gt (n:ℤ) |d| with hb | hb
  · rw [cM_big n d hb]; exact cI_pos n
  have hn3 : 3 ≤ n := by omega
  by_cases h1 : d - ((n-1:ℕ):ℤ) = 0
  · refine lt_of_lt_of_le (Nat.mul_pos (pos_ne 2 (by omega) _ ?_).1 (posA (n-2) (by omega) _ ?_)) (cM_ge n 2 (by omega) (by omega) d)
    · omega
    · right; omega
  · refine lt_of_lt_of_le (Nat.mul_pos (pos_ne 1 (by omega) _ h1).1 (posA (n-1) (by omega) _ ?_)) (cM_ge n 1 (by omega) (by omega) d)
    left; omega

theorem posP (n : ℕ) (hn : 1 ≤ n) (d : ℤ) (h : 4 ≤ n ∨ d ≠ 0) : 0 < cP n d := by
  by_cases hd : d = 0
  · subst hd
    rcases (show n = 4 ∨ 5 ≤ n by omega) with rfl | h5
    · have h2 : 0 < cM 2 0 := by
        refine lt_of_lt_of_le (Nat.mul_pos (pos_ne 1 le_rfl _ ?_).1 (pos_ne 1 le_rfl _ ?_).2) (cM_ge 2 1 one_pos (by omega) 0) <;> simp
      exact lt_of_lt_of_le (Nat.mul_pos h2 (posA 2 (by omega) 0 (Or.inl le_rfl))) (cP_ge 4 2 (by omega) (by omega) 0)
    · exact lt_of_lt_of_le (Nat.mul_pos (posM 3 (by omega) 0 (Or.inl le_rfl)) (posA (n-3) (by omega) 0 (by omega))) (cP_ge n 3 (by omega) (by omega) 0)
  · exact (pos_ne n hn d hd).1

/-- size ratios are bounded -/
theorem ratio_const (b : ℕ) : ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, b < n → (cS n : ℝ) ≤ K * cS (n-b) := by
  obtain ⟨c, C, hc, hC, h⟩ := ss_asymp
  have hr := rh_pos
  refine ⟨Real.sqrt (C/c) / rh ^ b, by positivity, fun n hn => ?_⟩
  have p1 := ss_pos n; have p2 := ss_pos (n-b)
  have h1 := (h n (by omega)).2
  have h2 := (h (n-b) (by omega)).1
  have hm : (0:ℝ) < (n-b:ℕ) := by exact_mod_cast (show 0 < n - b by omega)
  have hmn : ((n-b:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n b
  have h3 : ss n ≤ Real.sqrt (C/c) * ss (n-b) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h4 : ss n ^2 * ((n-b:ℕ):ℝ)^3 ≤ C := le_trans (by gcongr) h1
    have h5 : c * (ss n ^2 * ((n-b:ℕ):ℝ)^3) ≤ (C * ss (n-b)^2) * ((n-b:ℕ):ℝ)^3 := by
      have := mul_le_mul h4 h2 hc.le hC.le
      linarith
    have h6 : c * ss n ^ 2 ≤ C * ss (n-b)^2 := by
      refine le_of_mul_le_mul_right ?_ (show 0 < ((n-b:ℕ):ℝ)^3 by positivity)
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
  unfold ss at h3
  rw [show rh ^ n = rh ^ (n-b) * rh ^ b by rw [← pow_add]; congr 1; omega] at h3
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (pow_pos hr (n-b))
  linarith

theorem log_step {x X q y Y K : ℝ} (hX : 0 < X) (hq : 1 ≤ q) (hy : 0 < y) (hY : 0 < Y) (hK : 0 < K)
    (h1 : q * y ≤ x) (h2 : X ≤ K * Y) : - Real.log (x / X) ≤ - Real.log (y / Y) + Real.log K := by
  have hx : 0 < x := lt_of_lt_of_le (by positivity) h1
  have : y / Y ≤ K * (x / X) := by
    rw [div_le_iff₀ hY, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hX]
    have h3 : y ≤ x := le_trans (by nlinarith) h1
    calc y * X ≤ x * (K * Y) := mul_le_mul h3 h2 hX.le hx.le
      _ = _ := by ring
  have h4 := Real.log_le_log (div_pos hy hY) this
  rw [Real.log_mul hK.ne' (div_pos hx hX).ne'] at h4
  linarith

/-- relocation: `lA (n,d)` against `lA (n-b, d+b)` -/
theorem reloc_A (b : ℕ) (hb : 0 < b) : ∃ K : ℝ, ∀ n : ℕ, ∀ d : ℤ, b < n → (b:ℤ) ≤ |d - ((n-b:ℕ):ℤ)| → (2 ≤ n - b ∨ d + b ≠ 0) →
    lA n d ≤ lA (n-b) (d+b) + K := by
  obtain ⟨K, hK, h⟩ := ratio_const b
  refine ⟨Real.log K, fun n d hn hd hp => ?_⟩
  have h1 := cM_ge n b hb hn d
  rw [cP_big b _ hd] at h1
  have h2 := cA_rec n (by omega) d
  have h3 := posA (n-b) (by omega) (d+b) hp
  unfold lA
  refine log_step (q := (cI b : ℝ)) (by exact_mod_cast cS_pos n) (by exact_mod_cast cI_pos b) (by exact_mod_cast h3)
    (by exact_mod_cast cS_pos (n-b)) hK (by exact_mod_cast (show cI b * cA (n-b) (d+b) ≤ cA n d by omega)) (h n hn)

theorem cI_le_cS (n : ℕ) : cI n ≤ cS n := by
  rcases (show n = 0 ∨ n = 1 ∨ 2 ≤ n by omega) with rfl | rfl | h
  · rw [cS_zero]; unfold cI; rw [(c_zero _).2.1]
  · rw [cI_one, cS_one]
  · rw [cS_two n h]; omega

/-- `P`-type nodes at displacement 0, ±1 -/
theorem reloc_P : ∃ K : ℝ, ∀ n : ℕ, ∀ d : ℤ, 5 ≤ n → lP n d ≤ lA (n-3) d + K := by
  obtain ⟨K, hK, h⟩ := ratio_const 3
  refine ⟨Real.log K, fun n d hn => ?_⟩
  have h1 := cP_ge n 3 (by omega) (by omega) d
  have h2 := posM 3 (by omega) d (Or.inl le_rfl)
  have h3 := posA (n-3) (by omega) d (by omega)
  unfold lP lA
  refine log_step (q := (cM 3 d : ℝ)) (by exact_mod_cast cI_pos n) (by exact_mod_cast h2) (by exact_mod_cast h3)
    (by exact_mod_cast cS_pos (n-3)) hK (by exact_mod_cast h1) (le_trans (by exact_mod_cast cI_le_cS n) (h n (by omega)))

/-- `M`-type nodes near the corner have bounded cost -/
theorem corner_M : ∃ K : ℝ, ∀ n : ℕ, ∀ d : ℤ, 8 ≤ n → (n:ℤ) - 3 ≤ |d| → lM n d ≤ K := by
  obtain ⟨K, hK, h⟩ := ratio_const 4
  refine ⟨Real.log (2 * K), fun n d hn hd => ?_⟩
  have hn0 : (0:ℝ) < cI n := by exact_mod_cast cI_pos n
  have hm0 : (0:ℝ) < cS (n-4) := by exact_mod_cast cS_pos (n-4)
  have hr := h n (by omega)
  have hI : (cI n : ℝ) ≤ K * cS (n-4) := le_trans (by exact_mod_cast cI_le_cS n) hr
  have key : cS (n-4) ≤ 2 * cM n d := by
    rcases le_total 0 d with h0 | h0
    · rw [abs_of_nonneg h0] at hd
      have h1 := cM_ge n 4 (by omega) (by omega) d
      rw [cA_big (n-4) _ (by rw [abs_of_nonneg] <;> push_cast <;> omega)] at h1
      have h2 := posP 4 (by omega) (d - ((n-4:ℕ):ℤ)) (Or.inl le_rfl)
      nlinarith [Nat.mul_le_mul_right (cS (n-4)) h2]
    · rw [abs_of_nonpos h0] at hd
      have h1 := cM_ge n (n-4) (by omega) (by omega) d
      have e : n - (n-4) = 4 := by omega
      rw [e, cP_big (n-4) _ (by rw [abs_of_nonpos] <;> push_cast <;> omega)] at h1
      have h2 := posA 4 (by omega) (d + ((n-4:ℕ):ℤ)) (Or.inl (by omega))
      have h3 := cS_two (n-4) (by omega)
      nlinarith [Nat.mul_le_mul_left (cI (n-4)) h2]
  have hk : (cS (n-4) : ℝ) ≤ 2 * cM n d := by exact_mod_cast key
  have hM : (0:ℝ) < cM n d := by linarith
  unfold lM
  rw [← Real.log_inv, inv_div]
  refine Real.log_le_log (by positivity) ?_
  rw [div_le_iff₀ hM]
  have := mul_le_mul_of_nonneg_left hk hK.le
  linarith

/-! the unrolled system for `lP`, `lM` -/
noncomputable def el (φ : ℕ → ℤ → ℝ) : RR :=
  PowerSeries.mk fun n => ∑ d ∈ Finset.Ioo (-(n:ℤ)) n, LaurentPolynomial.C (φ n d) * LaurentPolynomial.T d
theorem cf_el (φ : ℕ → ℤ → ℝ) (n : ℕ) (d : ℤ) : cf n d (el φ) = if |d| < (n:ℤ) then φ n d else 0 := by
  unfold cf el
  rw [PowerSeries.coeff_mk, lp_sum_coeff]
  simp only [CT_coeff]
  rw [Finset.sum_ite_eq']
  exact if_congr (by rw [Finset.mem_Ioo, abs_lt]) rfl rfl
theorem el_nn {φ : ℕ → ℤ → ℝ} (h : ∀ n d, 0 ≤ φ n d) : N2 (el φ) := fun n d => by
  rw [cf_el]; split_ifs; exacts [h n d, le_rfl]
theorem cf_el' {φ : ℕ → ℤ → ℝ} (hb : ∀ (n : ℕ) (d : ℤ), (n:ℤ) ≤ |d| → φ n d = 0) (n : ℕ) (d : ℤ) : cf n d (el φ) = φ n d := by
  rw [cf_el]; split_ifs with h
  · rfl
  · exact (hb n d (not_lt.1 h)).symm

theorem log_ratio_nn (x y : ℕ) (h : x ≤ y) : 0 ≤ - Real.log ((x:ℝ)/y) := by
  have : (x:ℝ)/y ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast h) (Nat.cast_nonneg y)
  have := Real.log_nonpos (by positivity) this
  linarith

noncomputable def wP (n : ℕ) (d : ℤ) : ℝ := ii n * lP n d
noncomputable def wM (n : ℕ) (d : ℤ) : ℝ := ii n * lM n d
theorem wP_nn (n : ℕ) (d : ℤ) : 0 ≤ wP n d := mul_nonneg (ii_pos n).le (log_ratio_nn _ _ (c_le n d).2.1)
theorem wM_nn (n : ℕ) (d : ℤ) : 0 ≤ wM n d := mul_nonneg (ii_pos n).le (log_ratio_nn _ _ (c_le n d).1)
theorem wP_big (n : ℕ) (d : ℤ) (h : (n:ℤ) ≤ |d|) : wP n d = 0 := by
  unfold wP lP; rw [cP_big n d h, div_self (by exact_mod_cast (cI_pos n).ne')]; simp
theorem wM_big (n : ℕ) (d : ℤ) (h : (n:ℤ) ≤ |d|) : wM n d = 0 := by
  unfold wM lM; rw [cM_big n d h, div_self (by exact_mod_cast (cI_pos n).ne')]; simp

/-- `s_b lA(b,e) ≤ wM + wP` away from the bad small cases -/
theorem wA_le (b : ℕ) (hb : 1 ≤ b) (e : ℤ) (h : 4 ≤ b ∨ 2 ≤ |e| ∨ (b ≠ 2 ∧ e ≠ 0)) : ss b * lA b e ≤ wM b e + wP b e := by
  rcases (show b = 1 ∨ 2 ≤ b by omega) with rfl | hb2
  · have he : e ≠ 0 := by rintro rfl; simp at h
    have : lA 1 e = 0 := by
      unfold lA; rw [cA_big 1 e (by have := abs_pos.2 he; push_cast; omega), div_self (by exact_mod_cast (cS_pos 1).ne')]; simp
    rw [this, mul_zero]; exact add_nonneg (wM_nn _ _) (wP_nn _ _)
  · have hM := posM b hb e (by omega)
    have hP := posP b hb e (by
      rcases h with h | h | h
      · exact Or.inl h
      · right; rintro rfl; simp at h
      · exact Or.inr h.2)
    have h1 := mul_le_mul_of_nonneg_left (lA_le b hb2 e hM hP) (ss_pos b).le
    rw [ss_ii b hb2] at h1 ⊢
    unfold wM wP; linarith

noncomputable def tr (N : ℕ) (φ : ℕ → ℤ → ℝ) (n : ℕ) (d : ℤ) : ℝ := if N < n then φ n d else 0
noncomputable def sP (N : ℕ) (n : ℕ) (d : ℤ) : ℝ := if N < n then
  (if |d| ≤ 1 then wP n d else ∑ a ∈ Finset.Ioo 0 n, ((if a ≤ N then wM a d * ss (n-a) else 0) +
    (if n - a ≤ N then ii a * (wM (n-a) d + wP (n-a) d) else 0))) else 0
noncomputable def sM (N : ℕ) (n : ℕ) (d : ℤ) : ℝ := if N < n then
  (if (n:ℤ) - 3 ≤ |d| then wM n d else ∑ a ∈ Finset.Ioo 0 n, ((if a ≤ N then wP a (d - ((n-a:ℕ):ℤ)) * ss (n-a) else 0) +
    (if n - a ≤ N then ii a * (wM (n-a) (d+a) + wP (n-a) (d+a)) else 0))) else 0

theorem tr_nn (N : ℕ) {φ : ℕ → ℤ → ℝ} (h : ∀ n d, 0 ≤ φ n d) (n : ℕ) (d : ℤ) : 0 ≤ tr N φ n d := by
  unfold tr; split_ifs; exacts [h n d, le_rfl]
theorem tr_big (N : ℕ) {φ : ℕ → ℤ → ℝ} (hb : ∀ (n : ℕ) (d : ℤ), (n:ℤ) ≤ |d| → φ n d = 0) (n : ℕ) (d : ℤ) (h : (n:ℤ) ≤ |d|) : tr N φ n d = 0 := by
  unfold tr; split_ifs; exacts [hb n d h, rfl]
theorem ite_nn (p : Prop) [Decidable p] {x : ℝ} (h : 0 ≤ x) : 0 ≤ if p then x else 0 := by split_ifs; exacts [h, le_rfl]
theorem sP_nn (N n : ℕ) (d : ℤ) : 0 ≤ sP N n d := by
  unfold sP; refine ite_nn _ ?_
  split_ifs
  · exact wP_nn _ _
  · exact Finset.sum_nonneg fun a _ => add_nonneg (ite_nn _ (mul_nonneg (wM_nn _ _) (ss_pos _).le))
      (ite_nn _ (mul_nonneg (ii_pos _).le (add_nonneg (wM_nn _ _) (wP_nn _ _))))
theorem sM_nn (N n : ℕ) (d : ℤ) : 0 ≤ sM N n d := by
  unfold sM; refine ite_nn _ ?_
  split_ifs
  · exact wM_nn _ _
  · exact Finset.sum_nonneg fun a _ => add_nonneg (ite_nn _ (mul_nonneg (wP_nn _ _) (ss_pos _).le))
      (ite_nn _ (mul_nonneg (ii_pos _).le (add_nonneg (wM_nn _ _) (wP_nn _ _))))

/-- a convolution coefficient dominates the sum over `0 < a < n` -/
theorem conv_ge (s : ℤ) {f : PowerSeries ℝ} (hf : NN f) {g : RR} (hg : N2 g) (n : ℕ) (d : ℤ) :
    ∑ a ∈ Finset.Ioo 0 n, PowerSeries.coeff a f * cf (n-a) (d - a * s) g ≤ cf n d (io s f * g) := by
  rw [cf_io_mul]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) (fun i _ _ => mul_nonneg (hf i) (hg _ _))
  rw [Finset.mem_Ioo] at ha; exact Finset.mem_range.2 (by omega)

theorem reflect_Ioo (f : ℕ → ℝ) (n : ℕ) : ∑ a ∈ Finset.Ioo 0 n, f a = ∑ a ∈ Finset.Ioo 0 n, f (n-a) := by
  refine Finset.sum_bij' (fun a _ => n - a) (fun a _ => n - a) ?_ ?_ ?_ ?_ ?_
  · intro a ha; rw [Finset.mem_Ioo] at ha ⊢; omega
  · intro a ha; rw [Finset.mem_Ioo] at ha ⊢; omega
  · intro a ha; rw [Finset.mem_Ioo] at ha; omega
  · intro a ha; rw [Finset.mem_Ioo] at ha; omega
  · intro a ha; rw [Finset.mem_Ioo] at ha; congr 1; omega

theorem weight_eq (n a : ℕ) (ha : a < n) (x y : ℝ) : ii n * (ww n a * (x + y)) = (ii a * x) * ss (n-a) + ii a * (ss (n-a) * y) := by
  have h3 : (cI n : ℝ) ≠ 0 := by exact_mod_cast (cI_pos n).ne'
  unfold ww ii ss
  rw [show rh ^ n = rh ^ a * rh ^ (n-a) by rw [← pow_add]; congr 1; omega]
  field_simp

theorem split_ite (N m : ℕ) (x : ℝ) (φ : ℕ → ℤ → ℝ) (e : ℤ) : x * φ m e = (if m ≤ N then x * φ m e else 0) + x * tr N φ m e := by
  unfold tr; split_ifs <;> first | omega | simp

theorem JJ_coeff (a : ℕ) (h : 0 < a) : PowerSeries.coeff a JJ = ii a := by
  unfold JJ; rw [PowerSeries.coeff_mk, if_neg (by omega)]

theorem sysP (N : ℕ) (hN : 1 ≤ N) : L2 (el (tr N wP)) (el (sP N) + el (tr N wM) * io 0 QQ + io 0 JJ * (el (tr N wM) + el (tr N wP))) := by
  intro n d
  have nP := el_nn (tr_nn N wP_nn); have nM := el_nn (tr_nn N wM_nn)
  have r1 := (el_nn (sP_nn N)) n d
  have g1 := conv_ge 0 QQ_nn nM n d
  have g2 := conv_ge 0 JJ_nn (nM.add nP) n d
  have r2 := ((io_nn 0 QQ_nn).mul nM) n d
  have r3 := ((io_nn 0 JJ_nn).mul (nM.add nP)) n d
  rw [cf_add, cf_add, mul_comm (el (tr N wM))]
  rw [cf_el]
  split_ifs with hd
  swap
  · linarith
  by_cases hn : N < n
  swap
  · have e1 : tr N wP n d = 0 := by unfold tr; rw [if_neg hn]
    linarith
  rw [cf_el, if_pos hd]
  unfold sP; rw [if_pos hn]
  have e0 : tr N wP n d = wP n d := by unfold tr; rw [if_pos hn]
  rw [e0]
  split_ifs with h1
  · linarith
  push Not at h1
  have hrec : wP n d ≤ ∑ a ∈ Finset.Ioo 0 n, (wM a d * ss (n-a) + ii a * (wM (n-a) d + wP (n-a) d)) := by
    have h := mul_le_mul_of_nonneg_left (lP_le n (by omega) d (fun a ha => by
      rw [Finset.mem_Ioo] at ha
      exact ⟨posM a (by omega) d (Or.inr (by omega)), posA (n-a) (by omega) d (Or.inr (by rintro rfl; simp at h1))⟩)) (ii_pos n).le
    refine h.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha => ?_
    rw [Finset.mem_Ioo] at ha
    rw [weight_eq n a ha.2]
    exact add_le_add (le_of_eq rfl) (mul_le_mul_of_nonneg_left (wA_le (n-a) (by omega) d (Or.inr (Or.inl (by omega)))) (ii_pos a).le)
  have big : ∑ a ∈ Finset.Ioo 0 n, (tr N wM a d * ss (n-a) + ii a * (tr N wM (n-a) d + tr N wP (n-a) d)) ≤
      cf n d (io 0 QQ * el (tr N wM)) + cf n d (io 0 JJ * (el (tr N wM) + el (tr N wP))) := by
    refine le_trans (le_of_eq ?_) (add_le_add g1 g2)
    rw [reflect_Ioo (fun a => PowerSeries.coeff a QQ * cf (n-a) (d - a * 0) (el (tr N wM))), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_Ioo] at ha
    rw [QQ_coeff _ (by omega), JJ_coeff a ha.1, cf_add, cf_el' (tr_big N wM_big), cf_el' (tr_big N wM_big), cf_el' (tr_big N wP_big),
      show n - (n - a) = a by omega]
    simp only [mul_zero, sub_zero]; ring
  have spl : ∑ a ∈ Finset.Ioo 0 n, (wM a d * ss (n-a) + ii a * (wM (n-a) d + wP (n-a) d)) =
      ∑ a ∈ Finset.Ioo 0 n, ((if a ≤ N then wM a d * ss (n-a) else 0) + (if n - a ≤ N then ii a * (wM (n-a) d + wP (n-a) d) else 0))
      + ∑ a ∈ Finset.Ioo 0 n, (tr N wM a d * ss (n-a) + ii a * (tr N wM (n-a) d + tr N wP (n-a) d)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold tr; split_ifs <;> first | omega | ring
  linarith

theorem sysM (N : ℕ) (hN : 4 ≤ N) : L2 (el (tr N wM)) (el (sM N) + el (tr N wP) * io 1 QQ + io (-1) JJ * (el (tr N wM) + el (tr N wP))) := by
  intro n d
  have nP := el_nn (tr_nn N wP_nn); have nM := el_nn (tr_nn N wM_nn)
  have r1 := (el_nn (sM_nn N)) n d
  have g1 := conv_ge 1 QQ_nn nP n d
  have g2 := conv_ge (-1) JJ_nn (nM.add nP) n d
  have r2 := ((io_nn 1 QQ_nn).mul nP) n d
  have r3 := ((io_nn (-1) JJ_nn).mul (nM.add nP)) n d
  rw [cf_add, cf_add, mul_comm (el (tr N wP))]
  rw [cf_el]
  split_ifs with hd
  swap
  · linarith
  by_cases hn : N < n
  swap
  · have e1 : tr N wM n d = 0 := by unfold tr; rw [if_neg hn]
    linarith
  rw [cf_el, if_pos hd]
  unfold sM; rw [if_pos hn]
  have e0 : tr N wM n d = wM n d := by unfold tr; rw [if_pos hn]
  rw [e0]
  split_ifs with h1
  · linarith
  push Not at h1
  have hab := abs_lt.1 h1
  have hrec : wM n d ≤ ∑ a ∈ Finset.Ioo 0 n, (wP a (d - ((n-a:ℕ):ℤ)) * ss (n-a) + ii a * (wM (n-a) (d+a) + wP (n-a) (d+a))) := by
    have h := mul_le_mul_of_nonneg_left (lM_le n (by omega) d (fun a ha => by
      rw [Finset.mem_Ioo] at ha
      exact ⟨posP a (by omega) _ (by omega), posA (n-a) (by omega) _ (by omega)⟩)) (ii_pos n).le
    refine h.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha => ?_
    rw [Finset.mem_Ioo] at ha
    rw [weight_eq n a ha.2]
    refine add_le_add (le_of_eq rfl) (mul_le_mul_of_nonneg_left (wA_le (n-a) (by omega) (d+a) ?_) (ii_pos a).le)
    by_cases h4 : 4 ≤ n - a
    · exact Or.inl h4
    · by_cases h5 : n - a = 2
      · right; left
        rw [le_abs]; left; omega
      · exact Or.inr (Or.inr ⟨h5, by omega⟩)
  have big : ∑ a ∈ Finset.Ioo 0 n, (tr N wP a (d - ((n-a:ℕ):ℤ)) * ss (n-a) + ii a * (tr N wM (n-a) (d+a) + tr N wP (n-a) (d+a))) ≤
      cf n d (io 1 QQ * el (tr N wP)) + cf n d (io (-1) JJ * (el (tr N wM) + el (tr N wP))) := by
    refine le_trans (le_of_eq ?_) (add_le_add g1 g2)
    rw [reflect_Ioo (fun a => PowerSeries.coeff a QQ * cf (n-a) (d - a * 1) (el (tr N wP))), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_Ioo] at ha
    rw [QQ_coeff _ (by omega), JJ_coeff a ha.1, cf_add, cf_el' (tr_big N wP_big), cf_el' (tr_big N wM_big), cf_el' (tr_big N wP_big),
      show n - (n - a) = a by omega, mul_one, show d - (a:ℤ) * -1 = d + a by ring]
    ring
  have spl : ∑ a ∈ Finset.Ioo 0 n, (wP a (d - ((n-a:ℕ):ℤ)) * ss (n-a) + ii a * (wM (n-a) (d+a) + wP (n-a) (d+a))) =
      ∑ a ∈ Finset.Ioo 0 n, ((if a ≤ N then wP a (d - ((n-a:ℕ):ℤ)) * ss (n-a) else 0) + (if n - a ≤ N then ii a * (wM (n-a) (d+a) + wP (n-a) (d+a)) else 0))
      + ∑ a ∈ Finset.Ioo 0 n, (tr N wP a (d - ((n-a:ℕ):ℤ)) * ss (n-a) + ii a * (tr N wM (n-a) (d+a) + tr N wP (n-a) (d+a))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold tr; split_ifs <;> first | omega | ring
  linarith

/-! combining: Green-function bound for the truncated `wP` -/
theorem cf_sum {ι : Type*} (s : Finset ι) (f : ι → RR) (n : ℕ) (d : ℤ) : cf n d (∑ i ∈ s, f i) = ∑ i ∈ s, cf n d (f i) := by
  unfold cf; rw [map_sum, lp_sum_coeff]

/-- support of a series: displacement at most size -/
def Sup (f : RR) : Prop := ∀ (n : ℕ) (d : ℤ), (n:ℤ) < |d| → cf n d f = 0
theorem Sup.add {f g : RR} (hf : Sup f) (hg : Sup g) : Sup (f + g) := fun n d h => by
  rw [cf_add, hf n d h, hg n d h, add_zero]
theorem Sup.io_mul (s : ℤ) (hs : |s| ≤ 1) (f : PowerSeries ℝ) {g : RR} (hg : Sup g) : Sup (io s f * g) := fun n d h => by
  rw [cf_io_mul]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [hg _ _ ?_, mul_zero]
  have h1 : |d| ≤ |d - i * s| + |(i:ℤ) * s| := by
    have := abs_add_le (d - i * s) (i * s); rwa [sub_add_cancel] at this
  have h2 : |(i:ℤ) * s| ≤ i := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℤ) ≤ i)]
    exact mul_le_of_le_one_right (by positivity) hs
  omega
theorem Sup.el (φ : ℕ → ℤ → ℝ) : Sup (el φ) := fun n d h => by rw [cf_el, if_neg (by omega)]

/-- total source -/
noncomputable def C0 (N : ℕ) : RR := io 0 gg * el (sP N) + io 0 bb * io (-1) gg * el (sM N)
theorem C0_nn (N : ℕ) : N2 (C0 N) := ((io_nn 0 gg_nn).mul (el_nn (sP_nn N))).add
  (((io_nn 0 bb_nn).mul (io_nn (-1) gg_nn)).mul (el_nn (sM_nn N)))
theorem C0_sup (N : ℕ) : Sup (C0 N) := by
  unfold C0; rw [mul_assoc]
  exact ((Sup.el _).io_mul 0 (by simp) _).add (((Sup.el _).io_mul (-1) (by simp) _).io_mul 0 (by simp) _)

/-- high powers of `z` do not reach small sizes -/
theorem z_high (K n : ℕ) (hn : n < K) (d : ℤ) (c : RR) (hc : Sup c) :
    cf n d (((io 1 gg * io (-1) gg - 1) * io 0 bb) ^ K * c) = 0 := by
  -- truncate the support box at `n`
  rw [ab_expand]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [cf_triple]
  rw [Finset.sum_eq_zero, mul_zero]
  intro i _
  rw [Finset.sum_eq_zero, mul_zero]
  intro j _
  rw [Finset.sum_eq_zero, mul_zero]
  intro l hl
  rw [Finset.mem_range] at hl
  rw [bb_pow_low K l (by omega), zero_mul]

/-- restrict a series to sizes `≤ n` -/
noncomputable def cutt (n : ℕ) (c : RR) : RR := PowerSeries.mk fun m => if m ≤ n then PowerSeries.coeff m c else 0
theorem cf_cutt (n m : ℕ) (d : ℤ) (c : RR) : cf m d (cutt n c) = if m ≤ n then cf m d c else 0 := by
  unfold cf cutt; rw [PowerSeries.coeff_mk]; split_ifs <;> simp

theorem cf_ab' (k : ℕ) (c : RR) (hc : Sup c) (n : ℕ) (d : ℤ) :
    cf n d (((io 1 gg * io (-1) gg - 1) * io 0 bb) ^ k * c) =
      ∑ m ∈ Finset.range (n+1), ∑ e ∈ Finset.Icc (-(n:ℤ)) n, Tk k (n-m) (d-e) * cf m e c := by
  have e1 : cf n d (((io 1 gg * io (-1) gg - 1) * io 0 bb) ^ k * c) =
      cf n d (((io 1 gg * io (-1) gg - 1) * io 0 bb) ^ k * cutt n c) := by
    unfold cf
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, lp_sum_coeff, lp_sum_coeff]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    unfold cutt; rw [PowerSeries.coeff_mk, if_pos (by omega)]
  rw [e1, cf_ab k (cutt n c) n (fun m e h => by
    rw [cf_cutt]; split_ifs with h1
    · exact hc m e (by omega)
    · rfl) n d]
  refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.mem_range] at hm
  rw [cf_cutt, if_pos (by omega)]

/-- **Main linear bound**: `wP` is bounded by the Green function applied to the sources. -/
theorem wP_green (N : ℕ) (hN : 4 ≤ N) (n : ℕ) (hn : N < n) (d : ℤ) :
    wP n d ≤ ∑ k ∈ Finset.range (n+1), ∑ m ∈ Finset.range (n+1), ∑ e ∈ Finset.Icc (-(n:ℤ)) n,
      Tk k (n-m) (d-e) * cf m e (C0 N) := by
  have h := unroll JJ JJ_nn JJ_gg (el (tr N wM)) (el (tr N wP)) (el (sM N)) (el (sP N)) (sysP N (by omega)) (sysM N hN) (n+1) n d
  rw [cf_add, z_high (n+1) n (by omega) d _ (Sup.el _), add_zero, cf_el' (tr_big N wP_big), Finset.sum_mul, cf_sum] at h
  have e0 : tr N wP n d = wP n d := by unfold tr; rw [if_pos hn]
  rw [e0] at h
  refine h.trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
  exact cf_ab' k (C0 N) (C0_sup N) n d

/-- the diagonal value `lA n 0` reduces to `lA` at a fixed positive displacement -/
theorem lA_zero_reloc (E : ℕ) (hE : 1 ≤ E) : ∃ K : ℝ, ∀ n : ℕ, 2 * E + 2 ≤ n → lA n 0 ≤ lA (n-E) E + K := by
  obtain ⟨K, h⟩ := reloc_A E hE
  refine ⟨K, fun n hn => ?_⟩
  have := h n 0 (by omega) (by
    rw [zero_sub, abs_neg, abs_of_nonneg (by positivity)]; omega) (Or.inl (by omega))
  simpa using this

/-- `n^{3/2}` -/
noncomputable def R32 (n : ℕ) : ℝ := (n:ℝ) * Real.sqrt n
theorem R32_nn (n : ℕ) : 0 ≤ R32 n := by unfold R32; positivity
theorem R32_half (n m : ℕ) (h : n ≤ 2 * m) : R32 n ≤ 4 * R32 m := by
  unfold R32
  have h1 : (n:ℝ) ≤ 2 * m := by exact_mod_cast h
  have h2 : Real.sqrt n ≤ 2 * Real.sqrt m := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    have : (0:ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
  linarith

/-- convolution closure of the class `x_m ≤ β m^{-3/2}`, `Σ x ≤ θ` -/
theorem conv_class (x y : ℕ → ℝ) (hx : ∀ m, 0 ≤ x m) (hy : ∀ m, 0 ≤ y m) (β θ B C : ℝ)
    (n : ℕ) (x1 : ∀ m, m ≤ n → x m * R32 m ≤ β) (x2 : ∑ m ∈ Finset.range (n+1), x m ≤ θ)
    (y1 : ∀ m, m ≤ n → y m * R32 m ≤ B) (y2 : ∑ m ∈ Finset.range (n+1), y m ≤ C) :
    (∑ m ∈ Finset.range (n+1), x m * y (n-m)) * R32 n ≤ 4 * (B * θ + β * C) := by
  have hB : 0 ≤ B := le_trans (mul_nonneg (hy 0) (R32_nn 0)) (y1 0 (by omega))
  have hβ : 0 ≤ β := le_trans (mul_nonneg (hx 0) (R32_nn 0)) (x1 0 (by omega))
  have key : ∀ m ∈ Finset.range (n+1), x m * y (n-m) * R32 n ≤ 4 * B * x m + 4 * β * y (n-m) := by
    intro m hm
    rw [Finset.mem_range] at hm
    have a1 := hx m; have a2 := hy (n-m)
    rcases (show n ≤ 2 * m ∨ n ≤ 2 * (n-m) by omega) with h | h
    · have h1 := mul_le_mul_of_nonneg_left (R32_half n m h) (mul_nonneg a1 a2)
      have h2 := mul_le_mul_of_nonneg_right (x1 m (by omega)) a2
      have : 0 ≤ 4 * B * x m := by positivity
      linarith
    · have h1 := mul_le_mul_of_nonneg_left (R32_half n (n-m) h) (mul_nonneg a1 a2)
      have h2 := mul_le_mul_of_nonneg_right (y1 (n-m) (by omega)) a1
      have : 0 ≤ 4 * β * y (n-m) := by positivity
      linarith
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum key).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hr : ∑ m ∈ Finset.range (n+1), y (n-m) = ∑ m ∈ Finset.range (n+1), y m :=
    Finset.sum_range_reflect (fun j => y j) (n+1)
  rw [hr]
  have h1 := mul_le_mul_of_nonneg_left x2 (show 0 ≤ 4 * B by positivity)
  have h2 := mul_le_mul_of_nonneg_left y2 (show 0 ≤ 4 * β by positivity)
  linarith

/-- Green kernel at size 0 is a delta function -/
theorem Tk_size_zero (k : ℕ) (e : ℤ) : Tk k 0 e ≤ if k = 0 ∧ e = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    unfold Tk T3
    simp only [zero_add, Finset.sum_range_one, pow_zero, Nat.sub_self, mul_one, Nat.choose_self, Nat.cast_one, one_mul,
      Nat.sub_zero, PowerSeries.coeff_one, if_true, Nat.cast_zero, sub_zero, le_refl, and_true, true_and]
    split_ifs <;> first | omega | simp
  · rw [Tk_zero k 0 e (by omega)]; split_ifs <;> norm_num

/-- `wP` bounded through level sums of the source only -/
theorem wP_level : ∃ C : ℝ, 0 < C ∧ ∀ N n : ℕ, 4 ≤ N → N < n → ∀ d : ℤ,
    wP n d ≤ cf n d (C0 N) + ∑ m ∈ Finset.range n,
      C * (1 + Real.log ((n-m:ℕ):ℝ)) / R32 (n-m) * ∑ e ∈ Finset.Icc (-(n:ℤ)) n, cf m e (C0 N) := by
  obtain ⟨C, hC, h⟩ := green_bound
  refine ⟨C, hC, fun N n hN hn d => ?_⟩
  refine (wP_green N hN n hn d).trans ?_
  rw [Finset.sum_comm, Finset.sum_range_succ, add_comm]
  refine add_le_add ?_ (Finset.sum_le_sum fun m hm => ?_)
  · rw [Nat.sub_self]
    calc _ ≤ ∑ k ∈ Finset.range (n+1), ∑ e ∈ Finset.Icc (-(n:ℤ)) n,
          (if k = 0 then (if e = d then cf n d (C0 N) else 0) else 0) := by
          refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun e _ => ?_
          have h1 := mul_le_mul_of_nonneg_right (Tk_size_zero k (d-e)) (C0_nn N n e)
          refine h1.trans ?_
          by_cases hk : k = 0
          · by_cases he : e = d
            · subst he; simp [hk]
            · rw [if_neg (by omega), if_pos hk, if_neg he, zero_mul]
          · simp [hk]
      _ ≤ cf n d (C0 N) := by
          rw [Finset.sum_eq_single 0 (fun k _ hk => by simp [hk]) (fun h0 => by simp at h0)]
          simp only [if_true]
          rw [Finset.sum_ite_eq']
          split_ifs
          · exact le_rfl
          · exact C0_nn N n d
  · rw [Finset.mem_range] at hm
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (C0_nn N m e)
    have hR : 0 < R32 (n-m) := by
      unfold R32
      have : (0:ℝ) < ((n-m:ℕ):ℝ) := by exact_mod_cast (show 0 < n - m by omega)
      exact mul_pos this (Real.sqrt_pos.2 this)
    rw [le_div_iff₀ hR]
    exact h (n-m) (n+1) (d-e) (by omega)

/-- level sums of a product with a one-variable series: bounded by convolution of level sums -/
theorem level_io_mul (s : ℤ) (hs : |s| ≤ 1) {f : PowerSeries ℝ} (hf : NN f) {g : RR} (hg : N2 g) (hS : Sup g) (n : ℕ) (W : ℕ) (hW : n ≤ W) :
    ∑ e ∈ Finset.Icc (-(W:ℤ)) W, cf n e (io s f * g) ≤
      ∑ i ∈ Finset.range (n+1), PowerSeries.coeff i f * ∑ e ∈ Finset.Icc (-(W:ℤ)) W, cf (n-i) e g := by
  simp only [cf_io_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (hf i)
  rw [← Finset.sum_image (f := fun e => cf (n-i) e g) (g := fun e : ℤ => e - i * s) (fun x _ y _ h => by simpa using h)]
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun e => |e| ≤ (W:ℤ))]
  rw [Finset.sum_eq_zero (s := Finset.filter (fun e => ¬ |e| ≤ (W:ℤ)) _) (fun e he => hS _ _ (by
    have := (Finset.mem_filter.1 he).2; omega)), add_zero]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_) (fun _ _ _ => hg _ _)
  have := (Finset.mem_filter.1 he).2
  rw [abs_le] at this; exact Finset.mem_Icc.2 this

/-- `A_n(d) ≥ P_n(d)`, so it is enough to control `lP` -/
theorem lA_le_lP (n : ℕ) (hn : 2 ≤ n) (d : ℤ) (h : 0 < cP n d) : lA n d ≤ lP n d + Real.log 2 := by
  have h1 := cA_rec n hn d
  unfold lA lP
  refine log_step (q := 1) (by exact_mod_cast cS_pos n) le_rfl (by exact_mod_cast h) (by exact_mod_cast cI_pos n) (by norm_num) ?_ ?_
  · rw [one_mul]; exact_mod_cast (show cP n d ≤ cA n d by omega)
  · rw [cS_two n hn]; push_cast; exact le_rfl

/-- two-sided size asymptotics in `R32` form -/
theorem ii_R32 : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n → c ≤ ii n * R32 n ∧ ss n * R32 n ≤ C ∧ ii n ≤ ss n := by
  obtain ⟨c, C, hc, hC, h⟩ := ss_asymp
  refine ⟨Real.sqrt c / 2, Real.sqrt C, by positivity, by positivity, fun n hn => ?_⟩
  have hs := ss_pos n
  have e1 : (ss n * R32 n)^2 = ss n ^2 * (n:ℝ)^3 := by
    unfold R32; rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
  have h0 : 0 ≤ ss n * R32 n := mul_nonneg hs.le (R32_nn n)
  have a1 : Real.sqrt c ≤ ss n * R32 n := by rw [Real.sqrt_le_left h0, e1]; exact (h n hn).1
  have a2 : ss n * R32 n ≤ Real.sqrt C := by apply Real.le_sqrt_of_sq_le; rw [e1]; exact (h n hn).2
  have hI : ii n ≤ ss n := by
    unfold ii ss; exact mul_le_mul_of_nonneg_right (by exact_mod_cast cI_le_cS n) (pow_pos rh_pos n).le
  refine ⟨?_, a2, hI⟩
  have h2 : ss n ≤ 2 * ii n := by
    rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | h2
    · have : ii 1 = ss 1 := by unfold ii ss; rw [cI_one, cS_one]
      linarith [ii_pos 1]
    · exact (ss_ii n h2).le
  have := mul_le_mul_of_nonneg_right h2 (R32_nn n)
  linarith

/-- the weight `(1+log L)/L^{3/2}` is summable -/
theorem logweight_sum : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∑ L ∈ Finset.range (n+1), (1 + Real.log (L:ℝ)) / R32 L ≤ C := by
  have hsum : Summable (fun L : ℕ => 5 * (1 / (L:ℝ)^((5:ℝ)/4))) :=
    (Real.summable_one_div_nat_rpow.2 (by norm_num)).mul_left 5
  have hle : ∀ L : ℕ, (1 + Real.log (L:ℝ)) / R32 L ≤ 5 * (1 / (L:ℝ)^((5:ℝ)/4)) := by
    intro L
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · unfold R32; simp
    · have hL' : (0:ℝ) < L := by exact_mod_cast hL
      have hL1 : (1:ℝ) ≤ L := by exact_mod_cast hL
      have h1 : Real.log (L:ℝ) ≤ (L:ℝ)^((1:ℝ)/4) / (1/4) := Real.log_le_rpow_div hL'.le (by norm_num)
      have h2 : (1:ℝ) ≤ (L:ℝ)^((1:ℝ)/4) := Real.one_le_rpow hL1 (by norm_num)
      have e : R32 L = (L:ℝ)^((1:ℝ)/4) * (L:ℝ)^((5:ℝ)/4) := by
        unfold R32
        rw [← Real.rpow_add hL', Real.sqrt_eq_rpow]
        nth_rewrite 1 [← Real.rpow_one (L:ℝ)]
        rw [← Real.rpow_add hL']; norm_num
      have p1 : 0 < (L:ℝ)^((1:ℝ)/4) := Real.rpow_pos_of_pos hL' _
      have p2 : 0 < (L:ℝ)^((5:ℝ)/4) := Real.rpow_pos_of_pos hL' _
      rw [e, mul_one_div, div_le_div_iff₀ (by positivity) p2]
      have h3 : 1 + Real.log (L:ℝ) ≤ 5 * (L:ℝ)^((1:ℝ)/4) := by linarith
      have := mul_le_mul_of_nonneg_right h3 p2.le
      linarith
  refine ⟨∑' L : ℕ, 5 * (1 / (L:ℝ)^((5:ℝ)/4)) + 1, ?_, fun n => ?_⟩
  · have : 0 ≤ ∑' L : ℕ, 5 * (1 / (L:ℝ)^((5:ℝ)/4)) := tsum_nonneg fun L => by positivity
    linarith
  · have := (Finset.sum_le_sum fun L (_ : L ∈ Finset.range (n+1)) => hle L).trans (hsum.sum_le_tsum _ (fun L _ => by positivity))
    linarith

/-- Green function against a source of class `(β, θ)`: the logarithm only multiplies the mass `θ` -/
theorem green_class : ∃ C : ℝ, 0 < C ∧ ∀ (γ : ℕ → ℝ) (β θ : ℝ) (n : ℕ), 1 ≤ n → (∀ m, 0 ≤ γ m) →
    (∀ m, m ≤ n → γ m * R32 m ≤ β) → (∑ m ∈ Finset.range (n+1), γ m ≤ θ) →
    (∑ m ∈ Finset.range n, (1 + Real.log ((n-m:ℕ):ℝ)) / R32 (n-m) * γ m) * R32 n ≤ C * (θ * (1 + Real.log n) + β) := by
  obtain ⟨W, hW, hw⟩ := logweight_sum
  refine ⟨4 + 4 * W, by positivity, fun γ β θ n hn h0 h1 h2 => ?_⟩
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hn'
  have hβ : 0 ≤ β := le_trans (mul_nonneg (h0 0) (R32_nn 0)) (h1 0 (by omega))
  have hθ : 0 ≤ θ := le_trans (Finset.sum_nonneg fun m _ => h0 m) h2
  have wn : ∀ L : ℕ, 0 ≤ (1 + Real.log (L:ℝ)) / R32 L := fun L =>
    div_nonneg (by have := Real.log_natCast_nonneg L; linarith) (R32_nn L)
  have key : ∀ m ∈ Finset.range n, (1 + Real.log ((n-m:ℕ):ℝ)) / R32 (n-m) * γ m * R32 n ≤
      4 * (1 + Real.log n) * γ m + 4 * β * ((1 + Real.log ((n-m:ℕ):ℝ)) / R32 (n-m)) := by
    intro m hm
    rw [Finset.mem_range] at hm
    have g := h0 m; have w := wn (n-m)
    rcases (show n ≤ 2 * m ∨ n ≤ 2 * (n-m) by omega) with h | h
    · have a1 := mul_le_mul_of_nonneg_left (R32_half n m h) (mul_nonneg w g)
      have a2 := mul_le_mul_of_nonneg_right (h1 m (by omega)) w
      have : 0 ≤ 4 * (1 + Real.log n) * γ m := by positivity
      linarith
    · have hL : (0:ℝ) < ((n-m:ℕ):ℝ) := by exact_mod_cast (show 0 < n - m by omega)
      have hR : 0 < R32 (n-m) := by unfold R32; exact mul_pos hL (Real.sqrt_pos.2 hL)
      have a1 := mul_le_mul_of_nonneg_left (R32_half n (n-m) h) (mul_nonneg w g)
      have e : (1 + Real.log ((n-m:ℕ):ℝ)) / R32 (n-m) * γ m * (4 * R32 (n-m)) = 4 * (1 + Real.log ((n-m:ℕ):ℝ)) * γ m := by
        field_simp
      have a3 : Real.log ((n-m:ℕ):ℝ) ≤ Real.log n := Real.log_le_log hL (by exact_mod_cast Nat.sub_le n m)
      have a4 := mul_le_mul_of_nonneg_right a3 g
      have : 0 ≤ 4 * β * ((1 + Real.log ((n-m:ℕ):ℝ)) / R32 (n-m)) := by positivity
      linarith
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum key).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have s1 : ∑ m ∈ Finset.range n, γ m ≤ θ := le_trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset_range.2 (by omega)) (fun m _ _ => h0 m)) h2
  have s2 : ∑ m ∈ Finset.range n, (1 + Real.log ((n-m:ℕ):ℝ)) / R32 (n-m) ≤ W := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (show n ≤ n+1 by omega)) (fun m _ _ => wn _)) ?_
    refine le_trans (le_of_eq ?_) (hw n)
    exact Finset.sum_range_reflect (fun L : ℕ => (1 + Real.log (L:ℝ)) / R32 L) (n+1)
  have t1 := mul_le_mul_of_nonneg_left s1 (show 0 ≤ 4 * (1 + Real.log n) by positivity)
  have t2 := mul_le_mul_of_nonneg_left s2 (show 0 ≤ 4 * β by positivity)
  have t3 : 0 ≤ W * (θ * (1 + Real.log n)) := by positivity
  nlinarith

/-! total mass of the Green function terms over displacements -/
theorem T3_mass {f g h : PowerSeries ℝ} (hf : NN f) (hg : NN g) (hh : NN h) (L : ℕ) (S : Finset ℤ) :
    ∑ e ∈ S, T3 f g h L e ≤ PowerSeries.coeff L (f * (g * h)) := by
  unfold T3
  rw [Finset.sum_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [Finset.sum_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  have h1 : ∀ j ∈ Finset.range (L+1), ∑ e ∈ S, (if ((i:ℤ) - j = e ∧ i + j ≤ L) then
      PowerSeries.coeff i f * PowerSeries.coeff j g * PowerSeries.coeff (L - i - j) h else 0) ≤
      if i + j ≤ L then PowerSeries.coeff i f * PowerSeries.coeff j g * PowerSeries.coeff (L - i - j) h else 0 := by
    intro j _
    have p := mul_nonneg (mul_nonneg (hf i) (hg j)) (hh (L-i-j))
    by_cases hij : i + j ≤ L
    · simp only [hij, and_true, if_true]
      rw [Finset.sum_ite_eq]
      split_ifs; exacts [le_rfl, p]
    · simp [hij]
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  rw [← Finset.sum_filter]
  have e : (Finset.range (L+1)).filter (fun j => i + j ≤ L) = Finset.range (L - i + 1) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [e]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem coeff_two_split {x y : PowerSeries ℝ} (hx : NN x) (hy : NN y) (L : ℕ) (X Y : ℝ) (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y)
    (hX : ∀ j, L ≤ 2 * j → j ≤ L → PowerSeries.coeff j x ≤ X) (hY : ∀ j, L ≤ 2 * j → j ≤ L → PowerSeries.coeff j y ≤ Y)
    (mx : PS x L ≤ 1) (my : PS y L ≤ 1) : PowerSeries.coeff L (x * y) ≤ X + Y := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hr : ∑ i ∈ Finset.range (L+1), PowerSeries.coeff (L - i) y = PS y L :=
    Finset.sum_range_reflect (fun j => PowerSeries.coeff j y) (L+1)
  calc _ ≤ ∑ i ∈ Finset.range (L+1), (X * PowerSeries.coeff (L-i) y + Y * PowerSeries.coeff i x) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Finset.mem_range] at hi
        have p := hx i; have q := hy (L-i)
        rcases (show L ≤ 2 * i ∨ L ≤ 2 * (L-i) by omega) with h | h
        · have := mul_le_mul_of_nonneg_right (hX i h (by omega)) q
          have := mul_nonneg hY0 p
          simp only; linarith
        · have := mul_le_mul_of_nonneg_left (hY (L-i) h (by omega)) p
          have := mul_nonneg hX0 q
          simp only; linarith
    _ = X * PS y L + Y * PS x L := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hr]; rfl
    _ ≤ X + Y := add_le_add (mul_le_of_le_one_right hX0 my) (mul_le_of_le_one_right hY0 mx)

theorem Tk_mass : ∃ C : ℝ, 0 < C ∧ ∀ k L : ℕ, ∀ S : Finset ℤ, 1 ≤ k → 1 ≤ L →
    (∑ e ∈ S, Tk k L e) * (k:ℝ)^2 ≤ C ∧ (∑ e ∈ S, Tk k L e) * R32 L ≤ C * k := by
  obtain ⟨C, hC, b1, q1, b2, q2⟩ := walk_bounds
  obtain ⟨A, hA, hs⟩ := ss_le
  refine ⟨C + 12 * (C * A), by positivity, fun k L S hk hL => ?_⟩
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  have hrp := rr_pos
  have hR : 0 < R32 L := by unfold R32; exact mul_pos hL' (Real.sqrt_pos.2 hL')
  have hCA : 0 < C * A := mul_pos hC hA
  have mq : ∀ m, PS (qq ^ m) L ≤ 1 := fun m => (PS_pow_le qq_nn L m).trans (pow_le_one₀ (PS_nonneg qq_nn L) (qq_mass L))
  have ml : ∀ m, PS (lz ^ m) L ≤ 1 := fun m => (PS_pow_le lz_nn L m).trans (pow_le_one₀ (PS_nonneg lz_nn L) (lz_mass L))
  have mb : PS (bb ^ k) L ≤ 1 := (PS_pow_le bb_nn L k).trans (pow_le_one₀ (PS_nonneg bb_nn L) (bb_mass L))
  have mlq : ∀ u v, PS (lz ^ u * qq ^ v) L ≤ 1 := fun u v => (PS_mul (lz_nn.pow _) (qq_nn.pow _) L).trans
      (mul_le_one₀ (ml u) (PS_nonneg (qq_nn.pow _) L) (mq _))
  have red : ∀ B : ℝ, (∀ u ≤ k, PowerSeries.coeff L (bb ^ k * (lz ^ u * qq ^ k)) ≤ B) → ∑ e ∈ S, Tk k L e ≤ B := by
    intro B hB
    unfold Tk
    rw [Finset.sum_comm]
    calc _ ≤ ∑ u ∈ Finset.range (k+1), ((k.choose u : ℝ) * (rr * (1+rr))^u * rr^(k-u)) * B := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hu' : u ≤ k := by simpa [Nat.lt_succ_iff] using hu
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ((T3_mass (qq_nn.pow u) ((lz_nn.pow u).mul (qq_nn.pow (k-u))) (bb_nn.pow k) L S).trans ?_) (by positivity)
          rw [show qq ^ u * (lz ^ u * qq ^ (k-u) * bb ^ k) = bb ^ k * (lz ^ u * (qq ^ u * qq ^ (k-u))) by ring, ← pow_add,
            show u + (k-u) = k by omega]
          exact hB u hu'
      _ = B := by rw [← Finset.sum_mul, mix_one, one_mul]
  constructor
  · rw [← le_div_iff₀ (by positivity)]
    refine red _ fun u _ => ?_
    refine (coeff_mul_sup ((lz_nn.pow u).mul (qq_nn.pow k)) L (C / (k:ℝ)^2) 1 (by positivity)
      (fun j _ => by rw [le_div_iff₀ (by positivity)]; exact b2 k j hk) (mlq u k)).trans ?_
    rw [mul_one]
    gcongr
    linarith
  · rw [← le_div_iff₀ hR]
    have ssb : ∀ j, L ≤ 2 * j → j ≤ L → ss j ≤ 4 * A / R32 L := by
      intro j hj _
      have h1 := hs j (by omega)
      have h2 := R32_half L j hj
      rw [le_div_iff₀ hR]
      have h3 := mul_le_mul_of_nonneg_left h2 (ss_pos j).le
      have h4 : ss j * (4 * R32 j) = 4 * (ss j * ((j:ℝ) * Real.sqrt j)) := by unfold R32; ring
      linarith
    refine red _ fun u hu => ?_
    have huk : ((u + k : ℕ):ℝ) ≤ 2 * k := by exact_mod_cast (show u + k ≤ 2 * k by omega)
    refine (coeff_two_split (bb_nn.pow k) ((lz_nn.pow u).mul (qq_nn.pow k)) L (C * k * (4 * A / R32 L)) (C * (2 * k) * (4 * A / R32 L))
      (by positivity) (by positivity) (fun j h1 h2 => ?_) (fun j h1 h2 => ?_) mb (mlq u k)).trans ?_
    · exact (b1 k j (by omega)).trans (mul_le_mul_of_nonneg_left (ssb j h1 h2) (by positivity))
    · refine (lz_qq_jump C hC q1 u k j (by omega)).trans ?_
      have := ss_pos j
      exact mul_le_mul (mul_le_mul_of_nonneg_left huk hC.le) (ssb j h1 h2) this.le (by positivity)
    · rw [show C * k * (4 * A / R32 L) + C * (2 * k) * (4 * A / R32 L) = 12 * (C * A) * k / R32 L by ring]
      gcongr
      linarith

/-- squared sup-times-mass bound for one Green term -/
theorem Tk_sq : ∃ C : ℝ, 0 < C ∧ ∀ k L : ℕ, ∀ S : Finset ℤ, 1 ≤ k → 1 ≤ L →
    (∑ e ∈ S, Tk k L e ^ 2) * R32 L ^ 2 ≤ C ∧ (∑ e ∈ S, Tk k L e ^ 2) * ((k:ℝ)^3 * R32 L) ≤ C := by
  obtain ⟨C1, hC1, h1⟩ := Tk_bound
  obtain ⟨C2, hC2, h2⟩ := Tk_mass
  refine ⟨C1 * C2, by positivity, fun k L S hk hL => ?_⟩
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  have hR : 0 < R32 L := by unfold R32; exact mul_pos hL' (Real.sqrt_pos.2 hL')
  have h3 : ∑ e ∈ S, Tk k L e ^ 2 ≤ C1 / (k * R32 L) * ∑ e ∈ S, Tk k L e := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [pow_two]
    refine mul_le_mul_of_nonneg_right ?_ (Tk_nonneg k L e)
    rw [le_div_iff₀ (by positivity)]
    exact h1 k L e hk hL
  obtain ⟨m1, m2⟩ := h2 k L S hk hL
  have hq : 0 ≤ C1 / (k * R32 L) := by positivity
  constructor
  · calc _ ≤ (C1 / (k * R32 L) * ∑ e ∈ S, Tk k L e) * R32 L ^ 2 := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = C1 / k * ((∑ e ∈ S, Tk k L e) * R32 L) := by field_simp
      _ ≤ C1 / k * (C2 * k) := mul_le_mul_of_nonneg_left m2 (by positivity)
      _ = C1 * C2 := by field_simp
  · calc _ ≤ (C1 / (k * R32 L) * ∑ e ∈ S, Tk k L e) * ((k:ℝ)^3 * R32 L) := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = C1 * ((∑ e ∈ S, Tk k L e) * (k:ℝ)^2) := by field_simp
      _ ≤ C1 * C2 := mul_le_mul_of_nonneg_left m1 hC1.le

theorem Tk_k_zero (L : ℕ) (e : ℤ) (he : e ≠ 0) : Tk 0 L e = 0 := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · have := Tk_size_zero 0 e
    rw [if_neg (by omega)] at this
    exact le_antisymm this (Tk_nonneg _ _ _)
  · unfold Tk T3
    refine Finset.sum_eq_zero fun u hu => ?_
    have hu0 : u = 0 := by simpa using hu
    subst hu0
    rw [Finset.sum_eq_zero, mul_zero]
    intro i _
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [pow_zero, Nat.sub_self, mul_one, PowerSeries.coeff_one]
    split_ifs <;> first | omega | simp

/-- Green function against a source sitting at displacement `0, ±1`, seen from a large displacement `d`:
  the sup-constant `β` only enters with a small factor `η`. -/
theorem green_zero (η : ℝ) (hη : 0 < η) : ∃ E : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (w : ℕ → ℝ) (β θ : ℝ) (n : ℕ) (d : ℤ),
    1 ≤ n → (E:ℤ) ≤ |d| → (∀ m, 0 ≤ w m) → (∀ m, m ≤ n → w m * R32 m ≤ β) → (∑ m ∈ Finset.range (n+1), w m ≤ θ) →
    (∑ k ∈ Finset.range (n+1), ∑ m ∈ Finset.range (n+1), ∑ e ∈ Finset.Icc (-1:ℤ) 1, Tk k (n-m) (d-e) * w m) * R32 n
      ≤ η * β + C * (1 + Real.log n) * θ := by
  obtain ⟨E, hE⟩ := green_small (η / 12) (by positivity)
  obtain ⟨C, hC, hg⟩ := green_bound
  refine ⟨E + 2, 12 * C, by positivity, fun w β θ n d hn hd h0 h1 h2 => ?_⟩
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hn'
  have hβ : 0 ≤ β := le_trans (mul_nonneg (h0 0) (R32_nn 0)) (h1 0 (by omega))
  push_cast at hd
  have far : ∀ e ∈ Finset.Icc (-1:ℤ) 1, (E:ℤ) ≤ |d - e| ∧ d - e ≠ 0 := by
    intro e he
    rw [Finset.mem_Icc] at he
    have h3 : |d| ≤ |d - e| + |e| := by have := abs_add_le (d - e) e; rwa [sub_add_cancel] at this
    have h4 : |e| ≤ 1 := abs_le.2 he
    refine ⟨by omega, fun h => ?_⟩
    rw [h, abs_zero] at h3; omega
  -- pointwise in `m`, `e`
  have key : ∀ e ∈ Finset.Icc (-1:ℤ) 1, ∀ m ∈ Finset.range (n+1), (∑ k ∈ Finset.range (n+1), Tk k (n-m) (d-e)) * w m * R32 n ≤
      4 * β * (∑ k ∈ Finset.range (n+1), Tk k (n-m) (d-e)) + 4 * C * (1 + Real.log n) * w m := by
    intro e _ m hm
    rw [Finset.mem_range] at hm
    have g := h0 m
    have s0 : 0 ≤ ∑ k ∈ Finset.range (n+1), Tk k (n-m) (d-e) := Finset.sum_nonneg fun k _ => Tk_nonneg _ _ _
    rcases (show n ≤ 2 * m ∨ n < 2 * (n-m) by omega) with h | h
    · have a1 := mul_le_mul_of_nonneg_left (R32_half n m h) (mul_nonneg s0 g)
      have a2 := mul_le_mul_of_nonneg_left (h1 m (by omega)) s0
      have : 0 ≤ 4 * C * (1 + Real.log n) * w m := by positivity
      linarith
    · have hL : 1 ≤ n - m := by omega
      have hL' : (0:ℝ) < ((n-m:ℕ):ℝ) := by exact_mod_cast hL
      have a1 := mul_le_mul_of_nonneg_left (R32_half n (n-m) h.le) (mul_nonneg s0 g)
      have a2 := hg (n-m) (n+1) (d-e) hL
      have a3 : Real.log ((n-m:ℕ):ℝ) ≤ Real.log n := Real.log_le_log hL' (by exact_mod_cast Nat.sub_le n m)
      have a4 : (∑ k ∈ Finset.range (n+1), Tk k (n-m) (d-e)) * R32 (n-m) ≤ C * (1 + Real.log n) :=
        a2.trans (mul_le_mul_of_nonneg_left (by linarith) hC.le)
      have a5 := mul_le_mul_of_nonneg_right a4 g
      have : 0 ≤ 4 * β * ∑ k ∈ Finset.range (n+1), Tk k (n-m) (d-e) := by positivity
      linarith
  -- total Green mass at large displacement
  have tot : ∀ e ∈ Finset.Icc (-1:ℤ) 1, ∑ m ∈ Finset.range (n+1), ∑ k ∈ Finset.range (n+1), Tk k (n-m) (d-e) ≤ η / 12 := by
    intro e he
    obtain ⟨f1, f2⟩ := far e he
    have r : ∑ m ∈ Finset.range (n+1), ∑ k ∈ Finset.range (n+1), Tk k (n-m) (d-e) =
        ∑ L ∈ Finset.range (n+1), ∑ k ∈ Finset.range (n+1), Tk k L (d-e) :=
      Finset.sum_range_reflect (fun L => ∑ k ∈ Finset.range (n+1), Tk k L (d-e)) (n+1)
    rw [r, Finset.sum_comm]
    refine le_trans (le_of_eq ?_) (hE (d-e) f1 n n)
    symm
    refine Finset.sum_subset (fun k hk => ?_) (fun k h3 h4 => ?_)
    · rw [Finset.mem_Icc] at hk; exact Finset.mem_range.2 (by omega)
    · rw [Finset.mem_range] at h3; rw [Finset.mem_Icc] at h4
      obtain rfl : k = 0 := by omega
      exact Finset.sum_eq_zero fun L _ => Tk_k_zero L _ f2
  have e1 : (∑ k ∈ Finset.range (n+1), ∑ m ∈ Finset.range (n+1), ∑ e ∈ Finset.Icc (-1:ℤ) 1, Tk k (n-m) (d-e) * w m) * R32 n =
      ∑ e ∈ Finset.Icc (-1:ℤ) 1, ∑ m ∈ Finset.range (n+1), (∑ k ∈ Finset.range (n+1), Tk k (n-m) (d-e)) * w m * R32 n := by
    have q1 : ∑ k ∈ Finset.range (n+1), ∑ m ∈ Finset.range (n+1), ∑ e ∈ Finset.Icc (-1:ℤ) 1, Tk k (n-m) (d-e) * w m =
        ∑ e ∈ Finset.Icc (-1:ℤ) 1, ∑ m ∈ Finset.range (n+1), ∑ k ∈ Finset.range (n+1), Tk k (n-m) (d-e) * w m := by
      rw [Finset.sum_comm]
      rw [Finset.sum_congr rfl (fun m _ => Finset.sum_comm)]
      rw [Finset.sum_comm]
    rw [q1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Finset.sum_mul]
  rw [e1]
  have each : ∀ e ∈ Finset.Icc (-1:ℤ) 1, ∑ m ∈ Finset.range (n+1), (∑ k ∈ Finset.range (n+1), Tk k (n-m) (d-e)) * w m * R32 n ≤
      4 * β * (η / 12) + 4 * C * (1 + Real.log n) * θ := by
    intro e he
    refine (Finset.sum_le_sum (key e he)).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (tot e he) (by positivity)) (mul_le_mul_of_nonneg_left h2 (by positivity))
  refine (Finset.sum_le_sum each).trans (le_of_eq ?_)
  rw [Finset.sum_const, show (Finset.Icc (-1:ℤ) 1).card = 3 by decide, nsmul_eq_mul]
  push_cast; ring


def Cl (x : ℕ → ℝ) (β θ : ℝ) : Prop := (∀ m, 0 ≤ x m) ∧ (∀ m, x m * R32 m ≤ β) ∧ ∀ n, ∑ m ∈ Finset.range (n+1), x m ≤ θ
noncomputable def cv (x y : ℕ → ℝ) (n : ℕ) : ℝ := ∑ m ∈ Finset.range (n+1), x m * y (n-m)

theorem Cl.th {x : ℕ → ℝ} {β θ : ℝ} (h : Cl x β θ) : 0 ≤ θ := le_trans (Finset.sum_nonneg fun i _ => h.1 i) (h.2.2 0)

theorem Cl_cv {x y : ℕ → ℝ} {β θ B C : ℝ} (h : Cl x β θ) (k : Cl y B C) : Cl (cv x y) (4 * (B * θ + β * C)) (θ * C) := by
  refine ⟨fun m => Finset.sum_nonneg fun i _ => mul_nonneg (h.1 _) (k.1 _), fun n => ?_, fun n => ?_⟩
  · exact conv_class x y h.1 k.1 β θ B C n (fun m _ => h.2.1 m) (h.2.2 n) (fun m _ => k.2.1 m) (k.2.2 n)
  · have e : ∑ m ∈ Finset.range (n+1), cv x y m = ∑ i ∈ Finset.range (n+1), x i * ∑ j ∈ Finset.range (n-i+1), y j := by
      unfold cv
      simp only [Finset.mul_sum]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij' (fun p _ => ⟨p.2, p.1 - p.2⟩) (fun p _ => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨a, b⟩ h; simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢; omega
      · rintro ⟨a, b⟩ h; simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢; omega
      · rintro ⟨a, b⟩ h; simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢; congr 1; omega
      · rintro ⟨a, b⟩ h; simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢; congr 1; omega
      · rintro ⟨a, b⟩ h; rfl
    rw [e]
    calc _ ≤ ∑ i ∈ Finset.range (n+1), x i * C := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (k.2.2 _) (h.1 i)
      _ ≤ θ * C := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (h.2.2 n) k.th

theorem Cl.mono {x y : ℕ → ℝ} {β θ : ℝ} (h : Cl x β θ) (h0 : ∀ m, 0 ≤ y m) (k : ∀ m, y m ≤ x m) : Cl y β θ :=
  ⟨h0, fun m => (mul_le_mul_of_nonneg_right (k m) (R32_nn m)).trans (h.2.1 m), fun n => (Finset.sum_le_sum fun i _ => k i).trans (h.2.2 n)⟩

theorem Cl.add {x y : ℕ → ℝ} {β θ B C : ℝ} (h : Cl x β θ) (k : Cl y B C) : Cl (fun m => x m + y m) (β + B) (θ + C) := by
  refine ⟨fun m => add_nonneg (h.1 m) (k.1 m), fun m => ?_, fun n => ?_⟩
  · have := h.2.1 m; have := k.2.1 m; simp only [add_mul]; linarith
  · rw [Finset.sum_add_distrib]; exact add_le_add (h.2.2 n) (k.2.2 n)

theorem Cl_gg : ∃ B : ℝ, 0 < B ∧ Cl (fun m => PowerSeries.coeff m gg) B 2 ∧ Cl (fun m => PowerSeries.coeff m bb) B 2 := by
  obtain ⟨c, C, hc, hC, h⟩ := ii_R32
  have rr1 : rr ≤ 1 := by nlinarith [rr_eq, rr_pos]
  have hg : Cl (fun m => PowerSeries.coeff m gg) C 2 := by
    refine ⟨gg_nn, fun m => ?_, fun n => ?_⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [R32]; exact hC.le
      · simp only [gg_coeff]; exact (h m hm).2.1
    · have h1 := QQ_mass n
      have : gg = 1 + QQ := by unfold QQ; ring
      have e : ∑ m ∈ Finset.range (n+1), PowerSeries.coeff m gg = 1 + PS QQ n := by
        rw [this]; unfold PS; simp only [map_add, Finset.sum_add_distrib, PowerSeries.coeff_one]; simp
      rw [e]; linarith
  have hb := Cl_cv hg hg
  refine ⟨C + 4 * (C * 2 + C * 2), by positivity, ⟨hg.1, fun m => (hg.2.1 m).trans (by linarith), hg.2.2⟩, bb_nn, fun m => ?_, fun n => (bb_mass n).trans (by norm_num)⟩
  have h1 : PowerSeries.coeff m bb ≤ cv (fun m => PowerSeries.coeff m gg) (fun m => PowerSeries.coeff m gg) m := by
    unfold bb cv
    rw [map_sub, pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i gg * PowerSeries.coeff j gg)]
    have : (0:ℝ) ≤ PowerSeries.coeff m 1 := by rw [PowerSeries.coeff_one]; split_ifs <;> norm_num
    linarith
  exact (mul_le_mul_of_nonneg_right h1 (R32_nn m)).trans ((hb.2.1 m).trans (by linarith))

/-- general level bound -/
theorem gen_level : ∃ C : ℝ, 0 < C ∧ ∀ (c : RR) (_ : N2 c) (γ : ℕ → ℝ) (β θ : ℝ) (_ : Cl γ β θ) (n : ℕ) (_ : 1 ≤ n)
    (_ : ∀ m, m ≤ n → ∑ e ∈ Finset.Icc (-(n:ℤ)) n, cf m e c ≤ γ m) (d : ℤ),
    (∑ k ∈ Finset.range (n+1), ∑ m ∈ Finset.range (n+1), ∑ e ∈ Finset.Icc (-(n:ℤ)) n,
      Tk k (n-m) (d-e) * cf m e c) * R32 n ≤ C * (θ * (1 + Real.log n) + β) := by
  obtain ⟨C, hC, h⟩ := green_bound
  obtain ⟨D, hD, h'⟩ := green_class
  refine ⟨C * D + 1, by positivity, fun c hc γ β θ hγ n hn hl d => ?_⟩
  have key : (∑ k ∈ Finset.range (n+1), ∑ m ∈ Finset.range (n+1), ∑ e ∈ Finset.Icc (-(n:ℤ)) n,
      Tk k (n-m) (d-e) * cf m e c) ≤ γ n + ∑ m ∈ Finset.range n, C * (1 + Real.log ((n-m:ℕ):ℝ)) / R32 (n-m) * γ m := by
    rw [Finset.sum_comm, Finset.sum_range_succ, add_comm]
    refine add_le_add ?_ (Finset.sum_le_sum fun m hm => ?_)
    · refine le_trans ?_ (hl n le_rfl)
      rw [Nat.sub_self, Finset.sum_comm]
      refine Finset.sum_le_sum fun e _ => ?_
      rw [← Finset.sum_mul]
      refine mul_le_of_le_one_left (hc _ _) ?_
      calc _ ≤ ∑ k ∈ Finset.range (n+1), (if k = 0 then (1:ℝ) else 0) := Finset.sum_le_sum fun k _ =>
            (Tk_size_zero k (d-e)).trans (by split_ifs <;> simp_all)
        _ ≤ 1 := by simp
    · rw [Finset.mem_range] at hm
      have hR : 0 < R32 (n-m) := by
        unfold R32
        have : (0:ℝ) < ((n-m:ℕ):ℝ) := by exact_mod_cast (show 0 < n - m by omega)
        exact mul_pos this (Real.sqrt_pos.2 this)
      have hq : 0 ≤ C * (1 + Real.log ((n-m:ℕ):ℝ)) / R32 (n-m) := by
        have : 0 ≤ Real.log ((n-m:ℕ):ℝ) := Real.log_natCast_nonneg _
        positivity
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hl m hm.le) hq)
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun e _ => ?_
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hc m e)
      rw [le_div_iff₀ hR]
      exact h (n-m) (n+1) (d-e) (by omega)
  have h1 := h' γ β θ n hn hγ.1 (fun m _ => hγ.2.1 m) (hγ.2.2 n)
  have h2 := hγ.2.1 n
  have h3 : 0 ≤ θ * (1 + Real.log n) := mul_nonneg hγ.th (by have := Real.log_natCast_nonneg n; linarith)
  have e : ∑ m ∈ Finset.range n, C * (1 + Real.log ((n-m:ℕ):ℝ)) / R32 (n-m) * γ m =
      C * ∑ m ∈ Finset.range n, (1 + Real.log ((n-m:ℕ):ℝ)) / R32 (n-m) * γ m := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
  rw [e] at key
  have h4 := mul_le_mul_of_nonneg_right key (R32_nn n)
  have h5 := mul_le_mul_of_nonneg_left h1 hC.le
  nlinarith

noncomputable def xx (a : ℕ) : ℝ := lev wM a + lev wP a
theorem xx_nn (a : ℕ) : 0 ≤ xx a := add_nonneg (Finset.sum_nonneg fun _ _ => wM_nn _ _) (Finset.sum_nonneg fun _ _ => wP_nn _ _)
/-- crossing convolution -/
noncomputable def yy (N n : ℕ) : ℝ := ∑ b ∈ (Finset.Ioo 0 n).filter (· ≤ N), xx b * ss (n-b)
noncomputable def zP (N n : ℕ) (d : ℤ) : ℝ := if N < n ∧ |d| ≤ 1 then wP n d else 0
noncomputable def sR (N n : ℕ) (d : ℤ) : ℝ := if |d| ≤ 1 then 0 else sP N n d

theorem sP_split (N n : ℕ) (d : ℤ) : sP N n d = zP N n d + sR N n d := by
  unfold sR zP sP
  by_cases h : N < n <;> by_cases h' : |d| ≤ 1 <;> simp [h, h']

theorem ii_le_ss (n : ℕ) : ii n ≤ ss n := by
  unfold ii ss
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast cI_le_cS n) (pow_pos rh_pos n).le

theorem small_level (N n : ℕ) (φ : ℕ → ℤ → ℝ) (s t : ℕ → ℤ) (S : Finset ℤ)
    (hφ0 : ∀ n d, 0 ≤ φ n d) (hφ : ∀ (n : ℕ) (d : ℤ), (n:ℤ) ≤ |d| → φ n d = 0) (h1 : ∀ a, lev φ a ≤ xx a) :
    ∑ d ∈ S, ∑ a ∈ Finset.Ioo 0 n, ((if a ≤ N then φ a (d + s a) * ss (n-a) else 0) +
      (if n - a ≤ N then ii a * (wM (n-a) (d + t a) + wP (n-a) (d + t a)) else 0)) ≤ 2 * yy N n := by
  simp only [Finset.sum_add_distrib]
  rw [two_mul]
  refine add_le_add ?_ ?_
  · rw [Finset.sum_comm]; unfold yy; rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun a _ => ?_
    split_ifs
    · rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right ((lev_shift φ hφ0 hφ a S (s a)).trans (h1 a)) (ss_pos _).le
    · simp
  · rw [Finset.sum_comm]; unfold yy; rw [Finset.sum_filter, reflect_Ioo]
    refine Finset.sum_le_sum fun a ha => ?_
    rw [Finset.mem_Ioo] at ha
    have e : n - (n - a) = a := by omega
    rw [e]
    split_ifs
    · rw [← Finset.mul_sum, Finset.sum_add_distrib, mul_comm]
      refine mul_le_mul ?_ (ii_le_ss _) (ii_pos _).le (xx_nn a)
      exact add_le_add (lev_shift wM wM_nn wM_big a S _) (lev_shift wP wP_nn wP_big a S _)
    · simp

theorem sR_nn (N n : ℕ) (d : ℤ) : 0 ≤ sR N n d := by unfold sR; split_ifs; exacts [le_rfl, sP_nn N n d]
theorem zP_nn (N n : ℕ) (d : ℤ) : 0 ≤ zP N n d := by unfold zP; split_ifs; exacts [wP_nn n d, le_rfl]

theorem sR_level (N n : ℕ) (S : Finset ℤ) : ∑ d ∈ S, sR N n d ≤ if N < n then 2 * yy N n else 0 := by
  split_ifs with h
  · refine le_trans (Finset.sum_le_sum fun d _ => ?_) (small_level N n wM (fun _ => 0) (fun _ => 0) S wM_nn wM_big
      (fun a => by unfold xx; exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => wP_nn _ _)))
    unfold sR sP
    rw [if_pos h]
    split_ifs
    · exact Finset.sum_nonneg fun a _ => add_nonneg (ite_nn _ (mul_nonneg (wM_nn _ _) (ss_pos _).le)) (ite_nn _ (mul_nonneg (ii_pos _).le (add_nonneg (wM_nn _ _) (wP_nn _ _))))
    · simp
  · refine (Finset.sum_eq_zero fun d _ => ?_).le
    unfold sR sP; simp [h]

theorem sM_level : ∃ K : ℝ, 0 ≤ K ∧ ∀ N n : ℕ, 8 ≤ N → ∀ S : Finset ℤ, ∑ d ∈ S, sM N n d ≤ if N < n then 2 * yy N n + K * ii n else 0 := by
  obtain ⟨K, hK⟩ := corner_M
  refine ⟨8 * |K|, by positivity, fun N n hN S => ?_⟩
  split_ifs with h
  · have e : ∀ d ∈ S, sM N n d ≤ (∑ a ∈ Finset.Ioo 0 n, ((if a ≤ N then wP a (d + -((n-a:ℕ):ℤ)) * ss (n-a) else 0) +
      (if n - a ≤ N then ii a * (wM (n-a) (d + (a:ℤ)) + wP (n-a) (d + (a:ℤ))) else 0))) +
        (if d ∈ Finset.Icc ((n:ℤ)-3) n ∪ Finset.Icc (-(n:ℤ)) (-(n:ℤ)+3) then ii n * |K| else 0) := by
      intro d _
      have n1 : 0 ≤ ∑ a ∈ Finset.Ioo 0 n, ((if a ≤ N then wP a (d + -((n-a:ℕ):ℤ)) * ss (n-a) else 0) +
        (if n - a ≤ N then ii a * (wM (n-a) (d + (a:ℤ)) + wP (n-a) (d + (a:ℤ))) else 0)) :=
        Finset.sum_nonneg fun a _ => add_nonneg (ite_nn _ (mul_nonneg (wP_nn _ _) (ss_pos _).le)) (ite_nn _ (mul_nonneg (ii_pos _).le (add_nonneg (wM_nn _ _) (wP_nn _ _))))
      have n2 : 0 ≤ ii n * |K| := mul_nonneg (ii_pos n).le (abs_nonneg _)
      unfold sM
      rw [if_pos h]
      split_ifs with h1 h2 h2
      · have : wM n d ≤ ii n * |K| := mul_le_mul_of_nonneg_left ((hK n d (by omega) h1).trans (le_abs_self K)) (ii_pos n).le
        linarith
      · have : wM n d = 0 := by
          refine wM_big n d ?_
          by_contra h3
          apply h2
          rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
          rcases abs_cases d with h4 | h4 <;> omega
        linarith
      · simp only [sub_eq_add_neg] at *; linarith
      · simp only [sub_eq_add_neg] at *; linarith
    refine (Finset.sum_le_sum e).trans ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add (small_level N n wP (fun a => -((n-a:ℕ):ℤ)) (fun a => (a:ℤ)) S wP_nn wP_big
      (fun a => by unfold xx; exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => wM_nn _ _))) ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have c1 : (S.filter (fun d => d ∈ Finset.Icc ((n:ℤ)-3) n ∪ Finset.Icc (-(n:ℤ)) (-(n:ℤ)+3))).card ≤ 8 := by
      refine (Finset.card_le_card (t := Finset.Icc ((n:ℤ)-3) n ∪ Finset.Icc (-(n:ℤ)) (-(n:ℤ)+3)) fun d hd => (Finset.mem_filter.1 hd).2).trans ?_
      refine (Finset.card_union_le _ _).trans ?_
      rw [Int.card_Icc, Int.card_Icc]; omega
    have c2 : ((S.filter (fun d => d ∈ Finset.Icc ((n:ℤ)-3) n ∪ Finset.Icc (-(n:ℤ)) (-(n:ℤ)+3))).card : ℝ) ≤ 8 := by exact_mod_cast c1
    have := mul_le_mul_of_nonneg_right c2 (mul_nonneg (ii_pos n).le (abs_nonneg K))
    linarith
  · refine (Finset.sum_eq_zero fun d _ => ?_).le
    unfold sM; simp [h]


theorem tele (m : ℕ) (hm : 1 ≤ m) : 1 / R32 m ≤ 4 * (1 / Real.sqrt m - 1 / Real.sqrt ((m+1:ℕ):ℝ)) := by
  have h0 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have a := Real.sqrt_pos.2 (show (0:ℝ) < m by linarith)
  have b := Real.sqrt_pos.2 (show (0:ℝ) < ((m+1:ℕ):ℝ) by positivity)
  have a2 := Real.mul_self_sqrt (show (0:ℝ) ≤ m by linarith)
  have b2 := Real.mul_self_sqrt (show (0:ℝ) ≤ ((m+1:ℕ):ℝ) by positivity)
  unfold R32
  set u := Real.sqrt m
  set v := Real.sqrt ((m+1:ℕ):ℝ)
  push_cast at b2
  have huv : u ≤ v := Real.sqrt_le_sqrt (by push_cast; linarith)
  have hv : v ≤ 1.5 * u := by
    by_contra h; push Not at h; nlinarith
  have e : 1 / u - 1 / v = 1 / (u * v * (v + u)) := by
    have : (v - u) * (v + u) = 1 := by nlinarith
    field_simp; nlinarith
  rw [e, ← a2, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have : v * (v + u) ≤ 1.5 * u * (2.5 * u) := mul_le_mul hv (by linarith) (by positivity) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left this a.le]

theorem ss_tail : ∃ D : ℝ, 0 < D ∧ ∀ T n : ℕ, 1 ≤ T → ∑ m ∈ Finset.Ico T n, ss m ≤ D / Real.sqrt T := by
  obtain ⟨c, C, hc, hC, h⟩ := ii_R32
  refine ⟨4 * C, by positivity, fun T n hT => ?_⟩
  have key : ∀ n, T ≤ n → ∑ m ∈ Finset.Ico T n, ss m ≤ 4 * C * (1 / Real.sqrt T - 1 / Real.sqrt n) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [Finset.sum_Ico_succ_top hn]
      have h1 := (h n (by omega)).2.1
      have hR : 0 < R32 n := by
        unfold R32
        have : (0:ℝ) < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
        exact mul_pos this (Real.sqrt_pos.2 this)
      have h2 : ss n ≤ C * (1 / R32 n) := by rw [mul_one_div, le_div_iff₀ hR]; exact h1
      have h3 := mul_le_mul_of_nonneg_left (tele n (by omega)) hC.le
      linarith
  rcases le_total T n with h1 | h1
  · refine (key n h1).trans ?_
    have : 0 ≤ 1 / Real.sqrt n := by positivity
    rw [div_eq_mul_one_div (4 * C)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · rw [Finset.Ico_eq_empty_of_le h1]; simp; positivity

noncomputable def Th (N : ℕ) : ℝ := ∑ b ∈ Finset.Icc 1 N, xx b / Real.sqrt ((N+1-b:ℕ):ℝ) + 1 / Real.sqrt N

theorem Th_nn (N : ℕ) : 0 ≤ Th N := add_nonneg (Finset.sum_nonneg fun b _ => div_nonneg (xx_nn b) (Real.sqrt_nonneg _)) (by positivity)

theorem tail_shift {D : ℝ} (h : ∀ T n : ℕ, 1 ≤ T → ∑ m ∈ Finset.Ico T n, ss m ≤ D / Real.sqrt T) (N b n : ℕ) (hb : b ≤ N) :
    ∑ m ∈ Finset.range (n+1), (if N < m then ss (m-b) else 0) ≤ D / Real.sqrt ((N+1-b:ℕ):ℝ) := by
  refine le_trans (le_of_eq ?_) (h (N+1-b) (n+1-b) (by omega))
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun m _ => m - b) (fun m _ => m + b) ?_ ?_ ?_ ?_ ?_
  · intro m hm; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hm ⊢; omega
  · intro m hm; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hm ⊢; omega
  · intro m hm; simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢; omega
  · intro m hm; omega
  · intro m hm; rfl

theorem yy_class : ∃ D : ℝ, 0 < D ∧ ∀ N : ℕ, 1 ≤ N → ∃ β : ℝ, 0 ≤ β ∧
    Cl (fun m => if N < m then yy N m else 0) β (D * Th N) ∧ Cl (fun m => if N < m then ii m else 0) β (D * Th N) := by
  obtain ⟨D, hD, hd⟩ := ss_tail
  obtain ⟨c, C, hc, hC, h⟩ := ii_R32
  refine ⟨D, hD, fun N hN => ?_⟩
  have hX : 0 ≤ ∑ b ∈ Finset.Icc 1 N, xx b := Finset.sum_nonneg fun b _ => xx_nn b
  refine ⟨(∑ b ∈ Finset.Icc 1 N, xx b) * (((N:ℝ)+1)^2 * C) + C, by positivity, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · exact fun m => ite_nn _ (Finset.sum_nonneg fun b _ => mul_nonneg (xx_nn b) (ss_pos _).le)
  · intro m
    simp only
    split_ifs with hm
    · have : yy N m * R32 m ≤ (∑ b ∈ Finset.Icc 1 N, xx b) * (((N:ℝ)+1)^2 * C) := by
        unfold yy
        rw [Finset.sum_mul, Finset.sum_mul]
        have e : (Finset.Ioo 0 m).filter (· ≤ N) = Finset.Icc 1 N := by
          ext b; simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Icc]; omega
        rw [e]
        refine Finset.sum_le_sum fun b hb => ?_
        rw [Finset.mem_Icc] at hb
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (xx_nn b)
        have h1 := (h (m-b) (by omega)).2.1
        have h2 : (m:ℝ) ≤ ((N:ℝ)+1) * ((m-b:ℕ):ℝ) := by
          have : m ≤ (N+1) * (m-b) := by
            obtain ⟨t, rfl⟩ : ∃ t, m = b + t + 1 := ⟨m-b-1, by omega⟩
            have : b + t + 1 - b = t + 1 := by omega
            rw [this]; nlinarith
          exact_mod_cast this
        have h3 : R32 m ≤ ((N:ℝ)+1)^2 * R32 (m-b) := by
          unfold R32
          have q : Real.sqrt m ≤ ((N:ℝ)+1) * Real.sqrt ((m-b:ℕ):ℝ) := by
            refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
            rw [mul_pow, Real.sq_sqrt (by positivity)]
            have : (0:ℝ) ≤ ((m-b:ℕ):ℝ) := by positivity
            have hN0 : (0:ℝ) ≤ N := by positivity
            nlinarith [mul_nonneg hN0 this, mul_nonneg (mul_nonneg hN0 hN0) this]
          have := mul_le_mul h2 q (Real.sqrt_nonneg _) (by positivity)
          nlinarith
        have h4 := mul_le_mul_of_nonneg_left h3 (ss_pos (m-b)).le
        have h5 := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ ((N:ℝ)+1)^2 by positivity)
        linarith
      linarith
    · rw [zero_mul]; positivity
  · intro n
    have e : ∀ m, (if N < m then yy N m else 0) = ∑ b ∈ Finset.Icc 1 N, xx b * (if N < m then ss (m-b) else 0) := by
      intro m
      split_ifs with hm
      · unfold yy; congr 1; ext b; simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Icc]; omega
      · simp
    simp only [e]
    rw [Finset.sum_comm]
    have : ∑ b ∈ Finset.Icc 1 N, ∑ m ∈ Finset.range (n+1), xx b * (if N < m then ss (m-b) else 0) ≤ ∑ b ∈ Finset.Icc 1 N, D * (xx b / Real.sqrt ((N+1-b:ℕ):ℝ)) := by
      refine Finset.sum_le_sum fun b hb => ?_
      rw [Finset.mem_Icc] at hb
      rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left (tail_shift hd N b n hb.2) (xx_nn b)).trans (le_of_eq (by ring))
    refine this.trans ?_
    rw [← Finset.mul_sum]; unfold Th
    refine mul_le_mul_of_nonneg_left ?_ hD.le
    have : (0:ℝ) ≤ 1 / Real.sqrt N := by positivity
    linarith
  · exact fun m => ite_nn _ (ii_pos m).le
  · intro m
    simp only
    split_ifs with hm
    · have h1 := (h m (by omega)).2.1
      have h2 := mul_le_mul_of_nonneg_right (ii_le_ss m) (R32_nn m)
      have : 0 ≤ (∑ b ∈ Finset.Icc 1 N, xx b) * (((N:ℝ)+1)^2 * C) := by positivity
      linarith
    · rw [zero_mul]; positivity
  · intro n
    refine (Finset.sum_le_sum (g := fun m => if N < m then ss (m-0) else 0) fun m _ => by
      split_ifs; exacts [ii_le_ss m, le_rfl]).trans ((tail_shift hd N 0 n (by omega)).trans ?_)
    rw [div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left ?_ hD.le
    unfold Th
    have h1 : 0 ≤ ∑ b ∈ Finset.Icc 1 N, xx b / Real.sqrt ((N+1-b:ℕ):ℝ) := Finset.sum_nonneg fun b _ => div_nonneg (xx_nn b) (Real.sqrt_nonneg _)
    have h2 : 1 / Real.sqrt ((N+1-0:ℕ):ℝ) ≤ 1 / Real.sqrt N := by
      refine one_div_le_one_div_of_le (Real.sqrt_pos.2 (by exact_mod_cast hN)) (Real.sqrt_le_sqrt (by push_cast; linarith))
    linarith

theorem log_tail (δ : ℝ) (hδ : 0 < δ) : ∃ N0 : ℕ, ∀ N ≥ N0, ∀ n : ℕ, ∑ m ∈ Finset.Ioc N n, ii m * (1 + Real.log m) ≤ δ := by
  obtain ⟨W, hW, hw⟩ := logweight_sum
  obtain ⟨c, C, hc, hC, h⟩ := ii_R32
  have n1 : ∀ m : ℕ, 0 ≤ ii m * (1 + Real.log m) := fun m => mul_nonneg (ii_pos m).le (by have := Real.log_natCast_nonneg m; linarith)
  have n2 : ∀ m : ℕ, 1 ≤ m → ii m * (1 + Real.log m) ≤ C * ((1 + Real.log m) / R32 m) := by
    intro m hm
    have hR : 0 < R32 m := by
      unfold R32
      have : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm
      exact mul_pos this (Real.sqrt_pos.2 this)
    have h1 := (h m hm).2.1
    have h2 := mul_le_mul_of_nonneg_right (ii_le_ss m) hR.le
    rw [← mul_div_assoc, le_div_iff₀ hR]
    have := mul_le_mul_of_nonneg_right (h2.trans h1) (show 0 ≤ 1 + Real.log m by have := Real.log_natCast_nonneg m; linarith)
    linarith
  have s : Summable (fun m : ℕ => ii m * (1 + Real.log m)) := by
    refine summable_of_sum_range_le (c := ii 0 + C * W) n1 fun n => ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ n)) fun i _ _ => n1 i).trans ?_
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, Real.log_zero, add_zero, mul_one]
    rw [add_comm]
    refine add_le_add le_rfl ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hw n) hC.le)
    rw [Finset.mul_sum, Finset.sum_range_succ']
    refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun i _ => n2 (i+1) (by omega)) ?_
    simp [R32]
  have t := s.hasSum.tendsto_sum_nat
  have t2 := (Metric.tendsto_atTop.1 t) δ hδ
  obtain ⟨N0, h0⟩ := t2
  refine ⟨N0, fun N hN n => ?_⟩
  have h1 := h0 (N+1) (by omega)
  rw [Real.dist_eq, abs_lt] at h1
  rcases le_total n N with h2 | h2
  · rw [Finset.Ioc_eq_empty_of_le h2]; simp; exact hδ.le
  · have h3 := s.sum_le_tsum (Finset.range (n+1)) (fun i _ => n1 i)
    have h4 : ∑ m ∈ Finset.range (n+1), ii m * (1 + Real.log m) = ∑ m ∈ Finset.range (N+1), ii m * (1 + Real.log m) + ∑ m ∈ Finset.Ioc N n, ii m * (1 + Real.log m) := by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le (N+1)) (show N+1 ≤ n+1 by omega)]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext m; simp only [Finset.mem_Ico, Finset.mem_Ioc]; omega
    linarith [h1.1]


theorem Cl.smul {x : ℕ → ℝ} {β θ : ℝ} (h : Cl x β θ) (c : ℝ) (hc : 0 ≤ c) : Cl (fun m => c * x m) (c * β) (c * θ) := by
  refine ⟨fun m => mul_nonneg hc (h.1 m), fun m => ?_, fun n => ?_⟩
  · have := mul_le_mul_of_nonneg_left (h.2.1 m) hc; simp only; linarith
  · rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (h.2.2 n) hc

theorem Cl.be {x : ℕ → ℝ} {β θ : ℝ} (h : Cl x β θ) : 0 ≤ β := le_trans (mul_nonneg (h.1 0) (R32_nn 0)) (h.2.1 0)

theorem el_add (φ ψ : ℕ → ℤ → ℝ) : el (fun n d => φ n d + ψ n d) = el φ + el ψ := by
  unfold el
  ext n : 1
  rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_add, add_mul]

theorem cf_el_le {φ : ℕ → ℤ → ℝ} (h : ∀ n d, 0 ≤ φ n d) (n : ℕ) (d : ℤ) : cf n d (el φ) ≤ φ n d := by
  rw [cf_el]; split_ifs; exacts [le_rfl, h n d]

noncomputable def RS (N : ℕ) : RR := io 0 gg * el (sR N) + io 0 bb * (io (-1) gg * el (sM N))

theorem RS_nn (N : ℕ) : N2 (RS N) :=
  ((io_nn 0 gg_nn).mul (el_nn (sR_nn N))).add ((io_nn 0 bb_nn).mul ((io_nn (-1) gg_nn).mul (el_nn (sM_nn N))))

theorem C0_split (N : ℕ) : C0 N = io 0 gg * el (zP N) + RS N := by
  have e : sP N = fun n d => zP N n d + sR N n d := by funext n d; exact sP_split N n d
  unfold C0 RS
  rw [e, el_add]; ring

theorem RS_class : ∃ C1 : ℝ, 0 < C1 ∧ ∀ N : ℕ, 8 ≤ N → ∃ β : ℝ, ∃ γ : ℕ → ℝ, Cl γ β (C1 * Th N) ∧
    ∀ n m : ℕ, m ≤ n → ∑ e ∈ Finset.Icc (-(n:ℤ)) n, cf m e (RS N) ≤ γ m := by
  obtain ⟨D, hD, hy⟩ := yy_class
  obtain ⟨K, hK, hM⟩ := sM_level
  obtain ⟨B, hB, cg, cb⟩ := Cl_gg
  refine ⟨2 * (2 * D) + 2 * (2 * (2 * D + K * D)), by positivity, fun N hN => ?_⟩
  obtain ⟨β, hβ, c1, c2⟩ := hy N (by omega)
  have rP := c1.smul 2 (by norm_num)
  have rM := rP.add (c2.smul K hK)
  have k1 := Cl_cv cg rP
  have k2 := Cl_cv cb (Cl_cv cg rM)
  have k3 := k1.add k2
  refine ⟨_, _, ⟨k3.1, k3.2.1, fun n => (k3.2.2 n).trans (le_of_eq (by ring))⟩, fun n m hm => ?_⟩
  unfold RS
  simp only [cf_add, Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · refine (level_io_mul 0 (by norm_num) gg_nn (el_nn (sR_nn N)) (Sup.el _) m n hm).trans ?_
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (gg_nn i)
    refine (Finset.sum_le_sum fun e _ => cf_el_le (sR_nn N) (m-i) e).trans ((sR_level N (m-i) _).trans (le_of_eq ?_))
    beta_reduce
    split_ifs <;> ring
  · refine (level_io_mul 0 (by norm_num) bb_nn ((io_nn (-1) gg_nn).mul (el_nn (sM_nn N))) (Sup.io_mul _ (by norm_num) _ (Sup.el _)) m n hm).trans ?_
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (bb_nn i)
    refine (level_io_mul (-1) (by norm_num) gg_nn (el_nn (sM_nn N)) (Sup.el _) (m-i) n (by omega)).trans ?_
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (gg_nn j)
    refine (Finset.sum_le_sum fun e _ => cf_el_le (sM_nn N) (m-i-j) e).trans ((hM N (m-i-j) hN _).trans (le_of_eq ?_))
    beta_reduce
    split_ifs <;> ring

noncomputable def ze (N n m : ℕ) : ℝ := if N < m ∧ m ≤ n then ii m * (lP m (-1) + lP m 0 + lP m 1) else 0

theorem lP_nn (n : ℕ) (d : ℤ) : 0 ≤ lP n d := log_ratio_nn _ _ (c_le n d).2.1
theorem lM_nn (n : ℕ) (d : ℤ) : 0 ≤ lM n d := log_ratio_nn _ _ (c_le n d).1
theorem lA_nn (n : ℕ) (d : ℤ) : 0 ≤ lA n d := log_ratio_nn _ _ (c_le n d).2.2

theorem ze_nn (N n m : ℕ) : 0 ≤ ze N n m := ite_nn _ (mul_nonneg (ii_pos m).le (add_nonneg (add_nonneg (lP_nn _ _) (lP_nn _ _)) (lP_nn _ _)))

theorem ze_class : ∃ B : ℝ, 0 < B ∧ ∀ (N n : ℕ) (G θ : ℝ), 0 ≤ G → (∀ m : ℕ, ∀ e : ℤ, N < m → m ≤ n → |e| ≤ 1 → lP m e ≤ G) →
    (∑ m ∈ Finset.Ioc N n, ii m * (lP m (-1) + lP m 0 + lP m 1) ≤ θ) → Cl (ze N n) (B * G) θ := by
  obtain ⟨c, C, hc, hC, h⟩ := ii_R32
  refine ⟨3 * C, by positivity, fun N n G θ hG h1 h2 => ⟨ze_nn N n, fun m => ?_, fun M => ?_⟩⟩
  · unfold ze
    split_ifs with hm
    · have a1 := h1 m (-1) hm.1 hm.2 (by norm_num)
      have a2 := h1 m 0 hm.1 hm.2 (by norm_num)
      have a3 := h1 m 1 hm.1 hm.2 (by norm_num)
      have b := (mul_le_mul_of_nonneg_right (ii_le_ss m) (R32_nn m)).trans (h m (by omega)).2.1
      have b0 := mul_nonneg (ii_pos m).le (R32_nn m)
      have := mul_le_mul b (show lP m (-1) + lP m 0 + lP m 1 ≤ 3 * G by linarith)
        (add_nonneg (add_nonneg (lP_nn _ _) (lP_nn _ _)) (lP_nn _ _)) hC.le
      linarith
    · rw [zero_mul]; positivity
  · refine le_trans ?_ h2
    unfold ze
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) fun m _ _ =>
      mul_nonneg (ii_pos m).le (add_nonneg (add_nonneg (lP_nn _ _) (lP_nn _ _)) (lP_nn _ _))
    exact Finset.mem_Ioc.2 (Finset.mem_filter.1 hm).2

theorem Z_cf (N n m : ℕ) (hm : m ≤ n) (e : ℤ) : cf m e (io 0 gg * el (zP N)) ≤
    if |e| ≤ 1 then cv (fun i => PowerSeries.coeff i gg) (ze N n) m else 0 := by
  rw [cf_io_mul]
  split_ifs with he
  · refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (gg_nn i)
    rw [mul_zero, sub_zero]
    refine (cf_el_le (zP_nn N) _ _).trans ?_
    unfold zP ze wP
    by_cases h : N < m - i
    · rw [if_pos ⟨h, he⟩, if_pos ⟨h, by omega⟩]
      refine mul_le_mul_of_nonneg_left ?_ (ii_pos _).le
      have a1 := lP_nn (m-i) (-1)
      have a2 := lP_nn (m-i) 0
      have a3 := lP_nn (m-i) 1
      rw [abs_le] at he
      rcases (show e = -1 ∨ e = 0 ∨ e = 1 by omega) with rfl | rfl | rfl <;> linarith
    · rw [if_neg (fun q => h q.1), if_neg (fun q => h q.1)]
  · refine (Finset.sum_eq_zero fun i _ => ?_).le
    rw [mul_zero, sub_zero, cf_el]
    unfold zP
    simp [he]

theorem core : ∃ (E : ℕ) (C : ℝ), 0 < C ∧ ∀ N : ℕ, 8 ≤ N → ∃ β : ℝ, 0 ≤ β ∧ ∀ n : ℕ, N < n → ∀ d : ℤ, (E:ℤ) ≤ |d| →
    ∀ G θ : ℝ, 0 ≤ G → (∀ m : ℕ, ∀ e : ℤ, N < m → m ≤ n → |e| ≤ 1 → lP m e ≤ G) →
    (∑ m ∈ Finset.Ioc N n, ii m * (lP m (-1) + lP m 0 + lP m 1) ≤ θ) →
    lP n d ≤ G / 8 + C * (1 + Real.log n) * (θ + Th N) + β := by
  obtain ⟨c, C, hc, hC, hi⟩ := ii_R32
  obtain ⟨Bz, hBz, hz⟩ := ze_class
  obtain ⟨B, hB, cg, cb⟩ := Cl_gg
  obtain ⟨C1, hC1, hR⟩ := RS_class
  obtain ⟨Cl', hCl, hl⟩ := gen_level
  obtain ⟨E, Cz, hCz, hE⟩ := green_zero (c / (64 * Bz)) (by positivity)
  set η := c / (64 * Bz) with hη
  have hη0 : 0 < η := by positivity
  refine ⟨E, (4 * η * B + 2 * Cz + Cl' * C1) / c, by positivity, fun N hN => ?_⟩
  obtain ⟨β, γ, hγ, hγ'⟩ := hR N hN
  have hβ := hγ.be
  refine ⟨Cl' * β / c, by positivity, fun n hn d hd G θ hG h1 h2 => ?_⟩
  have hzc := hz N n G θ hG h1 h2
  have hθ := hzc.th
  have hw := Cl_cv cg hzc
  have g := wP_green N (by omega) n hn d
  have e1 : ∑ k ∈ Finset.range (n+1), ∑ m ∈ Finset.range (n+1), ∑ e ∈ Finset.Icc (-(n:ℤ)) n, Tk k (n-m) (d-e) * cf m e (C0 N)
      = (∑ k ∈ Finset.range (n+1), ∑ m ∈ Finset.range (n+1), ∑ e ∈ Finset.Icc (-(n:ℤ)) n, Tk k (n-m) (d-e) * cf m e (io 0 gg * el (zP N)))
       + ∑ k ∈ Finset.range (n+1), ∑ m ∈ Finset.range (n+1), ∑ e ∈ Finset.Icc (-(n:ℤ)) n, Tk k (n-m) (d-e) * cf m e (RS N) := by
    rw [C0_split]
    simp only [cf_add, mul_add, Finset.sum_add_distrib]
  rw [e1] at g
  have g1 := hl (RS N) (RS_nn N) γ β _ hγ n (by omega) (fun m hm => hγ' n m hm) d
  have g2 := hE _ _ _ n d (by omega) hd hw.1 (fun m _ => hw.2.1 m) (hw.2.2 n)
  have g3 : (∑ k ∈ Finset.range (n+1), ∑ m ∈ Finset.range (n+1), ∑ e ∈ Finset.Icc (-(n:ℤ)) n, Tk k (n-m) (d-e) * cf m e (io 0 gg * el (zP N)))
      ≤ ∑ k ∈ Finset.range (n+1), ∑ m ∈ Finset.range (n+1), ∑ e ∈ Finset.Icc (-1:ℤ) 1, Tk k (n-m) (d-e) * cv (fun i => PowerSeries.coeff i gg) (ze N n) m := by
    refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun m hm => ?_
    rw [Finset.mem_range] at hm
    refine (Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (Z_cf N n m (by omega) e) (Tk_nonneg _ _ _)).trans ?_
    simp only [mul_ite, mul_zero]
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_) fun e _ _ => mul_nonneg (Tk_nonneg _ _ _) (hw.1 m)
    exact Finset.mem_Icc.2 (abs_le.1 (Finset.mem_filter.1 he).2)
  have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hT := Th_nn N
  have q0 := mul_le_mul_of_nonneg_right (g.trans (add_le_add g3 le_rfl)) (R32_nn n)
  rw [add_mul] at q0
  have q1 := q0.trans (add_le_add g2 g1)
  have q2 : c * lP n d ≤ wP n d * R32 n := by
    unfold wP
    have := mul_le_mul_of_nonneg_right (hi n (by omega)).1 (lP_nn n d)
    linarith
  have q3 : η * (4 * (Bz * G * 2)) = c * (G / 8) := by rw [hη]; field_simp; ring
  have q4 : η * (4 * (B * θ)) ≤ 4 * η * B * (1 + Real.log n) * θ := by
    have : 0 ≤ 4 * η * B * Real.log n * θ := by positivity
    linarith
  have q5 : c * lP n d ≤ c * (G / 8) + (4 * η * B + 2 * Cz + Cl' * C1) * (1 + Real.log n) * (θ + Th N) + Cl' * β := by
    have p1 : 0 ≤ (4 * η * B + 2 * Cz) * (1 + Real.log n) * Th N := by positivity
    have p2 : 0 ≤ (Cl' * C1) * (1 + Real.log n) * θ := by positivity
    linarith
  have : lP n d ≤ (c * (G / 8) + (4 * η * B + 2 * Cz + Cl' * C1) * (1 + Real.log n) * (θ + Th N) + Cl' * β) / c := by
    rw [le_div_iff₀ hc]; linarith
  refine this.trans (le_of_eq ?_)
  field_simp


theorem lA_far (n : ℕ) (d : ℤ) (h : (n:ℤ) ≤ |d|) : lA n d = 0 := by
  unfold lA; rw [cA_big n d h, div_self (by exact_mod_cast (cS_pos n).ne')]; simp

theorem lA_base (M : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ n ≤ M, ∀ d, lA n d ≤ B := by
  refine ⟨∑ n ∈ Finset.range (M+1), ∑ d ∈ Finset.Icc (-(M:ℤ)) M, lA n d,
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => lA_nn _ _, fun n hn d => ?_⟩
  by_cases h : (n:ℤ) ≤ |d|
  · rw [lA_far n d h]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => lA_nn _ _
  · have h1 : d ∈ Finset.Icc (-(M:ℤ)) M := by
      rw [Finset.mem_Icc]; push Not at h; rw [abs_lt] at h; omega
    refine (Finset.single_le_sum (f := fun d => lA n d) (fun d _ => lA_nn n d) h1).trans ?_
    exact Finset.single_le_sum (f := fun n => ∑ d ∈ Finset.Icc (-(M:ℤ)) M, lA n d)
      (fun n _ => Finset.sum_nonneg fun _ _ => lA_nn _ _) (Finset.mem_range.2 (by omega))

theorem log_mono (a b : ℕ) (h : a ≤ b) : Real.log a ≤ Real.log b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp; exact Real.log_natCast_nonneg b
  · exact Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast h)

/-- strong induction with relocation -/
theorem run (E : ℕ) (hE : 1 ≤ E) : ∃ K : ℝ, ∀ (N : ℕ) (κ τ : ℝ), 0 ≤ κ → 0 ≤ τ →
    (∀ n ≤ N + 5 * E + 2, ∀ d, lA n d ≤ κ) → K ≤ κ / 2 →
    (∀ n, N < n → ∀ d : ℤ, (E:ℤ) ≤ |d| → (∀ m < n, ∀ e, lA m e ≤ κ + τ * Real.log m) → lA n d ≤ (κ + τ * Real.log n) / 2) →
    ∀ n d, lA n d ≤ κ + τ * Real.log n := by
  obtain ⟨K, hK⟩ := reloc_A (2*E) (by omega)
  refine ⟨K, fun N κ τ hκ hτ h0 h1 h2 n => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro d
    have hl : 0 ≤ τ * Real.log n := mul_nonneg hτ (Real.log_natCast_nonneg n)
    by_cases hn : n ≤ N + 5 * E + 2
    · have := h0 n hn d; linarith
    by_cases hd : (E:ℤ) ≤ |d|
    · have := h2 n (by omega) d hd ih; linarith
    · push Not at hd
      rw [abs_lt] at hd
      have a1 : ((2*E:ℕ):ℤ) ≤ |d - ((n-2*E:ℕ):ℤ)| := by rw [le_abs]; omega
      have a2 := hK n d (by omega) a1 (Or.inl (by omega))
      have a3 : (E:ℤ) ≤ |d + ((2*E:ℕ):ℤ)| := by rw [le_abs]; omega
      have a4 := h2 (n-2*E) (by omega) (d + ((2*E:ℕ):ℤ)) a3 (fun m hm e => ih m (by omega) e)
      have a5 := mul_le_mul_of_nonneg_left (log_mono (n-2*E) n (by omega)) hτ
      linarith

theorem step : ∃ (E : ℕ) (C K : ℝ), 1 ≤ E ∧ 0 < C ∧ 0 ≤ K ∧ ∀ N : ℕ, 8 ≤ N → ∃ β : ℝ, 0 ≤ β ∧ ∀ n : ℕ, N < n → ∀ d : ℤ, (E:ℤ) ≤ |d| →
    ∀ κ τ κ0 τ0 δ : ℝ, 0 ≤ κ → 0 ≤ τ → 0 ≤ κ0 → 0 ≤ τ0 → (∀ m < n, ∀ e, lA m e ≤ κ + τ * Real.log m) →
    (∀ m < n, ∀ e, lA m e ≤ κ0 + τ0 * Real.log m) → (∀ n : ℕ, ∑ m ∈ Finset.Ioc N n, ii m * (1 + Real.log m) ≤ δ) →
    lA n d ≤ (κ + τ * Real.log n + K) / 8 + C * (1 + Real.log n) * (3 * δ * (κ0 + K + τ0) + Th N) + β := by
  obtain ⟨E, C, hC, h⟩ := core
  obtain ⟨K, hK⟩ := reloc_P
  refine ⟨E + 1, C, |K|, by omega, hC, abs_nonneg K, fun N hN => ?_⟩
  obtain ⟨β, hβ, hb⟩ := h N hN
  refine ⟨β + Real.log 2, add_nonneg hβ (Real.log_nonneg (by norm_num)), fun n hn d hd κ τ κ0 τ0 δ k1 k2 k3 k4 i1 i2 i3 => ?_⟩
  have hK' := le_abs_self K
  have hKn := abs_nonneg K
  have hl := Real.log_natCast_nonneg n
  push_cast at hd
  have := hb n hn d (by omega) (κ + τ * Real.log n + |K|) (3 * δ * (κ0 + |K| + τ0)) (by positivity) ?_ ?_
  · have h2 := lA_le_lP n (by omega) d (posP n (by omega) d (Or.inl (by omega)))
    linarith
  · intro m e m1 m2 _
    have a1 := hK m e (by omega)
    have a2 := i1 (m-3) (by omega) e
    have a3 := mul_le_mul_of_nonneg_left (log_mono (m-3) n (by omega)) k2
    linarith
  · have q : ∀ m ∈ Finset.Ioc N n, ii m * (lP m (-1) + lP m 0 + lP m 1) ≤ (3 * (κ0 + |K| + τ0)) * (ii m * (1 + Real.log m)) := by
      intro m hm
      rw [Finset.mem_Ioc] at hm
      have p : ∀ e, lP m e ≤ (κ0 + |K| + τ0) * (1 + Real.log m) := by
        intro e
        have a1 := hK m e (by omega)
        have a2 := i2 (m-3) (by omega) e
        have a3 := mul_le_mul_of_nonneg_left (log_mono (m-3) m (by omega)) k4
        have a4 := Real.log_natCast_nonneg m
        have a5 : 0 ≤ (κ0 + |K|) * Real.log m := by positivity
        linarith
      have := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (p (-1)) (p 0)) (p 1)) (ii_pos m).le
      linarith
    refine (Finset.sum_le_sum q).trans ?_
    rw [← Finset.mul_sum]
    have := mul_le_mul_of_nonneg_left (i3 n) (show 0 ≤ 3 * (κ0 + |K| + τ0) by positivity)
    linarith

theorem apriori : ∃ κ τ : ℝ, 0 ≤ κ ∧ 0 ≤ τ ∧ ∀ n d, lA n d ≤ κ + τ * Real.log n := by
  obtain ⟨E, C, K, hE, hC, hK, h⟩ := step
  obtain ⟨R, hR⟩ := run E hE
  obtain ⟨N0, hN0⟩ := log_tail (1 / (48 * C)) (by positivity)
  obtain ⟨β, hβ, hb⟩ := h (N0 + 8) (by omega)
  obtain ⟨B, hB, hB'⟩ := lA_base (N0 + 8 + 5 * E + 2)
  have hT := Th_nn (N0+8)
  have hCT : 0 ≤ C * Th (N0+8) := by positivity
  have hR0 := abs_nonneg R
  have hR1 := le_abs_self R
  set L := 4 * (K + C * Th (N0+8) + β) + 2 * |R| + B with hL
  have hL0 : 0 ≤ L := by positivity
  refine ⟨L, L, hL0, hL0, hR (N0+8) L L hL0 hL0 (fun n hn d => (hB' n hn d).trans (by linarith)) (by linarith) ?_⟩
  intro n hn d hd ih
  have := hb n hn d hd L L L L (1 / (48 * C)) hL0 hL0 hL0 hL0 ih ih (fun n => hN0 (N0+8) (by omega) n)
  have hl := Real.log_natCast_nonneg n
  have e : C * (1 + Real.log n) * (3 * (1 / (48 * C)) * (L + K + L) + Th (N0+8)) = (1 + Real.log n) * ((L + K + L) / 16 + C * Th (N0+8)) := by
    field_simp; ring
  rw [e] at this
  have f : 0 ≤ Real.log n * (L / 4 - K / 16 - C * Th (N0+8)) := mul_nonneg hl (by linarith)
  linarith

theorem final_run (hTh : ∀ δ : ℝ, 0 < δ → ∀ N1 : ℕ, ∃ N ≥ N1, Th N ≤ δ) (τ : ℝ) (hτ : 0 < τ) :
    ∃ κ : ℝ, ∀ n d, lA n d ≤ κ + τ * Real.log n := by
  obtain ⟨κ0, τ0, hκ0, hτ0, h0⟩ := apriori
  obtain ⟨E, C, K, hE, hC, hK, h⟩ := step
  obtain ⟨R, hR⟩ := run E hE
  set δ := τ / (24 * C * (κ0 + K + τ0 + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨N0, hN0⟩ := log_tail δ hδ0
  obtain ⟨N, hN, hT⟩ := hTh (τ / (8 * C)) (by positivity) (N0 + 8)
  obtain ⟨β, hβ, hb⟩ := h N (by omega)
  obtain ⟨B, hB, hB'⟩ := lA_base (N + 5 * E + 2)
  have hR0 := abs_nonneg R
  have hR1 := le_abs_self R
  set L := 4 * (K + τ + β) + 2 * |R| + B with hL
  have hL0 : 0 ≤ L := by positivity
  refine ⟨L, hR N L τ hL0 hτ.le (fun n hn d => (hB' n hn d).trans (by linarith)) (by linarith) ?_⟩
  intro n hn d hd ih
  have := hb n hn d hd L τ κ0 τ0 δ hL0 hτ.le hκ0 hτ0 ih (fun m _ e => h0 m e) (fun n => hN0 N (by omega) n)
  have hl := Real.log_natCast_nonneg n
  have e1 : C * (3 * δ * (κ0 + K + τ0)) ≤ τ / 8 := by
    have : C * (3 * δ * (κ0 + K + τ0 + 1)) = τ / 8 := by rw [hδ]; field_simp; ring
    have : 0 ≤ C * (3 * δ) := by positivity
    linarith
  have e2 : C * Th N ≤ τ / 8 := by
    have := mul_le_mul_of_nonneg_left hT hC.le
    refine this.trans (le_of_eq ?_); field_simp
  have e3 : C * (1 + Real.log n) * (3 * δ * (κ0 + K + τ0) + Th N) ≤ (1 + Real.log n) * (τ / 4) := by
    have := mul_le_mul_of_nonneg_left (add_le_add e1 e2) (show 0 ≤ 1 + Real.log n by linarith)
    linarith
  have f : 0 ≤ Real.log n * τ := by positivity
  linarith


/-- Minkowski by duality -/
theorem mink {ι : Type*} (J : Finset ι) (S : Finset ℤ) (f : ℤ → ℝ) (a : ι → ℤ → ℝ) (P : ι → ℝ) (hf : ∀ d, 0 ≤ f d)
    (hP : ∀ j ∈ J, 0 ≤ P j) (h : ∀ d ∈ S, f d ≤ ∑ j ∈ J, a j d) (h2 : ∀ j ∈ J, ∑ d ∈ S, (a j d)^2 ≤ (P j)^2) :
    ∑ d ∈ S, f d ^ 2 ≤ (∑ j ∈ J, P j)^2 := by
  have hX : 0 ≤ ∑ d ∈ S, f d ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs := Real.mul_self_sqrt hX
  have hs0 := Real.sqrt_nonneg (∑ d ∈ S, f d ^ 2)
  set s := Real.sqrt (∑ d ∈ S, f d ^ 2)
  have hT : 0 ≤ ∑ j ∈ J, P j := Finset.sum_nonneg hP
  have key : ∑ d ∈ S, f d ^ 2 ≤ s * ∑ j ∈ J, P j := by
    calc _ ≤ ∑ d ∈ S, f d * ∑ j ∈ J, a j d := Finset.sum_le_sum fun d hd => by
          rw [pow_two]; exact mul_le_mul_of_nonneg_left (h d hd) (hf d)
      _ = ∑ j ∈ J, ∑ d ∈ S, f d * a j d := by simp only [Finset.mul_sum]; exact Finset.sum_comm
      _ ≤ ∑ j ∈ J, s * P j := Finset.sum_le_sum fun j hj => by
          have c := Finset.sum_mul_sq_le_sq_mul_sq S f (a j)
          have c2 := mul_le_mul_of_nonneg_left (h2 j hj) hX
          have c3 := mul_nonneg hs0 (hP j hj)
          by_contra hh
          push Not at hh
          nlinarith
      _ = _ := by rw [Finset.mul_sum]
  rcases hs0.eq_or_lt with h0 | h0
  · rw [← hs, ← h0]; simp; positivity
  · have : s ≤ ∑ j ∈ J, P j := by
      rw [← hs] at key; exact le_of_mul_le_mul_left key h0
    rw [← hs]; nlinarith

theorem log_sqrt_bd (L : ℕ) (hL : 1 ≤ L) : 1 + Real.log L ≤ 2 * Real.sqrt L ∧ (1 + Real.log L)^2 ≤ 16 * Real.sqrt L := by
  have h1 : (0:ℝ) < L := by exact_mod_cast hL
  have h2 := Real.sqrt_pos.2 h1
  have h3 := Real.sqrt_pos.2 h2
  have a := Real.log_le_sub_one_of_pos h2
  have b := Real.log_le_sub_one_of_pos h3
  have e1 := Real.log_sqrt h1.le
  have e2 := Real.log_sqrt h2.le
  have e3 := Real.mul_self_sqrt h2.le
  have l0 := Real.log_natCast_nonneg L
  constructor
  · linarith
  · have : 1 + Real.log L ≤ 4 * Real.sqrt (Real.sqrt L) := by linarith
    nlinarith

theorem R32_pos (n : ℕ) (h : 1 ≤ n) : 0 < R32 n := by
  unfold R32
  have : (0:ℝ) < (n:ℝ) := by exact_mod_cast h
  exact mul_pos this (Real.sqrt_pos.2 this)

theorem tele_sum (s K : ℕ) (hs : 1 ≤ s) : ∑ k ∈ Finset.range K, 1 / R32 (k+s) ≤ 4 / Real.sqrt s := by
  have : ∑ k ∈ Finset.range K, 1 / R32 (k+s) ≤ 4 * (1 / Real.sqrt s - 1 / Real.sqrt ((K+s:ℕ):ℝ)) := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ]
      have := tele (K+s) (by omega)
      rw [show K + s + 1 = K + 1 + s by ring] at this
      linarith
  have h0 : 0 ≤ 1 / Real.sqrt ((K+s:ℕ):ℝ) := by positivity
  rw [div_eq_mul_one_div]; linarith

theorem Tk_l2 : ∃ Q : ℕ → ℕ → ℝ, (∀ k L, 0 ≤ Q k L) ∧ (∀ k L, ∀ S : Finset ℤ, ∀ e : ℤ, ∑ d ∈ S, Tk k L (d-e)^2 ≤ Q k L ^2) ∧
    (∀ K, ∑ k ∈ Finset.range K, Q k 0 ≤ 1) ∧ ∃ C : ℝ, 0 < C ∧ ∀ L K : ℕ, 1 ≤ L → ∑ k ∈ Finset.range K, Q k L ≤ C / L := by
  obtain ⟨C0, hC0, h0⟩ := green_bound
  obtain ⟨C, hC, h1⟩ := Tk_sq
  have lg : ∀ L : ℕ, 0 ≤ 1 + Real.log L := fun L => by have := Real.log_natCast_nonneg L; linarith
  refine ⟨fun k L => if L = 0 then (if k = 0 then 1 else 0) else (if k = 0 then C0 * (1 + Real.log L) / R32 L else
    Real.sqrt (8*C) * (R32 (Nat.sqrt L + 1) / (R32 L * R32 (k + (Nat.sqrt L + 1))))), ?_, ?_, ?_, 2 * C0 + 8 * Real.sqrt (8*C), by positivity, ?_⟩
  · intro k L
    have a := R32_nn L
    have b := R32_nn (Nat.sqrt L + 1)
    have c := R32_nn (k + (Nat.sqrt L + 1))
    have d := lg L
    beta_reduce
    split_ifs <;> positivity
  · intro k L S e
    have red : ∀ S : Finset ℤ, ∀ X : ℝ, (∀ S : Finset ℤ, ∑ d ∈ S, Tk k L d ^ 2 ≤ X) → ∑ d ∈ S, Tk k L (d-e)^2 ≤ X := by
      intro S X h
      have := h (S.image (fun d => d - e))
      rwa [Finset.sum_image (fun x _ y _ h => by simpa using h)] at this
    refine red S _ fun S => ?_
    have single : ∀ X : ℝ, 0 ≤ X → (∀ d, Tk k L d ≤ if d = 0 then X else 0) → ∑ d ∈ S, Tk k L d ^ 2 ≤ X ^ 2 := by
      intro X hX h
      calc _ ≤ ∑ d ∈ S, (if d = 0 then X^2 else 0) := Finset.sum_le_sum fun d _ => by
            have := h d
            have t := Tk_nonneg k L d
            split_ifs at this ⊢
            · exact pow_le_pow_left₀ t this 2
            · have : Tk k L d = 0 := le_antisymm this t
              rw [this]; norm_num
        _ ≤ X^2 := by rw [Finset.sum_ite_eq']; split_ifs; exacts [le_rfl, sq_nonneg X]
    beta_reduce
    by_cases hL : L = 0
    · subst hL
      rw [if_pos rfl]
      refine single _ (by split_ifs <;> norm_num) fun d => (Tk_size_zero k d).trans ?_
      split_ifs <;> simp_all
    rw [if_neg hL]
    have hLp : 1 ≤ L := by omega
    have hRL := R32_pos L hLp
    by_cases hk : k = 0
    · subst hk
      rw [if_pos rfl]
      refine single _ (div_nonneg (mul_nonneg hC0.le (lg L)) hRL.le) fun d => ?_
      split_ifs with hd
      · rw [le_div_iff₀ hRL]
        have := h0 L 1 d hLp
        rw [Finset.sum_range_one] at this
        exact this
      · exact (Tk_k_zero L d hd).le
    · rw [if_neg hk]
      obtain ⟨a1, a2⟩ := h1 k L S (by omega) hLp
      set T := ∑ e ∈ S, Tk k L e ^ 2
      set s := Nat.sqrt L + 1 with hs
      have hsp : 1 ≤ s := by omega
      have hks := R32_pos (k+s) (by omega)
      have sq32 : ∀ m : ℕ, R32 m ^ 2 = (m:ℝ)^3 := fun m => by
        unfold R32; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      have b1 : R32 L ≤ (s:ℝ)^3 := by
        have hs1 : Real.sqrt L ≤ s := by
          rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
          have := Nat.lt_succ_sqrt L
          have : L ≤ s^2 := by rw [hs, pow_two]; exact this.le
          exact_mod_cast this
        have : R32 L = Real.sqrt L ^ 3 := by
          unfold R32
          nlinarith [Real.mul_self_sqrt (show (0:ℝ) ≤ L by positivity)]
        rw [this]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hs1 3
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity), sq32 s, sq32 (k+s), ← mul_div_assoc, le_div_iff₀ (by rw [← sq32]; positivity)]
      have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have c1 : ((k+s:ℕ):ℝ)^3 ≤ 4 * ((k:ℝ)^3 + (s:ℝ)^3) := by
        push_cast
        have hk0 : (0:ℝ) ≤ k := by positivity
        have hs0 : (0:ℝ) ≤ s := by positivity
        nlinarith [mul_nonneg (add_nonneg hk0 hs0) (sq_nonneg ((k:ℝ) - s))]
      have c2 := mul_le_mul_of_nonneg_left c1 (mul_nonneg hT (sq_nonneg (R32 L)))
      have c3 := mul_le_mul_of_nonneg_left a2 hRL.le
      have c4 := mul_le_mul_of_nonneg_right a1 (show (0:ℝ) ≤ (s:ℝ)^3 by positivity)
      have c5 := mul_le_mul_of_nonneg_right b1 hC.le
      linarith
  · intro K
    simp only [if_true]
    rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
  · intro L K hL
    have hRL := R32_pos L hL
    have hL' : (0:ℝ) < L := by exact_mod_cast hL
    have hsq := Real.sqrt_pos.2 hL'
    set s := Nat.sqrt L + 1 with hs
    have hs2 : (s:ℝ) ≤ 2 * Real.sqrt L := by
      have a := Real.nat_sqrt_le_real_sqrt (a := L)
      have b : 1 ≤ Real.sqrt L := by rw [Real.one_le_sqrt]; exact_mod_cast hL
      rw [hs]; push_cast; linarith
    have hsp : (0:ℝ) < s := by rw [hs]; positivity
    have hq := Real.sqrt_pos.2 hsp
    calc _ ≤ ∑ k ∈ Finset.range K, ((if k = 0 then C0 * (1 + Real.log L) / R32 L else 0) + Real.sqrt (8*C) * (R32 s / R32 L) * (1 / R32 (k + s))) := by
          refine Finset.sum_le_sum fun k _ => ?_
          beta_reduce
          rw [if_neg (show ¬ L = 0 by omega)]
          have a := R32_nn s
          have c := R32_nn (k + s)
          split_ifs
          · have : 0 ≤ Real.sqrt (8*C) * (R32 s / R32 L) * (1 / R32 (k + s)) := by positivity
            linarith
          · rw [zero_add]; refine le_of_eq ?_
            rw [mul_assoc]; congr 1; rw [div_mul_div_comm, mul_one]
      _ ≤ C0 * (1 + Real.log L) / R32 L + Real.sqrt (8*C) * (R32 s / R32 L) * (4 / Real.sqrt s) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          refine add_le_add ?_ (mul_le_mul_of_nonneg_left (tele_sum s K (by omega)) (by have := R32_nn s; positivity))
          rw [Finset.sum_ite_eq']; split_ifs
          · exact le_rfl
          · exact div_nonneg (mul_nonneg hC0.le (lg L)) hRL.le
      _ ≤ 2 * C0 / L + 8 * Real.sqrt (8*C) / L := by
          refine add_le_add ?_ ?_
          · rw [div_le_div_iff₀ hRL hL']; unfold R32
            have := mul_le_mul_of_nonneg_left (log_sqrt_bd L hL).1 (mul_pos hC0 hL').le
            linarith
          · have e : Real.sqrt (8*C) * (R32 s / R32 L) * (4 / Real.sqrt s) = Real.sqrt (8*C) * 4 * s / R32 L := by
              unfold R32; field_simp
            rw [e, div_le_div_iff₀ hRL hL']; unfold R32
            have := mul_le_mul_of_nonneg_left hs2 (show 0 ≤ Real.sqrt (8*C) * 4 * L by positivity)
            linarith
      _ = _ := by ring

theorem conv_harm (γ : ℕ → ℝ) (β θ : ℝ) (n : ℕ) (hn : 1 ≤ n) (h0 : ∀ m, 0 ≤ γ m) (h1 : ∀ m ≤ n, γ m * R32 m ≤ β * (1 + Real.log n))
    (h2 : ∑ m ∈ Finset.range n, γ m ≤ θ) (hβ : 0 ≤ β) :
    γ n ≤ 2 * β / n ∧ ∑ m ∈ Finset.range n, γ m / ((n-m:ℕ):ℝ) ≤ (2 * θ + 64 * β) / n := by
  have hR := R32_pos n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hsq := Real.sqrt_pos.2 hn'
  have hl := Real.log_natCast_nonneg n
  obtain ⟨l1, l2⟩ := log_sqrt_bd n hn
  constructor
  · rw [le_div_iff₀ hn']
    have a := h1 n le_rfl
    have b := mul_le_mul_of_nonneg_left l1 hβ
    unfold R32 at a
    have : γ n * n * Real.sqrt n ≤ 2 * β * Real.sqrt n := by linarith
    exact le_of_mul_le_mul_right this hsq
  · have hs : ∑ m ∈ Finset.range n, 1 / ((n-m:ℕ):ℝ) ≤ 1 + Real.log n := by
      refine le_trans (le_of_eq ?_) (harm_le n hn)
      rw [Finset.sum_range_succ', if_pos rfl, add_zero, ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [if_neg (by omega), show n - (n - 1 - j) = j + 1 by omega]
    have key : ∀ m ∈ Finset.range n, γ m / ((n-m:ℕ):ℝ) ≤ 2 / n * γ m + 4 * β * (1 + Real.log n) / R32 n * (1 / ((n-m:ℕ):ℝ)) := by
      intro m hm
      rw [Finset.mem_range] at hm
      have hd : (0:ℝ) < ((n-m:ℕ):ℝ) := by exact_mod_cast (show 0 < n - m by omega)
      have g := h0 m
      rcases (show n ≤ 2 * m ∨ n < 2 * (n-m) by omega) with h | h
      · have a : γ m ≤ 4 * β * (1 + Real.log n) / R32 n := by
          rw [le_div_iff₀ hR]
          have := mul_le_mul_of_nonneg_left (R32_half n m h) g
          have := h1 m hm.le
          linarith
        have := mul_le_mul_of_nonneg_right a (show 0 ≤ 1 / ((n-m:ℕ):ℝ) by positivity)
        rw [div_eq_mul_one_div]
        have : 0 ≤ 2 / n * γ m := by positivity
        linarith
      · have h' : (n:ℝ) ≤ 2 * ((n-m:ℕ):ℝ) := by exact_mod_cast h.le
        have a : γ m / ((n-m:ℕ):ℝ) ≤ 2 / n * γ m := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ hd hn']
          have := mul_le_mul_of_nonneg_left h' g
          linarith
        have : 0 ≤ 4 * β * (1 + Real.log n) / R32 n * (1 / ((n-m:ℕ):ℝ)) := by positivity
        linarith
    refine (Finset.sum_le_sum key).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have a := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 / (n:ℝ) by positivity)
    have b := mul_le_mul_of_nonneg_left hs (show 0 ≤ 4 * β * (1 + Real.log n) / R32 n by positivity)
    have c : 4 * β * (1 + Real.log n) / R32 n * (1 + Real.log n) ≤ 64 * β / n := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hR hn']; unfold R32
      have := mul_le_mul_of_nonneg_left l2 (show 0 ≤ 4 * β * n by positivity)
      linarith
    refine (add_le_add a (b.trans c)).trans (le_of_eq ?_)
    ring


theorem L2P : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 9 ≤ n → ∀ S : Finset ℤ, ∑ d ∈ S, wP n d ^ 2 ≤ (C / n)^2 := by
  obtain ⟨κ, τ, hκ, hτ, hA⟩ := apriori
  obtain ⟨K, hK⟩ := reloc_P
  obtain ⟨Bz, hBz, hz⟩ := ze_class
  obtain ⟨B, hB, cg, cb⟩ := Cl_gg
  obtain ⟨C1, hC1, hR⟩ := RS_class
  obtain ⟨β, γ, hγ, hγ'⟩ := hR 8 le_rfl
  obtain ⟨W, hW, hw⟩ := logweight_sum
  obtain ⟨ci, Ci, hci, hCi, hi⟩ := ii_R32
  obtain ⟨Q, hQ0, hQ1, hQ2, C, hC, hQ3⟩ := Tk_l2
  have hKn := abs_nonneg K
  have hβ := hγ.be
  have hT := Th_nn 8
  set H := κ + τ + |K| with hH
  have hH0 : 0 ≤ H := by positivity
  set θz := 3 * H * (Ci * W) with hθz
  have hθz0 : 0 ≤ θz := by positivity
  set b := 3 * (4 * (Bz * H * 2 + B * θz)) + β with hb
  have hb0 : 0 ≤ b := by positivity
  set t := 3 * (2 * θz) + C1 * Th 8 with ht
  have ht0 : 0 ≤ t := by positivity
  refine ⟨2 * b + C * (2 * t + 64 * b) + 1, by positivity, fun n hn S => ?_⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hl := Real.log_natCast_nonneg n
  have lPb : ∀ m : ℕ, ∀ e : ℤ, 8 < m → lP m e ≤ H * (1 + Real.log m) := by
    intro m e hm
    have a1 := hK m e (by omega)
    have a2 := hA (m-3) e
    have a3 := mul_le_mul_of_nonneg_left (log_mono (m-3) m (by omega)) hτ
    have a4 := le_abs_self K
    have a5 := Real.log_natCast_nonneg m
    have a6 : 0 ≤ (κ + |K|) * Real.log m := by positivity
    linarith
  have hzc := hz 8 n (H * (1 + Real.log n)) θz (by positivity) (fun m e h1 h2 _ => (lPb m e h1).trans
      (mul_le_mul_of_nonneg_left (by have := log_mono m n h2; linarith) hH0)) (by
    have q : ∀ m ∈ Finset.Ioc 8 n, ii m * (lP m (-1) + lP m 0 + lP m 1) ≤ 3 * H * Ci * ((1 + Real.log m) / R32 m) := by
      intro m hm
      rw [Finset.mem_Ioc] at hm
      have hRm := R32_pos m (by omega)
      have a := add_le_add (add_le_add (lPb m (-1) hm.1) (lPb m 0 hm.1)) (lPb m 1 hm.1)
      have b1 : ii m ≤ Ci / R32 m := by
        rw [le_div_iff₀ hRm]; exact (mul_le_mul_of_nonneg_right (ii_le_ss m) hRm.le).trans (hi m (by omega)).2.1
      have := mul_le_mul b1 a (add_nonneg (add_nonneg (lP_nn _ _) (lP_nn _ _)) (lP_nn _ _)) (by positivity)
      refine this.trans (le_of_eq (by ring))
    refine (Finset.sum_le_sum q).trans ?_
    rw [← Finset.mul_sum]
    have : ∑ m ∈ Finset.Ioc 8 n, (1 + Real.log (m:ℝ)) / R32 m ≤ W := by
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) fun m _ _ => ?_) (hw n)
      · rw [Finset.mem_Ioc] at hm; exact Finset.mem_range.2 (by omega)
      · exact div_nonneg (by have := Real.log_natCast_nonneg m; linarith) (R32_nn m)
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ 3 * H * Ci by positivity)
    linarith)
  have hwc := Cl_cv cg hzc
  have hG := (hwc.smul 3 (by norm_num)).add hγ
  set g : ℕ → ℝ := fun m => 3 * cv (fun m => PowerSeries.coeff m gg) (ze 8 n) m + γ m with hg
  have lev1 : ∀ m ≤ n, ∑ e ∈ Finset.Icc (-(n:ℤ)) n, cf m e (C0 8) ≤ g m := by
    intro m hm
    rw [C0_split]
    simp only [cf_add, Finset.sum_add_distrib]
    refine add_le_add ?_ (hγ' n m hm)
    refine (Finset.sum_le_sum fun e _ => Z_cf 8 n m hm e).trans ?_
    rw [← Finset.sum_filter]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.Icc (-1:ℤ) 1) (fun e he => Finset.mem_Icc.2 (abs_le.1 (Finset.mem_filter.1 he).2)) fun e _ _ => hwc.1 m).trans ?_
    have c3 : (Finset.Icc (-1:ℤ) 1).card = 3 := by decide
    rw [Finset.sum_const, nsmul_eq_mul, c3, Nat.cast_ofNat]
  have harm := conv_harm g b t n (by omega) hG.1 (fun m _ => (hG.2.1 m).trans (by
      have : 0 ≤ (3 * (4 * (B * θz)) + β) * Real.log n := by positivity
      linarith)) (by
      have h1 := hG.2.2 n
      rw [Finset.sum_range_succ] at h1
      have h2 := hG.1 n
      linarith) hb0
  have m1 := mink (Finset.range (n+1) ×ˢ (Finset.range (n+1) ×ˢ Finset.Icc (-(n:ℤ)) n)) S (wP n)
    (fun j d => Tk j.1 (n-j.2.1) (d-j.2.2) * cf j.2.1 j.2.2 (C0 8)) (fun j => Q j.1 (n-j.2.1) * cf j.2.1 j.2.2 (C0 8))
    (wP_nn n) (fun j _ => mul_nonneg (hQ0 _ _) (C0_nn 8 _ _)) (fun d _ => by
      refine (wP_green 8 (by norm_num) n (by omega) d).trans (le_of_eq ?_)
      rw [Finset.sum_product]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_product]) (fun j _ => by
      simp only [mul_pow]
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hQ1 _ _ S _) (sq_nonneg _))
  refine m1.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => mul_nonneg (hQ0 _ _) (C0_nn 8 _ _)) ?_ 2)
  have e1 : ∑ j ∈ Finset.range (n+1) ×ˢ (Finset.range (n+1) ×ˢ Finset.Icc (-(n:ℤ)) n), Q j.1 (n-j.2.1) * cf j.2.1 j.2.2 (C0 8)
      = ∑ m ∈ Finset.range (n+1), (∑ k ∈ Finset.range (n+1), Q k (n-m)) * ∑ e ∈ Finset.Icc (-(n:ℤ)) n, cf m e (C0 8) := by
    rw [Finset.sum_product]
    simp only [Finset.sum_product]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
  rw [e1, Finset.sum_range_succ, Nat.sub_self]
  have p1 : (∑ k ∈ Finset.range (n+1), Q k 0) * ∑ e ∈ Finset.Icc (-(n:ℤ)) n, cf n e (C0 8) ≤ 2 * b / n := by
    refine le_trans ?_ harm.1
    refine le_trans (mul_le_mul (hQ2 (n+1)) (lev1 n le_rfl) (Finset.sum_nonneg fun e _ => C0_nn 8 _ _) (by norm_num)) ?_
    rw [one_mul]
  have p2 : ∑ m ∈ Finset.range n, (∑ k ∈ Finset.range (n+1), Q k (n-m)) * ∑ e ∈ Finset.Icc (-(n:ℤ)) n, cf m e (C0 8) ≤ C * ((2 * t + 64 * b) / n) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left harm.2 hC.le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    rw [Finset.mem_range] at hm
    refine le_trans (mul_le_mul (hQ3 (n-m) (n+1) (by omega)) (lev1 m hm.le) (Finset.sum_nonneg fun e _ => C0_nn 8 _ _) (by positivity)) (le_of_eq (by ring))
  refine (add_le_add p2 p1).trans ?_
  have : (2 * b + C * (2 * t + 64 * b) + 1) / (n:ℝ) = C * ((2 * t + 64 * b) / n) + 2 * b / n + 1 / n := by ring
  rw [this]
  have : 0 ≤ 1 / (n:ℝ) := by positivity
  linarith

/-- squared logs have linear total -/
theorem L2l : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 10 ≤ n → ∀ S : Finset ℤ, ∑ d ∈ S, lP n d ^ 2 ≤ C * n ∧
    ∑ d ∈ Finset.Ioo (-(n:ℤ)) n, lM n d ^ 2 ≤ C * n := by
  obtain ⟨C, hC, h⟩ := L2P
  obtain ⟨c, D, hc, hD, hi⟩ := ii_R32
  obtain ⟨K, hK, hr⟩ := ratio_const 1
  obtain ⟨K2, hK2⟩ := corner_M
  have hP : ∀ n : ℕ, 9 ≤ n → ∀ S : Finset ℤ, ∑ d ∈ S, lP n d ^ 2 ≤ (C / c)^2 * n := by
    intro n hn S
    have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hRn := R32_pos n (by omega)
    have a := h n hn S
    have e : ∑ d ∈ S, wP n d ^ 2 = ii n ^ 2 * ∑ d ∈ S, lP n d ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ => by unfold wP; ring
    rw [e] at a
    have hX : 0 ≤ ∑ d ∈ S, lP n d ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have b := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le (hi n (by omega)).1 2) hX
    have b2 := mul_le_mul_of_nonneg_right a (sq_nonneg (R32 n))
    have e2 : (C / n)^2 * R32 n ^ 2 = C^2 * n := by
      unfold R32; rw [mul_pow, Real.sq_sqrt hn'.le]; field_simp
    rw [e2] at b2
    have : c^2 * ∑ d ∈ S, lP n d ^ 2 ≤ C^2 * n := by linarith
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  set K1 := |Real.log K| + |K2| with hK1
  have hK10 : 0 ≤ K1 := by positivity
  refine ⟨2 * (C / c)^2 + 4 * K1^2 + 1, by positivity, fun n hn S => ?_⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have x1 : 0 ≤ (C / c)^2 * n := by positivity
  have x2 : 0 ≤ K1^2 * n := by positivity
  refine ⟨(hP n (by omega) S).trans (by linarith), ?_⟩
  have pt : ∀ d ∈ Finset.Ioo (-(n:ℤ)) n, lM n d ^ 2 ≤ 2 * lP (n-1) (d-1) ^ 2 + 2 * K1^2 := by
    intro d hd
    rw [Finset.mem_Ioo] at hd
    have le : lM n d ≤ lP (n-1) (d-1) + K1 := by
      have a0 := lP_nn (n-1) (d-1)
      have a1 := le_abs_self (Real.log K)
      have a2 := le_abs_self K2
      have a3 := abs_nonneg (Real.log K)
      have a4 := abs_nonneg K2
      by_cases he : d + ((n-1:ℕ):ℤ) = 0
      · have := hK2 n d (by omega) (by rw [le_abs]; omega)
        linarith
      · have h1 := cM_ge n (n-1) (by omega) (by omega) d
        rw [show n - (n-1) = 1 by omega, (c_one _).1, if_neg he, mul_one] at h1
        have r := hr n (by omega)
        have t1 := cS_two n (by omega)
        have t2 := cS_two (n-1) (by omega)
        rw [t1, t2] at r
        push_cast at r h1
        have := log_step (x := (cM n d : ℝ)) (X := cI n) (q := 1) (y := cP (n-1) (d-1)) (Y := cI (n-1)) (K := K)
          (by exact_mod_cast cI_pos n) le_rfl (by exact_mod_cast posP (n-1) (by omega) (d-1) (Or.inl (by omega)))
          (by exact_mod_cast cI_pos (n-1)) hK (by rw [one_mul]; exact_mod_cast h1) (by linarith)
        unfold lM lP at *
        linarith
    have a0 := lP_nn (n-1) (d-1)
    have b := pow_le_pow_left₀ (lM_nn n d) le 2
    nlinarith [sq_nonneg (lP (n-1) (d-1) - K1)]
  refine (Finset.sum_le_sum pt).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Int.card_Ioo]
  have q := hP (n-1) (by omega) ((Finset.Ioo (-(n:ℤ)) n).image (fun d => d - 1))
  rw [Finset.sum_image (fun x _ y _ h => by simpa using h)] at q
  have q2 : ((n-1:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
  have q3 := mul_le_mul_of_nonneg_left q2 (show 0 ≤ (C / c)^2 by positivity)
  have q4 : (((n:ℤ) - (-(n:ℤ)) - 1).toNat : ℝ) ≤ 2 * n := by
    have : ((n:ℤ) - (-(n:ℤ)) - 1).toNat ≤ 2 * n := by omega
    exact_mod_cast this
  have q5 := mul_le_mul_of_nonneg_right q4 (show 0 ≤ 2 * K1^2 by positivity)
  linarith

theorem ptw (x δ : ℝ) (hδ : 0 < δ) : - Real.log x ≤ (2 + 1 / (2 * δ)) * |1 - x| + δ * (- Real.log x)^2 := by
  have h0 := abs_nonneg (1 - x)
  have h1 : 0 ≤ 1 / (2 * δ) * |1 - x| := by positivity
  rcases le_or_gt (1/2) x with h | h
  · have hx : 0 < x := by linarith
    have a := Real.log_le_sub_one_of_pos (inv_pos.2 hx)
    rw [Real.log_inv] at a
    have b : x⁻¹ - 1 ≤ 2 * |1 - x| := by
      have : x⁻¹ - 1 = (1 - x) * x⁻¹ := by field_simp
      rw [this]
      have i2 : x⁻¹ ≤ 2 := by rw [inv_le_comm₀ hx (by norm_num)]; linarith
      have := mul_le_mul (le_abs_self (1 - x)) i2 (inv_pos.2 hx).le h0
      linarith
    have : 0 ≤ δ * (- Real.log x)^2 := by positivity
    linarith
  · have a : 1/2 ≤ |1 - x| := (by linarith : (1:ℝ)/2 ≤ 1 - x).trans (le_abs_self _)
    have b : - Real.log x ≤ δ * (- Real.log x)^2 + 1 / (4 * δ) := by
      have : δ * (- Real.log x)^2 + 1 / (4 * δ) - (- Real.log x) = δ * (- Real.log x - 1 / (2 * δ))^2 := by field_simp; ring
      have : 0 ≤ δ * (- Real.log x - 1 / (2 * δ))^2 := by positivity
      linarith
    have c := mul_le_mul_of_nonneg_left a (show 0 ≤ 1 / (2 * δ) by positivity)
    have d : 1 / (2 * δ) * (1 / 2) = 1 / (4 * δ) := by field_simp; ring
    linarith

theorem lev_pt (δ : ℝ) (hδ : 0 < δ) (n : ℕ) :
    lev wP n ≤ (2 + 1 / (2 * δ)) * lev UP n + δ * (ii n * ∑ d ∈ Finset.Ioo (-(n:ℤ)) n, lP n d ^ 2) ∧
    lev wM n ≤ (2 + 1 / (2 * δ)) * lev UM n + δ * (ii n * ∑ d ∈ Finset.Ioo (-(n:ℤ)) n, lM n d ^ 2) := by
  have hI : (0:ℝ) < cI n := by exact_mod_cast cI_pos n
  have gen : ∀ x : ℕ, x ≤ cI n → ii n * (-Real.log ((x:ℝ) / cI n)) ≤ (2 + 1 / (2 * δ)) * (((cI n : ℝ) - x) * rh ^ n) + δ * (ii n * (-Real.log ((x:ℝ) / cI n))^2) := by
    intro x hx
    have hx' : (x:ℝ) ≤ cI n := by exact_mod_cast hx
    have a := mul_le_mul_of_nonneg_left (ptw ((x:ℝ) / cI n) δ hδ) (ii_pos n).le
    have : |1 - (x:ℝ) / cI n| = 1 - (x:ℝ) / cI n := abs_of_nonneg (by rw [sub_nonneg, div_le_one hI]; exact hx')
    rw [this] at a
    have e : ii n * (1 - (x:ℝ) / cI n) = ((cI n : ℝ) - x) * rh ^ n := by unfold ii; field_simp
    rw [← e]; linarith
  constructor
  · unfold lev
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun d _ => gen (cP n d) (c_le n d).2.1
  · unfold lev
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun d _ => gen (cM n d) (c_le n d).1

theorem sqrt_sum (n : ℕ) : ∑ k ∈ Finset.range (n+1), 1 / Real.sqrt k ≤ 2 * Real.sqrt n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hp : (0:ℝ) < ((n+1:ℕ):ℝ) := by positivity
    have a := Real.sqrt_pos.2 hp
    have a2 := Real.mul_self_sqrt hp.le
    have b2 := Real.mul_self_sqrt (show (0:ℝ) ≤ n by positivity)
    have b := Real.sqrt_nonneg (n:ℝ)
    have : 1 / Real.sqrt ((n+1:ℕ):ℝ) ≤ 2 * Real.sqrt ((n+1:ℕ):ℝ) - 2 * Real.sqrt n := by
      rw [div_le_iff₀ a]
      push_cast at a2 ⊢
      nlinarith [sq_nonneg (Real.sqrt ((n:ℝ)+1) - Real.sqrt n)]
    linarith

theorem V_small (η : ℝ) (hη : 0 < η) : ∃ N0 : ℕ, ∀ N ≥ N0, ∑ a ∈ Finset.range (N+1), xx a ≤ η * Real.sqrt N := by
  obtain ⟨C, hC, h⟩ := L2l
  obtain ⟨c, D, hc, hD, hi⟩ := ii_R32
  set δ := η / (12 * (D * C)) with hδ
  have hδ0 : 0 < δ := by positivity
  set A := 2 + 1 / (2 * δ) with hA
  have hA0 : 0 < A := by positivity
  obtain ⟨N0, h0⟩ := occupancy (η / (3 * A)) (by positivity)
  set Z := ∑ a ∈ Finset.range 10, xx a with hZ
  have hZ0 : 0 ≤ Z := Finset.sum_nonneg fun a _ => xx_nn a
  obtain ⟨N1, h1⟩ := exists_nat_ge ((3 * Z / η)^2)
  refine ⟨N0 + N1, fun N hN => ?_⟩
  have pt : ∀ a ∈ Finset.range (N+1), xx a ≤ A * (lev UM a + lev UP a) + δ * (2 * (D * C)) * (1 / Real.sqrt a) + if a < 10 then xx a else 0 := by
    intro a _
    have n1 : 0 ≤ lev UM a := Finset.sum_nonneg fun _ _ => UM_nn _ _
    have n2 : 0 ≤ lev UP a := Finset.sum_nonneg fun _ _ => UP_nn _ _
    split_ifs with ha
    · have : 0 ≤ δ * (2 * (D * C)) * (1 / Real.sqrt a) := by positivity
      have : 0 ≤ A * (lev UM a + lev UP a) := by positivity
      linarith
    · obtain ⟨p1, p2⟩ := lev_pt δ hδ0 a
      obtain ⟨q1, q2⟩ := h a (by omega) (Finset.Ioo (-(a:ℤ)) a)
      have ha' : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
      have hs := Real.sqrt_pos.2 ha'
      have hR := R32_pos a (by omega)
      have b : ii a * (C * a) ≤ D * C * (1 / Real.sqrt a) := by
        have := (mul_le_mul_of_nonneg_right (ii_le_ss a) hR.le).trans (hi a (by omega)).2.1
        rw [mul_one_div, le_div_iff₀ hs]
        have := mul_le_mul_of_nonneg_right this hC.le
        unfold R32 at this; linarith
      have r1 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left q1 (ii_pos a).le).trans b) hδ0.le
      have r2 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left q2 (ii_pos a).le).trans b) hδ0.le
      unfold xx; linarith
  refine (Finset.sum_le_sum pt).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_add_distrib]
  have s1 : A * (∑ a ∈ Finset.range (N+1), lev UM a + ∑ a ∈ Finset.range (N+1), lev UP a) ≤ η / 3 * Real.sqrt N := by
    have := h0 N (by omega)
    unfold PS sm sp at this
    simp only [PowerSeries.coeff_mk] at this
    refine (mul_le_mul_of_nonneg_left this hA0.le).trans (le_of_eq ?_)
    field_simp
  have s2 : δ * (2 * (D * C)) * ∑ a ∈ Finset.range (N+1), 1 / Real.sqrt a ≤ η / 3 * Real.sqrt N := by
    refine (mul_le_mul_of_nonneg_left (sqrt_sum N) (by positivity)).trans (le_of_eq ?_)
    rw [hδ]; field_simp; ring
  have s3 : ∑ a ∈ Finset.range (N+1) with a < 10, xx a ≤ η / 3 * Real.sqrt N := by
    have u1 : ∑ a ∈ Finset.range (N+1) with a < 10, xx a ≤ Z :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => Finset.mem_range.2 (Finset.mem_filter.1 ha).2) fun a _ _ => xx_nn a
    have u2 : 3 * Z / η ≤ Real.sqrt N := Real.le_sqrt_of_sq_le (h1.trans (by exact_mod_cast (show N1 ≤ N by omega)))
    rw [div_le_iff₀ hη] at u2
    linarith
  linarith

theorem Th_small (δ : ℝ) (hδ : 0 < δ) (N1 : ℕ) : ∃ N ≥ N1, Th N ≤ δ := by
  obtain ⟨N0, h0⟩ := V_small (δ / 8) (by positivity)
  obtain ⟨N2, h2⟩ := exists_nat_ge ((2 / δ)^2)
  set M := N0 + N1 + N2 + 1 with hM
  have hM' : (0:ℝ) < M := by rw [hM]; positivity
  have hsM := Real.sqrt_pos.2 hM'
  have tot : ∑ N ∈ Finset.Ico M (2*M), ∑ b ∈ Finset.Icc 1 N, xx b / Real.sqrt ((N+1-b:ℕ):ℝ) ≤ δ / 2 * M := by
    have s1 : ∑ N ∈ Finset.Ico M (2*M), ∑ b ∈ Finset.Icc 1 N, xx b / Real.sqrt ((N+1-b:ℕ):ℝ) ≤
        ∑ b ∈ Finset.range (2*M+1), xx b * ∑ k ∈ Finset.range (2*M+1), 1 / Real.sqrt k := by
      have : ∀ N ∈ Finset.Ico M (2*M), ∑ b ∈ Finset.Icc 1 N, xx b / Real.sqrt ((N+1-b:ℕ):ℝ) ≤
          ∑ b ∈ Finset.range (2*M+1), xx b * (if b ≤ N then 1 / Real.sqrt ((N+1-b:ℕ):ℝ) else 0) := by
        intro N hN
        rw [Finset.mem_Ico] at hN
        refine le_trans (Finset.sum_le_sum (g := fun b => xx b * (if b ≤ N then 1 / Real.sqrt ((N+1-b:ℕ):ℝ) else 0)) fun b hb => ?_)
          (Finset.sum_le_sum_of_subset_of_nonneg (fun b hb => ?_) fun b _ _ => mul_nonneg (xx_nn b) (ite_nn _ (by positivity)))
        · rw [Finset.mem_Icc] at hb
          beta_reduce
          rw [if_pos hb.2, mul_one_div]
        · rw [Finset.mem_Icc] at hb; exact Finset.mem_range.2 (by omega)
      refine (Finset.sum_le_sum this).trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun b _ => ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (xx_nn b)
      rw [← Finset.sum_filter, ← Finset.sum_image (f := fun k : ℕ => 1 / Real.sqrt (k:ℝ)) (g := fun N => N + 1 - b) (fun x hx y hy h => by
        have := (Finset.mem_filter.1 hx).2; have := (Finset.mem_filter.1 hy).2; simp only at h; omega)]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ => by positivity
      obtain ⟨N, hN, rfl⟩ := Finset.mem_image.1 hk
      have := (Finset.mem_filter.1 hN).1
      rw [Finset.mem_Ico] at this; exact Finset.mem_range.2 (by omega)
    refine s1.trans ?_
    rw [← Finset.sum_mul]
    have a := h0 (2*M) (by omega)
    have b := sqrt_sum (2*M)
    have := mul_le_mul a b (Finset.sum_nonneg fun k _ => by positivity) (by positivity)
    refine this.trans (le_of_eq ?_)
    have e := Real.mul_self_sqrt (show (0:ℝ) ≤ ((2*M:ℕ):ℝ) by positivity)
    push_cast at e ⊢
    linear_combination (δ / 4) * e
  obtain ⟨N, hN, hle⟩ : ∃ N ∈ Finset.Ico M (2*M), ∑ b ∈ Finset.Icc 1 N, xx b / Real.sqrt ((N+1-b:ℕ):ℝ) ≤ δ / 2 := by
    refine Finset.exists_le_of_sum_le (Finset.nonempty_Ico.2 (by omega)) (tot.trans (le_of_eq ?_))
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, show 2 * M - M = M by omega]; ring
  rw [Finset.mem_Ico] at hN
  refine ⟨N, by omega, ?_⟩
  unfold Th
  have : 1 / Real.sqrt N ≤ δ / 2 := by
    have u2 : 2 / δ ≤ Real.sqrt N := Real.le_sqrt_of_sq_le (h2.trans (by exact_mod_cast (show N2 ≤ N by omega)))
    have p : 0 < 2 / δ := by positivity
    have := one_div_le_one_div_of_le p u2
    rwa [one_div_div] at this
  linarith

end Prove2MeSeparableDerangements.Proof_slower_than_every_power

open Prove2MeSeparableDerangements.Proof_slower_than_every_power

theorem Prove2MeSeparableDerangements.slower_than_every_power (ε : ℝ) (hε : 0 < ε) :
    Filter.Tendsto (fun n : ℕ => (n : ℝ)^ε * proportion n) Filter.atTop Filter.atTop := by
  refine reduce (fun ε hε => ?_) ε hε
  obtain ⟨κ, h⟩ := final_run Th_small ε hε
  exact ⟨κ, 2, fun n hn => ⟨posA n (by omega) 0 (Or.inl hn), by have := h n 0; linarith⟩⟩
