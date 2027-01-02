-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request. The same proof was accepted on Prove2Me:
-- https://prove2.me/submissions/a20000ff-a0e0-4d3a-b0cf-01ee7a46583d
-- Helper declarations are in the namespace Prove2MeRosaHub.Proof_linear.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeRosaHub

open scoped Classical
open Filter Topology

open Prove2MeRosaHub

namespace Prove2MeRosaHub.Proof_linear

def Good (n D e P j lo hi : ℕ) : Prop :=
  (P ≤ n ∧ lo = P + (2*j+e) ∧ hi = P + D + j + e) ∨
  (P ≤ n ∧ lo + (2*j+e) = P ∧ hi + j = P + D) ∨
  (∃ x, P = n + x ∧ hi = x + 2*j + e ∧ lo + D = x + j) ∨
  (∃ x, P = n + x ∧ hi + 2*j + e = x ∧ lo + D + j + e = x)

theorem hit (S R : Finset ℕ) (φ ψ : ℕ → ℕ) (h : Set.InjOn φ S) :
    (S.filter (fun j => ∃ i ∈ R, φ j = ψ i)).card ≤ R.card := by
  calc _ = ((S.filter (fun j => ∃ i ∈ R, φ j = ψ i)).image φ).card := by
        rw [Finset.card_image_of_injOn]
        intro x hx y hy hxy
        have hx' := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
        have hy' := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
        exact h hx'.1 hy'.1 hxy
    _ ≤ (R.image ψ).card := by
        apply Finset.card_le_card
        intro y hy
        simp only [Finset.mem_image, Finset.mem_filter] at hy ⊢
        obtain ⟨j, ⟨_, i, hi, h2⟩, rfl⟩ := hy
        exact ⟨i, hi, h2.symm⟩
    _ ≤ R.card := Finset.card_image_le

theorem avoid (S R : Finset ℕ) (φ1 ψ1 φ2 ψ2 φ3 ψ3 φ4 ψ4 φ5 ψ5 : ℕ → ℕ)
    (h1 : Set.InjOn φ1 S) (h2 : Set.InjOn φ2 S) (h3 : Set.InjOn φ3 S)
    (h4 : Set.InjOn φ4 S) (h5 : Set.InjOn φ5 S) (hc : 5 * R.card < S.card) :
    ∃ j ∈ S, ∀ i ∈ R, φ1 j ≠ ψ1 i ∧ φ2 j ≠ ψ2 i ∧ φ3 j ≠ ψ3 i ∧ φ4 j ≠ ψ4 i ∧ φ5 j ≠ ψ5 i := by
  by_contra hcon
  push Not at hcon
  have hsub : S ⊆ (((S.filter (fun j => ∃ i ∈ R, φ1 j = ψ1 i)) ∪ (S.filter (fun j => ∃ i ∈ R, φ2 j = ψ2 i))) ∪ ((S.filter (fun j => ∃ i ∈ R, φ3 j = ψ3 i)) ∪ (S.filter (fun j => ∃ i ∈ R, φ4 j = ψ4 i)))) ∪ (S.filter (fun j => ∃ i ∈ R, φ5 j = ψ5 i)) := by
    intro j hj
    obtain ⟨i, hi, h⟩ := hcon j hj
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases e1 : φ1 j = ψ1 i
    · exact Or.inl (Or.inl (Or.inl ⟨hj, i, hi, e1⟩))
    by_cases e2 : φ2 j = ψ2 i
    · exact Or.inl (Or.inl (Or.inr ⟨hj, i, hi, e2⟩))
    by_cases e3 : φ3 j = ψ3 i
    · exact Or.inl (Or.inr (Or.inl ⟨hj, i, hi, e3⟩))
    by_cases e4 : φ4 j = ψ4 i
    · exact Or.inl (Or.inr (Or.inr ⟨hj, i, hi, e4⟩))
    exact Or.inr ⟨hj, i, hi, h e1 e2 e3 e4⟩
  have hh := Finset.card_le_card hsub
  have u1 := Finset.card_union_le (((S.filter (fun j => ∃ i ∈ R, φ1 j = ψ1 i)) ∪ (S.filter (fun j => ∃ i ∈ R, φ2 j = ψ2 i))) ∪ ((S.filter (fun j => ∃ i ∈ R, φ3 j = ψ3 i)) ∪ (S.filter (fun j => ∃ i ∈ R, φ4 j = ψ4 i)))) (S.filter (fun j => ∃ i ∈ R, φ5 j = ψ5 i))
  have u2 := Finset.card_union_le ((S.filter (fun j => ∃ i ∈ R, φ1 j = ψ1 i)) ∪ (S.filter (fun j => ∃ i ∈ R, φ2 j = ψ2 i))) ((S.filter (fun j => ∃ i ∈ R, φ3 j = ψ3 i)) ∪ (S.filter (fun j => ∃ i ∈ R, φ4 j = ψ4 i)))
  have u3 := Finset.card_union_le (S.filter (fun j => ∃ i ∈ R, φ1 j = ψ1 i)) (S.filter (fun j => ∃ i ∈ R, φ2 j = ψ2 i))
  have u4 := Finset.card_union_le (S.filter (fun j => ∃ i ∈ R, φ3 j = ψ3 i)) (S.filter (fun j => ∃ i ∈ R, φ4 j = ψ4 i))
  have k1 := hit S R φ1 ψ1 h1
  have k2 := hit S R φ2 ψ2 h2
  have k3 := hit S R φ3 ψ3 h3
  have k4 := hit S R φ4 ψ4 h4
  have k5 := hit S R φ5 ψ5 h5
  omega

def lab (p : ℕ → ℕ) (n : ℕ) (F0 l x : ℕ → ℕ) (v : ℕ) : ℕ :=
  if p ((v-1)/2) = 0 then F0 v else if v % 2 = 1 then l ((v-1)/2) else n + x ((v-1)/2)

theorem greedy (p : ℕ → ℕ) (n : ℕ) (hp : ∀ i < n, p i ≤ 2*i) (m : ℕ)
    (hm : m = ((Finset.range n).filter fun i => p i ≠ 0).card)
    (a g F0 : ℕ → ℕ) (D e X0 X1 X2 L0 L1 J : ℕ) (hX : X1 ≤ X2)
    (hg : ∀ x, X0 ≤ x → x < X1 → a (g x) = x)
    (hF0 : ∀ k < n, p k ≠ 0 → p ((p k - 1)/2) = 0 → n + X0 ≤ F0 (p k) ∧ F0 (p k) ≤ n + X2)
    (hcand : ∀ P, (L0 ≤ P ∧ P ≤ L1 ∨ n + X0 ≤ P ∧ P ≤ n + X2) →
      ∃ (S : Finset ℕ) (lo hi : ℕ → ℕ), 5*(m-1) < S.card ∧ Set.InjOn lo S ∧ Set.InjOn hi S ∧
        ∀ j ∈ S, (1 ≤ j ∧ j ≤ J) ∧ (L0 ≤ lo j ∧ lo j ≤ L1) ∧ (X0 ≤ hi j ∧ hi j < X1) ∧
          lo j ≠ g (hi j) ∧ Good n D e P j (lo j) (hi j)) :
    ∀ k ≤ n, ∃ c l x : ℕ → ℕ, ∀ i < k, p i ≠ 0 →
      (1 ≤ c i ∧ c i ≤ J) ∧ (L0 ≤ l i ∧ l i ≤ L1) ∧ (X0 ≤ x i ∧ x i < X1) ∧
      Good n D e (lab p n F0 l x (p i)) (c i) (l i) (x i) ∧
      ∀ i' < k, p i' ≠ 0 → l i ≠ g (x i') ∧ (i ≠ i' → c i ≠ c i' ∧ l i ≠ l i' ∧ x i ≠ x i') := by
  intro k
  induction k with
  | zero => intro _; exact ⟨id, id, id, by intro i hi; omega⟩
  | succ k ih =>
    intro hk
    obtain ⟨c, l, x, H⟩ := ih (by omega)
    by_cases hpk : p k = 0
    · refine ⟨c, l, x, ?_⟩
      intro i hi hpi
      have hik : i ≠ k := by rintro rfl; exact hpi hpk
      obtain ⟨h1, h2, h3, h4, h5⟩ := H i (by omega) hpi
      refine ⟨h1, h2, h3, h4, ?_⟩
      intro i' hi' hpi'
      have hik : i' ≠ k := by rintro rfl; exact hpi' hpk
      exact h5 i' (by omega) hpi'
    have hpk2 := hp k (by omega)
    have hP : (L0 ≤ lab p n F0 l x (p k) ∧ lab p n F0 l x (p k) ≤ L1 ∨ n + X0 ≤ lab p n F0 l x (p k) ∧ lab p n F0 l x (p k) ≤ n + X2) := by
      unfold lab
      split_ifs with h1 h2
      · exact Or.inr (hF0 k (by omega) hpk h1)
      · have := H ((p k - 1)/2) (by omega) h1
        left; exact this.2.1
      · have := (H ((p k - 1)/2) (by omega) h1).2.2.1
        right; omega
    obtain ⟨S, lo, hi, hc, hlo, hhi, hS⟩ := hcand _ hP
    have hR : ((Finset.range k).filter fun i => p i ≠ 0).card + 1 ≤ m := by
      rw [hm]
      have hins : (insert k ((Finset.range k).filter fun i => p i ≠ 0)) ⊆ ((Finset.range n).filter fun i => p i ≠ 0) := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range] at hy ⊢
        rcases hy with rfl | hy
        · exact ⟨by omega, hpk⟩
        · exact ⟨by omega, hy.2⟩
      have := Finset.card_le_card hins
      rw [Finset.card_insert_of_notMem (by simp)] at this
      exact this
    have hghi : Set.InjOn (fun j => g (hi j)) S := by
      intro y hy z hz hyz
      (try simp only at hyz)
      apply hhi hy hz
      have e1 := hg _ (hS y hy).2.2.1.1 (hS y hy).2.2.1.2
      have e2 := hg _ (hS z hz).2.2.1.1 (hS z hz).2.2.1.2
      rw [← e1, ← e2, hyz]
    obtain ⟨j, hjS, hj⟩ := avoid S ((Finset.range k).filter fun i => p i ≠ 0) id c lo l lo (fun i => g (x i)) hi x (fun j => g (hi j)) l
      (Set.injOn_id _) hlo hlo hhi hghi (by omega)
    obtain ⟨s1, s2, s3, s4, s5⟩ := hS j hjS
    have hj' : ∀ i < k, p i ≠ 0 → j ≠ c i ∧ lo j ≠ l i ∧ lo j ≠ g (x i) ∧ hi j ≠ x i ∧ g (hi j) ≠ l i := by
      intro i hik hpi
      exact hj i (by simp [hik, hpi])
    have hlab : ∀ i < k+1, p i ≠ 0 → lab p n F0 (Function.update l k (lo j)) (Function.update x k (hi j)) (p i) = lab p n F0 l x (p i) := by
      intro i hik hpi
      have := hp i (by omega)
      have hne : (p i - 1)/2 ≠ k := by omega
      unfold lab
      rw [Function.update_of_ne hne, Function.update_of_ne hne]
    refine ⟨Function.update c k j, Function.update l k (lo j), Function.update x k (hi j), ?_⟩
    intro i hik hpi
    rw [hlab i hik hpi]
    by_cases hi1 : i = k
    · subst hi1
      simp only [Function.update_self]
      refine ⟨s1, s2, s3, s5, ?_⟩
      intro i' hi' hpi'
      by_cases hi2 : i' = i
      · subst hi2
        simp only [Function.update_self]
        exact ⟨s4, fun h => absurd rfl h⟩
      · rw [Function.update_of_ne hi2, Function.update_of_ne hi2, Function.update_of_ne hi2]
        obtain ⟨q1, q2, q3, q4, q5⟩ := hj' i' (by omega) hpi'
        exact ⟨q3, fun _ => ⟨q1, q2, q4⟩⟩
    · rw [Function.update_of_ne hi1, Function.update_of_ne hi1, Function.update_of_ne hi1]
      obtain ⟨h1, h2, h3, h4, h5⟩ := H i (by omega) hpi
      refine ⟨h1, h2, h3, h4, ?_⟩
      intro i' hi' hpi'
      by_cases hi2 : i' = k
      · subst hi2
        simp only [Function.update_self]
        obtain ⟨q1, q2, q3, q4, q5⟩ := hj' i (by omega) hpi
        exact ⟨q5.symm, fun _ => ⟨q1.symm, q2.symm, q4.symm⟩⟩
      · rw [Function.update_of_ne hi2, Function.update_of_ne hi2, Function.update_of_ne hi2]
        exact h5 i' (by omega) hpi'

theorem cand_aux (n D e P J L0 L1 X0 X1 m : ℕ) (g lo hi : ℕ → ℕ) (j0 j1 : ℕ)
    (hN : 5*(m-1) + 3 + j0 ≤ j1)
    (h : ∀ j, j0 ≤ j → j < j1 → (1 ≤ j ∧ j ≤ J) ∧ (L0 ≤ lo j ∧ lo j ≤ L1) ∧ (X0 ≤ hi j ∧ hi j < X1) ∧
          Good n D e P j (lo j) (hi j))
    (h1 : ∀ j j', j0 ≤ j → j < j1 → j0 ≤ j' → j' < j1 → lo j = lo j' → j = j')
    (h2 : ∀ j j', j0 ≤ j → j < j1 → j0 ≤ j' → j' < j1 → hi j = hi j' → j = j')
    (h3 : ∀ j j', j0 ≤ j → j < j1 → j0 ≤ j' → j' < j1 → lo j + 2 * hi j = lo j' + 2 * hi j' → j = j')
    (K : ℕ) (hgK : ∀ x, X0 ≤ x → x < X1 → g x + 2*x = K ∨ g x + 2*x + 2 = K) :
      ∃ (S : Finset ℕ) (lo hi : ℕ → ℕ), 5*(m-1) < S.card ∧ Set.InjOn lo S ∧ Set.InjOn hi S ∧
        ∀ j ∈ S, (1 ≤ j ∧ j ≤ J) ∧ (L0 ≤ lo j ∧ lo j ≤ L1) ∧ (X0 ≤ hi j ∧ hi j < X1) ∧
          lo j ≠ g (hi j) ∧ Good n D e P j (lo j) (hi j) := by
  refine ⟨(Finset.Ico j0 j1).filter (fun j => ¬ lo j = g (hi j)), lo, hi, ?_, ?_, ?_, ?_⟩
  · have e1 := Finset.card_filter_add_card_filter_not (s := Finset.Ico j0 j1) (fun j => lo j = g (hi j))
    have e2 : ((Finset.Ico j0 j1).filter (fun j => lo j = g (hi j))).card ≤ 2 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hcon
      simp only [Finset.mem_filter, Finset.mem_Ico] at ha hb hc
      have ga := hgK _ (h a ha.1.1 ha.1.2).2.2.1.1 (h a ha.1.1 ha.1.2).2.2.1.2
      have gb := hgK _ (h b hb.1.1 hb.1.2).2.2.1.1 (h b hb.1.1 hb.1.2).2.2.1.2
      have gc := hgK _ (h c hc.1.1 hc.1.2).2.2.1.1 (h c hc.1.1 hc.1.2).2.2.1.2
      rw [← ha.2] at ga; rw [← hb.2] at gb; rw [← hc.2] at gc
      have kab := fun q => hab (h3 a b ha.1.1 ha.1.2 hb.1.1 hb.1.2 q)
      have kac := fun q => hac (h3 a c ha.1.1 ha.1.2 hc.1.1 hc.1.2 q)
      have kbc := fun q => hbc (h3 b c hb.1.1 hb.1.2 hc.1.1 hc.1.2 q)
      rcases ga with ga | ga <;> rcases gb with gb | gb <;> rcases gc with gc | gc <;>
        first
        | exact kab (by omega)
        | exact kac (by omega)
        | exact kbc (by omega)
    rw [Nat.card_Ico] at e1
    omega
  · intro y hy z hz hyz
    have hy := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).1
    have hz := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).1
    exact h1 y z hy.1 hy.2 hz.1 hz.2 hyz
  · intro y hy z hz hyz
    have hy := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).1
    have hz := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).1
    exact h2 y z hy.1 hy.2 hz.1 hz.2 hyz
  · intro j hj
    have hj' := Finset.mem_filter.mp hj
    have hj := Finset.mem_Ico.mp hj'.1
    obtain ⟨q1, q2, q3, q4⟩ := h j hj.1 hj.2
    exact ⟨q1, q2, q3, hj'.2, q4⟩

set_option maxHeartbeats 2000000 in
theorem cand (n m s D e X0 X1 X2 K : ℕ) (g : ℕ → ℕ) (hm : 1 ≤ m) (hs : 50*m + 46 ≤ 4*s)
    (hD : 2*s ≤ D) (hD' : D ≤ 2*s+1) (he : e ≤ 1) (hX0 : 4*s ≤ X0) (hX0' : X0 ≤ 4*s+4)
    (hX1 : 6*s ≤ X1 + m + 1) (hX1' : X1 + m ≤ 6*s+2) (hX2 : X2 ≤ 6*s+3+m) (hn : 4*s ≤ n + 1)
    (hgK : ∀ x, X0 ≤ x → x < X1 → g x + 2*x = K ∨ g x + 2*x + 2 = K) :
    ∀ P, (2*s ≤ P ∧ P ≤ 4*s-1 ∨ n + X0 ≤ P ∧ P ≤ n + X2) →
      ∃ (S : Finset ℕ) (lo hi : ℕ → ℕ), 5*(m-1) < S.card ∧ Set.InjOn lo S ∧ Set.InjOn hi S ∧
        ∀ j ∈ S, (1 ≤ j ∧ j ≤ s/2) ∧ (2*s ≤ lo j ∧ lo j ≤ 4*s-1) ∧ (X0 ≤ hi j ∧ hi j < X1) ∧
          lo j ≠ g (hi j) ∧ Good n D e P j (lo j) (hi j) := by
  intro P hP
  by_cases h1 : P < 3*s ∧ P ≤ 4*s-1 ∧ 2*s ≤ P
  · have hr : ∀ j, 4 ≤ j → j < s/2 → X0 ≤ P + D + j + e ∧ P + D + j + e < X1 := by
      intro j _ _; omega
    refine cand_aux n D e P (s/2) (2*s) (4*s-1) X0 X1 m g (fun j => P + (2*j+e)) (fun j => P + D + j + e) 4 (s/2) (by omega) ?_ ?_ ?_ ?_ K hgK
    · intro j hj hj'
      exact ⟨by omega, by omega, hr j hj hj', Or.inl ⟨by omega, rfl, rfl⟩⟩
    · intro j j' _ _ _ _ h; (try simp only at h); omega
    · intro j j' _ _ _ _ h; (try simp only at h); omega
    · intro j j' _ _ _ _ h; (try simp only at h); omega
  by_cases h2 : 3*s ≤ P ∧ P ≤ 4*s-1
  · have hr : ∀ j, m+3 ≤ j → j < s/2 → X0 ≤ P + D - j ∧ P + D - j < X1 := by
      intro j _ _; omega
    refine cand_aux n D e P (s/2) (2*s) (4*s-1) X0 X1 m g (fun j => P - (2*j+e)) (fun j => P + D - j) (m+3) (s/2) (by omega) ?_ ?_ ?_ ?_ K hgK
    · intro j hj hj'
      exact ⟨by omega, by omega, hr j hj hj', Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)⟩
    · intro j j' _ _ _ _ h; (try simp only at h); omega
    · intro j j' _ _ _ _ h; (try simp only at h); omega
    · intro j j' _ _ _ _ h; (try simp only at h); omega
  have hP' : n + X0 ≤ P ∧ P ≤ n + X2 := by omega
  obtain ⟨x, rfl⟩ : ∃ x, P = n + x := ⟨P - n, by omega⟩
  have hx1 : X0 ≤ x := by omega
  have hx2 : x ≤ X2 := by omega
  clear hP h1 h2 hP'
  by_cases h3 : x < 5*s
  · have hr : ∀ j, 1 ≤ j → j < (s-m)/2 - 1 → X0 ≤ x + 2*j + e ∧ x + 2*j + e < X1 := by
      intro j _ _; omega
    refine cand_aux n D e (n+x) (s/2) (2*s) (4*s-1) X0 X1 m g (fun j => x + j - D) (fun j => x + 2*j + e) 1 ((s-m)/2-1) (by omega) ?_ ?_ ?_ ?_ K hgK
    · intro j hj hj'
      exact ⟨by omega, by omega, hr j hj hj', Or.inr (Or.inr (Or.inl ⟨x, rfl, rfl, by omega⟩))⟩
    · intro j j' _ _ _ _ h; (try simp only at h); omega
    · intro j j' _ _ _ _ h; (try simp only at h); omega
    · intro j j' _ _ _ _ h; (try simp only at h); omega
  · have hr : ∀ j, m+4 ≤ j → j < (s-3)/2 → X0 ≤ x - (2*j + e) ∧ x - (2*j + e) < X1 := by
      intro j _ _; omega
    refine cand_aux n D e (n+x) (s/2) (2*s) (4*s-1) X0 X1 m g (fun j => x - (D + j + e)) (fun j => x - (2*j + e)) (m+4) ((s-3)/2) (by omega) ?_ ?_ ?_ ?_ K hgK
    · intro j hj hj'
      exact ⟨by omega, by omega, hr j hj hj', Or.inr (Or.inr (Or.inr ⟨x, rfl, by omega, by omega⟩))⟩
    · intro j j' _ _ _ _ h; (try simp only at h); omega
    · intro j j' _ _ _ _ h; (try simp only at h); omega
    · intro j j' _ _ _ _ h; (try simp only at h); omega

theorem extend (n : ℕ) (S : Finset ℕ) (σ0 : ℕ → ℕ)
    (h1 : ∀ i ∈ S, 1 ≤ σ0 i ∧ σ0 i ≤ n) (hinj : Set.InjOn σ0 S) :
    ∃ σ : ℕ → ℕ, (∀ i < n, 1 ≤ σ i ∧ σ i ≤ n) ∧ (∀ i < n, ∀ i' < n, σ i = σ i' → i = i') ∧
      ∀ i < n, i ∈ S → σ i = σ0 i := by
  have hc : Fintype.card (Fin n) = (Finset.Icc 1 n).card := by simp
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq hc
    (s := Finset.univ.filter (fun i : Fin n => (i:ℕ) ∈ S)) (f := fun i => σ0 i)
    (by
      intro y hy
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      obtain ⟨i, hi, rfl⟩ := hy
      exact Finset.mem_Icc.mpr (h1 _ hi))
    (by
      intro y hy z hz hyz
      have hy := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
      have hz := (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2
      exact Fin.ext (hinj hy hz hyz))
  refine ⟨fun i => if h : i < n then (g ⟨i, h⟩ : ℕ) else 0, ?_, ?_, ?_⟩
  · intro i hi
    simp only [hi, dif_pos]
    exact Finset.mem_Icc.mp (g ⟨i, hi⟩).2
  · intro i hi i' hi' h
    simp only [hi, hi', dif_pos] at h
    have := g.injective (Subtype.ext h)
    exact congrArg Fin.val this
  · intro i hi hiS
    simp only [hi, dif_pos]
    exact hg ⟨i, hi⟩ (by simp [hiS])

theorem finish (p : ℕ → ℕ) (n : ℕ) (hp : ∀ i < n, p i ≤ 2*i) (hn1 : 1 ≤ n)
    (a g σ F0 c l x : ℕ → ℕ) (D e X0 X1 L0 L1 J : ℕ)
    (ha1 : ∀ v, 1 ≤ v → v ≤ n → 1 ≤ a v)
    (hinj : ∀ v w, 1 ≤ v → v ≤ n → 1 ≤ w → w ≤ n →
      (a v = a w → v = w) ∧ (a v + v = a w + w → v = w) ∧ a v ≠ a w + w)
    (hrange : ∀ v, 1 ≤ v → v ≤ n → if n % 4 < 2 then a v + v ≤ 2*n else
      (a v + v ≤ 2*n+1 ∧ a v + v ≠ 2*n ∧ a v ≠ 2*n))
    (hwork : ∀ j, 1 ≤ j → j ≤ J → a (2*j+e) + j = D)
    (hg : ∀ y, X0 ≤ y → y < X1 → 1 ≤ g y ∧ g y ≤ n ∧ a (g y) = y)
    (hL : 1 ≤ L0) (hL1 : L1 ≤ n)
    (hσ1 : ∀ i < n, 1 ≤ σ i ∧ σ i ≤ n) (hσ2 : ∀ i < n, ∀ i' < n, σ i = σ i' → i = i')
    (H : ∀ i < n, p i ≠ 0 →
      (1 ≤ c i ∧ c i ≤ J) ∧ (L0 ≤ l i ∧ l i ≤ L1) ∧ (X0 ≤ x i ∧ x i < X1) ∧
      Good n D e (lab p n F0 l x (p i)) (c i) (l i) (x i) ∧
      ∀ i' < n, p i' ≠ 0 → l i ≠ g (x i') ∧ (i ≠ i' → c i ≠ c i' ∧ l i ≠ l i' ∧ x i ≠ x i'))
    (hσT : ∀ i < n, p i ≠ 0 → σ i = 2 * c i + e)
    (hσA : ∀ k < n, p k ≠ 0 → p ((p k - 1)/2) = 0 → X1 ≤ a (σ ((p k - 1)/2)) ∧
      F0 (p k) = if p k % 2 = 1 then n + a (σ ((p k - 1)/2)) else n + a (σ ((p k - 1)/2)) + σ ((p k - 1)/2)) :
    ∃ f : ℕ → ℕ, f 0 = 0 ∧ Set.InjOn f (Set.Iic (2*n)) ∧
      (∀ i ≤ 2*n, f i ≤ if n % 4 < 2 then 3*n else 3*n+1) ∧
      (edges p n).image (fun e => Nat.dist (f e.1) (f e.2)) = goalSet n := by
  obtain ⟨G, hG⟩ : ∃ G : ℕ → Prop, ∀ v, G v ↔ ∃ i < n, p i ≠ 0 ∧ v = g (x i) := ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨f, hf0, hf1, hf2, hfl⟩ : ∃ f : ℕ → ℕ, f 0 = 0 ∧
      (∀ i, f (2*i+1) = if p i ≠ 0 then l i else if G (σ i) then σ i else n + a (σ i)) ∧
      (∀ i, f (2*i+2) = if p i ≠ 0 then n + x i else n + a (σ i) + σ i) ∧
      (∀ v, v ≠ 0 → p ((v-1)/2) ≠ 0 → f v = lab p n F0 l x v) := by
    refine ⟨fun v => if v = 0 then 0 else if v % 2 = 1 then
      (if p ((v-1)/2) ≠ 0 then l ((v-1)/2) else if G (σ ((v-1)/2)) then σ ((v-1)/2) else n + a (σ ((v-1)/2)))
      else (if p ((v-1)/2) ≠ 0 then n + x ((v-1)/2) else n + a (σ ((v-1)/2)) + σ ((v-1)/2)), ?_, ?_, ?_, ?_⟩
    · simp
    · intro i
      have e1 : (2*i+1-1)/2 = i := by omega
      have e2 : (2*i+1) % 2 = 1 := by omega
      simp only [e1, e2, if_true]
      rw [if_neg (by omega)]
    · intro i
      have e1 : (2*i+2-1)/2 = i := by omega
      have e2 : ¬ (2*i+2) % 2 = 1 := by omega
      simp only [e1, e2, if_false]
      rw [if_neg (by omega)]
    · intro v hv hpv
      unfold lab
      simp only [hv, hpv, if_false, if_true, ne_eq, not_false_eq_true]
  have hxi : ∀ i < n, p i ≠ 0 → 1 ≤ g (x i) ∧ g (x i) ≤ n ∧ a (g (x i)) = x i := by
    intro i hi hpi
    have := (H i hi hpi).2.2.1
    exact hg _ this.1 this.2
  have hA : ∀ i < n, ∀ i' < n, f (2*i+1) = f (2*i'+1) → i = i' := by
    have hTH : ∀ i < n, ∀ i' < n, p i ≠ 0 → p i' = 0 → f (2*i+1) ≠ f (2*i'+1) := by
      intro i hi i' hi' h1 h2
      have hs := hσ1 i' hi'
      have hs2 := ha1 _ hs.1 hs.2
      have hh := H i hi h1
      rw [hf1, hf1, if_pos h1, if_neg (not_not.mpr h2)]
      split_ifs with h3
      · obtain ⟨k, hk, hpk, h4⟩ := (hG _).mp h3
        rw [h4]
        exact (hh.2.2.2.2 k hk hpk).1
      · have := hh.2.1
        omega
    intro i hi i' hi' h
    by_cases h1 : p i = 0 <;> by_cases h2 : p i' = 0
    · have hs := hσ1 i hi
      have hs2 := ha1 _ hs.1 hs.2
      have hs' := hσ1 i' hi'
      have hs2' := ha1 _ hs'.1 hs'.2
      rw [hf1, hf1, if_neg (not_not.mpr h1), if_neg (not_not.mpr h2)] at h
      apply hσ2 i hi i' hi'
      split_ifs at h
      · exact h
      · omega
      · omega
      · exact (hinj _ _ hs.1 hs.2 hs'.1 hs'.2).1 (by omega)
    · exact absurd h.symm (hTH i' hi' i hi h2 h1)
    · exact absurd h (hTH i hi i' hi' h1 h2)
    · by_contra hne
      rw [hf1, hf1, if_pos h1, if_pos h2] at h
      exact ((H i hi h1).2.2.2.2 i' hi' h2).2 hne |>.2.1 h
  have hB : ∀ i < n, ∀ i' < n, f (2*i+2) = f (2*i'+2) → i = i' := by
    have hTH : ∀ i < n, ∀ i' < n, p i ≠ 0 → p i' = 0 → f (2*i+2) ≠ f (2*i'+2) := by
      intro i hi i' hi' h1 h2
      have hs := hσ1 i' hi'
      have hh := hxi i hi h1
      rw [hf2, hf2, if_pos h1, if_neg (not_not.mpr h2)]
      have := (hinj (g (x i)) (σ i') hh.1 hh.2.1 hs.1 hs.2).2.2
      omega
    intro i hi i' hi' h
    by_cases h1 : p i = 0 <;> by_cases h2 : p i' = 0
    · have hs := hσ1 i hi
      have hs' := hσ1 i' hi'
      rw [hf2, hf2, if_neg (not_not.mpr h1), if_neg (not_not.mpr h2)] at h
      apply hσ2 i hi i' hi'
      exact (hinj _ _ hs.1 hs.2 hs'.1 hs'.2).2.1 (by omega)
    · exact absurd h.symm (hTH i' hi' i hi h2 h1)
    · exact absurd h (hTH i hi i' hi' h1 h2)
    · by_contra hne
      rw [hf2, hf2, if_pos h1, if_pos h2] at h
      exact ((H i hi h1).2.2.2.2 i' hi' h2).2 hne |>.2.2 (by omega)
  have hC : ∀ i < n, ∀ i' < n, f (2*i+1) ≠ f (2*i'+2) := by
    intro i hi i' hi' h
    have hs := hσ1 i hi
    have hs2 := ha1 _ hs.1 hs.2
    have hs' := hσ1 i' hi'
    have hs2' := ha1 _ hs'.1 hs'.2
    have hbig : n < f (2*i'+2) := by
      rw [hf2]
      split_ifs with h1
      · have hh := hxi i' hi' h1
        have := ha1 _ hh.1 hh.2.1
        omega
      · omega
    rw [hf1] at h
    split_ifs at h with h1 h2
    · have := (H i hi h1).2.1
      omega
    · omega
    · rw [hf2] at h
      split_ifs at h with h3
      · have hh := hxi i' hi' h3
        apply h2
        rw [hG]
        exact ⟨i', hi', h3, (hinj _ _ hs.1 hs.2 hh.1 hh.2.1).1 (by omega)⟩
      · exact (hinj _ _ hs.1 hs.2 hs'.1 hs'.2).2.2 (by omega)
  have hD1 : ∀ i < n, 1 ≤ f (2*i+1) ∧ f (2*i+1) ≤ if n % 4 < 2 then 3*n else 3*n+1 := by
    intro i hi
    have hs := hσ1 i hi
    have hs2 := ha1 _ hs.1 hs.2
    have hs3 := hrange _ hs.1 hs.2
    rw [hf1]
    split_ifs at hs3 ⊢ with h1 h2 h3
    all_goals first
      | omega
      | (have := (H i hi (by assumption)).2.1; omega)
  have hD2 : ∀ i < n, 1 ≤ f (2*i+2) ∧ f (2*i+2) ≤ if n % 4 < 2 then 3*n else 3*n+1 := by
    intro i hi
    have hs := hσ1 i hi
    have hs2 := ha1 _ hs.1 hs.2
    have hs3 := hrange _ hs.1 hs.2
    by_cases h1 : p i ≠ 0
    · rw [hf2, if_pos h1]
      have hh := hxi i hi h1
      have h4 := ha1 _ hh.1 hh.2.1
      have h5 := hrange _ hh.1 hh.2.1
      split_ifs at h5 ⊢ <;> omega
    · rw [hf2, if_neg h1]
      split_ifs at hs3 ⊢ <;> omega
  have hE : ∀ i < n, ∀ d, (d = Nat.dist (f (p i)) (f (2*i+1)) ∨ d = Nat.dist (f (p i)) (f (2*i+2)) ∨ d = Nat.dist (f (2*i+1)) (f (2*i+2))) ↔
      (d = σ i ∨ d = n + a (σ i) ∨ d = n + a (σ i) + σ i) := by
    intro i hi d
    have hs := hσ1 i hi
    have hs2 := ha1 _ hs.1 hs.2
    by_cases h1 : p i = 0
    · rw [hf1, hf2, h1, hf0]
      simp only [ne_eq, not_true_eq_false, if_false, Nat.dist]
      split_ifs <;> omega
    · obtain ⟨t1, t2, t3, t4, t5⟩ := H i hi h1
      have hpi := hp i hi
      have hlab : f (p i) = lab p n F0 l x (p i) := by
        by_cases h2 : p ((p i - 1)/2) = 0
        · obtain ⟨u1, u2⟩ := hσA i hi h1 h2
          have hnG : ¬ G (σ ((p i - 1)/2)) := by
            rw [hG]
            rintro ⟨k, hk, hpk, h3⟩
            have h4 := hxi k hk hpk
            have h5 := (H k hk hpk).2.2.1
            rw [h3] at u1
            omega
          unfold lab
          rw [if_pos h2, u2]
          generalize hu : (p i - 1)/2 = u at *
          split_ifs with h6
          · have : p i = 2*u+1 := by omega
            rw [this, hf1, if_neg (not_not.mpr h2), if_neg hnG]
          · have : p i = 2*u+2 := by omega
            rw [this, hf2, if_neg (not_not.mpr h2)]
        · exact hfl _ h1 h2
      rw [hf1, hf2, if_pos h1, if_pos h1, hlab, hσT i hi h1]
      have hw := hwork (c i) t1.1 t1.2
      generalize lab p n F0 l x (p i) = P at *
      simp only [Nat.dist]
      have hxl := t2
      rcases t4 with ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩ | ⟨y, g1, g2, g3⟩ | ⟨y, g1, g2, g3⟩
      all_goals
        constructor
        · rintro (h | h | h) <;> omega
        · rintro (h | h | h) <;> omega
  refine ⟨f, hf0, ?_, ?_, ?_⟩
  · have hcase : ∀ v ≤ 2*n, v = 0 ∨ ∃ i < n, v = 2*i+1 ∨ v = 2*i+2 := by
      intro v hv
      rcases Nat.eq_zero_or_pos v with h | h
      · exact Or.inl h
      · exact Or.inr ⟨(v-1)/2, by omega, by omega⟩
    intro v hv w hw hvw
    have hv : v ≤ 2*n := hv
    have hw : w ≤ 2*n := hw
    rcases hcase v hv with rfl | ⟨i, hi, rfl | rfl⟩ <;> rcases hcase w hw with rfl | ⟨i', hi', rfl | rfl⟩
    · rfl
    · have := (hD1 i' hi').1; omega
    · have := (hD2 i' hi').1; omega
    · have := (hD1 i hi).1; omega
    · rw [hA i hi i' hi' hvw]
    · exact absurd hvw (hC i hi i' hi')
    · have := (hD2 i hi).1; omega
    · exact absurd hvw.symm (hC i' hi' i hi)
    · rw [hB i hi i' hi' hvw]
  · intro v hv
    rcases Nat.eq_zero_or_pos v with h | h
    · rw [h, hf0]; exact Nat.zero_le _
    · obtain ⟨i, hi, rfl | rfl⟩ : ∃ i < n, v = 2*i+1 ∨ v = 2*i+2 := ⟨(v-1)/2, by omega, by omega⟩
      · exact (hD1 i hi).2
      · exact (hD2 i hi).2
  · have hmem : ∀ d, d ∈ (edges p n).image (fun e => Nat.dist (f e.1) (f e.2)) ↔ ∃ i < n, (d = σ i ∨ d = n + a (σ i) ∨ d = n + a (σ i) + σ i) := by
      intro d
      simp only [edges, triangleEdges, Finset.mem_image, Finset.mem_biUnion, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨q, ⟨i, hi, h⟩, rfl⟩
        refine ⟨i, hi, (hE i hi _).mp ?_⟩
        rcases h with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro ⟨i, hi, h⟩
        rcases (hE i hi d).mpr h with rfl | rfl | rfl
        · exact ⟨_, ⟨i, hi, Or.inl rfl⟩, rfl⟩
        · exact ⟨_, ⟨i, hi, Or.inr (Or.inl rfl)⟩, rfl⟩
        · exact ⟨_, ⟨i, hi, Or.inr (Or.inr rfl)⟩, rfl⟩
    have hsub : (edges p n).image (fun e => Nat.dist (f e.1) (f e.2)) ⊆ goalSet n := by
      intro d hd
      obtain ⟨i, hi, h⟩ := (hmem d).mp hd
      have hs := hσ1 i hi
      have hs2 := ha1 _ hs.1 hs.2
      have hs3 := hrange _ hs.1 hs.2
      simp only [goalSet, Finset.mem_insert, Finset.mem_Ico]
      split_ifs at hs3 ⊢ <;> omega
    apply Finset.eq_of_subset_of_card_le hsub
    have e1 : (goalSet n).card ≤ 3*n := by
      unfold goalSet
      refine (Finset.card_insert_le _ _).trans ?_
      rw [Nat.card_Ico]; omega
    refine e1.trans ?_
    have hU : ((Finset.range n).image σ ∪ ((Finset.range n).image (fun i => n + a (σ i)) ∪ (Finset.range n).image (fun i => n + a (σ i) + σ i))) ⊆ (edges p n).image (fun e => Nat.dist (f e.1) (f e.2)) := by
      intro d hd
      rw [hmem]
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range] at hd
      rcases hd with ⟨i, hi, h⟩ | ⟨i, hi, h⟩ | ⟨i, hi, h⟩
      · exact ⟨i, hi, Or.inl h.symm⟩
      · exact ⟨i, hi, Or.inr (Or.inl h.symm)⟩
      · exact ⟨i, hi, Or.inr (Or.inr h.symm)⟩
    refine le_trans ?_ (Finset.card_le_card hU)
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_image_of_injOn, Finset.card_image_of_injOn, Finset.card_image_of_injOn, Finset.card_range]
    · omega
    · intro i hi i' hi' h
      have hi := Finset.mem_range.mp (Finset.mem_coe.mp hi)
      have hi' := Finset.mem_range.mp (Finset.mem_coe.mp hi')
      have hs := hσ1 i hi
      have hs' := hσ1 i' hi'
      (try simp only at h)
      exact hσ2 i hi i' hi' ((hinj _ _ hs.1 hs.2 hs'.1 hs'.2).2.1 (by omega))
    · intro i hi i' hi' h
      have hi := Finset.mem_range.mp (Finset.mem_coe.mp hi)
      have hi' := Finset.mem_range.mp (Finset.mem_coe.mp hi')
      have hs := hσ1 i hi
      have hs' := hσ1 i' hi'
      (try simp only at h)
      exact hσ2 i hi i' hi' ((hinj _ _ hs.1 hs.2 hs'.1 hs'.2).1 (by omega))
    · intro i hi i' hi' h
      have hi := Finset.mem_range.mp (Finset.mem_coe.mp hi)
      have hi' := Finset.mem_range.mp (Finset.mem_coe.mp hi')
      exact hσ2 i hi i' hi' h
    · rw [Finset.disjoint_left]
      intro d h1 h2
      simp only [Finset.mem_image, Finset.mem_range] at h1 h2
      obtain ⟨i, hi, h1⟩ := h1
      obtain ⟨i', hi', h2⟩ := h2
      have hs := hσ1 i hi
      have hs' := hσ1 i' hi'
      exact (hinj _ _ hs.1 hs.2 hs'.1 hs'.2).2.2 (by omega)
    · rw [Finset.disjoint_left]
      intro d h1 h2
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range] at h1 h2
      obtain ⟨i, hi, h1⟩ := h1
      have hs := hσ1 i hi
      rcases h2 with ⟨i', hi', h2⟩ | ⟨i', hi', h2⟩
      · have hs' := hσ1 i' hi'
        have := ha1 _ hs'.1 hs'.2
        omega
      · have hs' := hσ1 i' hi'
        have := ha1 _ hs'.1 hs'.2
        omega

theorem stage (p : ℕ → ℕ) (n : ℕ) (hp : ∀ i < n, p i ≤ 2*i)
    (m : ℕ) (hm : m = ((Finset.range n).filter fun i => p i ≠ 0).card) (hpos : 1 ≤ m)
    (a g v0 : ℕ → ℕ) (s D e X0 X1 X2 K : ℕ) (hs : 50*m + 46 ≤ 4*s)
    (hD : 2*s ≤ D) (hD' : D ≤ 2*s+1) (he : e ≤ 1) (hX0 : 4*s ≤ X0) (hX0' : X0 ≤ 4*s+4)
    (hX1 : 6*s ≤ X1 + m + 1) (hX1' : X1 + m ≤ 6*s+2) (hX2 : X2 ≤ 6*s+3+m) (hX12 : X1 ≤ X2) (hn : 4*s ≤ n + 1)
    (hgK : ∀ x, X0 ≤ x → x < X1 → g x + 2*x = K ∨ g x + 2*x + 2 = K)
    (ha1 : ∀ v, 1 ≤ v → v ≤ n → 1 ≤ a v)
    (hinj : ∀ v w, 1 ≤ v → v ≤ n → 1 ≤ w → w ≤ n →
      (a v = a w → v = w) ∧ (a v + v = a w + w → v = w) ∧ a v ≠ a w + w)
    (hrange : ∀ v, 1 ≤ v → v ≤ n → if n % 4 < 2 then a v + v ≤ 2*n else
      (a v + v ≤ 2*n+1 ∧ a v + v ≠ 2*n ∧ a v ≠ 2*n))
    (hwork : ∀ j, 1 ≤ j → j ≤ s/2 → a (2*j+e) + j = D)
    (hg : ∀ y, X0 ≤ y → y < X1 → 1 ≤ g y ∧ g y ≤ n ∧ a (g y) = y)
    (hv0 : ∀ q < m, 1 ≤ v0 q ∧ v0 q ≤ n ∧ X1 ≤ a (v0 q) ∧ a (v0 q) + v0 q ≤ X2)
    (hv0i : ∀ q q', v0 q = v0 q' → q = q') :
    ∃ f : ℕ → ℕ, f 0 = 0 ∧ Set.InjOn f (Set.Iic (2*n)) ∧
      (∀ i ≤ 2*n, f i ≤ if n % 4 < 2 then 3*n else 3*n+1) ∧
      (edges p n).image (fun e => Nat.dist (f e.1) (f e.2)) = goalSet n := by
  obtain ⟨A, hA⟩ : ∃ A : Finset ℕ, A = (((Finset.range n).filter fun i => p i ≠ 0).image (fun k => (p k - 1)/2)).filter (fun i => p i = 0) := ⟨_, rfl⟩
  have hAc : A.card ≤ m := by
    rw [hA, hm]
    exact (Finset.card_filter_le _ _).trans Finset.card_image_le
  have hAp : ∀ i ∈ A, p i = 0 := by
    intro i hi
    rw [hA] at hi
    exact (Finset.mem_filter.mp hi).2
  have hAm : ∀ k < n, p k ≠ 0 → p ((p k - 1)/2) = 0 → (p k - 1)/2 ∈ A := by
    intro k hk h1 h2
    rw [hA]
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨k, ?_, rfl⟩, h2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, h1⟩
  obtain ⟨τ, hτ1, hτ2⟩ : ∃ τ : ℕ → ℕ, (∀ i ∈ A, τ i < m) ∧ ∀ i ∈ A, ∀ i' ∈ A, τ i = τ i' → i = i' := by
    have hlt : ∀ i ∈ A, ∀ i' , i < i' → (A.filter (· < i)).card < (A.filter (· < i')).card := by
      intro i hi i' hii
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨i, by simp [hi, hii], by simp⟩
      · intro y hy
        simp only [Finset.mem_filter] at hy ⊢
        exact ⟨hy.1, by omega⟩
    refine ⟨fun i => (A.filter (· < i)).card, ?_, ?_⟩
    · intro i hi
      refine lt_of_lt_of_le (Finset.card_lt_card ?_) hAc
      rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
      exact ⟨i, hi, by simp⟩
    · intro i hi i' hi' h
      (try simp only at h)
      rcases Nat.lt_trichotomy i i' with h1 | h1 | h1
      · have := hlt i hi i' h1; omega
      · exact h1
      · have := hlt i' hi' i h1; omega
  obtain ⟨F0, hF0⟩ : ∃ F0 : ℕ → ℕ, ∀ v, F0 v = if v % 2 = 1 then n + a (v0 (τ ((v - 1)/2))) else n + a (v0 (τ ((v - 1)/2))) + v0 (τ ((v - 1)/2)) := ⟨_, fun _ => rfl⟩
  obtain ⟨c, l, x, H⟩ := greedy p n hp m hm a g F0 D e X0 X1 X2 (2*s) (4*s-1) (s/2) hX12
    (fun y h1 h2 => (hg y h1 h2).2.2)
    (by
      intro k hk h1 h2
      have := hv0 _ (hτ1 _ (hAm k hk h1 h2))
      rw [hF0]
      split_ifs <;> omega)
    (cand n m s D e X0 X1 X2 K g hpos hs hD hD' he hX0 hX0' hX1 hX1' hX2 hn hgK) n le_rfl
  have hwa : ∀ i < n, p i ≠ 0 → a (2 * c i + e) < X1 := by
    intro i hi h1
    have h2 := (H i hi h1).1
    have := hwork _ h2.1 h2.2
    omega
  obtain ⟨σ, hσ1, hσ2, hσ3⟩ := extend n (((Finset.range n).filter fun i => p i ≠ 0) ∪ A)
    (fun i => if p i = 0 then v0 (τ i) else 2 * c i + e)
    (by
      intro i hi
      rcases Finset.mem_union.mp hi with hi | hi
      · have hi := Finset.mem_filter.mp hi
        have hin := Finset.mem_range.mp hi.1
        have := (H i hin hi.2).1
        rw [if_neg hi.2]
        omega
      · rw [if_pos (hAp i hi)]
        have := hv0 _ (hτ1 i hi)
        omega)
    (by
      intro i hi i' hi' h
      have hi := Finset.mem_union.mp (Finset.mem_coe.mp hi)
      have hi' := Finset.mem_union.mp (Finset.mem_coe.mp hi')
      simp only [Finset.mem_filter, Finset.mem_range] at hi hi'
      (try simp only at h)
      rcases hi with hi | hi <;> rcases hi' with hi' | hi'
      · rw [if_neg hi.2, if_neg hi'.2] at h
        by_contra hne
        exact (((H i hi.1 hi.2).2.2.2.2 i' hi'.1 hi'.2).2 hne).1 (by omega)
      · rw [if_neg hi.2, if_pos (hAp i' hi')] at h
        have h1 := hwa i hi.1 hi.2
        have h2 := (hv0 _ (hτ1 i' hi')).2.2.1
        rw [h] at h1
        omega
      · rw [if_neg hi'.2, if_pos (hAp i hi)] at h
        have h1 := hwa i' hi'.1 hi'.2
        have h2 := (hv0 _ (hτ1 i hi)).2.2.1
        rw [← h] at h1
        omega
      · rw [if_pos (hAp i hi), if_pos (hAp i' hi')] at h
        exact hτ2 i hi i' hi' (hv0i _ _ h))
  refine finish p n hp (by omega) a g σ F0 c l x D e X0 X1 (2*s) (4*s-1) (s/2) ha1 hinj hrange hwork hg (by omega) (by omega) hσ1 hσ2 H ?_ ?_
  · intro i hi h1
    have := hσ3 i hi (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, h1⟩))
    rw [this, if_neg h1]
  · intro k hk h1 h2
    have hpk := hp k hk
    have hmA := hAm k hk h1 h2
    have := hσ3 ((p k - 1)/2) (by omega) (Finset.mem_union_right _ hmA)
    rw [if_pos h2] at this
    rw [this]
    exact ⟨(hv0 _ (hτ1 _ hmA)).2.2.1, hF0 _⟩

def tabA (s v : ℕ) : ℕ := if v % 2 = 0 then 6*s - v/2 else if v = 1 then s else if v = 2*s-1 then 2*s else if v = 4*s-1 then 2*s+1 else if v < 2*s-1 then (4*s+1-v)/2 else (4*s-1-v)/2

def tabB (s v : ℕ) : ℕ := if v % 2 = 0 then 6*s + 2 - v/2 else if v = 1 then s+1 else if v = 2*s-1 then 2*s+2 else if v = 4*s+1 then 2*s+1 else if v < 2*s-1 then (4*s+3-v)/2 else (4*s+1-v)/2

def tabC (s v : ℕ) : ℕ := if v = 4*s+2 then 4*s+3 else if v % 2 = 0 then 2*s + 1 - v/2 else if v = 1 then 7*s+3 else if v = 4*s+1 then 2*s+1 else if v = 2*s+1 then 4*s+2 else if v < 2*s+1 then (12*s+5-v)/2 else (12*s+7-v)/2

def tabD (s v : ℕ) : ℕ := if v = 4*s-2 then 2*s+1 else if v = 4*s-1 then 4*s else if v % 2 = 0 then 6*s - 1 - v/2 else if v = 1 then s else if v = 2*s-1 then 2*s else if v < 2*s-1 then (4*s+1-v)/2 else (4*s-1-v)/2

set_option maxHeartbeats 4000000 in
theorem tabA_1 (s : ℕ) (hs : 20 ≤ s) (v w : ℕ) (h1 : 1 ≤ v) (h2 : v ≤ 4*s) (h3 : 1 ≤ w) (h4 : w ≤ 4*s) : tabA s v = tabA s w → v = w := by
  unfold tabA
  split_ifs <;> omega

set_option maxHeartbeats 4000000 in
theorem tabA_2 (s : ℕ) (hs : 20 ≤ s) (v w : ℕ) (h1 : 1 ≤ v) (h2 : v ≤ 4*s) (h3 : 1 ≤ w) (h4 : w ≤ 4*s) : tabA s v + v = tabA s w + w → v = w := by
  unfold tabA
  split_ifs <;> omega

set_option maxHeartbeats 4000000 in
theorem tabA_3 (s : ℕ) (hs : 20 ≤ s) (v w : ℕ) (h1 : 1 ≤ v) (h2 : v ≤ 4*s) (h3 : 1 ≤ w) (h4 : w ≤ 4*s) : tabA s v ≠ tabA s w + w := by
  unfold tabA
  split_ifs <;> omega

set_option maxHeartbeats 4000000 in
theorem tabB_1 (s : ℕ) (hs : 20 ≤ s) (v w : ℕ) (h1 : 1 ≤ v) (h2 : v ≤ 4*s+1) (h3 : 1 ≤ w) (h4 : w ≤ 4*s+1) : tabB s v = tabB s w → v = w := by
  unfold tabB
  split_ifs <;> omega

set_option maxHeartbeats 4000000 in
theorem tabB_2 (s : ℕ) (hs : 20 ≤ s) (v w : ℕ) (h1 : 1 ≤ v) (h2 : v ≤ 4*s+1) (h3 : 1 ≤ w) (h4 : w ≤ 4*s+1) : tabB s v + v = tabB s w + w → v = w := by
  unfold tabB
  split_ifs <;> omega

set_option maxHeartbeats 4000000 in
theorem tabB_3 (s : ℕ) (hs : 20 ≤ s) (v w : ℕ) (h1 : 1 ≤ v) (h2 : v ≤ 4*s+1) (h3 : 1 ≤ w) (h4 : w ≤ 4*s+1) : tabB s v ≠ tabB s w + w := by
  unfold tabB
  split_ifs <;> omega

set_option maxHeartbeats 4000000 in
theorem tabC_1 (s : ℕ) (hs : 20 ≤ s) (v w : ℕ) (h1 : 1 ≤ v) (h2 : v ≤ 4*s+2) (h3 : 1 ≤ w) (h4 : w ≤ 4*s+2) : tabC s v = tabC s w → v = w := by
  unfold tabC
  split_ifs <;> omega

set_option maxHeartbeats 4000000 in
theorem tabC_2 (s : ℕ) (hs : 20 ≤ s) (v w : ℕ) (h1 : 1 ≤ v) (h2 : v ≤ 4*s+2) (h3 : 1 ≤ w) (h4 : w ≤ 4*s+2) : tabC s v + v = tabC s w + w → v = w := by
  unfold tabC
  split_ifs <;> omega

set_option maxHeartbeats 4000000 in
theorem tabC_3 (s : ℕ) (hs : 20 ≤ s) (v w : ℕ) (h1 : 1 ≤ v) (h2 : v ≤ 4*s+2) (h3 : 1 ≤ w) (h4 : w ≤ 4*s+2) : tabC s v ≠ tabC s w + w := by
  unfold tabC
  split_ifs <;> omega

set_option maxHeartbeats 4000000 in
theorem tabD_1 (s : ℕ) (hs : 20 ≤ s) (v w : ℕ) (h1 : 1 ≤ v) (h2 : v ≤ 4*s-1) (h3 : 1 ≤ w) (h4 : w ≤ 4*s-1) : tabD s v = tabD s w → v = w := by
  unfold tabD
  split_ifs <;> omega

set_option maxHeartbeats 4000000 in
theorem tabD_2 (s : ℕ) (hs : 20 ≤ s) (v w : ℕ) (h1 : 1 ≤ v) (h2 : v ≤ 4*s-1) (h3 : 1 ≤ w) (h4 : w ≤ 4*s-1) : tabD s v + v = tabD s w + w → v = w := by
  unfold tabD
  split_ifs <;> omega

set_option maxHeartbeats 4000000 in
theorem tabD_3 (s : ℕ) (hs : 20 ≤ s) (v w : ℕ) (h1 : 1 ≤ v) (h2 : v ≤ 4*s-1) (h3 : 1 ≤ w) (h4 : w ≤ 4*s-1) : tabD s v ≠ tabD s w + w := by
  unfold tabD
  split_ifs <;> omega

set_option maxHeartbeats 4000000 in
theorem linear_aux (p : ℕ → ℕ) (n : ℕ) (hp : ∀ i < n, p i ≤ 2*i)
    (m : ℕ) (hm : m = ((Finset.range n).filter fun i => p i ≠ 0).card)
    (hpos : 1 ≤ m) (hn : 50*m + 49 ≤ n) :
    ∃ f : ℕ → ℕ, f 0 = 0 ∧ Set.InjOn f (Set.Iic (2*n)) ∧
      (∀ i ≤ 2*n, f i ≤ if n % 4 < 2 then 3*n else 3*n+1) ∧
      (edges p n).image (fun e => Nat.dist (f e.1) (f e.2)) = goalSet n := by
  have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h4 with h4 | h4 | h4 | h4
  · obtain ⟨s, hs⟩ : ∃ s, n = 4*s := ⟨n/4, by omega⟩
    refine stage p n hp m hm hpos (tabA s) (fun x => 12*s - 2*x) (fun q => 2*(q+1)) s (2*s) 1 (4*s) (6*s-m) (6*s+m) (12*s)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro x h1 h2; left; show 12*s - 2*x + 2*x = _; omega
    · intro v h1 h2; unfold tabA; split_ifs <;> omega
    · intro v w h1 h2 h3 h5; exact ⟨tabA_1 s (by omega) v w h1 (by omega) h3 (by omega), tabA_2 s (by omega) v w h1 (by omega) h3 (by omega), tabA_3 s (by omega) v w h1 (by omega) h3 (by omega)⟩
    · intro v h1 h2; rw [if_pos (by omega)]; unfold tabA; split_ifs <;> omega
    · intro j h1 h2; unfold tabA; split_ifs <;> omega
    · intro y h1 h2; refine ⟨by omega, by omega, ?_⟩; unfold tabA; split_ifs <;> omega
    · intro q hq; unfold tabA; refine ⟨by omega, by omega, ?_, ?_⟩ <;> split_ifs <;> omega
    · intro q q' h; omega
  · obtain ⟨s, hs⟩ : ∃ s, n = 4*s+1 := ⟨n/4, by omega⟩
    refine stage p n hp m hm hpos (tabB s) (fun x => 12*s + 4 - 2*x) (fun q => 2*(q+1)) s (2*s+1) 1 (4*s+2) (6*s+2-m) (6*s+2+m) (12*s+4)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro x h1 h2; left; show 12*s + 4 - 2*x + 2*x = _; omega
    · intro v h1 h2; unfold tabB; split_ifs <;> omega
    · intro v w h1 h2 h3 h5; exact ⟨tabB_1 s (by omega) v w h1 (by omega) h3 (by omega), tabB_2 s (by omega) v w h1 (by omega) h3 (by omega), tabB_3 s (by omega) v w h1 (by omega) h3 (by omega)⟩
    · intro v h1 h2; rw [if_pos (by omega)]; unfold tabB; split_ifs <;> omega
    · intro j h1 h2; unfold tabB; split_ifs <;> omega
    · intro y h1 h2; refine ⟨by omega, by omega, ?_⟩; unfold tabB; split_ifs <;> omega
    · intro q hq; unfold tabB; refine ⟨by omega, by omega, ?_, ?_⟩ <;> split_ifs <;> omega
    · intro q q' h; omega
  · obtain ⟨s, hs⟩ : ∃ s, n = 4*s+2 := ⟨n/4, by omega⟩
    refine stage p n hp m hm hpos (tabC s) (fun x => if x ≤ 5*s+2 then 12*s + 7 - 2*x else 12*s+5-2*x) (fun q => 2*(q+1)+1) s (2*s+1) 0 (4*s+4) (6*s+2-m) (6*s+3+m) (12*s+7)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro x h1 h2; split_ifs <;> omega
    · intro v h1 h2; unfold tabC; split_ifs <;> omega
    · intro v w h1 h2 h3 h5; exact ⟨tabC_1 s (by omega) v w h1 (by omega) h3 (by omega), tabC_2 s (by omega) v w h1 (by omega) h3 (by omega), tabC_3 s (by omega) v w h1 (by omega) h3 (by omega)⟩
    · intro v h1 h2; rw [if_neg (by omega)]; unfold tabC; split_ifs <;> omega
    · intro j h1 h2; unfold tabC; split_ifs <;> omega
    · intro y h1 h2; by_cases hy : y ≤ 5*s+2
      · rw [if_pos hy]; refine ⟨by omega, by omega, ?_⟩; unfold tabC; split_ifs <;> omega
      · rw [if_neg hy]; refine ⟨by omega, by omega, ?_⟩; unfold tabC; split_ifs <;> omega
    · intro q hq; unfold tabC; refine ⟨by omega, by omega, ?_, ?_⟩ <;> split_ifs <;> omega
    · intro q q' h; omega
  · obtain ⟨s, hs⟩ : ∃ s, n + 1 = 4*s := ⟨(n+1)/4, by omega⟩
    refine stage p n hp m hm hpos (tabD s) (fun x => 12*s - 2 - 2*x) (fun q => 2*(q+1)) s (2*s) 1 (4*s+1) (6*s-1-m) (6*s-1+m) (12*s-2)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro x h1 h2; left; show 12*s - 2 - 2*x + 2*x = _; omega
    · intro v h1 h2; unfold tabD; split_ifs <;> omega
    · intro v w h1 h2 h3 h5; exact ⟨tabD_1 s (by omega) v w h1 (by omega) h3 (by omega), tabD_2 s (by omega) v w h1 (by omega) h3 (by omega), tabD_3 s (by omega) v w h1 (by omega) h3 (by omega)⟩
    · intro v h1 h2; rw [if_neg (by omega)]; unfold tabD; split_ifs <;> omega
    · intro j h1 h2; unfold tabD; split_ifs <;> omega
    · intro y h1 h2; refine ⟨by omega, by omega, ?_⟩; unfold tabD; split_ifs <;> omega
    · intro q hq; unfold tabD; refine ⟨by omega, by omega, ?_, ?_⟩ <;> split_ifs <;> omega
    · intro q q' h; omega

end Prove2MeRosaHub.Proof_linear

open Prove2MeRosaHub.Proof_linear

theorem Prove2MeRosaHub.linear (p : ℕ → ℕ) (n : ℕ) (hp : ∀ i < n, p i ≤ 2*i)
    (m : ℕ) (hm : m = ((Finset.range n).filter fun i => p i ≠ 0).card)
    (hpos : 1 ≤ m) (hn : 50*m + 49 ≤ n) :
    ∃ f : ℕ → ℕ, f 0 = 0 ∧ Set.InjOn f (Set.Iic (2*n)) ∧
      (∀ i ≤ 2*n, f i ≤ if n % 4 < 2 then 3*n else 3*n+1) ∧
      (edges p n).image (fun e => Nat.dist (f e.1) (f e.2)) = goalSet n := by
  exact linear_aux p n hp m hm hpos hn
