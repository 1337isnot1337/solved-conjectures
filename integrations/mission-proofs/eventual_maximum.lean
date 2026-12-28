-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeErdosThreeColorCliqueCover.Proof_eventual_maximum.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeErdosThreeColorCliqueCover

open Prove2MeErdosThreeColorCliqueCover

namespace Prove2MeErdosThreeColorCliqueCover.Proof_eventual_maximum

open Finset

def Mono {n : ℕ} (χ : ThreeColoring n) (K : Finset (Fin n)) : Prop :=
  ∃ c : Fin 3, ∀ x ∈ K, ∀ y ∈ K, x ≠ y → χ s(x, y) = c

def Cov {n : ℕ} (χ : ThreeColoring n) (T : Fin n → Fin n → Prop) (c : ℝ) : Prop :=
  ∃ C : Finset (Finset (Fin n)), (∀ K ∈ C, 2 ≤ K.card ∧ Mono χ K) ∧
    (∀ x y, x ≠ y → T x y → ∃ K ∈ C, x ∈ K ∧ y ∈ K) ∧ (C.card : ℝ) ≤ c

theorem Cov.mono {n : ℕ} {χ : ThreeColoring n} {T T' : Fin n → Fin n → Prop} {c c' : ℝ}
    (h : Cov χ T c) (hT : ∀ x y, x ≠ y → T' x y → T x y) (hc : c ≤ c') : Cov χ T' c' := by
  obtain ⟨C, h1, h2, h3⟩ := h
  exact ⟨C, h1, fun x y hxy ht => h2 x y hxy (hT x y hxy ht), h3.trans hc⟩

theorem Cov.union {n : ℕ} {χ : ThreeColoring n} {T T' : Fin n → Fin n → Prop} {c c' : ℝ}
    (h : Cov χ T c) (h' : Cov χ T' c') : Cov χ (fun x y => T x y ∨ T' x y) (c + c') := by
  classical
  obtain ⟨C, h1, h2, h3⟩ := h
  obtain ⟨C', h1', h2', h3'⟩ := h'
  refine ⟨C ∪ C', ?_, ?_, ?_⟩
  · intro K hK
    rcases Finset.mem_union.1 hK with h | h
    exacts [h1 K h, h1' K h]
  · rintro x y hxy (h | h)
    · obtain ⟨K, hK, hh⟩ := h2 x y hxy h
      exact ⟨K, Finset.mem_union_left _ hK, hh⟩
    · obtain ⟨K, hK, hh⟩ := h2' x y hxy h
      exact ⟨K, Finset.mem_union_right _ hK, hh⟩
  · have := Finset.card_union_le C C'
    have : ((C ∪ C').card : ℝ) ≤ C.card + C'.card := by exact_mod_cast this
    linarith

theorem Cov.idx {n : ℕ} {χ : ThreeColoring n} {ι : Type*} (I : Finset ι) (K : ι → Finset (Fin n))
    (h : ∀ i ∈ I, Mono χ (K i)) : Cov χ (fun x y => ∃ i ∈ I, x ∈ K i ∧ y ∈ K i) (I.card : ℝ) := by
  classical
  refine ⟨(I.image K).filter (fun S => 2 ≤ S.card), ?_, ?_, ?_⟩
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_image] at hS
    obtain ⟨⟨i, hi, rfl⟩, h2⟩ := hS
    exact ⟨h2, h i hi⟩
  · rintro x y hxy ⟨i, hi, hx, hy⟩
    refine ⟨K i, ?_, hx, hy⟩
    simp only [Finset.mem_filter, Finset.mem_image]
    exact ⟨⟨i, hi, rfl⟩, Finset.one_lt_card.2 ⟨x, hx, y, hy, hxy⟩⟩
  · exact_mod_cast (Finset.card_filter_le _ _).trans Finset.card_image_le

theorem Cov.sum {n : ℕ} {χ : ThreeColoring n} {ι : Type*} (I : Finset ι)
    (T : ι → Fin n → Fin n → Prop) (c : ι → ℝ)
    (h : ∀ i ∈ I, Cov χ (T i) (c i)) : Cov χ (fun x y => ∃ i ∈ I, T i x y) (∑ i ∈ I, c i) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine ((h a (by simp)).union (ih fun i hi => h i (by simp [hi]))).mono ?_ le_rfl
    rintro x y - ⟨i, hi, hT⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact Or.inl hT
    · exact Or.inr ⟨i, hi, hT⟩

theorem mono_pair {n : ℕ} (χ : ThreeColoring n) (x y : Fin n) : Mono χ {x, y} := by
  refine ⟨χ s(x, y), ?_⟩
  intro a ha b hb hab
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd rfl hab
  · rfl
  · rw [Sym2.eq_swap]
  · exact absurd rfl hab

theorem mono_triple {n : ℕ} (χ : ThreeColoring n) (x y z : Fin n)
    (h1 : χ s(x, y) = χ s(x, z)) (h2 : χ s(y, z) = χ s(x, z)) : Mono χ {x, y, z} := by
  refine ⟨χ s(x, z), ?_⟩
  intro a ha b hb hab
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hab
    | rfl
    | assumption
    | (rw [Sym2.eq_swap]; done)
    | (rw [Sym2.eq_swap]; assumption)

theorem Cov.pairs {n : ℕ} (χ : ThreeColoring n) (P : Finset (Fin n × Fin n)) :
    Cov χ (fun x y => (x, y) ∈ P ∨ (y, x) ∈ P) (P.card : ℝ) := by
  refine (Cov.idx (χ := χ) P (fun p => {p.1, p.2}) fun i _ => mono_pair χ _ _).mono ?_ le_rfl
  rintro x y - (h | h)
  · exact ⟨_, h, by simp, by simp⟩
  · exact ⟨_, h, by simp, by simp⟩

theorem Cov.cn {n : ℕ} {χ : ThreeColoring n} {c : ℝ} (h : Cov χ (fun _ _ => True) c) :
    (coverNumber χ : ℝ) ≤ c := by
  obtain ⟨C, h1, h2, h3⟩ := h
  refine le_trans ?_ h3
  have : coverNumber χ ≤ C.card := Nat.sInf_le ⟨C, ⟨h1, fun x y hxy => h2 x y hxy trivial⟩, rfl⟩
  exact_mod_cast this

theorem ramsey3 (s : ℕ) : ∀ a : Fin 3 → ℕ, a 0 + a 1 + a 2 = s → ∃ N : ℕ, ∀ (n : ℕ)
    (χ : ThreeColoring n) (S : Finset (Fin n)), N ≤ S.card →
    ∃ c : Fin 3, ∃ K ⊆ S, K.card = a c ∧ ∀ x ∈ K, ∀ y ∈ K, x ≠ y → χ s(x, y) = c := by
  classical
  induction s with
  | zero =>
    intro a ha
    exact ⟨0, fun n χ S _ => ⟨0, ∅, by simp, by simp; omega, by simp⟩⟩
  | succ s ih =>
    intro a ha
    by_cases h0 : ∃ c, a c = 0
    · obtain ⟨c, hc⟩ := h0
      exact ⟨0, fun n χ S _ => ⟨c, ∅, by simp, by simp [hc], by simp⟩⟩
    push Not at h0
    have key : ∀ c : Fin 3, ∃ N : ℕ, ∀ (n : ℕ)
        (χ : ThreeColoring n) (S : Finset (Fin n)), N ≤ S.card →
        ∃ c' : Fin 3, ∃ K ⊆ S, K.card = (Function.update a c (a c - 1)) c' ∧
          ∀ x ∈ K, ∀ y ∈ K, x ≠ y → χ s(x, y) = c' := by
      intro c
      apply ih
      have := h0 0; have := h0 1; have := h0 2
      fin_cases c <;> simp [Function.update] <;> omega
    choose N hN using key
    refine ⟨N 0 + N 1 + N 2 + 1, fun n χ S hS => ?_⟩
    obtain ⟨v, hv⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
    have hsum : (S.erase v).card = ∑ c : Fin 3, ((S.erase v).filter (fun x => χ s(v, x) = c)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    rw [Finset.card_erase_of_mem hv, Fin.sum_univ_three] at hsum
    obtain ⟨c, hc⟩ : ∃ c, N c ≤ ((S.erase v).filter (fun x => χ s(v, x) = c)).card := by
      by_contra hcon
      push Not at hcon
      have := hcon 0; have := hcon 1; have := hcon 2
      omega
    obtain ⟨c', K, hKS, hK, hKc⟩ := hN c n χ _ hc
    have hKS' : K ⊆ S := hKS.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _))
    by_cases hcc : c' = c
    · subst hcc
      have hvK : v ∉ K := fun h => by simpa using hKS h
      refine ⟨c', insert v K, Finset.insert_subset hv hKS', ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hvK, hK]
        have := h0 c'
        simp; omega
      · intro x hx y hy hxy
        rcases Finset.mem_insert.1 hx with hx' | hx' <;>
          rcases Finset.mem_insert.1 hy with hy' | hy'
        · exact absurd (hx'.trans hy'.symm) hxy
        · rw [hx']; exact (Finset.mem_filter.1 (hKS hy')).2
        · rw [hy', Sym2.eq_swap]; exact (Finset.mem_filter.1 (hKS hx')).2
        · exact hKc x hx' y hy' hxy
    · refine ⟨c', K, hKS', ?_, hKc⟩
      rw [hK, Function.update_of_ne hcc]

set_option maxHeartbeats 4000000 in
theorem caseAux (r0 r1 r2 r3 r4 b0 b1 b2 b3 b4 m0 m1 m2 m3 m4 w0 w1 w2 w3 w4 u : ℝ)
    (u0 : 0 < u)
    (hu0 : r0 + b0 ≤ u)
    (hm0 : m0 ≤ r0 + r1)
    (hw0 : w0 ≤ b0 + b2)
    (gm0 : m0 ≤ u)
    (gw0 : w0 ≤ u)
    (hu1 : r1 + b1 ≤ u)
    (hm1 : m1 ≤ r1 + r2)
    (hw1 : w1 ≤ b1 + b3)
    (gm1 : m1 ≤ u)
    (gw1 : w1 ≤ u)
    (hu2 : r2 + b2 ≤ u)
    (hm2 : m2 ≤ r2 + r3)
    (hw2 : w2 ≤ b2 + b4)
    (gm2 : m2 ≤ u)
    (gw2 : w2 ≤ u)
    (hu3 : r3 + b3 ≤ u)
    (hm3 : m3 ≤ r3 + r4)
    (hw3 : w3 ≤ b3 + b0)
    (gm3 : m3 ≤ u)
    (gw3 : w3 ≤ u)
    (hu4 : r4 + b4 ≤ u)
    (hm4 : m4 ≤ r4 + r0)
    (hw4 : w4 ≤ b4 + b1)
    (gm4 : m4 ≤ u)
    (gw4 : w4 ≤ u)
    (z0 : 0 ≤ r0)
    (z1 : 0 ≤ r1)
    (z2 : 0 ≤ r2)
    (z3 : 0 ≤ r3)
    (z4 : 0 ≤ r4)
    (z5 : 0 ≤ b0)
    (z6 : 0 ≤ b1)
    (z7 : 0 ≤ b2)
    (z8 : 0 ≤ b3)
    (z9 : 0 ≤ b4)
    (z10 : 0 ≤ m0)
    (z11 : 0 ≤ m1)
    (z12 : 0 ≤ m2)
    (z13 : 0 ≤ m3)
    (z14 : 0 ≤ m4)
    (z15 : 0 ≤ w0)
    (z16 : 0 ≤ w1)
    (z17 : 0 ≤ w2)
    (z18 : 0 ≤ w3)
    (z19 : 0 ≤ w4)
    (H00 : (4 - 1/1000) * u ≤ (r0 + m1 + m3) + (b0 + w2 + w1))
    (H01 : (4 - 1/1000) * u ≤ (r0 + m1 + m3) + (b1 + w3 + w2))
    (H02 : (4 - 1/1000) * u ≤ (r0 + m1 + m3) + (b2 + w4 + w3))
    (H03 : (4 - 1/1000) * u ≤ (r0 + m1 + m3) + (b3 + w0 + w4))
    (H04 : (4 - 1/1000) * u ≤ (r0 + m1 + m3) + (b4 + w1 + w0))
    (H10 : (4 - 1/1000) * u ≤ (r1 + m2 + m4) + (b0 + w2 + w1))
    (H11 : (4 - 1/1000) * u ≤ (r1 + m2 + m4) + (b1 + w3 + w2))
    (H12 : (4 - 1/1000) * u ≤ (r1 + m2 + m4) + (b2 + w4 + w3))
    (H13 : (4 - 1/1000) * u ≤ (r1 + m2 + m4) + (b3 + w0 + w4))
    (H14 : (4 - 1/1000) * u ≤ (r1 + m2 + m4) + (b4 + w1 + w0))
    (H20 : (4 - 1/1000) * u ≤ (r2 + m3 + m0) + (b0 + w2 + w1))
    (H21 : (4 - 1/1000) * u ≤ (r2 + m3 + m0) + (b1 + w3 + w2))
    (H22 : (4 - 1/1000) * u ≤ (r2 + m3 + m0) + (b2 + w4 + w3))
    (H23 : (4 - 1/1000) * u ≤ (r2 + m3 + m0) + (b3 + w0 + w4))
    (H24 : (4 - 1/1000) * u ≤ (r2 + m3 + m0) + (b4 + w1 + w0))
    (H30 : (4 - 1/1000) * u ≤ (r3 + m4 + m1) + (b0 + w2 + w1))
    (H31 : (4 - 1/1000) * u ≤ (r3 + m4 + m1) + (b1 + w3 + w2))
    (H32 : (4 - 1/1000) * u ≤ (r3 + m4 + m1) + (b2 + w4 + w3))
    (H33 : (4 - 1/1000) * u ≤ (r3 + m4 + m1) + (b3 + w0 + w4))
    (H34 : (4 - 1/1000) * u ≤ (r3 + m4 + m1) + (b4 + w1 + w0))
    (H40 : (4 - 1/1000) * u ≤ (r4 + m0 + m2) + (b0 + w2 + w1))
    (H41 : (4 - 1/1000) * u ≤ (r4 + m0 + m2) + (b1 + w3 + w2))
    (H42 : (4 - 1/1000) * u ≤ (r4 + m0 + m2) + (b2 + w4 + w3))
    (H43 : (4 - 1/1000) * u ≤ (r4 + m0 + m2) + (b3 + w0 + w4))
    (H44 : (4 - 1/1000) * u ≤ (r4 + m0 + m2) + (b4 + w1 + w0))
    (E0 : (m0 ≤ r0 ∧ r1 ≤ r0) ∨ (m0 ≤ r1 ∧ r0 ≤ r1))
    (E1 : (m1 ≤ r1 ∧ r2 ≤ r1) ∨ (m1 ≤ r2 ∧ r1 ≤ r2))
    (E2 : (m2 ≤ r2 ∧ r3 ≤ r2) ∨ (m2 ≤ r3 ∧ r2 ≤ r3))
    (E3 : (m3 ≤ r3 ∧ r4 ≤ r3) ∨ (m3 ≤ r4 ∧ r3 ≤ r4))
    (E4 : (m4 ≤ r4 ∧ r0 ≤ r4) ∨ (m4 ≤ r0 ∧ r4 ≤ r0))
    (E5 : (w0 ≤ b0 ∧ b2 ≤ b0) ∨ (w0 ≤ b2 ∧ b0 ≤ b2))
    (E6 : (w1 ≤ b1 ∧ b3 ≤ b1) ∨ (w1 ≤ b3 ∧ b1 ≤ b3))
    (E7 : (w2 ≤ b2 ∧ b4 ≤ b2) ∨ (w2 ≤ b4 ∧ b2 ≤ b4))
    (E8 : (w3 ≤ b3 ∧ b0 ≤ b3) ∨ (w3 ≤ b0 ∧ b3 ≤ b0))
    (E9 : (w4 ≤ b4 ∧ b1 ≤ b4) ∨ (w4 ≤ b1 ∧ b4 ≤ b1)) :
    ((1 - 1/50) * u ≤ r1 ∧ (1 - 1/50) * u ≤ r4 ∧ (1 - 1/50) * u ≤ b2 ∧ (1 - 1/50) * u ≤ b3) ∨
    ((1 - 1/50) * u ≤ r2 ∧ (1 - 1/50) * u ≤ r0 ∧ (1 - 1/50) * u ≤ b3 ∧ (1 - 1/50) * u ≤ b4) ∨
    ((1 - 1/50) * u ≤ r3 ∧ (1 - 1/50) * u ≤ r1 ∧ (1 - 1/50) * u ≤ b4 ∧ (1 - 1/50) * u ≤ b0) ∨
    ((1 - 1/50) * u ≤ r4 ∧ (1 - 1/50) * u ≤ r2 ∧ (1 - 1/50) * u ≤ b0 ∧ (1 - 1/50) * u ≤ b1) ∨
    ((1 - 1/50) * u ≤ r0 ∧ (1 - 1/50) * u ≤ r3 ∧ (1 - 1/50) * u ≤ b1 ∧ (1 - 1/50) * u ≤ b2) := by
  · rcases E0 with ⟨p0, q0⟩ | ⟨p0, q0⟩
    · rcases E1 with ⟨p1, q1⟩ | ⟨p1, q1⟩
      · rcases E2 with ⟨p2, q2⟩ | ⟨p2, q2⟩
        · rcases E6 with ⟨p6, q6⟩ | ⟨p6, q6⟩
          · exact absurd u0 (not_lt.2 (by linarith only [hu0, hw0, gw0, hu1, hu2, gw2, hu4, gm4, H10, H44, p0, q1, p2, p6]))
          · rcases E8 with ⟨p8, q8⟩ | ⟨p8, q8⟩
            · rcases E3 with ⟨p3, q3⟩ | ⟨p3, q3⟩
              · exact Or.inr (Or.inl ⟨by linarith only [u0, hu0, gw2, hu3, H40, p0, p2, p6, q3], by linarith only [u0, hu0, gw2, hu3, H00, q0, p1, p6, p3], by linarith only [u0, hu0, hu2, hw2, hu4, H40, p0, p2, p6], by linarith only [u0, hu0, hu2, hw2, hu3, H40, p0, p2, p6, q3]⟩)
              · rcases E4 with ⟨p4, q4⟩ | ⟨p4, q4⟩
                · exact Or.inl ⟨by linarith only [u0, gw0, hu3, hu4, H34, p1, p6, p4], by linarith only [u0, hu1, gw2, hu3, H31, p1, p8, p4], by linarith only [u0, hu1, hw2, hu3, hu4, H31, p1, p8, p4], by linarith only [u0, hu1, hu2, hu4, hw4, H12, p2, p8, p4]⟩
                · rcases E5 with ⟨p5, q5⟩ | ⟨p5, q5⟩
                  · exact Or.inr (Or.inl ⟨by linarith only [u0, hu0, gw1, hu4, H24, p0, p3, p5], by linarith only [u0, hu0, gw1, hu4, H24, p0, q0, q1, p3, p5], by linarith only [u0, hu0, gm1, hu4, H04, p6, p3, p5], by linarith only [u0, hu0, gm1, hu3, H34, p6, p4, p5]⟩)
                  · rcases E7 with ⟨p7, q7⟩ | ⟨p7, q7⟩
                    · exact Or.inl ⟨by linarith only [u0, hu0, gw1, hu2, H10, p2, p4, p7], by linarith only [u0, hu0, gw1, hu2, H40, p0, p2, p7], by linarith only [u0, hu0, gm1, hu3, H30, p6, p4, p7], by linarith only [u0, hu0, hu1, hu2, hu4, hw4, gm4, H10, H43, p0, p2, p6, p5, p7]⟩
                    · exact Or.inr (Or.inl ⟨by linarith only [u0, hu0, gw1, hu4, H20, p0, p3, p7], by linarith only [u0, gw1, hu2, hu4, H24, p0, p3, p5], by linarith only [u0, hu0, gm1, hu4, H00, p6, p3, p7], by linarith only [u0, hu0, gm1, hu3, H30, p6, p4, p7]⟩)
            · exact absurd u0 (not_lt.2 (by linarith only [hu0, gw0, hu1, hu2, hu4, hw4, H42, H44, p0, q1, p2, p6, p8, q8]))
        · rcases E5 with ⟨p5, q5⟩ | ⟨p5, q5⟩
          · exact absurd u0 (not_lt.2 (by linarith only [hu0, hu1, hw1, gw1, hu3, gm3, hu4, gw4, H03, H44, p0, p1, p2, p5]))
          · rcases E3 with ⟨p3, q3⟩ | ⟨p3, q3⟩
            · rcases E6 with ⟨p6, q6⟩ | ⟨p6, q6⟩
              · rcases E4 with ⟨p4, q4⟩ | ⟨p4, q4⟩
                · exact Or.inr (Or.inr (Or.inr (Or.inr (⟨by linarith only [u0, hu2, hu3, gw4, H23, p0, p5, p3], by linarith only [u0, gw0, hu1, hu4, H34, p1, p6, p4], by linarith only [u0, hu2, hu3, hu4, hw4, H23, p0, p5, p3, q4], by linarith only [u0, hu1, gm2, hu4, H14, p5, p6, p4]⟩))))
                · rcases E7 with ⟨p7, q7⟩ | ⟨p7, q7⟩
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (⟨by linarith only [u0, hu2, hu3, gw4, H23, p0, p5, p3], by linarith only [u0, hu0, hu1, gw2, H10, p2, p6, p4], by linarith only [u0, hu0, hu2, gm3, H20, p0, p6, p7], by linarith only [u0, hu0, hu1, hu3, hw3, gm3, H01, H10, p1, p2, p6, p4, p7]⟩))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (⟨by linarith only [u0, hu3, hu4, gw4, H43, p0, p2, p5, q7], by linarith only [u0, hu0, hu1, gw2, H10, p2, p6, p4], by linarith only [u0, hu0, gm2, hu4, H40, p0, p6, p7], by linarith only [u0, hu0, hu1, gm2, hu3, hu4, gm4, gw4, H33, H40, p0, p1, p5, p6, p7]⟩))))
              · exact absurd u0 (not_lt.2 (by linarith only [hu0, gm0, hu2, gw2, hu3, hu4, H24, H40, p0, p2, p5, p3, p6]))
            · rcases E7 with ⟨p7, q7⟩ | ⟨p7, q7⟩
              · rcases E4 with ⟨p4, q4⟩ | ⟨p4, q4⟩
                · rcases E6 with ⟨p6, q6⟩ | ⟨p6, q6⟩
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (⟨by linarith only [u0, gw0, hu1, hu4, H04, p1, p3, p6], by linarith only [u0, gw0, hu1, hu4, H14, p2, p4, p6], by linarith only [u0, gm0, hu2, hu4, H24, p5, p3, p6], by linarith only [u0, hu1, hu4, gm4, H34, p1, p5, q3, p6]⟩))))
                  · exact Or.inl ⟨by linarith only [u0, gw0, hu3, hu4, H34, p1, p4, p6], by linarith only [u0, hu1, hu2, gw2, hu3, gw3, hu4, H24, H31, p0, p1, p5, p3, p4, q4, p6], by linarith only [u0, gm0, hu1, hu3, hu4, hw4, H14, H43, p2, p5, p4, p6], by linarith only [u0, gm0, hu2, hu4, H24, p5, p3, p6]⟩
                · rcases E6 with ⟨p6, q6⟩ | ⟨p6, q6⟩
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (⟨by linarith only [u0, gw0, hu1, hu2, hu3, hu4, gw4, H24, H33, p0, p1, p5, p3, p4, p6], by linarith only [u0, hu0, hu1, gw2, H10, p2, p4, p6], by linarith only [u0, gm0, hu2, hu4, H24, p5, p3, p6], by linarith only [u0, hu0, hu1, gm2, hu4, gm4, H04, H10, p1, p5, p3, p7, p6]⟩))))
                  · exact Or.inl ⟨by linarith only [u0, hu0, gw2, hu3, H10, p2, p4, p6], by linarith only [u0, hu0, gw1, hu2, H20, p0, p3, p7], by linarith only [u0, hu0, gm1, hu3, H30, p7, p4, p6], by linarith only [u0, hu0, hu2, gm3, H20, p0, p7, p6]⟩
              · exact absurd u0 (not_lt.2 (by linarith only [hu0, hu1, gw1, hu3, hw3, hu4, H00, H41, p0, p1, p2, p3, p7]))
      · rcases E2 with ⟨p2, q2⟩ | ⟨p2, q2⟩
        · rcases E3 with ⟨p3, q3⟩ | ⟨p3, q3⟩
          · rcases E4 with ⟨p4, q4⟩ | ⟨p4, q4⟩
            · rcases E5 with ⟨p5, q5⟩ | ⟨p5, q5⟩
              · rcases E6 with ⟨p6, q6⟩ | ⟨p6, q6⟩
                · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith only [u0, hu0, hu1, hu2, hw2, gw3, hu4, gw4, H10, H12, q0, p2, p4, p6], by linarith only [u0, hu0, gw0, hu1, hu3, hu4, gw4, H13, H24, p0, p2, p3, p4, p5, p6], by linarith only [u0, hu1, gm2, hu4, H14, p4, p5, p6], by linarith only [u0, hu0, gm2, hu4, H44, p0, p5, p6]⟩)))
                · exact absurd u0 (not_lt.2 (by linarith only [hu0, gm1, hu2, gm2, hu3, gw3, hu4, gw4, H22, H34, H44, p0, p3, p4, p5, p6]))
              · exact absurd u0 (not_lt.2 (by linarith only [hu1, gw1, hu2, hu3, hu4, hw4, H14, H33, p1, p2, p4, p5]))
            · rcases E7 with ⟨p7, q7⟩ | ⟨p7, q7⟩
              · exact absurd u0 (not_lt.2 (by linarith only [hu0, hu1, gw1, hu2, hu3, hw3, H11, H30, p1, p2, p4, p7]))
              · rcases E8 with ⟨p8, q8⟩ | ⟨p8, q8⟩
                · rcases E5 with ⟨p5, q5⟩ | ⟨p5, q5⟩
                  · rcases E6 with ⟨p6, q6⟩ | ⟨p6, q6⟩
                    · exact Or.inr (Or.inl ⟨by linarith only [u0, hu0, hu1, gw2, H10, p2, p4, p6], by linarith only [u0, hu1, hu2, gw4, H12, p2, p4, p8, q6], by linarith only [u0, hu0, hu1, hu2, hw2, hu4, gm4, gw4, H12, H40, p0, p2, p8, p6], by linarith only [u0, hu0, hu1, gm2, H14, p4, p5, p6]⟩)
                    · exact Or.inr (Or.inl ⟨by linarith only [u0, hu0, gw1, hu4, H44, p0, p2, p5], by linarith only [u0, hu2, hu3, gw4, H22, p0, p3, p8], by linarith only [u0, hu0, gm2, hu4, H44, p0, p5, p6], by linarith only [u0, hu0, hu2, hw2, hu3, H00, p1, p3, p6]⟩)
                  · rcases E6 with ⟨p6, q6⟩ | ⟨p6, q6⟩
                    · exact Or.inr (Or.inl ⟨by linarith only [u0, hu0, hu1, gw2, H10, p2, p4, p6], by linarith only [u0, gw1, hu2, hu4, H44, p0, p2, p5], by linarith only [u0, gm0, hu1, hu2, hu4, gm4, gw4, H14, H42, p2, p8, p5, p6], by linarith only [u0, hu0, hu1, gm2, H10, p4, p7, p6]⟩)
                    · exact Or.inr (Or.inl ⟨by linarith only [u0, hu0, gw2, hu3, H00, p1, p3, p6], by linarith only [u0, gw1, hu2, hu3, hu4, gw4, H00, H43, p0, p1, p2, p3, p7, p5, q5], by linarith only [u0, hu0, gm2, hu4, H40, p0, p7, p6], by linarith only [u0, hu0, gm2, hu3, H40, p0, q3, p7, p6]⟩)
                · exact absurd u0 (not_lt.2 (by linarith only [hu0, hu1, hu2, gm2, hu4, gw4, H12, H41, p0, p2, p4, p7, p8]))
          · rcases E4 with ⟨p4, q4⟩ | ⟨p4, q4⟩
            · rcases E5 with ⟨p5, q5⟩ | ⟨p5, q5⟩
              · rcases E9 with ⟨p9, q9⟩ | ⟨p9, q9⟩
                · exact absurd u0 (not_lt.2 (by linarith only [hu0, gm1, hu2, hu3, gw3, hu4, H22, H33, p0, p3, p4, p5, p9]))
                · rcases E6 with ⟨p6, q6⟩ | ⟨p6, q6⟩
                  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith only [u0, hu1, hu2, gw3, H12, p2, p4, p9], by linarith only [u0, hu0, gw1, hu4, H44, p0, p2, p5], by linarith only [u0, hu1, hu2, hw2, hu4, H10, p2, p4, p6], by linarith only [u0, hu0, gm1, hu4, H04, p3, p5, p6]⟩)))
                  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith only [u0, hu2, hu3, gw3, H32, p1, p4, p9, q6], by linarith only [u0, gw0, hu3, hu4, H34, p1, p4, p6], by linarith only [u0, gm1, hu3, hu4, H34, p4, p5, p6], by linarith only [u0, hu0, gm1, hu2, hu3, gw3, hu4, gm4, H04, H32, p1, p3, p5, p9, p6]⟩)))
              · exact absurd u0 (not_lt.2 (by linarith only [hu1, gw1, hu2, hu3, hu4, hw4, H13, H34, p1, p2, p4, p5]))
            · rcases E7 with ⟨p7, q7⟩ | ⟨p7, q7⟩
              · exact absurd u0 (not_lt.2 (by linarith only [hu0, hu1, gw1, hu2, hu3, hw3, H11, H30, p1, p2, p4, p7]))
              · rcases E8 with ⟨p8, q8⟩ | ⟨p8, q8⟩
                · rcases E5 with ⟨p5, q5⟩ | ⟨p5, q5⟩
                  · rcases E6 with ⟨p6, q6⟩ | ⟨p6, q6⟩
                    · exact Or.inr (Or.inl ⟨by linarith only [u0, hu0, hu1, hm2, hu3, hu4, gw4, H10, H23, p0, p3, p4, p7, p5, p6], by linarith only [u0, hu1, hu2, gw4, H12, p2, p4, p8, q6], by linarith only [u0, hu0, hw0, gm0, hu1, hu2, hu4, gw4, H14, H42, p2, p4, p8, p6], by linarith only [u0, hu0, hu1, gm2, H14, p4, p5, p6]⟩)
                    · exact Or.inr (Or.inl ⟨by linarith only [u0, hu0, gw1, hu4, H44, p0, p2, p5], by linarith only [u0, hu2, hu3, gw4, H32, p1, p4, p8], by linarith only [u0, hu0, gm2, hu4, H44, p0, p5, p6], by linarith only [u0, hu0, gm1, hu3, H30, p4, p7, p6]⟩)
                  · rcases E6 with ⟨p6, q6⟩ | ⟨p6, q6⟩
                    · exact Or.inr (Or.inl ⟨by linarith only [u0, hu0, hu1, gw2, H10, p2, p4, p6], by linarith only [u0, gw1, hu2, hu4, H44, p0, p2, p5], by linarith only [u0, hu0, hu1, gm1, hu2, hu4, gm4, gw4, H03, H10, p2, p3, p7, p5, p6], by linarith only [u0, hu1, hu2, gm4, H10, p2, p7, q5, p6]⟩)
                    · exact Or.inr (Or.inl ⟨by linarith only [u0, hu0, gw1, hu4, H40, p0, p2, p7], by linarith only [u0, gw1, hu2, hu3, hu4, gw4, H03, H34, p1, p3, p4, p5], by linarith only [u0, hu0, gm1, hu4, H00, p3, p7, p6], by linarith only [u0, hu2, hu3, gm4, H34, p1, p5, p6]⟩)
                · exact absurd u0 (not_lt.2 (by linarith only [hu0, hu1, hu2, gm2, hu4, gw4, H01, H12, p1, p3, p4, p7, p8]))
        · rcases E6 with ⟨p6, q6⟩ | ⟨p6, q6⟩
          · rcases E4 with ⟨p4, q4⟩ | ⟨p4, q4⟩
            · rcases E9 with ⟨p9, q9⟩ | ⟨p9, q9⟩
              · exact absurd u0 (not_lt.2 (by linarith only [hu0, gw0, hu2, hu3, hw3, hu4, H33, H42, p0, p1, p2, p4, p9]))
              · rcases E3 with ⟨p3, q3⟩ | ⟨p3, q3⟩
                · rcases E5 with ⟨p5, q5⟩ | ⟨p5, q5⟩
                  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith only [u0, gw0, hu1, hu3, H13, p2, p4, p9], by linarith only [u0, hu0, hu3, gw4, H23, p0, p3, p5], by linarith only [u0, hu1, hu3, gm4, H13, p2, p9, p5], by linarith only [u0, hu0, gm2, hu4, H44, p0, p6, p5]⟩)))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (⟨by linarith only [u0, hu2, hu3, gw4, H03, p1, p3, p5], by linarith only [u0, gw1, hu2, hu4, H34, p1, p4, p5], by linarith only [u0, hu2, hu3, gm4, H33, p1, p9, p5], by linarith only [u0, hu1, hu3, gm4, H13, p2, p9, p5]⟩))))
                · rcases E5 with ⟨p5, q5⟩ | ⟨p5, q5⟩
                  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith only [u0, gw0, hu1, hu4, H14, p2, p6, p4, q3], by linarith only [u0, hu0, gw1, hu4, H24, p0, p3, p5], by linarith only [u0, hu1, hu3, gm4, H13, p2, p9, p5], by linarith only [u0, hu0, gm1, hu3, gm3, hu4, H04, H43, p0, p2, p6, p9, p5]⟩)))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (⟨by linarith only [u0, gw1, hu2, hu4, H24, p0, p3, p5], by linarith only [u0, gw0, hu1, hu4, H14, p2, p6, p4], by linarith only [u0, gm0, hu2, hu3, gm3, hu4, H24, H33, p1, p6, p4, p9, p5], by linarith only [u0, hu1, gm2, hu4, H14, p6, p4, p5]⟩))))
            · rcases E5 with ⟨p5, q5⟩ | ⟨p5, q5⟩
              · exact absurd u0 (not_lt.2 (by linarith only [hu0, hu1, gm2, hu3, hu4, gw4, H13, H44, p0, p2, p6, p4, p5]))
              · rcases E3 with ⟨p3, q3⟩ | ⟨p3, q3⟩
                · rcases E7 with ⟨p7, q7⟩ | ⟨p7, q7⟩
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (⟨by linarith only [u0, hu2, hu3, gw4, H03, p1, p5, p3], by linarith only [u0, hu0, gw1, hu2, H30, p1, p4, p7], by linarith only [u0, hu0, hu2, gm3, H00, p1, p6, p7], by linarith only [u0, hu0, hu1, hw1, hu3, H10, p2, p4, p7]⟩))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (⟨by linarith only [u0, hu3, hu4, gw4, H43, p0, p2, p5, q7], by linarith only [u0, hu0, hu1, gw2, H10, p2, p6, p4], by linarith only [u0, hu0, gm2, hu4, H40, p0, p6, p7], by linarith only [u0, hu0, hu1, hu3, hw3, hu4, gm4, gw4, H13, H41, p0, p2, p5, p7]⟩))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (⟨by linarith only [u0, gw1, hu2, hu4, H04, p1, p5, p3], by linarith only [u0, hu0, hu1, gw2, H10, p2, p6, p4], by linarith only [u0, hu0, hu2, hw2, hu4, gm4, H04, H30, p1, p6, p5, p3, q3], by linarith only [u0, hu1, hu4, gm4, H14, p2, p6, p5, q3]⟩))))
          · exact absurd u0 (not_lt.2 (by linarith only [hu0, hw0, gw0, hu2, gw2, hu3, hu4, gm4, H30, H44, p0, p1, p2, p6]))
    · rcases E1 with ⟨p1, q1⟩ | ⟨p1, q1⟩
      · rcases E2 with ⟨p2, q2⟩ | ⟨p2, q2⟩
        · rcases E4 with ⟨p4, q4⟩ | ⟨p4, q4⟩
          · rcases E3 with ⟨p3, q3⟩ | ⟨p3, q3⟩
            · rcases E5 with ⟨p5, q5⟩ | ⟨p5, q5⟩
              · exact Or.inr (Or.inr (Or.inl ⟨by linarith only [u0, hu0, hu1, hw1, gw2, hu3, gw3, hu4, H01, H04, p1, q4, p3, p5], by linarith only [u0, hu0, hu3, gw4, H03, p1, p3, p5], by linarith only [u0, hu0, hu1, hw1, hu3, H04, p1, p3, p5], by linarith only [u0, hu1, hw1, hu3, hu4, H04, p1, q4, p3, p5]⟩))
              · exact absurd u0 (not_lt.2 (by linarith only [hu1, hu2, gw2, hu3, gw3, hu4, hw4, H23, H31, H43, p0, p1, p2, p4, p3, p5]))
            · rcases E6 with ⟨p6, q6⟩ | ⟨p6, q6⟩
              · exact absurd u0 (not_lt.2 (by linarith only [hu0, gw0, hu1, hu2, hw2, hu4, H00, H14, p1, p2, p4, p3, p6]))
              · rcases E7 with ⟨p7, q7⟩ | ⟨p7, q7⟩
                · rcases E5 with ⟨p5, q5⟩ | ⟨p5, q5⟩
                  · exact Or.inl ⟨by linarith only [u0, hu0, gw1, hu4, H04, p1, p3, p5], by linarith only [u0, hu0, hu1, gw3, H01, p1, p3, p7, q5], by linarith only [u0, hu0, hu1, gm1, hu3, gw3, hu4, gm4, H04, H31, p1, p3, p6, p7, p5], by linarith only [u0, hu0, gm1, hu4, H04, p3, p6, p5]⟩
                  · exact Or.inl ⟨by linarith only [u0, gw1, hu2, hu4, H44, p0, p2, p5], by linarith only [u0, hu1, hu2, gw3, H31, p1, q2, p4, p7], by linarith only [u0, hu1, hu3, hu4, hw4, H33, p1, p4, p5], by linarith only [u0, hu1, hu2, hu4, hw4, H23, p0, p3, p5]⟩
                · exact absurd u0 (not_lt.2 (by linarith only [hu0, hu1, gm1, hu3, gw3, hu4, H01, H30, p1, p4, p3, p6, p7]))
          · rcases E3 with ⟨p3, q3⟩ | ⟨p3, q3⟩
            · rcases E7 with ⟨p7, q7⟩ | ⟨p7, q7⟩
              · exact absurd u0 (not_lt.2 (by linarith only [hu0, hu1, hu2, hu3, hw3, gw3, H11, H21, p0, p2, p4, p3, p7]))
              · rcases E9 with ⟨p9, q9⟩ | ⟨p9, q9⟩
                · rcases E5 with ⟨p5, q5⟩ | ⟨p5, q5⟩
                  · rcases E6 with ⟨p6, q6⟩ | ⟨p6, q6⟩
                    · exact Or.inr (Or.inr (Or.inl ⟨by linarith only [u0, hu0, hu1, gw2, H00, p1, p3, p6], by linarith only [u0, hu0, hu1, gw2, H10, q1, p2, p4, p6], by linarith only [u0, hu0, hu1, gm3, H04, p1, p5, p6], by linarith only [u0, hu1, gm2, hu4, H44, p0, p5, p6]⟩))
                    · rcases E8 with ⟨p8, q8⟩ | ⟨p8, q8⟩
                      · exact Or.inr (Or.inl ⟨by linarith only [u0, hu1, gw2, hu3, H21, p0, p3, p8], by linarith only [u0, hu1, gw2, hu3, H01, p1, p3, p8], by linarith only [u0, gm0, hu2, hu4, H42, p2, p9, p8], by linarith only [u0, hu0, hu1, gm1, gm2, hu3, H01, H43, p0, p3, q3, p7, p9, p5, p8]⟩)
                      · exact Or.inr (Or.inr (Or.inl ⟨by linarith only [u0, hu0, hu1, gw2, H31, p1, p4, p8], by linarith only [u0, hu0, hu2, hu3, gw3, hu4, gw4, H32, H43, p0, p1, p2, p4, p9, p5], by linarith only [u0, hu0, gm1, hu3, H33, p4, p9, p5], by linarith only [u0, hu1, gm2, hu4, H41, p0, p7, p8]⟩))
                  · exact Or.inr (Or.inl ⟨by linarith only [u0, hu1, gw3, hu4, H41, p0, p2, p7], by linarith only [u0, hu1, hw1, hu2, gw2, hu3, gw3, hu4, H34, H41, p0, p1, p2, p4, p5], by linarith only [u0, hu1, hw1, hu2, hu4, H44, p0, p2, p5], by linarith only [u0, hu1, hw1, hu2, hu3, H24, p0, p3, p5]⟩)
                · exact absurd u0 (not_lt.2 (by linarith only [hu0, hu1, hu2, hu3, hw3, gw3, hu4, H01, H42, p0, p1, p2, p3, p7, p9]))
            · rcases E6 with ⟨p6, q6⟩ | ⟨p6, q6⟩
              · exact absurd u0 (not_lt.2 (by linarith only [hu0, gw0, hu1, hu2, hw2, gw2, hu4, H00, H14, H40, p0, p1, p2, p4, p3, p6]))
              · rcases E8 with ⟨p8, q8⟩ | ⟨p8, q8⟩
                · rcases E5 with ⟨p5, q5⟩ | ⟨p5, q5⟩
                  · exact Or.inr (Or.inl ⟨by linarith only [u0, hu0, hu1, gm1, gw2, hu3, gw3, hu4, H31, H44, p0, p2, p4, p6, p5], by linarith only [u0, hu1, gw2, hu3, H31, p1, p4, p8], by linarith only [u0, hu0, gm1, hu4, H04, p3, p6, p5], by linarith only [u0, hu0, gm1, hu3, H34, p4, p6, p5]⟩)
                  · rcases E7 with ⟨p7, q7⟩ | ⟨p7, q7⟩
                    · exact Or.inl ⟨by linarith only [u0, gw1, hu2, hu4, H44, p0, p2, p5], by linarith only [u0, hu1, hu2, gw3, H41, p0, p2, p7], by linarith only [u0, hu0, gm1, hu3, H30, p4, p6, p7], by linarith only [u0, hu0, gm0, hu1, hu2, hu4, hw4, H10, H43, p2, p4, p6, p5, p7]⟩
                    · exact Or.inr (Or.inl ⟨by linarith only [u0, hu1, gw3, hu4, H41, p0, p2, p7], by linarith only [u0, hu1, gw2, hu3, H31, p1, p4, p8], by linarith only [u0, hu1, gm2, hu4, H41, p0, p8, p7], by linarith only [u0, hu1, hu3, gm4, H31, p1, p8, p7]⟩)
                · exact absurd u0 (not_lt.2 (by linarith only [hu0, hu1, hu2, hw2, gw2, hu4, H01, H11, p1, p2, p4, p3, p8]))
        · rcases E3 with ⟨p3, q3⟩ | ⟨p3, q3⟩
          · rcases E8 with ⟨p8, q8⟩ | ⟨p8, q8⟩
            · exact absurd u0 (not_lt.2 (by linarith only [hu1, hu2, gw2, hu3, hu4, hw4, H21, H42, p0, p2, p3, p8]))
            · rcases E9 with ⟨p9, q9⟩ | ⟨p9, q9⟩
              · rcases E4 with ⟨p4, q4⟩ | ⟨p4, q4⟩
                · rcases E5 with ⟨p5, q5⟩ | ⟨p5, q5⟩
                  · exact Or.inr (Or.inr (Or.inl ⟨by linarith only [u0, hu0, hu1, gw2, H01, p1, p3, p8], by linarith only [u0, gw0, hu3, hu4, H33, p1, p9, p4], by linarith only [u0, hu0, gm1, hu3, H03, p3, p9, p5], by linarith only [u0, gm1, hu3, hu4, H33, p9, p4, p5]⟩))
                  · exact Or.inr (Or.inr (Or.inl ⟨by linarith only [u0, hu1, hu2, gw2, H21, p0, p3, p8, q5], by linarith only [u0, gw0, hu3, hu4, H33, p1, p9, p4], by linarith only [u0, gm0, hu2, hu3, H23, p3, p9, p5], by linarith only [u0, hu1, gm1, hu2, gw2, hu3, gm3, hu4, H23, H31, p0, p8, p9, p4, p5]⟩))
                · rcases E5 with ⟨p5, q5⟩ | ⟨p5, q5⟩
                  · exact Or.inr (Or.inr (Or.inl ⟨by linarith only [u0, hu0, hu1, gw2, H41, p0, p2, p8, q4], by linarith only [u0, gw0, hu3, hu4, H43, p0, p2, p9], by linarith only [u0, hu0, gm1, hu3, H03, p3, p9, p5], by linarith only [u0, hu1, hw1, hu3, hu4, H44, p0, p2, p5]⟩))
                  · exact Or.inr (Or.inr (Or.inl ⟨by linarith only [u0, hu0, hu1, gw2, H31, p1, p8, p4], by linarith only [u0, gw0, hu3, hu4, H43, p0, p2, p9], by linarith only [u0, gm0, hu2, hu3, H23, p3, p9, p5], by linarith only [u0, gm0, hu1, hu2, gw2, hu3, gm3, hu4, H23, H41, p0, p2, p8, p9, p5]⟩))
              · exact absurd u0 (not_lt.2 (by linarith only [hu0, gw0, hu1, hu2, hu3, gm3, H03, H22, p0, p1, p3, p8, p9]))
          · rcases E6 with ⟨p6, q6⟩ | ⟨p6, q6⟩
            · exact absurd u0 (not_lt.2 (by linarith only [hu0, hw0, gw0, hu1, hu2, hu4, H04, H24, p0, p1, p3, p6]))
            · rcases E7 with ⟨p7, q7⟩ | ⟨p7, q7⟩
              · rcases E4 with ⟨p4, q4⟩ | ⟨p4, q4⟩
                · rcases E5 with ⟨p5, q5⟩ | ⟨p5, q5⟩
                  · exact Or.inl ⟨by linarith only [u0, gw0, hu3, hu4, H44, p0, p2, p6], by linarith only [u0, hu1, hu2, gw3, H21, p0, p3, p7], by linarith only [u0, hu0, hu1, gm1, hu3, gm3, gw3, hu4, H01, H14, p2, p6, p7, p4, p5], by linarith only [u0, hu0, gm1, hu4, H04, p3, p6, p5]⟩
                  · exact Or.inl ⟨by linarith only [u0, gw1, hu2, hu4, H24, p0, p3, p5], by linarith only [u0, hu1, hu2, gw3, H21, p0, p3, p7], by linarith only [u0, gm0, hu3, hu4, H44, p2, p6, p5], by linarith only [u0, hu1, hw1, hu2, hu4, H24, p0, p3, p5]⟩
                · exact Or.inl ⟨by linarith only [u0, hu0, gw0, gw2, hu3, hu4, H14, H40, p0, p2, p6, p4], by linarith only [u0, hu1, hu2, gw3, H21, p0, p3, p7], by linarith only [u0, hu0, gm0, hu3, H40, p2, p6, p7, q4], by linarith only [u0, hu0, gm0, hu2, H20, p3, p6, p7, q4]⟩
              · exact absurd u0 (not_lt.2 (by linarith only [hu0, gm0, hu1, hu3, gw3, hu4, H01, H40, p1, p2, p3, p6, p7]))
      · rcases E2 with ⟨p2, q2⟩ | ⟨p2, q2⟩
        · rcases E3 with ⟨p3, q3⟩ | ⟨p3, q3⟩
          · rcases E4 with ⟨p4, q4⟩ | ⟨p4, q4⟩
            · rcases E5 with ⟨p5, q5⟩ | ⟨p5, q5⟩
              · rcases E8 with ⟨p8, q8⟩ | ⟨p8, q8⟩
                · exact absurd u0 (not_lt.2 (by linarith only [hu1, hu2, hu3, hu4, hw4, gw4, H22, H32, p0, p1, p3, p4, p8]))
                · rcases E6 with ⟨p6, q6⟩ | ⟨p6, q6⟩
                  · rcases E7 with ⟨p7, q7⟩ | ⟨p7, q7⟩
                    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith only [u0, hu0, hm0, hu1, hu2, gw3, H10, H41, p2, p4, p6, p7], by linarith only [u0, hu0, gw0, hu1, hu2, hu3, hu4, gw4, H03, H10, H24, p0, p1, p2, q2, p3, p4, p6, p7], by linarith only [u0, hu1, hu2, gm4, H10, p2, p6, p7], by linarith only [u0, hu0, hu2, gm3, H01, p1, p8, p7]⟩)))
                    · rcases E9 with ⟨p9, q9⟩ | ⟨p9, q9⟩
                      · exact Or.inr (Or.inr (Or.inl ⟨by linarith only [u0, hu2, gw3, hu4, H32, p1, p4, p9], by linarith only [u0, hu2, gw3, hu4, H42, p0, p2, p9], by linarith only [u0, hu0, hu2, gm3, H02, p1, p8, p9], by linarith only [u0, gm1, hu3, hu4, H33, p4, p5, p9]⟩))
                      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith only [u0, hu1, hu2, gw3, H42, p0, p2, p9], by linarith only [u0, hu0, hu2, gw4, H02, p1, q2, p3, p8], by linarith only [u0, hu1, gm2, hu4, H14, p4, p5, p6], by linarith only [u0, hu0, hu2, gm3, H02, p1, p8, p9]⟩)))
                  · exact Or.inr (Or.inr (Or.inl ⟨by linarith only [u0, hu0, hu2, gw4, H02, p1, p3, p8], by linarith only [u0, hu0, hu2, gm2, hu3, gw3, hu4, gw4, H04, H42, p0, p1, p3, p5, p6], by linarith only [u0, hu0, hu2, hu3, hw4, H02, p1, p3, p8, q6], by linarith only [u0, hu1, hu2, hw2, hu4, H11, p2, p4, p8]⟩))
              · exact absurd u0 (not_lt.2 (by linarith only [hu1, hu2, hu3, hu4, hw4, gw4, H23, H33, p0, p1, p3, p4, p5]))
            · rcases E7 with ⟨p7, q7⟩ | ⟨p7, q7⟩
              · exact absurd u0 (not_lt.2 (by linarith only [hu0, hu1, hw1, gw1, hu2, hu3, H10, H30, p1, p2, p4, p7]))
              · rcases E9 with ⟨p9, q9⟩ | ⟨p9, q9⟩
                · rcases E5 with ⟨p5, q5⟩ | ⟨p5, q5⟩
                  · rcases E6 with ⟨p6, q6⟩ | ⟨p6, q6⟩
                    · exact Or.inr (Or.inr (Or.inl ⟨by linarith only [u0, hu0, hu1, hu2, gm2, gw3, hu4, gw4, H02, H44, p0, p1, p3, p5, p6], by linarith only [u0, hu2, gw3, hu4, H42, p0, p2, p9], by linarith only [u0, hu0, hu1, gm2, H10, p4, p7, p6], by linarith only [u0, hu1, gm2, hu4, H40, p0, p7, p6]⟩))
                    · rcases E8 with ⟨p8, q8⟩ | ⟨p8, q8⟩
                      · exact Or.inr (Or.inl ⟨by linarith only [u0, hu0, hu2, hu3, hm3, gw3, hu4, H02, H44, p0, p1, q1, p2, p9, p5, p6], by linarith only [u0, hu2, hu3, gw4, H02, p1, p3, p8], by linarith only [u0, gm0, hu2, hu4, H42, p2, p9, p8], by linarith only [u0, hu0, gm1, hu3, H04, p3, p5, p6]⟩)
                      · exact Or.inr (Or.inr (Or.inl ⟨by linarith only [u0, hu0, hu2, gw4, H02, p1, p3, p8], by linarith only [u0, hu0, hu2, gw4, H12, p2, p4, p8], by linarith only [u0, hu0, hu1, hu2, hw2, gm3, H01, H42, p0, p1, p2, q4, p9, p8], by linarith only [u0, hu1, gm2, hu4, H41, p0, p7, p8]⟩))
                  · exact Or.inr (Or.inl ⟨by linarith only [u0, hu1, gw3, hu4, H41, p0, p2, p7], by linarith only [u0, hu2, hu3, gw4, H03, p1, p3, p5], by linarith only [u0, gm0, hu2, hu4, H43, p2, p9, p5], by linarith only [u0, hu2, hu3, gm4, H33, p1, p9, p5]⟩)
                · exact absurd u0 (not_lt.2 (by linarith only [hu0, hw0, hu1, hu2, hu3, gw3, H12, H23, p0, p2, p3, p4, p9]))
          · rcases E4 with ⟨p4, q4⟩ | ⟨p4, q4⟩
            · rcases E5 with ⟨p5, q5⟩ | ⟨p5, q5⟩
              · rcases E9 with ⟨p9, q9⟩ | ⟨p9, q9⟩
                · exact absurd u0 (not_lt.2 (by linarith only [hu0, gm1, hu2, hu3, gw3, hu4, H03, H32, p1, p3, p4, p5, p9]))
                · rcases E6 with ⟨p6, q6⟩ | ⟨p6, q6⟩
                  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith only [u0, hu1, hu2, gw3, H12, p2, p4, p9], by linarith only [u0, gw0, hu1, hu4, H24, p0, p3, p6], by linarith only [u0, hu1, hu2, hw2, gm2, hu4, H10, H24, p0, p3, p4, p5, p6], by linarith only [u0, hu0, gm1, hu4, H04, p3, p5, p6]⟩)))
                  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith only [u0, hu2, hu3, gw3, H32, p1, p4, p9, q6], by linarith only [u0, gw0, hu3, hu4, H34, p1, p4, p6], by linarith only [u0, gm1, hu3, hu4, H34, p4, p5, p6], by linarith only [u0, hu0, gm1, hu2, hu3, gw3, hu4, gm4, H04, H32, p1, p3, p5, p9, p6]⟩)))
              · exact absurd u0 (not_lt.2 (by linarith only [hu1, gw1, hu2, hu3, hu4, hw4, H13, H34, p1, p2, p4, p5]))
            · rcases E6 with ⟨p6, q6⟩ | ⟨p6, q6⟩
              · exact absurd u0 (not_lt.2 (by linarith only [hu0, hu1, hu2, hw2, gw3, hu4, gw4, H02, H10, H40, p0, p1, p2, p3, p4, p6]))
              · exact Or.inr (Or.inl ⟨by linarith only [u0, hu0, gw2, hu3, H30, p1, p4, p6], by linarith only [u0, hu0, hw0, hu2, hu3, gw3, hu4, gw4, H02, H34, p1, p3, p4, p6], by linarith only [u0, hu0, hu2, hw2, hu4, H00, p1, p3, p6], by linarith only [u0, hu0, hu2, hw2, hu3, H30, p1, p4, p6]⟩)
        · rcases E5 with ⟨p5, q5⟩ | ⟨p5, q5⟩
          · rcases E8 with ⟨p8, q8⟩ | ⟨p8, q8⟩
            · exact absurd u0 (not_lt.2 (by linarith only [hu1, gw1, hu2, hw2, hu3, hu4, H41, H44, p0, q1, p2, p5, p8, q8]))
            · rcases E3 with ⟨p3, q3⟩ | ⟨p3, q3⟩
              · rcases E4 with ⟨p4, q4⟩ | ⟨p4, q4⟩
                · rcases E6 with ⟨p6, q6⟩ | ⟨p6, q6⟩
                  · rcases E7 with ⟨p7, q7⟩ | ⟨p7, q7⟩
                    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith only [u0, hu0, gw0, hu1, hu2, hu3, gm3, gw4, H03, H10, p1, p2, p4, p6, p7], by linarith only [u0, hu0, hu3, gw4, H03, p1, p5, p3], by linarith only [u0, hu1, hu2, gm3, H20, p0, p6, p7], by linarith only [u0, hu0, hu2, gm3, H01, p1, p8, p7]⟩)))
                    · rcases E9 with ⟨p9, q9⟩ | ⟨p9, q9⟩
                      · exact Or.inr (Or.inr (Or.inl ⟨by linarith only [u0, hu2, gw3, hu4, H42, p0, q1, p2, p9], by linarith only [u0, gw0, hu3, hu4, H43, p0, p2, p9], by linarith only [u0, hu0, gm1, hu3, H03, p5, p3, p9], by linarith only [u0, gm0, hu3, hu4, H43, p2, p5, p9]⟩))
                      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith only [u0, gw0, hu1, hu3, H43, p0, p2, p9], by linarith only [u0, gw0, hu1, hu3, H23, p0, p3, p9], by linarith only [u0, hu1, gm2, hu3, H43, p0, p5, q3, p9], by linarith only [u0, hu0, gm1, hu3, H03, p5, p3, p9]⟩)))
                  · exact Or.inr (Or.inr (Or.inl ⟨by linarith only [u0, gw0, hu3, hu4, H34, p1, q2, p4, p6], by linarith only [u0, gw0, hu3, hu4, H14, p2, p4, p6], by linarith only [u0, hu0, gm1, hu3, H04, p5, p3, p6], by linarith only [u0, hu1, gm1, hu3, hu4, hw4, H03, H44, p0, p2, p5, p3, q4, p6]⟩))
                · exact Or.inr (Or.inr (Or.inl ⟨by linarith only [u0, hu0, hu1, gw2, hu3, gw4, H01, H43, p0, p1, p2, q2, p5, p8, p3, q4], by linarith only [u0, hu0, hu3, gw4, H13, p2, p5, p4], by linarith only [u0, hu0, hu1, hu3, hw4, H13, p2, p5, p4], by linarith only [u0, hu1, hw1, hu3, hu4, H44, p0, p2, p5]⟩))
              · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith only [u0, hu0, gw1, hu4, H04, p1, q2, p5, p3, q3], by linarith only [u0, hu0, gw1, hu4, H04, p1, p5, p3], by linarith only [u0, hu1, hu2, hu4, hw4, H22, p0, p8, p3], by linarith only [u0, hu0, hu2, hw2, hu4, H01, p1, p8, p3]⟩)))
          · exact absurd u0 (not_lt.2 (by linarith only [hu1, gw1, hu2, hu3, gm3, hu4, hw4, gw4, H23, H43, H44, p0, q1, p2, p5]))

theorem maxAux (a b : ℝ) : (max a b ≤ a ∧ b ≤ a) ∨ (max a b ≤ b ∧ a ≤ b) := by
  rcases le_total a b with h | h
  · exact Or.inr ⟨max_le h le_rfl, h⟩
  · exact Or.inl ⟨max_le le_rfl h, h⟩

theorem maxAux2 (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : max a b ≤ a + b :=
  max_le (by linarith) (by linarith)

theorem caseLemma (r b : Fin 5 → ℝ) (u : ℝ) (u0 : 0 < u) (hr : ∀ i, 0 ≤ r i) (hb : ∀ i, 0 ≤ b i)
    (hu : ∀ i, r i + b i ≤ u)
    (h : ∀ k l : Fin 5, (4 - 1/1000) * u ≤
      (r k + max (r (k+1)) (r (k+2)) + max (r (k+3)) (r (k+4))) +
      (b l + max (b (l+2)) (b (l+4)) + max (b (l+1)) (b (l+3)))) :
    ∃ i : Fin 5, (1 - 1/50) * u ≤ r (i+1) ∧ (1 - 1/50) * u ≤ r (i+4) ∧
      (1 - 1/50) * u ≤ b (i+2) ∧ (1 - 1/50) * u ≤ b (i+3) := by
  have hru : ∀ i, r i ≤ u := fun i => by linarith [hu i, hb i]
  have hbu : ∀ i, b i ≤ u := fun i => by linarith [hu i, hr i]
  have key := caseAux (r 0) (r 1) (r 2) (r 3) (r 4) (b 0) (b 1) (b 2) (b 3) (b 4)
    (max (r 0) (r 1)) (max (r 1) (r 2)) (max (r 2) (r 3)) (max (r 3) (r 4)) (max (r 4) (r 0))
    (max (b 0) (b 2)) (max (b 1) (b 3)) (max (b 2) (b 4)) (max (b 3) (b 0)) (max (b 4) (b 1)) u
    u0
    (hu _)
    (maxAux2 _ _ (hr _) (hr _))
    (maxAux2 _ _ (hb _) (hb _))
    (max_le (hru _) (hru _))
    (max_le (hbu _) (hbu _))
    (hu _)
    (maxAux2 _ _ (hr _) (hr _))
    (maxAux2 _ _ (hb _) (hb _))
    (max_le (hru _) (hru _))
    (max_le (hbu _) (hbu _))
    (hu _)
    (maxAux2 _ _ (hr _) (hr _))
    (maxAux2 _ _ (hb _) (hb _))
    (max_le (hru _) (hru _))
    (max_le (hbu _) (hbu _))
    (hu _)
    (maxAux2 _ _ (hr _) (hr _))
    (maxAux2 _ _ (hb _) (hb _))
    (max_le (hru _) (hru _))
    (max_le (hbu _) (hbu _))
    (hu _)
    (maxAux2 _ _ (hr _) (hr _))
    (maxAux2 _ _ (hb _) (hb _))
    (max_le (hru _) (hru _))
    (max_le (hbu _) (hbu _))
    (hr _)
    (hr _)
    (hr _)
    (hr _)
    (hr _)
    (hb _)
    (hb _)
    (hb _)
    (hb _)
    (hb _)
    (le_max_of_le_left (hr _))
    (le_max_of_le_left (hr _))
    (le_max_of_le_left (hr _))
    (le_max_of_le_left (hr _))
    (le_max_of_le_left (hr _))
    (le_max_of_le_left (hb _))
    (le_max_of_le_left (hb _))
    (le_max_of_le_left (hb _))
    (le_max_of_le_left (hb _))
    (le_max_of_le_left (hb _))
    (h 0 0)
    (h 0 1)
    (h 0 2)
    (h 0 3)
    (h 0 4)
    (h 1 0)
    (h 1 1)
    (h 1 2)
    (h 1 3)
    (h 1 4)
    (h 2 0)
    (h 2 1)
    (h 2 2)
    (h 2 3)
    (h 2 4)
    (h 3 0)
    (h 3 1)
    (h 3 2)
    (h 3 3)
    (h 3 4)
    (h 4 0)
    (h 4 1)
    (h 4 2)
    (h 4 3)
    (h 4 4)
    (maxAux _ _)
    (maxAux _ _)
    (maxAux _ _)
    (maxAux _ _)
    (maxAux _ _)
    (maxAux _ _)
    (maxAux _ _)
    (maxAux _ _)
    (maxAux _ _)
    (maxAux _ _)
  rcases key with h | h | h | h | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩
  · exact ⟨3, h⟩
  · exact ⟨4, h⟩

def HH {n : ℕ} (χ : ThreeColoring n) (l : Fin n → Fin 3) (x y : Fin n) : Prop :=
  x ≠ y ∧ χ s(x, y) ≠ l x ∧ χ s(x, y) ≠ l y

structure GG {n : ℕ} (χ : ThreeColoring n) (l : Fin n → Fin 3) (M : Fin n → Fin n → Prop) : Prop where
  symm : ∀ x y, M x y → M y x
  sub : ∀ x y, M x y → HH χ l x y
  tri : ∀ x y z, M x y → M x z → y ≠ z → χ s(x, y) = χ s(x, z) → χ s(y, z) ≠ χ s(x, z)

theorem third3 : ∀ a b c d : Fin 3, a ≠ b → c ≠ a → c ≠ b → d ≠ a → d ≠ b → c = d := by decide

theorem fact1 {n : ℕ} {χ : ThreeColoring n} {l : Fin n → Fin 3} {M : Fin n → Fin n → Prop}
    (g : GG χ l M) {v x y z : Fin n} {c : Fin 3} (h1 : M v x) (h2 : M v y) (h3 : M v z)
    (c1 : χ s(v, x) = c) (c2 : χ s(v, y) = c) (c3 : χ s(v, z) = c)
    (hxy : M x y) (hxz : M x z) (hne : y ≠ z) : ¬ HH χ l y z := by
  intro hH
  have a1 := g.tri v x y h1 h2 (g.sub _ _ hxy).1 (c1.trans c2.symm)
  have a2 := g.tri v x z h1 h3 (g.sub _ _ hxz).1 (c1.trans c3.symm)
  have a3 := g.tri v y z h2 h3 hne (c2.trans c3.symm)
  have b1 := (g.sub _ _ h2).2.2
  have b2 := (g.sub _ _ h3).2.2
  rw [c2] at a1 b1
  rw [c3] at a2 a3 b2
  have e1 := third3 _ _ _ _ b1 a1 (g.sub _ _ hxy).2.2 a3 hH.2.1
  have e2 := third3 _ _ _ _ b2 a2 (g.sub _ _ hxz).2.2 a3 hH.2.2
  exact g.tri x y z hxy hxz hne (e1.trans e2.symm) e2.symm

theorem fact2 {n : ℕ} {χ : ThreeColoring n} {l : Fin n → Fin 3} {M : Fin n → Fin n → Prop}
    (g : GG χ l M) {v x x' y : Fin n} {c d : Fin 3} (hcd : c ≠ d) (h1 : M v x) (h2 : M v x')
    (c1 : χ s(v, x) = c) (c2 : χ s(v, x') = c)
    (hxy : M y x) (hxz : M y x') (d1 : χ s(y, x) = d) (d2 : χ s(y, x') = d) (hne : x ≠ x') :
    ¬ HH χ l x x' := by
  intro hH
  have a3 := g.tri v x x' h1 h2 hne (c1.trans c2.symm)
  have b1 := (g.sub _ _ h1).2.2
  have b2 := (g.sub _ _ hxy).2.2
  rw [c1] at b1
  rw [c2] at a3
  have e1 := third3 _ _ _ _ b1 a3 hH.2.1 (by rw [d1]; exact hcd.symm) b2
  exact g.tri y x x' hxy hxz hne (d1.trans d2.symm) (e1.trans (d1.trans d2.symm))

theorem fact3 {n : ℕ} {χ : ThreeColoring n} {l : Fin n → Fin 3} {M : Fin n → Fin n → Prop}
    (g : GG χ l M) {v x y y' : Fin n} {d : Fin 3} (h1 : M v y) (h2 : M v y')
    (c1 : χ s(v, y) = d) (c2 : χ s(v, y') = d)
    (hxy : M x y) (hxz : M x y') (d1 : χ s(x, y) ≠ d) (d2 : χ s(x, y') ≠ d) (hne : y ≠ y') :
    ¬ HH χ l y y' := by
  intro hH
  have a3 := g.tri v y y' h1 h2 hne (c1.trans c2.symm)
  have b1 := (g.sub _ _ h1).2.2
  have b2 := (g.sub _ _ h2).2.2
  rw [c1] at b1
  rw [c2] at a3 b2
  have e1 := third3 _ _ _ _ b1 d1 (g.sub _ _ hxy).2.2 a3 hH.2.1
  have e2 := third3 _ _ _ _ b2 d2 (g.sub _ _ hxz).2.2 a3 hH.2.2
  exact g.tri x y y' hxy hxz hne (e1.trans e2.symm) e2.symm

open Classical in
noncomputable def dM {n : ℕ} (M : Fin n → Fin n → Prop) (W : Finset (Fin n)) (x : Fin n) : ℕ :=
  (W.filter fun y => M x y).card

open Classical in
noncomputable def eN {n : ℕ} (χ : ThreeColoring n) (l : Fin n → Fin 3) (W : Finset (Fin n))
    (x : Fin n) : ℕ := (W.filter fun y => ¬ HH χ l x y).card

theorem indep_le {n : ℕ} {χ : ThreeColoring n} {l : Fin n → Fin 3} {W S : Finset (Fin n)}
    (hS : S ⊆ W) (h : ∀ y ∈ S, ∀ z ∈ S, y ≠ z → ¬ HH χ l y z) {y : Fin n} (hy : y ∈ S) :
    S.card ≤ eN χ l W y := by
  classical
  apply Finset.card_le_card
  intro z hz
  rw [Finset.mem_filter]
  refine ⟨hS hz, ?_⟩
  by_cases hyz : y = z
  · intro hH; exact hH.1 hyz
  · exact h y hy z hz hyz

theorem sumDeg {n : ℕ} (R : Fin n → Fin n → Prop) (hR : ∀ x y, R x y → R y x) (A : Finset (Fin n))
    (e : Fin n → ℕ) (h : ∀ x ∈ A, ∀ y ∈ A, R x y → dM R A x ≤ e y) :
    ∑ x ∈ A, (dM R A x : ℝ) ≤ ∑ x ∈ A, (e x : ℝ) := by
  classical
  have hcard : ∀ y, ∀ c : ℝ, ∑ x ∈ A, (if R y x then c else 0) = dM R A y * c := by
    intro y c
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    simp only [dM]
  have hpos : ∀ x ∈ A, ∀ y ∈ A, R x y → 0 < (dM R A x : ℝ) := by
    intro x _ y hy hxy
    have : 0 < dM R A x := Finset.card_pos.2 ⟨y, by simp [hy, hxy]⟩
    exact_mod_cast this
  have h1 : ∑ y ∈ A, ∑ x ∈ A, (if R y x then (dM R A x : ℝ) / dM R A y else 0) ≤
      ∑ y ∈ A, (e y : ℝ) := by
    apply Finset.sum_le_sum
    intro y hy
    calc ∑ x ∈ A, (if R y x then (dM R A x : ℝ) / dM R A y else 0)
        ≤ ∑ x ∈ A, (if R y x then (e y : ℝ) / dM R A y else 0) := by
          apply Finset.sum_le_sum
          intro x hx
          split_ifs with hyx
          · have := h x hx y hy (hR _ _ hyx)
            have h' : (dM R A x : ℝ) ≤ e y := by exact_mod_cast this
            exact div_le_div_of_nonneg_right h' (Nat.cast_nonneg _)
          · exact le_rfl
      _ = dM R A y * ((e y : ℝ) / dM R A y) := hcard _ _
      _ ≤ e y := by
          by_cases h0 : (dM R A y : ℝ) = 0
          · rw [h0]; simp
          · rw [mul_div_cancel₀ _ h0]
  have h2 : ∑ y ∈ A, ∑ x ∈ A, (if R y x then (dM R A x : ℝ) / dM R A y else 0) =
      ∑ y ∈ A, ∑ x ∈ A, (if R y x then (dM R A y : ℝ) / dM R A x else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    by_cases hh : R x y
    · rw [if_pos hh, if_pos (hR _ _ hh)]
    · rw [if_neg hh, if_neg (fun h => hh (hR _ _ h))]
  have h3 : ∑ y ∈ A, ∑ x ∈ A, (if R y x then (2:ℝ) else 0) ≤
      ∑ y ∈ A, ∑ x ∈ A, ((if R y x then (dM R A x : ℝ) / dM R A y else 0) +
        (if R y x then (dM R A y : ℝ) / dM R A x else 0)) := by
    refine Finset.sum_le_sum fun y hy => Finset.sum_le_sum fun x hx => ?_
    split_ifs with hyx
    · have p1 := hpos y hy x hx hyx
      have p2 := hpos x hx y hy (hR _ _ hyx)
      rw [div_add_div _ _ p1.ne' p2.ne', le_div_iff₀ (mul_pos p1 p2)]
      nlinarith [sq_nonneg ((dM R A x : ℝ) - dM R A y)]
    · simp
  simp only [Finset.sum_add_distrib] at h3
  simp only [hcard] at h3
  rw [← Finset.sum_mul] at h3
  linarith



theorem swapSum {n : ℕ} (R : Fin n → Fin n → Prop) (hR : ∀ x y, R x y → R y x)
    (A B : Finset (Fin n)) : ∑ x ∈ A, dM R B x = ∑ y ∈ B, dM R A y := by
  classical
  have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := A) (t := B) R
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at this
  simp only [dM]
  refine this.trans (Finset.sum_congr rfl fun y _ => ?_)
  congr 1
  apply Finset.filter_congr
  intro x _
  exact ⟨hR _ _, hR _ _⟩

theorem between {n : ℕ} {χ : ThreeColoring n} {l : Fin n → Fin 3} {M : Fin n → Fin n → Prop}
    (g : GG χ l M) {W A B : Finset (Fin n)} (hAW : A ⊆ W) (hBW : B ⊆ W) {v : Fin n} {c d : Fin 3}
    (hcd : c ≠ d) (hA : ∀ x ∈ A, M v x ∧ χ s(v, x) = c) (hB : ∀ x ∈ B, M v x ∧ χ s(v, x) = d)
    {mA mB : ℕ} (hmA : ∀ x ∈ A, eN χ l W x ≤ mA) (hmB : ∀ x ∈ B, eN χ l W x ≤ mB) :
    ∑ x ∈ A, dM M B x ≤ B.card * mA + A.card * mB := by
  classical
  have h1 : ∀ x ∈ A, dM M B x ≤ dM (fun x y => M x y ∧ χ s(x, y) = d) B x + mB := by
    intro x hx
    have e : dM M B x = dM (fun x y => M x y ∧ χ s(x, y) = d) B x +
        dM (fun x y => M x y ∧ ¬ χ s(x, y) = d) B x := by
      simp only [dM]
      rw [← Finset.card_filter_add_card_filter_not (s := B.filter fun y => M x y)
        (fun y => χ s(x, y) = d), Finset.filter_filter, Finset.filter_filter]
    rw [e]
    apply Nat.add_le_add_left
    simp only [dM]
    rcases Finset.eq_empty_or_nonempty (B.filter fun y => M x y ∧ ¬ χ s(x, y) = d) with h0 | ⟨y, hy⟩
    · rw [h0]; simp
    · refine (indep_le (χ := χ) (l := l) (W := W) ((Finset.filter_subset _ _).trans hBW) ?_ hy).trans
        (hmB y (Finset.mem_filter.1 hy).1)
      intro y hy z hz hyz
      rw [Finset.mem_filter] at hy hz
      exact fact3 g (hB y hy.1).1 (hB z hz.1).1 (hB y hy.1).2 (hB z hz.1).2 hy.2.1 hz.2.1
        hy.2.2 hz.2.2 hyz
  have h2 : ∑ x ∈ A, dM (fun x y => M x y ∧ χ s(x, y) = d) B x ≤ B.card * mA := by
    rw [swapSum]
    · rw [← smul_eq_mul]
      apply Finset.sum_le_card_nsmul
      intro y hy
      simp only [dM]
      rcases Finset.eq_empty_or_nonempty (A.filter fun x => M y x ∧ χ s(y, x) = d) with h0 | ⟨x, hx⟩
      · rw [h0]; simp
      · refine (indep_le (χ := χ) (l := l) (W := W) ((Finset.filter_subset _ _).trans hAW) ?_
          hx).trans (hmA x (Finset.mem_filter.1 hx).1)
        intro x hx z hz hyz
        rw [Finset.mem_filter] at hx hz
        exact fact2 g hcd (hA x hx.1).1 (hA z hz.1).1 (hA x hx.1).2 (hA z hz.1).2 hx.2.1 hz.2.1
          hx.2.2 hz.2.2 hyz
    · intro x y h
      exact ⟨g.symm _ _ h.1, by rw [Sym2.eq_swap]; exact h.2⟩
  calc ∑ x ∈ A, dM M B x ≤ ∑ x ∈ A, (dM (fun x y => M x y ∧ χ s(x, y) = d) B x + mB) :=
        Finset.sum_le_sum h1
    _ ≤ _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
        exact Nat.add_le_add_right h2 _

/-- within one colour class -/
theorem withinA {n : ℕ} {χ : ThreeColoring n} {l : Fin n → Fin 3} {M : Fin n → Fin n → Prop}
    (g : GG χ l M) {W A : Finset (Fin n)} (hAW : A ⊆ W) {v : Fin n} {c : Fin 3}
    (hA : ∀ x ∈ A, M v x ∧ χ s(v, x) = c) : ∀ x ∈ A, ∀ y ∈ A, M x y → dM M A x ≤ eN χ l W y := by
  classical
  intro x hx y hy hxy
  unfold dM
  refine indep_le ((Finset.filter_subset _ _).trans hAW) ?_ (Finset.mem_filter.2 ⟨hy, hxy⟩)
  intro y hy z hz hyz
  rw [Finset.mem_filter] at hy hz
  exact fact1 g (hA x hx).1 (hA y hy.1).1 (hA z hz.1).1 (hA x hx).2 (hA y hy.1).2 (hA z hz.1).2
    hy.2 hz.2 hyz

theorem dM_split2 {n : ℕ} (M : Fin n → Fin n → Prop) {W A B : Finset (Fin n)} (hAW : A ⊆ W)
    (hBW : B ⊆ W) (hAB : Disjoint A B) (x : Fin n) :
    dM M W x + (A.card + B.card) ≤ W.card + dM M A x + dM M B x := by
  classical
  unfold dM
  have h1 : W.filter (fun y => M x y) ⊆ (W \ (A ∪ B)) ∪ (A.filter (fun y => M x y) ∪
      B.filter (fun y => M x y)) := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff] at hy ⊢
    tauto
  have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  have h3 := Finset.card_union_le (A.filter (fun y => M x y)) (B.filter (fun y => M x y))
  have h4 := Finset.card_sdiff_add_card_eq_card (Finset.union_subset hAW hBW)
  rw [Finset.card_union_of_disjoint hAB] at h4
  omega

theorem dM_split1 {n : ℕ} (M : Fin n → Fin n → Prop) {W A : Finset (Fin n)} (hAW : A ⊆ W)
    (x : Fin n) : dM M W x + A.card ≤ W.card + dM M A x := by
  have := dM_split2 M hAW (Finset.empty_subset W) (Finset.disjoint_empty_right A) x
  simpa [dM] using this

theorem dM_add_eN {n : ℕ} {χ : ThreeColoring n} {l : Fin n → Fin 3} {M : Fin n → Fin n → Prop}
    (g : GG χ l M) (W : Finset (Fin n)) (x : Fin n) : dM M W x + eN χ l W x ≤ W.card := by
  classical
  unfold dM eN
  rw [← Finset.card_union_of_disjoint]
  · exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))
  · rw [Finset.disjoint_left]
    intro y hy hy'
    exact (Finset.mem_filter.1 hy').2 (g.sub _ _ (Finset.mem_filter.1 hy).2)

theorem basicA {n : ℕ} {χ : ThreeColoring n} {l : Fin n → Fin 3} {M : Fin n → Fin n → Prop}
    (g : GG χ l M) {W A : Finset (Fin n)} (hAW : A ⊆ W) {v : Fin n} {c : Fin 3}
    (hA : ∀ x ∈ A, M v x ∧ χ s(v, x) = c) (t : ℝ)
    (hd : ∀ x ∈ W, t + eN χ l W x ≤ dM M W x) :
    (A.card : ℝ) * t ≤ A.card * (W.card - A.card) := by
  have h1 := sumDeg M g.symm A (eN χ l W) (withinA g hAW hA)
  have h2 : ∑ x ∈ A, (t + eN χ l W x) ≤ ∑ x ∈ A, ((W.card : ℝ) - A.card + dM M A x) := by
    apply Finset.sum_le_sum
    intro x hx
    have a1 := hd x (hAW hx)
    have a2 : (dM M W x : ℝ) + A.card ≤ W.card + dM M A x := by exact_mod_cast dM_split1 M hAW x
    linarith
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul] at h2
  linarith

theorem basicS {n : ℕ} {χ : ThreeColoring n} {l : Fin n → Fin 3} {M : Fin n → Fin n → Prop}
    (g : GG χ l M) {W A B : Finset (Fin n)} (hAW : A ⊆ W) (hBW : B ⊆ W) (hAB : Disjoint A B)
    {v : Fin n} {c d : Fin 3}
    (hcd : c ≠ d) (hA : ∀ x ∈ A, M v x ∧ χ s(v, x) = c) (hB : ∀ x ∈ B, M v x ∧ χ s(v, x) = d)
    {mA mB : ℕ} (hmA : ∀ x ∈ A, eN χ l W x ≤ mA) (hmB : ∀ x ∈ B, eN χ l W x ≤ mB) (t : ℝ)
    (hd : ∀ x ∈ W, t + eN χ l W x ≤ dM M W x) :
    ((A.card : ℝ) + B.card) * (t + (A.card + B.card) - W.card) ≤
      2 * (B.card * mA + A.card * mB) := by
  have h1 := sumDeg M g.symm A (eN χ l W) (withinA g hAW hA)
  have h1' := sumDeg M g.symm B (eN χ l W) (withinA g hBW hB)
  have hb : (∑ x ∈ A, (dM M B x : ℝ)) ≤ B.card * mA + A.card * mB := by
    exact_mod_cast between g hAW hBW hcd hA hB hmA hmB
  have hb' : (∑ x ∈ B, (dM M A x : ℝ)) ≤ B.card * mA + A.card * mB := by
    have : (∑ x ∈ B, (dM M A x : ℝ)) = ∑ x ∈ A, (dM M B x : ℝ) := by
      exact_mod_cast swapSum M g.symm B A
    rw [this]; exact hb
  have key : ∀ S ⊆ W, ∑ x ∈ S, (t + eN χ l W x) ≤
      ∑ x ∈ S, (((W.card : ℝ) - A.card - B.card + dM M A x) + dM M B x) := by
    intro S hS
    apply Finset.sum_le_sum
    intro x hx
    have a1 := hd x (hS hx)
    have a2 : (dM M W x : ℝ) + (A.card + B.card) ≤ W.card + dM M A x + dM M B x := by
      exact_mod_cast dM_split2 M hAW hBW hAB x
    linarith
  have k1 := key A hAW
  have k2 := key B hBW
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at k1 k2
  nlinarith

theorem two_cols : ∀ a : Fin 3, ∃ c d : Fin 3, c ≠ d ∧ a ≠ c ∧ a ≠ d := by decide

theorem setup {n : ℕ} {χ : ThreeColoring n} {l : Fin n → Fin 3} {M : Fin n → Fin n → Prop}
    (g : GG χ l M) (W : Finset (Fin n)) (hW : W.Nonempty) :
    ∃ v ∈ W, (∀ x ∈ W, eN χ l W x ≤ eN χ l W v) ∧ ∃ c d : Fin 3, c ≠ d ∧
      ∃ A ⊆ W, ∃ B ⊆ W, Disjoint A B ∧ (∀ x ∈ A, M v x ∧ χ s(v, x) = c) ∧
        (∀ x ∈ B, M v x ∧ χ s(v, x) = d) ∧ A.card + B.card = dM M W v := by
  classical
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image W (eN χ l W) hW
  obtain ⟨c, d, hcd, hc, hd⟩ := two_cols (l v)
  refine ⟨v, hv, hmax, c, d, hcd, W.filter (fun x => M v x ∧ χ s(v, x) = c),
    Finset.filter_subset _ _, W.filter (fun x => M v x ∧ χ s(v, x) = d),
    Finset.filter_subset _ _, ?_, fun x hx => (Finset.mem_filter.1 hx).2,
    fun x hx => (Finset.mem_filter.1 hx).2, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx hy
    exact hcd ((Finset.mem_filter.1 hx).2.2.symm.trans (Finset.mem_filter.1 hy).2.2)
  · unfold dM
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (h | h)
        exacts [⟨h.1, h.2.1⟩, ⟨h.1, h.2.1⟩]
      · rintro ⟨h, h'⟩
        by_cases h1 : χ s(v, x) = c
        · exact Or.inl ⟨h, h', h1⟩
        · refine Or.inr ⟨h, h', ?_⟩
          exact third3 _ _ _ _ hc (g.sub _ _ h').2.1 h1 hd.symm hcd.symm
    · rw [Finset.disjoint_left]
      intro x hx hy
      exact hcd ((Finset.mem_filter.1 hx).2.2.symm.trans (Finset.mem_filter.1 hy).2.2)

/-- minimum degree cannot exceed 8/5 -/
theorem upperDeg {n : ℕ} {χ : ThreeColoring n} {l : Fin n → Fin 3} {M : Fin n → Fin n → Prop}
    (g : GG χ l M) (W : Finset (Fin n)) (hW : W.Nonempty) :
    ∃ x ∈ W, (dM M W x : ℝ) - eN χ l W x ≤ 3/5 * W.card := by
  by_contra hcon
  push Not at hcon
  obtain ⟨v, hv, hmax, c, d, hcd, A, hA, B, hB, hAB, hA', hB', hs⟩ := setup g W hW
  have h1 := basicS g hA hB hAB hcd hA' hB' (fun x hx => hmax x (hA hx)) (fun x hx => hmax x (hB hx))
    (3/5 * W.card) (fun x hx => by linarith [hcon x hx])
  have h2 := hcon v hv
  have h3 : (dM M W v : ℝ) + eN χ l W v ≤ W.card := by exact_mod_cast dM_add_eN g W v
  have h4 : (A.card : ℝ) + B.card = dM M W v := by exact_mod_cast hs
  have hp : 0 < (W.card : ℝ) := by exact_mod_cast Finset.card_pos.2 hW
  have he : 0 ≤ (eN χ l W v : ℝ) := Nat.cast_nonneg _
  have h5 : ((A.card : ℝ) + B.card) * (3/5 * W.card + (A.card + B.card) - W.card) ≤
      (A.card + B.card) * (2 * eN χ l W v) := by nlinarith
  rw [h4] at h5
  have h6 := le_of_mul_le_mul_left h5 (by linarith)
  linarith

def tau (r b : Fin 3) (i j : Fin 5) : Fin 3 := if j = i + 1 ∨ i = j + 1 then r else b

def KH (x y p q s t : Fin 3) : Prop :=
  ¬ ((p = s ∧ x = s) ∨ (q = t ∧ x = t) ∨ (p = q ∧ y = q) ∨ (s = t ∧ y = t))

instance instKH (x y p q s t : Fin 3) : Decidable (KH x y p q s t) := by
  unfold KH; infer_instance

def KK (c d x y p q s t : Fin 3) : Prop :=
  x = d ∧ y = c ∧ ((p = c ∧ q = d ∧ s = d ∧ t = c) ∨ (p = d ∧ q = c ∧ s = c ∧ t = d))

instance instKK (c d x y p q s t : Fin 3) : Decidable (KK c d x y p q s t) := by
  unfold KK; infer_instance

def KJ (c d l2 l3 l4 x y p q s : Fin 3) : Prop :=
    ∀ t : Fin 3, (s ≠ l2 ∧ s ≠ l3) ∧ (t ≠ l2 ∧ t ≠ l4) → KH x y p q s t → KK c d x y p q s t

instance instKJ (c d l2 l3 l4 x y p q s : Fin 3) : Decidable (KJ c d l2 l3 l4 x y p q s) := by
  unfold KJ; infer_instance

def KI (c d l1 l2 l3 l4 x y : Fin 3) : Prop :=
    ∀ p q : Fin 3, (p ≠ l1 ∧ p ≠ l3) ∧ (q ≠ l1 ∧ q ≠ l4) →
    ∀ s : Fin 3, KJ c d l2 l3 l4 x y p q s

instance instKI (c d l1 l2 l3 l4 x y : Fin 3) : Decidable (KI c d l1 l2 l3 l4 x y) := by
  unfold KI; infer_instance

theorem colK5a : ∀ c d : Fin 3, c ≠ d → ∀ l1 l2, l1 ≠ c ∧ l2 ≠ c → ∀ l3 l4, l3 ≠ d ∧ l4 ≠ d →
    ∀ x, x ≠ c ∧ x ≠ l1 ∧ x ≠ l2 → ∀ y, y ≠ d ∧ y ≠ l3 ∧ y ≠ l4 → KI c d l1 l2 l3 l4 x y := by
  decide +kernel

theorem colK5 (c d : Fin 3) (h : c ≠ d) (l1) (h1 : l1 ≠ c) (l2) (h2 : l2 ≠ c) (l3) (h3 : l3 ≠ d)
    (l4) (h4 : l4 ≠ d) (x) (x0 : x ≠ c) (x1 : x ≠ l1) (x2 : x ≠ l2) (y) (y0 : y ≠ d) (y1 : y ≠ l3)
    (y2 : y ≠ l4) (p) (p1 : p ≠ l1) (p2 : p ≠ l3) (q) (q1 : q ≠ l1) (q2 : q ≠ l4)
    (s) (s1 : s ≠ l2) (s2 : s ≠ l3) (t) (t1 : t ≠ l2) (t2 : t ≠ l4)
    (a1 : ¬ (p = s ∧ x = s)) (a2 : ¬ (q = t ∧ x = t)) (a3 : ¬ (p = q ∧ y = q))
    (a4 : ¬ (s = t ∧ y = t)) :
    x = d ∧ y = c ∧ ((p = c ∧ q = d ∧ s = d ∧ t = c) ∨ (p = d ∧ q = c ∧ s = c ∧ t = d)) :=
  colK5a c d h l1 l2 ⟨h1, h2⟩ l3 l4 ⟨h3, h4⟩ x ⟨x0, x1, x2⟩ y ⟨y0, y1, y2⟩ p q ⟨⟨p1, p2⟩, q1, q2⟩
    s t ⟨⟨s1, s2⟩, t1, t2⟩ (by unfold KH; tauto)

theorem mk5 {n : ℕ} {χ : ThreeColoring n} {l : Fin n → Fin 3} {M : Fin n → Fin n → Prop}
    (g : GG χ l M) (P : Fin n → Prop) (r b : Fin 3) (v0 v1 v2 v3 v4 : Fin n)
    (p0 : P v0) (p1 : P v1) (p2 : P v2) (p3 : P v3) (p4 : P v4)
    (h01 : M v0 v1) (h12 : M v1 v2) (h23 : M v2 v3) (h34 : M v3 v4) (h40 : M v4 v0)
    (h02 : M v0 v2) (h13 : M v1 v3) (h24 : M v2 v4) (h30 : M v3 v0) (h41 : M v4 v1)
    (c01 : χ s(v0, v1) = r) (c12 : χ s(v1, v2) = r) (c23 : χ s(v2, v3) = r)
    (c34 : χ s(v3, v4) = r) (c40 : χ s(v4, v0) = r)
    (c02 : χ s(v0, v2) = b) (c13 : χ s(v1, v3) = b) (c24 : χ s(v2, v4) = b)
    (c30 : χ s(v3, v0) = b) (c41 : χ s(v4, v1) = b) :
    ∃ q : Fin 5 → Fin n, (∀ i, P (q i)) ∧ (∀ i j, i ≠ j → M (q i) (q j)) ∧
      ∀ i j, i ≠ j → χ s(q i, q j) = tau r b i j := by
  refine ⟨![v0, v1, v2, v3, v4], ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> assumption
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | assumption
      | (apply g.symm; assumption)
  · have hs : ∀ i j, tau r b i j = tau r b j i := by
      intro i j; unfold tau; simp only [or_comm]
    have key : ∀ i j : Fin 5, (j = i + 1 ∨ j = i + 2) →
        χ s(![v0, v1, v2, v3, v4] i, ![v0, v1, v2, v3, v4] j) = tau r b i j := by
      rintro i j (rfl | rfl)
      · fin_cases i
        exacts [c01, c12, c23, c34, c40]
      · fin_cases i
        exacts [c02, c13, c24, c30, c41]
    have fin : ∀ i j : Fin 5, i ≠ j → (j = i + 1 ∨ j = i + 2) ∨ (i = j + 1 ∨ i = j + 2) := by decide
    intro i j hij
    rcases fin i j hij with h | h
    · exact key i j h
    · rw [Sym2.eq_swap, hs]; exact key j i h

theorem sideGood {n : ℕ} {χ : ThreeColoring n} {l : Fin n → Fin 3} {M : Fin n → Fin n → Prop}
    (g : GG χ l M) {W A B : Finset (Fin n)} (hAW : A ⊆ W) (hBW : B ⊆ W) (hAB : Disjoint A B)
    {v : Fin n} {c : Fin 3} (hA : ∀ x ∈ A, M v x ∧ χ s(v, x) = c) (P E : ℝ) (hP : (W.card : ℝ) = P)
    (hP0 : 0 < P) (hE0 : 0 ≤ E)
    (hd : ∀ x ∈ W, 3/5 * P - E + eN χ l W x ≤ dM M W x)
    (hm : ∀ x ∈ W, (eN χ l W x : ℝ) ≤ 1/5 * P + E / 2)
    (ha : 2/5 * P - 4 * E ≤ A.card) (u : Fin n) (hu : u ∈ A) :
    (eN χ l W u : ℝ) - 5 * E ≤ dM M A u ∧ (∀ y ∈ A, M u y → (dM M A u : ℝ) ≤ eN χ l W y) ∧
      (B.card : ℝ) - dM M B u ≤ 1/5 * P + 6 * E - eN χ l W u := by
  classical
  have h1 : (dM M W u : ℝ) + A.card ≤ W.card + dM M A u := by exact_mod_cast dM_split1 M hAW u
  have h2 : (dM M W u : ℝ) + (A.card + B.card) ≤ W.card + dM M A u + dM M B u := by
    exact_mod_cast dM_split2 M hAW hBW hAB u
  have h3 := hd u (hAW hu)
  have h4 : ∀ y ∈ A, M u y → (dM M A u : ℝ) ≤ eN χ l W y := fun y hy hh => by
    exact_mod_cast withinA g hAW hA u hu y hy hh
  have h5 : (dM M A u : ℝ) ≤ 1/5 * P + E / 2 := by
    by_cases h0 : dM M A u = 0
    · rw [h0]; simp; positivity
    · obtain ⟨y, hy⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h0)
      rw [Finset.mem_filter] at hy
      exact (h4 y hy.1 hy.2).trans (hm y (hAW hy.1))
  refine ⟨by linarith, h4, by linarith⟩

theorem pick2 {n : ℕ} (M : Fin n → Fin n → Prop) (B S : Finset (Fin n)) (hS : S ⊆ B) (u u' : Fin n)
    (h : ((B.card : ℝ) - dM M B u) + (B.card - dM M B u') < S.card) : ∃ w ∈ S, M u w ∧ M u' w := by
  classical
  by_contra hcon
  push Not at hcon
  have h1 : S ⊆ B.filter (fun y => ¬ M u y) ∪ B.filter (fun y => ¬ M u' y) := by
    intro y hy
    have := hcon y hy
    simp only [Finset.mem_union, Finset.mem_filter]
    have := hS hy
    tauto
  have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  have h3 := Finset.card_filter_add_card_filter_not (s := B) (fun y => M u y)
  have h4 := Finset.card_filter_add_card_filter_not (s := B) (fun y => M u' y)
  have h2' : (S.card : ℝ) ≤ (B.filter (fun y => ¬ M u y)).card + (B.filter (fun y => ¬ M u' y)).card := by
    exact_mod_cast h2
  have h3' : (dM M B u : ℝ) + (B.filter (fun y => ¬ M u y)).card = B.card := by
    unfold dM; exact_mod_cast h3
  have h4' : (dM M B u' : ℝ) + (B.filter (fun y => ¬ M u' y)).card = B.card := by
    unfold dM; exact_mod_cast h4
  linarith

theorem stab {n : ℕ} {χ : ThreeColoring n} {l : Fin n → Fin 3} {M : Fin n → Fin n → Prop}
    (g : GG χ l M) (W : Finset (Fin n)) (hW : W.Nonempty) (P E : ℝ) (hP : (W.card : ℝ) = P)
    (hE0 : 0 ≤ E) (hE : E ≤ P / 5000)
    (hd : ∀ x ∈ W, 3/5 * P - E + eN χ l W x ≤ dM M W x) :
    ∃ r b : Fin 3, r ≠ b ∧ ∃ q : Fin 5 → Fin n,
      (∀ i, q i ∈ W ∧ 1/5 * P - 50 * E ≤ eN χ l W (q i)) ∧ (∀ i j, i ≠ j → M (q i) (q j)) ∧
      ∀ i j, i ≠ j → χ s(q i, q j) = tau r b i j := by
  classical
  obtain ⟨v, hv, hmax, c, d, hcd, A, hA, B, hB, hAB, hA', hB', hs⟩ := setup g W hW
  have hp : 0 < P := by rw [← hP]; exact_mod_cast Finset.card_pos.2 hW
  have hd' : ∀ x ∈ W, (3/5 * P - E) + eN χ l W x ≤ dM M W x := hd
  have h1 := basicS g hA hB hAB hcd hA' hB' (fun x hx => hmax x (hA hx)) (fun x hx => hmax x (hB hx))
    _ hd'
  have h2 := hd v hv
  have h3 : (dM M W v : ℝ) + eN χ l W v ≤ P := by
    rw [← hP]; exact_mod_cast dM_add_eN g W v
  have h4 : (A.card : ℝ) + B.card = dM M W v := by exact_mod_cast hs
  have he : 0 ≤ (eN χ l W v : ℝ) := Nat.cast_nonneg _
  have ha0 : 0 ≤ (A.card : ℝ) := Nat.cast_nonneg _
  have hb0 : 0 ≤ (B.card : ℝ) := Nat.cast_nonneg _
  have a1 := basicA g hA hA' _ hd'
  have b1 := basicA g hB hB' _ hd'
  rw [hP] at h1 a1 b1
  have h5 : ((A.card : ℝ) + B.card) * (3/5 * P - E + (A.card + B.card) - P) ≤
      (A.card + B.card) * (2 * eN χ l W v) := by nlinarith
  have hspos : 0 < (A.card : ℝ) + B.card := by linarith
  have h6 := le_of_mul_le_mul_left h5 hspos
  have a2 : (A.card : ℝ) ≤ 2/5 * P + E := by
    rcases ha0.eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · have := le_of_mul_le_mul_left a1 h0; linarith
  have b2 : (B.card : ℝ) ≤ 2/5 * P + E := by
    rcases hb0.eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · have := le_of_mul_le_mul_left b1 h0; linarith
  have a3 : 2/5 * P - 4 * E ≤ A.card := by linarith
  have b3 : 2/5 * P - 4 * E ≤ B.card := by linarith
  have hm : ∀ x ∈ W, (eN χ l W x : ℝ) ≤ 1/5 * P + E / 2 := by
    intro x hx
    have : (eN χ l W x : ℝ) ≤ eN χ l W v := by exact_mod_cast hmax x hx
    linarith
  have hAne : A.Nonempty := by
    rw [← Finset.card_pos]; have : (0:ℝ) < A.card := by linarith
    exact_mod_cast this
  have hBne : B.Nonempty := by
    rw [← Finset.card_pos]; have : (0:ℝ) < B.card := by linarith
    exact_mod_cast this
  obtain ⟨u0, hu0, hu0m⟩ := Finset.exists_max_image A (eN χ l W) hAne
  obtain ⟨w0, hw0, hw0m⟩ := Finset.exists_max_image B (eN χ l W) hBne
  have k1 := basicS g hA hB hAB hcd hA' hB' hu0m hw0m _ hd'
  rw [hP] at k1
  have k2 : ((A.card : ℝ) + B.card) * (2/5 * P - 4 * E) ≤
      2 * (B.card * eN χ l W u0 + A.card * eN χ l W w0) := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hspos.le) k1
    linarith
  have eu : 1/5 * P - 9 * E ≤ eN χ l W u0 := by
    by_contra hcon
    push Not at hcon
    have q1 := mul_lt_mul_of_pos_left hcon (show (0:ℝ) < B.card by linarith)
    have q2 := mul_le_mul_of_nonneg_left (hm w0 (hB hw0)) ha0
    have q3 : 0 ≤ (14 * (B.card : ℝ) - 5 * A.card) * E := mul_nonneg (by linarith) hE0
    nlinarith
  have ew : 1/5 * P - 9 * E ≤ eN χ l W w0 := by
    by_contra hcon
    push Not at hcon
    have q1 := mul_lt_mul_of_pos_left hcon (show (0:ℝ) < A.card by linarith)
    have q2 := mul_le_mul_of_nonneg_left (hm u0 (hA hu0)) hb0
    have q3 : 0 ≤ (14 * (A.card : ℝ) - 5 * B.card) * E := mul_nonneg (by linarith) hE0
    nlinarith
  have GA := sideGood g hA hB hAB hA' P E hP hp hE0 hd hm a3
  have GB := sideGood g hB hA hAB.symm hB' P E hP hp hE0 hd hm b3
  obtain ⟨ga1, ga2, ga3⟩ := GA u0 hu0
  obtain ⟨u1, hu1⟩ : (A.filter (fun y => M u0 y)).Nonempty := by
    rw [← Finset.card_pos]
    have : (0:ℝ) < dM M A u0 := by linarith
    unfold dM at this
    exact_mod_cast this
  rw [Finset.mem_filter] at hu1
  have e1 := ga2 u1 hu1.1 hu1.2
  obtain ⟨-, -, gb3⟩ := GA u1 hu1.1
  obtain ⟨gc1, gc2, -⟩ := GB w0 hw0
  obtain ⟨w1, hw1, m01, m11⟩ := pick2 M B (B.filter (fun y => M w0 y)) (Finset.filter_subset _ _)
    u0 u1 (by change _ < (dM M B w0 : ℝ); linarith)
  rw [Finset.mem_filter] at hw1
  have e2 := gc2 w1 hw1.1 hw1.2
  obtain ⟨gd1, gd2, -⟩ := GB w1 hw1.1
  obtain ⟨w2, hw2, m02, m12⟩ := pick2 M B (B.filter (fun y => M w1 y)) (Finset.filter_subset _ _)
    u0 u1 (by change _ < (dM M B w1 : ℝ); linarith)
  rw [Finset.mem_filter] at hw2
  have e3 := gd2 w2 hw2.1 hw2.2
  have mu0 := hA' u0 hu0
  have mu1 := hA' u1 hu1.1
  have mw1 := hB' w1 hw1.1
  have mw2 := hB' w2 hw2.1
  have M01 := hu1.2
  have M12 := hw2.2
  have T := colK5 c d hcd (l u0) (by rw [← mu0.2]; exact (g.sub _ _ mu0.1).2.2.symm)
    (l u1) (by rw [← mu1.2]; exact (g.sub _ _ mu1.1).2.2.symm)
    (l w1) (by rw [← mw1.2]; exact (g.sub _ _ mw1.1).2.2.symm)
    (l w2) (by rw [← mw2.2]; exact (g.sub _ _ mw2.1).2.2.symm)
    (χ s(u0, u1)) (by have := g.tri v u0 u1 mu0.1 mu1.1 (g.sub _ _ M01).1 (mu0.2.trans mu1.2.symm)
                      rwa [mu1.2] at this) (g.sub _ _ M01).2.1 (g.sub _ _ M01).2.2
    (χ s(w1, w2)) (by have := g.tri v w1 w2 mw1.1 mw2.1 (g.sub _ _ M12).1 (mw1.2.trans mw2.2.symm)
                      rwa [mw2.2] at this) (g.sub _ _ M12).2.1 (g.sub _ _ M12).2.2
    (χ s(u0, w1)) (g.sub _ _ m01).2.1 (g.sub _ _ m01).2.2
    (χ s(u0, w2)) (g.sub _ _ m02).2.1 (g.sub _ _ m02).2.2
    (χ s(u1, w1)) (g.sub _ _ m11).2.1 (g.sub _ _ m11).2.2
    (χ s(u1, w2)) (g.sub _ _ m12).2.1 (g.sub _ _ m12).2.2
    (fun h => g.tri w1 u0 u1 (g.symm _ _ m01) (g.symm _ _ m11) (g.sub _ _ M01).1
      (by rw [Sym2.eq_swap, h.1, Sym2.eq_swap]) (by rw [h.2, Sym2.eq_swap]))
    (fun h => g.tri w2 u0 u1 (g.symm _ _ m02) (g.symm _ _ m12) (g.sub _ _ M01).1
      (by rw [Sym2.eq_swap, h.1, Sym2.eq_swap]) (by rw [h.2, Sym2.eq_swap]))
    (fun h => g.tri u0 w1 w2 m01 m02 (g.sub _ _ M12).1 h.1 h.2)
    (fun h => g.tri u1 w1 w2 m11 m12 (g.sub _ _ M12).1 h.1 h.2)
  obtain ⟨t1, t2, t3⟩ := T
  refine ⟨c, d, hcd, ?_⟩
  have pv : v ∈ W ∧ 1/5 * P - 50 * E ≤ eN χ l W v := ⟨hv, by linarith⟩
  have pu0 : u0 ∈ W ∧ 1/5 * P - 50 * E ≤ eN χ l W u0 := ⟨hA hu0, by linarith⟩
  have pu1 : u1 ∈ W ∧ 1/5 * P - 50 * E ≤ eN χ l W u1 := ⟨hA hu1.1, by linarith⟩
  have pw1 : w1 ∈ W ∧ 1/5 * P - 50 * E ≤ eN χ l W w1 := ⟨hB hw1.1, by linarith⟩
  have pw2 : w2 ∈ W ∧ 1/5 * P - 50 * E ≤ eN χ l W w2 := ⟨hB hw2.1, by linarith⟩
  have sw : ∀ x y e, χ s(x, y) = e → χ s(y, x) = e := fun x y e h => by rw [Sym2.eq_swap]; exact h
  rcases t3 with ⟨z1, z2, z3, z4⟩ | ⟨z1, z2, z3, z4⟩
  · exact mk5 g (fun x => x ∈ W ∧ 1/5 * P - 50 * E ≤ eN χ l W x) c d v u0 w1 w2 u1 pv pu0 pw1 pw2 pu1
      mu0.1 m01 M12 (g.symm _ _ m12) (g.symm _ _ mu1.1) mw1.1 m02 (g.symm _ _ m11)
      (g.symm _ _ mw2.1) (g.symm _ _ M01) mu0.2 z1 t2 (sw _ _ _ z4) (sw _ _ _ mu1.2) mw1.2 z2
      (sw _ _ _ z3) (sw _ _ _ mw2.2) (sw _ _ _ t1)
  · exact mk5 g (fun x => x ∈ W ∧ 1/5 * P - 50 * E ≤ eN χ l W x) c d v u0 w2 w1 u1 pv pu0 pw2 pw1 pu1
      mu0.1 m02 (g.symm _ _ M12) (g.symm _ _ m11) (g.symm _ _ mu1.1) mw2.1 m01 (g.symm _ _ m12)
      (g.symm _ _ mw1.1) (g.symm _ _ M01) mu0.2 z2 (sw _ _ _ t2) (sw _ _ _ z3) (sw _ _ _ mu1.2)
      mw2.2 z1 (sw _ _ _ z4) (sw _ _ _ mw1.2) (sw _ _ _ t1)

def tb (i j : Fin 5) : Bool := decide (j = i + 1 ∨ i = j + 1)

theorem tau_tb (r b : Fin 3) (i j : Fin 5) : tau r b i j = if tb i j = true then r else b := by
  unfold tau tb; simp only [decide_eq_true_eq]

theorem tb1 : ∀ i : Fin 5, ∀ c : Fin 5 → Bool,
    (∀ j k, j ≠ i → k ≠ i → j ≠ k → ¬ (c j = c k ∧ tb j k = c k)) → ∀ j, j ≠ i → c j = tb i j := by
  decide +kernel

theorem tb2 : ∀ c : Fin 5 → Bool, ∃ j k, j ≠ k ∧ c j = c k ∧ tb j k = c k := by
  decide +kernel

theorem tb3 : ∀ i j : Fin 5, i ≠ j → ∃ k, k ≠ i ∧ k ≠ j ∧ tb i k = tb j k ∧ tb i j ≠ tb j k := by
  decide +kernel

theorem tb4 : ∀ a : Fin 5 → Bool, (∃ i, a i = false) →
    2 ≤ (∑ i, (if a i = false then 1 else 0)) +
      ∑ i, (if a i = false ∧ ∀ j, j ≠ i → a j = true then 1 else 0) := by
  decide +kernel

theorem other_col : ∀ r b : Fin 3, r ≠ b → ∃ g : Fin 3, g ≠ r ∧ g ≠ b := by decide

theorem coreX {n : ℕ} {χ : ThreeColoring n} {l : Fin n → Fin 3} {M : Fin n → Fin n → Prop}
    (g : GG χ l M) (W : Finset (Fin n)) (P E : ℝ) (hP : (W.card : ℝ) = P)
    (hd : ∀ x ∈ W, 3/5 * P - E + eN χ l W x ≤ dM M W x)
    (r b : Fin 3) (hrb : r ≠ b) (q : Fin 5 → Fin n)
    (hq : ∀ i, q i ∈ W ∧ 1/5 * P - 50 * E ≤ eN χ l W (q i)) (hM : ∀ i j, i ≠ j → M (q i) (q j))
    (hc : ∀ i j, i ≠ j → χ s(q i, q j) = tau r b i j) :
    ∃ g0 : Fin 3, g0 ≠ r ∧ g0 ≠ b ∧ ∃ X : Fin 5 → Finset (Fin n),
      (∀ i j x, x ∈ X i → x ∈ X j → i = j) ∧
      (∀ i, ((X i).card : ℝ) ≤ 1/5 * P + 51 * E ∧ 1/5 * P - 459 * E ≤ (X i).card) ∧
      (∀ i, ∀ x ∈ X i, ∀ y ∈ X i, x ≠ y → χ s(x, y) = g0) ∧
      (∀ i j, i ≠ j → ∀ x ∈ X i,
        (((X j).filter fun y => χ s(x, y) ≠ tau r b i j).card : ℝ) ≤ 919 * E) := by
  classical
  obtain ⟨g0, hgr, hgb⟩ := other_col r b hrb
  have n1 : ∀ j : Fin 5, j ≠ j + 1 ∧ j ≠ j + 2 ∧ tb j (j+1) = true ∧ tb j (j+2) = false := by decide
  have hl : ∀ j, l (q j) = g0 := by
    intro j
    obtain ⟨a1, a2, a3, a4⟩ := n1 j
    have h1 := (g.sub _ _ (hM j (j+1) a1)).2.1
    have h2 := (g.sub _ _ (hM j (j+2) a2)).2.1
    rw [hc _ _ a1, tau_tb, a3, if_pos rfl] at h1
    rw [hc _ _ a2, tau_tb, a4, if_neg (by simp)] at h2
    exact third3 _ _ _ _ hrb h1.symm h2.symm hgr hgb
  have hrbc : ∀ c : Fin 3, c ≠ g0 → c = if decide (c = r) = true then r else b := by
    intro c hc0
    by_cases h : c = r
    · simp [h]
    · simp only [h, decide_false]
      exact third3 _ _ _ _ hgr hc0 h hgb.symm hrb.symm
  have hxq : ∀ x j, M x (q j) → χ s(x, q j) ≠ g0 := by
    intro x j h
    have := (g.sub _ _ h).2.2
    rwa [hl] at this
  set X : Fin 5 → Finset (Fin n) := fun i =>
    W.filter (fun x => ¬ M x (q i) ∧ ∀ j, j ≠ i → M x (q j)) with hX
  have memX : ∀ i x, x ∈ X i ↔ x ∈ W ∧ ¬ M x (q i) ∧ ∀ j, j ≠ i → M x (q j) := by
    intro i x; simp only [hX, Finset.mem_filter]
  have triB : ∀ x j k, M x (q j) → M x (q k) → j ≠ k →
      ¬ (decide (χ s(x, q j) = r) = decide (χ s(x, q k) = r) ∧ tb j k = decide (χ s(x, q k) = r)) := by
    rintro x j k h1 h2 hjk ⟨e1, e2⟩
    have a1 := hrbc _ (hxq x j h1)
    have a2 := hrbc _ (hxq x k h2)
    refine g.tri x (q j) (q k) h1 h2 (g.sub _ _ (hM j k hjk)).1 ?_ ?_
    · rw [a1, a2, e1]
    · rw [hc _ _ hjk, tau_tb, e2, ← a2]
  have hcol : ∀ i, ∀ x ∈ X i, ∀ j, j ≠ i → χ s(x, q j) = tau r b i j := by
    intro i x hx j hj
    rw [memX] at hx
    have := tb1 i (fun j => decide (χ s(x, q j) = r))
      (fun j k h1 h2 h3 => triB x j k (hx.2.2 j h1) (hx.2.2 k h2) h3) j hj
    rw [tau_tb, ← this]
    exact hrbc _ (hxq x j (hx.2.2 j hj))
  have hcr : ∀ i, ∀ x ∈ X i, M x (q (i+1)) ∧ χ s(x, q (i+1)) = r := by
    intro i x hx
    obtain ⟨a1, a2, a3, a4⟩ := n1 i
    refine ⟨((memX i x).1 hx).2.2 _ a1.symm, ?_⟩
    rw [hcol i x hx _ a1.symm, tau_tb, a3, if_pos rfl]
  have hcb : ∀ i, ∀ x ∈ X i, M x (q (i+2)) ∧ χ s(x, q (i+2)) = b := by
    intro i x hx
    obtain ⟨a1, a2, a3, a4⟩ := n1 i
    refine ⟨((memX i x).1 hx).2.2 _ a2.symm, ?_⟩
    rw [hcol i x hx _ a2.symm, tau_tb, a4, if_neg (by simp)]
  have hlx : ∀ i, ∀ x ∈ X i, l x = g0 := by
    intro i x hx
    have h1 := hcr i x hx
    have h2 := hcb i x hx
    have h3 := (g.sub _ _ h1.1).2.1
    have h4 := (g.sub _ _ h2.1).2.1
    rw [h1.2] at h3
    rw [h2.2] at h4
    exact third3 _ _ _ _ hrb h3.symm h4.symm hgr hgb
  have hsame : ∀ i, ∀ x ∈ X i, ∀ y ∈ X i, x ≠ y → χ s(x, y) = g0 := by
    intro i x hx y hy hxy
    have x1 := hcr i x hx
    have x2 := hcb i x hx
    have y1 := hcr i y hy
    have y2 := hcb i y hy
    have h1 := g.tri (q (i+1)) x y (g.symm _ _ x1.1) (g.symm _ _ y1.1) hxy
      (by rw [Sym2.eq_swap, x1.2, Sym2.eq_swap, y1.2])
    have h2 := g.tri (q (i+2)) x y (g.symm _ _ x2.1) (g.symm _ _ y2.1) hxy
      (by rw [Sym2.eq_swap, x2.2, Sym2.eq_swap, y2.2])
    rw [show s(q (i+1), y) = s(y, q (i+1)) from Sym2.eq_swap, y1.2] at h1
    rw [show s(q (i+2), y) = s(y, q (i+2)) from Sym2.eq_swap, y2.2] at h2
    exact third3 _ _ _ _ hrb h1 h2 hgr hgb
  have hcross : ∀ i j, i ≠ j → ∀ x ∈ X i, ∀ y ∈ X j, M x y → χ s(x, y) = tau r b i j := by
    intro i j hij x hx y hy hxy
    obtain ⟨k, k1, k2, k3, k4⟩ := tb3 i j hij
    have x1 := hcol i x hx k k1
    have y1 := hcol j y hy k k2
    have h1 := g.tri (q k) x y (g.symm _ _ (((memX i x).1 hx).2.2 k k1))
      (g.symm _ _ (((memX j y).1 hy).2.2 k k2)) (g.sub _ _ hxy).1
      (by rw [Sym2.eq_swap, x1, Sym2.eq_swap, y1, tau_tb, tau_tb, k3])
    rw [show s(q k, y) = s(y, q k) from Sym2.eq_swap, y1, tau_tb] at h1
    have h2 := (g.sub _ _ hxy).2.1
    rw [hlx i x hx] at h2
    rw [tau_tb]
    have h3 := hrbc _ h2
    revert h1 k4
    cases tb i j <;> cases tb j k <;> simp only [ne_eq, not_true_eq_false, false_imp_iff,
      if_true, Bool.false_eq_true, if_false] <;> intro _ h1
    · exact third3 _ _ _ _ hgr h2 h1 hgb.symm hrb.symm
    · exact third3 _ _ _ _ hgb h2 h1 hgr.symm hrb
  have hXW : ∀ i, X i ⊆ W := fun i => Finset.filter_subset _ _
  have hnon : ∀ i, ((W.filter (fun x => ¬ M x (q i))).card : ℝ) ≤ 1/5 * P + 51 * E := by
    intro i
    have h1 := Finset.card_filter_add_card_filter_not (s := W) (fun x => M x (q i))
    have h2 : (W.filter (fun x => M x (q i))).card = dM M W (q i) := by
      unfold dM
      congr 1
      exact Finset.filter_congr fun x _ => ⟨g.symm _ _, g.symm _ _⟩
    rw [h2] at h1
    have h1' : (dM M W (q i) : ℝ) + (W.filter (fun x => ¬ M x (q i))).card = P := by
      rw [← hP]; exact_mod_cast h1
    have h3 := hd (q i) (hq i).1
    linarith [(hq i).2]
  have hup : ∀ i, ((X i).card : ℝ) ≤ 1/5 * P + 51 * E := by
    intro i
    refine le_trans ?_ (hnon i)
    exact_mod_cast Finset.card_le_card (fun x hx => Finset.mem_filter.2
      ⟨((memX i x).1 hx).1, ((memX i x).1 hx).2.1⟩)
  have hsum : 2 * W.card ≤ (∑ i, (W.filter (fun x => ¬ M x (q i))).card) + ∑ i, (X i).card := by
    have e1 : ∀ i, (W.filter (fun x => ¬ M x (q i))).card =
        ∑ x ∈ W, if ¬ M x (q i) then 1 else 0 := fun i => by rw [Finset.card_filter]
    have e2 : ∀ i, (X i).card =
        ∑ x ∈ W, if (¬ M x (q i) ∧ ∀ j, j ≠ i → M x (q j)) then 1 else 0 := fun i => by
      rw [hX, Finset.card_filter]
    simp only [e1, e2]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := W), ← Finset.sum_add_distrib,
      mul_comm, ← smul_eq_mul]
    apply Finset.card_nsmul_le_sum
    intro x hx
    have := tb4 (fun i => decide (M x (q i))) (by
      by_contra hcon
      push Not at hcon
      have hall : ∀ i, M x (q i) := fun i => by simpa using hcon i
      obtain ⟨j, k, h1, h2⟩ := tb2 (fun j => decide (χ s(x, q j) = r))
      exact triB x j k (hall j) (hall k) h1 h2)
    simpa only [decide_eq_false_iff_not, decide_eq_true_eq] using this
  have hsum' : 2 * P ≤ (∑ i, ((W.filter (fun x => ¬ M x (q i))).card : ℝ)) + ∑ i, ((X i).card : ℝ) := by
    rw [← hP]; exact_mod_cast hsum
  have hlow : ∀ i, 1/5 * P - 459 * E ≤ (X i).card := by
    simp only [Fin.sum_univ_five] at hsum'
    have h0 := hnon 0
    have h1 := hnon 1
    have h2 := hnon 2
    have h3 := hnon 3
    have h4 := hnon 4
    have h0' := hup 0
    have h1' := hup 1
    have h2' := hup 2
    have h3' := hup 3
    have h4' := hup 4
    intro i
    fin_cases i
    · change _ ≤ ((X 0).card : ℝ); linarith
    · change _ ≤ ((X 1).card : ℝ); linarith
    · change _ ≤ ((X 2).card : ℝ); linarith
    · change _ ≤ ((X 3).card : ℝ); linarith
    · change _ ≤ ((X 4).card : ℝ); linarith
  refine ⟨g0, hgr, hgb, X, ?_, fun i => ⟨hup i, hlow i⟩, hsame, ?_⟩
  · intro i j x hi hj
    by_contra hij
    exact ((memX j x).1 hj).2.1 (((memX i x).1 hi).2.2 j (Ne.symm hij))
  · intro i j hij x hx
    have hxW := hXW i hx
    have h1 : (X i).card ≤ eN χ l W x := by
      apply Finset.card_le_card
      intro y hy
      refine Finset.mem_filter.2 ⟨hXW i hy, fun hH => ?_⟩
      have := hsame i x hx y hy hH.1
      exact hH.2.1 (this.trans (hlx i x hx).symm)
    have h2 : ((X j).filter fun y => χ s(x, y) ≠ tau r b i j).card + (X i).card + dM M W x ≤ W.card := by
      unfold dM
      rw [← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint]
      · exact Finset.card_le_card (Finset.union_subset (Finset.union_subset
          ((Finset.filter_subset _ _).trans (hXW j)) (hXW i)) (Finset.filter_subset _ _))
      · rw [Finset.disjoint_left]
        intro y hy hy'
        have hy' := (Finset.mem_filter.1 hy').2
        rcases Finset.mem_union.1 hy with hy | hy
        · rw [Finset.mem_filter] at hy
          exact hy.2 (hcross i j hij x hx y hy.1 hy')
        · have := g.sub _ _ hy'
          exact this.2.1 ((hsame i x hx y hy this.1).trans (hlx i x hx).symm)
      · rw [Finset.disjoint_left]
        intro y hy hy'
        have hy := (Finset.mem_filter.1 hy).1
        exact ((memX j y).1 hy).2.1 (((memX i y).1 hy').2.2 j (Ne.symm hij))
    have h1' : ((X i).card : ℝ) ≤ eN χ l W x := by exact_mod_cast h1
    have h2' : (((X j).filter fun y => χ s(x, y) ≠ tau r b i j).card : ℝ) + (X i).card + dM M W x ≤ P := by
      rw [← hP]; exact_mod_cast h2
    have h3 := hd x hxW
    linarith [hlow i]

theorem markLemma {n : ℕ} (χ : ThreeColoring n) (k : ℕ) : ∀ S : Finset (Sym2 (Fin n)), S.card = k →
    ∃ T ⊆ S, (∀ x y z, s(x, y) ∈ T → s(x, z) ∈ T → y ≠ z → χ s(x, y) = χ s(x, z) →
      χ s(y, z) ≠ χ s(x, z)) ∧
      Cov χ (fun x y => s(x, y) ∈ S) (((S.card : ℝ) + T.card) / 2) := by
  classical
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro S hS
    by_cases h : ∃ x y z, s(x, y) ∈ S ∧ s(x, z) ∈ S ∧ y ≠ z ∧ χ s(x, y) = χ s(x, z) ∧
        χ s(y, z) = χ s(x, z)
    · obtain ⟨x, y, z, h1, h2, h3, h4, h5⟩ := h
      have hne : s(x, z) ≠ s(x, y) := fun h => h3 (Sym2.congr_right.1 h).symm
      have h2' : s(x, z) ∈ S.erase s(x, y) := Finset.mem_erase.2 ⟨hne, h2⟩
      have c1 := Finset.card_erase_add_one h1
      have c2 := Finset.card_erase_add_one h2'
      obtain ⟨T, hT, hT1, hT2⟩ := ih _ (by omega) ((S.erase s(x, y)).erase s(x, z)) rfl
      refine ⟨T, hT.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)), hT1, ?_⟩
      refine (hT2.union (Cov.idx (χ := χ) ({()} : Finset Unit) (fun _ => {x, y, z})
        (fun _ _ => mono_triple χ x y z h4 h5))).mono ?_ ?_
      · intro a b hab hS
        by_cases e1 : s(a, b) = s(x, y)
        · right
          refine ⟨(), by simp, ?_⟩
          rcases Sym2.eq_iff.1 e1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        by_cases e2 : s(a, b) = s(x, z)
        · right
          refine ⟨(), by simp, ?_⟩
          rcases Sym2.eq_iff.1 e2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        · left
          exact Finset.mem_erase.2 ⟨e2, Finset.mem_erase.2 ⟨e1, hS⟩⟩
      · have : (((S.erase s(x, y)).erase s(x, z)).card : ℝ) + 2 = S.card := by
          rw [← c1, ← c2]; push_cast; ring
        simp only [Finset.card_singleton, Nat.cast_one]
        linarith
    · refine ⟨S, le_rfl, ?_, ?_⟩
      · intro x y z h1 h2 h3 h4 h5
        exact h ⟨x, y, z, h1, h2, h3, h4, h5⟩
      · have := Cov.idx (χ := χ) S (fun e => Finset.univ.filter (fun x => x ∈ e)) (by
          intro e he
          refine ⟨χ e, ?_⟩
          intro x hx y hy hxy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
          rw [(Sym2.mem_and_mem_iff hxy).1 ⟨hx, hy⟩])
        refine this.mono ?_ (by linarith)
        intro x y hxy hS
        exact ⟨_, hS, by simp, by simp⟩

theorem degSum {n : ℕ} (S : Finset (Sym2 (Fin n))) (hS : ∀ x, s(x, x) ∉ S) :
    2 * S.card ≤ ∑ x, dM (fun x y => s(x, y) ∈ S) Finset.univ x := by
  classical
  have h1 : ∑ x, dM (fun x y => s(x, y) ∈ S) Finset.univ x =
      ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => s(p.1, p.2) ∈ S)).card := by
    rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [dM]
    rw [Finset.card_filter]
  have h2 := Finset.card_eq_sum_card_fiberwise (f := fun p : Fin n × Fin n => s(p.1, p.2)) (t := S)
    (s := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => s(p.1, p.2) ∈ S))
    (fun p hp => (Finset.mem_filter.1 hp).2)
  rw [h1, h2, mul_comm, ← smul_eq_mul]
  apply Finset.card_nsmul_le_sum
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := by rintro rfl; exact hS _ he
    have : ({(a, b), (b, a)} : Finset (Fin n × Fin n)).card = 2 := by
      rw [Finset.card_pair]
      intro h
      exact hab (Prod.mk.inj h).1
    rw [← this]
    apply Finset.card_le_card
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · simp [he]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [show s(b, a) = s(a, b) from Sym2.eq_swap]
      exact ⟨he, rfl⟩

theorem eraseSum {n : ℕ} (R : Fin n → Fin n → Prop) (hR : ∀ x y, R x y → R y x)
    (hi : ∀ x, ¬ R x x) (W : Finset (Fin n)) (v : Fin n) (hv : v ∈ W) :
    ∑ x ∈ W, dM R W x = ∑ x ∈ W.erase v, dM R (W.erase v) x + 2 * dM R W v := by
  classical
  have h1 : ∀ x, dM R W x = dM R (W.erase v) x + if R x v then 1 else 0 := by
    intro x
    simp only [dM]
    conv_lhs => rw [← Finset.insert_erase hv]
    rw [Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]
    · simp
  rw [← Finset.add_sum_erase W _ hv]
  have h2 : ∑ x ∈ W.erase v, dM R W x = ∑ x ∈ W.erase v, dM R (W.erase v) x + dM R W v := by
    rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_add_distrib]
    congr 1
    rw [h1 v, if_neg (hi v), ← Finset.card_filter]
    simp only [dM, add_zero]
    congr 1
    exact Finset.filter_congr fun x _ => ⟨hR _ _, hR _ _⟩
  rw [h2]; ring

noncomputable def FS {n : ℕ} (χ : ThreeColoring n) (l : Fin n → Fin 3) (M : Fin n → Fin n → Prop)
    (W : Finset (Fin n)) : ℝ := ((∑ x ∈ W, dM (HH χ l) W x : ℕ) : ℝ) + ((∑ x ∈ W, dM M W x : ℕ) : ℝ)

theorem HH.symm' {n : ℕ} {χ : ThreeColoring n} {l : Fin n → Fin 3} (x y : Fin n)
    (h : HH χ l x y) : HH χ l y x := by
  refine ⟨h.1.symm, ?_, ?_⟩ <;> rw [Sym2.eq_swap]
  exacts [h.2.2, h.2.1]

theorem FS_erase {n : ℕ} {χ : ThreeColoring n} {l : Fin n → Fin 3} {M : Fin n → Fin n → Prop}
    (g : GG χ l M) (W : Finset (Fin n)) (v : Fin n) (hv : v ∈ W) :
    FS χ l M W = FS χ l M (W.erase v) + 2 * (W.card - eN χ l W v + dM M W v) := by
  classical
  have h1 := eraseSum (HH χ l) HH.symm' (fun x h => h.1 rfl) W v hv
  have h2 := eraseSum M g.symm (fun x h => (g.sub _ _ h).1 rfl) W v hv
  have h3 : (dM (HH χ l) W v : ℝ) + eN χ l W v = W.card := by
    unfold dM eN
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := W) (fun y => HH χ l v y)
  unfold FS
  rw [h1, h2, ← h3]
  push_cast
  ring

theorem FS_upper {n : ℕ} {χ : ThreeColoring n} {l : Fin n → Fin 3} {M : Fin n → Fin n → Prop}
    (g : GG χ l M) (k : ℕ) : ∀ W : Finset (Fin n), W.card = k →
    FS χ l M W ≤ 8/5 * (k * (k + 1)) := by
  classical
  induction k with
  | zero => intro W hW; rw [Finset.card_eq_zero.1 hW]; simp [FS]
  | succ k ih =>
    intro W hW
    obtain ⟨x, hx, hd⟩ := upperDeg g W (Finset.card_pos.1 (by omega))
    have h1 := ih (W.erase x) (by rw [Finset.card_erase_of_mem hx, hW]; rfl)
    rw [FS_erase g W x hx]
    rw [hW] at hd ⊢
    push_cast at hd ⊢
    linarith

theorem maxW {n : ℕ} {χ : ThreeColoring n} {l : Fin n → Fin 3} {M : Fin n → Fin n → Prop}
    (g : GG χ l M) (ε : ℝ) : ∃ W : Finset (Fin n),
      (∀ x ∈ W, 3/5 * (W.card : ℝ) - ε * W.card + eN χ l W x ≤ dM M W x) ∧
      FS χ l M Finset.univ - (8/5 - ε) * (n * (n + 1)) ≤ ε * (W.card * (W.card + 1)) := by
  classical
  obtain ⟨W, -, hW⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset (Fin n)))
    (fun W => FS χ l M W - (8/5 - ε) * (W.card * (W.card + 1))) ⟨∅, Finset.mem_univ _⟩
  refine ⟨W, ?_, ?_⟩
  · intro x hx
    have h1 := hW (W.erase x) (Finset.mem_univ _)
    have h2 : ((W.erase x).card : ℝ) = W.card - 1 := by
      have := Finset.card_erase_add_one hx
      rw [← this]; push_cast; ring
    simp only [h2] at h1
    rw [FS_erase g W x hx] at h1
    nlinarith
  · have h1 := hW Finset.univ (Finset.mem_univ _)
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    have h2 := FS_upper g W.card W rfl
    linarith

theorem ramCover (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ χ : ThreeColoring n,
    ∃ l : Fin n → Fin 3, Cov χ (fun x y => χ s(x, y) = l x ∨ χ s(x, y) = l y) (ε * n ^ 2) := by
  classical
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
  have hK0 : 0 < (K : ℝ) := lt_trans (by positivity) hK
  have hK0' : 0 < K := by exact_mod_cast hK0
  obtain ⟨R, hR⟩ := ramsey3 _ (fun _ => K) rfl
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * R / ε)
  refine ⟨N, fun n hn χ => ?_⟩
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
  let pr : Finset (Finset (Fin n)) → Prop := fun Q =>
    (∀ C ∈ Q, C.card = K ∧ Mono χ C) ∧ (∀ C ∈ Q, ∀ D ∈ Q, C ≠ D → Disjoint C D)
  obtain ⟨Q, hQ, hQm⟩ := Finset.exists_max_image
    (Finset.univ.filter pr) (fun Q => Q.card) ⟨∅, by simp [pr]⟩
  have hQ' := (Finset.mem_filter.1 hQ).2
  set U := Q.biUnion (fun C => C) with hU
  have hUc : (Uᶜ).card < R := by
    by_contra hcon
    push Not at hcon
    obtain ⟨c, C, hC, hC1, hC2⟩ := hR n χ Uᶜ hcon
    have hdis : ∀ D ∈ Q, Disjoint C D := by
      intro D hD
      rw [Finset.disjoint_left]
      intro x hx hxD
      have := hC hx
      rw [Finset.mem_compl] at this
      exact this (Finset.mem_biUnion.2 ⟨D, hD, hxD⟩)
    have hCQ : C ∉ Q := by
      intro h
      have := hdis C h
      rw [disjoint_self] at this
      rw [this] at hC1
      simp at hC1
      omega
    have := hQm (insert C Q) (Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      refine ⟨?_, ?_⟩
      · intro D hD
        rcases Finset.mem_insert.1 hD with rfl | hD
        · exact ⟨hC1, c, hC2⟩
        · exact hQ'.1 D hD
      · intro D hD D' hD' hne
        rcases Finset.mem_insert.1 hD with h1 | h1 <;>
          rcases Finset.mem_insert.1 hD' with h2 | h2
        · exact absurd (h1.trans h2.symm) hne
        · rw [h1]; exact hdis D' h2
        · rw [h2]; exact (hdis D h1).symm
        · exact hQ'.2 D h1 D' h2 hne⟩)
    rw [Finset.card_insert_of_notMem hCQ] at this
    omega
  have hQc : (Q.card : ℝ) * K ≤ n := by
    have h1 : U.card = Q.card * K := by
      rw [hU, Finset.card_biUnion (fun C hC D hD hne => hQ'.2 C hC D hD hne)]
      rw [Finset.sum_congr rfl (fun C hC => (hQ'.1 C hC).1), Finset.sum_const, smul_eq_mul]
    have h2 : U.card ≤ n := by simpa using Finset.card_le_univ U
    rw [h1] at h2
    exact_mod_cast h2
  have hcol : ∀ C : Finset (Fin n), ∃ c : Fin 3, C ∈ Q → ∀ x ∈ C, ∀ y ∈ C, x ≠ y → χ s(x, y) = c := by
    intro C
    by_cases h : C ∈ Q
    · obtain ⟨c, hc⟩ := (hQ'.1 C h).2
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose col hcol using hcol
  have hl : ∀ y : Fin n, ∃ c : Fin 3, y ∈ U → ∃ C ∈ Q, y ∈ C ∧ col C = c := by
    intro y
    by_cases h : y ∈ U
    · obtain ⟨C, hC, hy⟩ := Finset.mem_biUnion.1 h
      exact ⟨col C, fun _ => ⟨C, hC, hy, rfl⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose l hl using hl
  refine ⟨l, ?_⟩
  have c1 := Cov.pairs χ (Uᶜ ×ˢ (Finset.univ : Finset (Fin n)))
  have c2 := Cov.idx (χ := χ) (Q ×ˢ (Finset.univ : Finset (Fin n)))
    (fun p => insert p.2 (p.1.filter (fun y => χ s(p.2, y) = col p.1))) (by
      rintro ⟨C, x⟩ hp
      have hC := (Finset.mem_product.1 hp).1
      refine ⟨col C, ?_⟩
      intro a ha b hb hab
      simp only [Finset.mem_insert, Finset.mem_filter] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact absurd (ha.trans hb.symm) hab
      · rw [ha]; exact hb.2
      · rw [hb, Sym2.eq_swap]; exact ha.2
      · exact hcol C hC a ha.1 b hb.1 hab)
  have key : ∀ x y : Fin n, χ s(x, y) = l y → y ∈ U → ∃ i ∈ Q ×ˢ (Finset.univ : Finset (Fin n)),
      x ∈ insert i.2 (i.1.filter (fun y => χ s(i.2, y) = col i.1)) ∧
      y ∈ insert i.2 (i.1.filter (fun y => χ s(i.2, y) = col i.1)) := by
    intro x y hxy hy
    obtain ⟨C, hC, hyC, hcl⟩ := hl y hy
    exact ⟨(C, x), by simp [hC], by simp, by simp [hyC, hcl, hxy]⟩
  refine (c1.union c2).mono ?_ ?_
  · rintro x y hxy (h | h)
    · by_cases hx : x ∈ U
      · obtain ⟨i, hi, h1, h2⟩ := key y x (by rw [Sym2.eq_swap]; exact h) hx
        exact Or.inr ⟨i, hi, h2, h1⟩
      · exact Or.inl (Or.inl (by simp [hx]))
    · by_cases hy : y ∈ U
      · exact Or.inr (key x y h hy)
      · exact Or.inl (Or.inr (by simp [hy]))
  · rw [Finset.card_product, Finset.card_product]
    simp only [Finset.card_univ, Fintype.card_fin]
    push_cast
    have h1 : ((Uᶜ).card : ℝ) ≤ R := by exact_mod_cast hUc.le
    have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
    rw [div_lt_iff₀ hε] at hK hN
    have h2 : (Q.card : ℝ) ≤ ε / 2 * n := by
      have : (Q.card : ℝ) * 2 ≤ Q.card * (K * ε) :=
        mul_le_mul_of_nonneg_left hK.le (Nat.cast_nonneg _)
      nlinarith
    have h3 : (R : ℝ) ≤ ε / 2 * n := by nlinarith
    nlinarith

def Core {n : ℕ} (χ : ThreeColoring n) (δ : ℝ) : Prop :=
  ∃ r b g : Fin 3, r ≠ b ∧ g ≠ r ∧ g ≠ b ∧ ∃ X : Fin 5 → Finset (Fin n),
      (∀ i j x, x ∈ X i → x ∈ X j → i = j) ∧
      (∀ i, ((X i).card : ℝ) ≤ (1/5 + δ) * n ∧ (1/5 - δ) * n ≤ (X i).card) ∧
      (∀ i, ∀ x ∈ X i, ∀ y ∈ X i, x ≠ y → χ s(x, y) = g) ∧
      (∀ i j, i ≠ j → ∀ x ∈ X i,
        (((X j).filter fun y => χ s(x, y) ≠ tau r b i j).card : ℝ) ≤ δ * n)

theorem coreExists : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ χ : ThreeColoring n,
    Cov χ (fun _ _ => True) (2/5 * n ^ 2) ∨ Core χ (1/100000) := by
  classical
  obtain ⟨N, hN⟩ := ramCover (1/10^14) (by norm_num)
  refine ⟨N + 10^15, fun n hn χ => ?_⟩
  have hnR : (10:ℝ)^15 ≤ n := by
    have : 10^15 ≤ n := by omega
    exact_mod_cast this
  obtain ⟨l, hl⟩ := hN n (by omega) χ
  let S : Finset (Sym2 (Fin n)) := ((Finset.univ : Finset (Fin n × Fin n)).filter
    (fun p => HH χ l p.1 p.2)).image (fun p => s(p.1, p.2))
  have hS : ∀ x y, s(x, y) ∈ S ↔ HH χ l x y := by
    intro x y
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, hp, h⟩
      rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]; exact hp
      · rw [← h1, ← h2]; exact HH.symm' _ _ hp
    · intro h; exact ⟨(x, y), h, rfl⟩
  obtain ⟨T, hTS, hT1, hT2⟩ := markLemma χ _ S rfl
  have g : GG χ l (fun x y => s(x, y) ∈ T) :=
    ⟨fun x y h => by rw [Sym2.eq_swap]; exact h, fun x y h => (hS x y).1 (hTS h), hT1⟩
  by_cases hcost : 1/10^14 * (n:ℝ)^2 + ((S.card : ℝ) + T.card) / 2 ≤ 2/5 * n^2
  · left
    refine (hl.union hT2).mono ?_ hcost
    intro x y hxy _
    by_cases h : HH χ l x y
    · exact Or.inr ((hS x y).2 h)
    · left
      by_contra hcon
      push Not at hcon
      exact h ⟨hxy, hcon.1, hcon.2⟩
  right
  push Not at hcost
  have hFS : 2 * ((S.card : ℝ) + T.card) ≤ FS χ l (fun x y => s(x, y) ∈ T) Finset.univ := by
    have h1 := degSum S (fun x h => ((hS x x).1 h).1 rfl)
    have h2 := degSum T (fun x h => ((hS x x).1 (hTS h)).1 rfl)
    have h3 : (fun x y => s(x, y) ∈ S) = HH χ l := by
      funext x y; exact propext (hS x y)
    rw [h3] at h1
    have h1' : 2 * (S.card : ℝ) ≤ ((∑ x, dM (HH χ l) Finset.univ x : ℕ) : ℝ) := by exact_mod_cast h1
    have h2' : 2 * (T.card : ℝ) ≤ ((∑ x, dM (fun x y => s(x, y) ∈ T) Finset.univ x : ℕ) : ℝ) := by
      exact_mod_cast h2
    unfold FS
    linarith
  obtain ⟨W, hW1, hW2⟩ := maxW g (1/10^8)
  have hWn : (W.card : ℝ) ≤ n := by
    have : W.card ≤ n := by simpa using Finset.card_le_univ W
    exact_mod_cast this
  have hp : (1 - 1/10^5) * (n:ℝ) ≤ W.card := by
    by_contra hcon
    push Not at hcon
    have h0 : (0:ℝ) ≤ W.card := Nat.cast_nonneg _
    have h1 : (W.card : ℝ) * W.card ≤ ((1 - 1/10^5) * n) * ((1 - 1/10^5) * n) :=
      mul_le_mul hcon.le hcon.le h0 (h0.trans hcon.le)
    have h2 : (10:ℝ)^15 * n ≤ n * n := mul_le_mul_of_nonneg_right hnR (by linarith)
    nlinarith
  have hW0 : W.Nonempty := by
    rw [← Finset.card_pos]
    have : (0:ℝ) < W.card := by linarith
    exact_mod_cast this
  obtain ⟨r, b, hrb, q, hq, hM, hc⟩ := stab g W hW0 W.card (1/10^8 * W.card) rfl (by positivity)
    (by linarith [show (0:ℝ) ≤ W.card from Nat.cast_nonneg _]) hW1
  obtain ⟨g0, hgr, hgb, X, x1, x2, x3, x4⟩ := coreX g W W.card (1/10^8 * W.card) rfl hW1 r b hrb q
    hq hM hc
  refine ⟨r, b, g0, hrb, hgr, hgb, X, x1, ?_, x3, ?_⟩
  · intro i
    have := x2 i
    constructor <;> linarith [this.1, this.2]
  · intro i j hij x hx
    have := x4 i j hij x hx
    linarith

theorem greedy {n : ℕ} (Rel : Fin n → Fin n → Prop) (P Q : Finset (Fin n)) (t : ℝ)
    (h : ∀ y ∈ P, ∀ Q' ⊆ Q, (∀ z ∈ Q', ¬ Rel y z) → (Q'.card : ℝ) ≤ t) (k : ℕ) :
    k ≤ P.card → ((k:ℝ) + t ≤ Q.card ∨ k = 0) → ∃ P' ⊆ P, ∃ f : Fin n → Fin n, P'.card = k ∧
      Set.InjOn f P' ∧ ∀ y ∈ P', f y ∈ Q ∧ Rel y (f y) := by
  classical
  induction k with
  | zero => intro _ _; exact ⟨∅, by simp, id, by simp, by simp, by simp⟩
  | succ k ih =>
    intro h1 h2
    have h2' : ((k:ℝ) + 1) + t ≤ Q.card := by
      rcases h2 with h2 | h2
      · push_cast at h2; exact h2
      · omega
    obtain ⟨P', hP', f, hk, hinj, hf⟩ := ih (by omega) (Or.inl (by linarith))
    obtain ⟨y, hy⟩ : (P \ P').Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hP']; omega
    rw [Finset.mem_sdiff] at hy
    have himg : (P'.image f) ⊆ Q := by
      intro z hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
      exact (hf w hw).1
    have hc : (P'.image f).card = k := by rw [Finset.card_image_of_injOn hinj, hk]
    obtain ⟨z, hz, hyz⟩ : ∃ z ∈ Q \ P'.image f, Rel y z := by
      by_contra hcon
      push Not at hcon
      have h3 := h y hy.1 _ Finset.sdiff_subset hcon
      have h4 := Finset.card_sdiff_add_card_eq_card himg
      rw [hc] at h4
      have h4' : ((Q \ P'.image f).card : ℝ) + k = Q.card := by exact_mod_cast h4
      linarith
    rw [Finset.mem_sdiff] at hz
    refine ⟨insert y P', Finset.insert_subset hy.1 hP', Function.update f y z, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hy.2, hk]
    · have hne : ∀ a ∈ P', a ≠ y := fun a ha h => hy.2 (h ▸ ha)
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_insert] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · rw [ha, hb]
      · rw [ha, Function.update_self, Function.update_of_ne (hne b hb)] at hab
        exact absurd (Finset.mem_image.2 ⟨b, hb, hab.symm⟩) hz.2
      · rw [hb, Function.update_self, Function.update_of_ne (hne a ha)] at hab
        exact absurd (Finset.mem_image.2 ⟨a, ha, hab⟩) hz.2
      · rw [Function.update_of_ne (hne a ha), Function.update_of_ne (hne b hb)] at hab
        exact hinj ha hb hab
    · intro a ha
      rcases Finset.mem_insert.1 ha with rfl | ha
      · rw [Function.update_self]; exact ⟨hz.1, hyz⟩
      · rw [Function.update_of_ne (fun h : a = y => hy.2 (h ▸ ha))]; exact hf a ha

theorem singles {n : ℕ} (χ : ThreeColoring n) (x : Fin n) (P : Finset (Fin n)) :
    Cov χ (fun a y => a = x ∧ y ∈ P) (P.card : ℝ) := by
  classical
  refine (Cov.idx (χ := χ) P (fun y => {x, y}) (fun y _ => mono_pair χ x y)).mono ?_ le_rfl
  rintro a y - ⟨rfl, hy⟩
  exact ⟨y, hy, by simp, by simp⟩

theorem matchCov {n : ℕ} (χ : ThreeColoring n) (x : Fin n) (c : Fin 3) (P Q : Finset (Fin n))
    (hP : ∀ y ∈ P, χ s(x, y) = c) (hQ : ∀ y ∈ Q, χ s(x, y) = c) (t : ℝ) (ht : 0 ≤ t)
    (h : ∀ y ∈ P, ((Q.filter fun z => χ s(y, z) ≠ c).card : ℝ) ≤ t) :
    Cov χ (fun a y => a = x ∧ (y ∈ P ∨ y ∈ Q)) (max (P.card : ℝ) Q.card + t + 1) := by
  classical
  have hmm := max_add_min (P.card : ℝ) (Q.card : ℝ)
  have m1 := min_le_left (P.card : ℝ) (Q.card : ℝ)
  have m2 := min_le_right (P.card : ℝ) (Q.card : ℝ)
  set k := ⌊min (P.card : ℝ) Q.card - t⌋₊ with hk
  have hk1 : min (P.card : ℝ) Q.card - t < k + 1 := Nat.lt_floor_add_one _
  have hk2 : (k : ℝ) + t ≤ min (P.card : ℝ) Q.card ∨ k = 0 := by
    by_cases h0 : 0 ≤ min (P.card : ℝ) Q.card - t
    · left; have := Nat.floor_le h0; linarith
    · right; exact Nat.floor_of_nonpos (by linarith)
  have hk3 : k ≤ P.card := by
    rcases hk2 with h2 | h2
    · have : (k:ℝ) ≤ P.card := by linarith
      exact_mod_cast this
    · omega
  obtain ⟨P', hP', f, hc, hinj, hf⟩ := greedy (fun y z => χ s(y, z) = c) P Q t (by
    intro y hy Q' hQ' hz
    refine le_trans ?_ (h y hy)
    exact_mod_cast Finset.card_le_card (fun z hz' => Finset.mem_filter.2 ⟨hQ' hz', hz z hz'⟩)) k hk3
    (hk2.imp (fun h => by linarith) id)
  have himg : (P'.image f) ⊆ Q := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
    exact (hf w hw).1
  have hci : (P'.image f).card = k := by rw [Finset.card_image_of_injOn hinj, hc]
  have h4 := Finset.card_sdiff_add_card_eq_card himg
  rw [hci] at h4
  have h4' : ((Q \ P'.image f).card : ℝ) + k = Q.card := by exact_mod_cast h4
  have C1 := Cov.idx (χ := χ) P (fun y => if y ∈ P' then {x, y, f y} else {x, y}) (by
    intro y hy
    split_ifs with hyP
    · apply mono_triple
      · rw [hP y hy, hQ _ (hf y hyP).1]
      · rw [(hf y hyP).2, hQ _ (hf y hyP).1]
    · exact mono_pair χ x y)
  refine (C1.union (singles χ x (Q \ P'.image f))).mono ?_ (by linarith)
  rintro a y - ⟨rfl, hy | hy⟩
  · left
    refine ⟨y, hy, ?_⟩
    split_ifs <;> simp
  · by_cases hyi : y ∈ P'.image f
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hyi
      left
      exact ⟨w, hP' hw, by rw [if_pos hw]; simp, by rw [if_pos hw]; simp⟩
    · right
      exact ⟨rfl, Finset.mem_sdiff.2 ⟨hy, hyi⟩⟩

theorem colCost {n : ℕ} (χ : ThreeColoring n) (x : Fin n) (c : Fin 3) (S : Fin 5 → Finset (Fin n))
    (hS : ∀ i, ∀ y ∈ S i, χ s(x, y) = c) (t : ℝ) (ht : 0 ≤ t) (p0 p1 p2 p3 p4 : Fin 5)
    (hp : ∀ i, i = p0 ∨ i = p1 ∨ i = p2 ∨ i = p3 ∨ i = p4)
    (h12 : ∀ y ∈ S p1, (((S p2).filter fun z => χ s(y, z) ≠ c).card : ℝ) ≤ t)
    (h34 : ∀ y ∈ S p3, (((S p4).filter fun z => χ s(y, z) ≠ c).card : ℝ) ≤ t) :
    Cov χ (fun a y => a = x ∧ ∃ i, y ∈ S i)
      ((S p0).card + max ((S p1).card : ℝ) (S p2).card + max ((S p3).card : ℝ) (S p4).card
        + (2 * t + 2)) := by
  refine (((singles χ x (S p0)).union (matchCov χ x c _ _ (hS p1) (hS p2) t ht h12)).union
    (matchCov χ x c _ _ (hS p3) (hS p4) t ht h34)).mono ?_ (by linarith)
  rintro a y - ⟨rfl, i, hi⟩
  rcases hp i with rfl | rfl | rfl | rfl | rfl <;> simp [hi]

theorem tauVals : ∀ r b : Fin 3, ∀ k : Fin 5, tau r b (k+1) (k+2) = r ∧ tau r b (k+3) (k+4) = r ∧
    tau r b (k+2) (k+4) = b ∧ tau r b (k+1) (k+3) = b ∧ tau r b k (k+1) = r ∧ tau r b k (k+4) = r ∧
    tau r b k (k+2) = b ∧ tau r b k (k+3) = b := by decide +kernel

theorem idx5 : ∀ k i : Fin 5, i = k ∨ i = k+1 ∨ i = k+2 ∨ i = k+3 ∨ i = k+4 := by decide

theorem idx5' : ∀ k i : Fin 5, i = k ∨ i = k+2 ∨ i = k+4 ∨ i = k+1 ∨ i = k+3 := by decide

theorem ne5 : ∀ k : Fin 5, k+1 ≠ k+2 ∧ k+3 ≠ k+4 ∧ k+2 ≠ k+4 ∧ k+1 ≠ k+3 := by decide

theorem fin3cases : ∀ r b g c : Fin 3, r ≠ b → g ≠ r → g ≠ b → c = r ∨ c = b ∨ c = g := by decide

theorem starLemma {n : ℕ} (χ : ThreeColoring n) (hn : (10:ℝ)^7 ≤ n) (r b g : Fin 3) (hrb : r ≠ b)
    (hgr : g ≠ r) (hgb : g ≠ b) (X : Fin 5 → Finset (Fin n))
    (x2 : ∀ i, ((X i).card : ℝ) ≤ (1/5 + 1/100000) * n ∧ (1/5 - 1/100000 : ℝ) * n ≤ (X i).card)
    (x3 : ∀ i, ∀ x ∈ X i, ∀ y ∈ X i, x ≠ y → χ s(x, y) = g)
    (x4 : ∀ i j, i ≠ j → ∀ x ∈ X i,
        (((X j).filter fun y => χ s(x, y) ≠ tau r b i j).card : ℝ) ≤ 1/100000 * n) (x : Fin n) :
    (∃ i, ∀ j, j ≠ i → (((X j).filter fun y => χ s(x, y) ≠ tau r b i j).card : ℝ) ≤ 1/200 * n) ∨
    Cov χ (fun a y => a = x ∧ ∃ i, y ∈ X i) (7999/10000 * n) := by
  classical
  have hn0 : (0:ℝ) < n := lt_of_lt_of_le (by norm_num) hn
  let R : Fin 3 → Fin 5 → Finset (Fin n) := fun c i => (X i).filter (fun y => χ s(x, y) = c)
  have hRc : ∀ c i, ∀ y ∈ R c i, χ s(x, y) = c := fun c i y hy => (Finset.mem_filter.1 hy).2
  have hRX : ∀ c i, R c i ⊆ X i := fun c i => Finset.filter_subset _ _
  have hbad : ∀ i j c, i ≠ j → tau r b i j = c → ∀ y ∈ R c i,
      (((R c j).filter fun z => χ s(y, z) ≠ c).card : ℝ) ≤ 1/100000 * n := by
    intro i j c hij hc y hy
    refine le_trans ?_ (x4 i j hij y (hRX c i hy))
    rw [hc]
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (hRX c j))
  by_cases hcase : ∀ k l : Fin 5, (4 - 1/1000) * ((1/5 + 1/100000) * (n:ℝ)) ≤
      (((R r k).card : ℝ) + max ((R r (k+1)).card : ℝ) (R r (k+2)).card +
        max ((R r (k+3)).card : ℝ) (R r (k+4)).card) +
      (((R b l).card : ℝ) + max ((R b (l+2)).card : ℝ) (R b (l+4)).card +
        max ((R b (l+1)).card : ℝ) (R b (l+3)).card)
  · left
    obtain ⟨i, h1, h2, h3, h4⟩ := caseLemma (fun i => ((R r i).card : ℝ)) (fun i => ((R b i).card : ℝ))
      ((1/5 + 1/100000) * (n:ℝ)) (by positivity) (fun i => Nat.cast_nonneg _)
      (fun i => Nat.cast_nonneg _) (fun i => by
        refine le_trans ?_ (x2 i).1
        have : (R r i).card + (R b i).card ≤ (X i).card := by
          rw [← Finset.card_union_of_disjoint]
          · exact Finset.card_le_card (Finset.union_subset (hRX _ _) (hRX _ _))
          · rw [Finset.disjoint_left]
            intro y h1 h2
            exact hrb ((hRc _ _ _ h1).symm.trans (hRc _ _ _ h2))
        exact_mod_cast this) hcase
    refine ⟨i, ?_⟩
    have key : ∀ j c, tau r b i j = c → (1 - 1/50) * ((1/5 + 1/100000) * (n:ℝ)) ≤ (R c j).card →
        (((X j).filter fun y => χ s(x, y) ≠ tau r b i j).card : ℝ) ≤ 1/200 * n := by
      intro j c hc hcard
      rw [hc]
      have h5 : ((R c j).card : ℝ) + ((X j).filter fun y => χ s(x, y) ≠ c).card = (X j).card := by
        exact_mod_cast Finset.card_filter_add_card_filter_not (s := X j) (fun y => χ s(x, y) = c)
      linarith [(x2 j).1]
    obtain ⟨-, -, -, -, t1, t2, t3, t4⟩ := tauVals r b i
    intro j hj
    rcases idx5 i j with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hj
    · exact key _ _ t1 h1
    · exact key _ _ t3 h3
    · exact key _ _ t4 h4
    · exact key _ _ t2 h2
  · right
    push Not at hcase
    obtain ⟨k, l, hkl⟩ := hcase
    obtain ⟨t1, t2, -, -, -⟩ := tauVals r b k
    obtain ⟨-, -, t3, t4, -⟩ := tauVals r b l
    obtain ⟨n1, n2, -, -⟩ := ne5 k
    obtain ⟨-, -, n3, n4⟩ := ne5 l
    have CR := colCost χ x r (R r) (hRc r) (1/100000 * n) (by positivity) k (k+1) (k+2) (k+3) (k+4)
      (idx5 k) (hbad _ _ r n1 t1) (hbad _ _ r n2 t2)
    have CB := colCost χ x b (R b) (hRc b) (1/100000 * n) (by positivity) l (l+2) (l+4) (l+1) (l+3)
      (idx5' l) (hbad _ _ b n3 t3) (hbad _ _ b n4 t4)
    have CG := Cov.idx (χ := χ) (Finset.univ : Finset (Fin 5)) (fun i => insert x (R g i)) (by
      intro i _
      refine ⟨g, ?_⟩
      intro a ha c hc hac
      rcases Finset.mem_insert.1 ha with ha | ha <;> rcases Finset.mem_insert.1 hc with hc | hc
      · exact absurd (ha.trans hc.symm) hac
      · rw [ha]; exact hRc _ _ _ hc
      · rw [hc, Sym2.eq_swap]; exact hRc _ _ _ ha
      · exact x3 i a (hRX _ _ ha) c (hRX _ _ hc) hac)
    refine ((CR.union CB).union CG).mono ?_ ?_
    · rintro a y - ⟨rfl, i, hi⟩
      rcases fin3cases r b g (χ s(a, y)) hrb hgr hgb with h | h | h
      · exact Or.inl (Or.inl ⟨rfl, i, Finset.mem_filter.2 ⟨hi, h⟩⟩)
      · exact Or.inl (Or.inr ⟨rfl, i, Finset.mem_filter.2 ⟨hi, h⟩⟩)
      · exact Or.inr ⟨i, Finset.mem_univ _, by simp,
          Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hi, h⟩)⟩
    · simp only [Finset.card_univ, Fintype.card_fin]
      have h5 : ((5:ℕ):ℝ) = 5 := by norm_num
      rw [h5]
      linarith

def ctau (i j : Fin 5) : Fin 3 := if i = j then 0 else tau 1 2 i j

theorem ctau_symm : ∀ i j, ctau i j = ctau j i := by decide +kernel

theorem ctau_tri : ∀ i j k : Fin 5, i ≠ j → ¬ (ctau i j = ctau i k ∧ ctau j k = ctau i k) := by
  decide +kernel

theorem ctau_zero : ∀ i j : Fin 5, ctau i j = 0 ↔ i = j := by decide +kernel

theorem arith5 (n : ℕ) : ∑ m ∈ Finset.range n, (m - m / 5) = 2 * n ^ 2 / 5 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 5 ∧ n = 5 * q + r := ⟨n / 5, n % 5, by omega, by omega⟩
    have h1 : 2 * (5 * q + r) ^ 2 = 5 * (10 * (q * q) + 4 * (q * r)) + 2 * (r * r) := by ring
    have h2 : 2 * (5 * q + r + 1) ^ 2 = 5 * (10 * (q * q) + 4 * (q * r) + 4 * q) + 2 * ((r + 1) * (r + 1)) := by
      ring
    rw [h1, h2]
    interval_cases r <;> omega

theorem lowerBound (n : ℕ) (hn : 10 ≤ n) : ∃ χ : ThreeColoring n,
    ∀ C, IsMonochromaticCover χ C → 2 * n ^ 2 / 5 + 5 ≤ C.card := by
  classical
  let p : Fin n → Fin 5 := fun x => ⟨x.1 % 5, Nat.mod_lt _ (by norm_num)⟩
  let χ : ThreeColoring n := Sym2.lift ⟨fun x y => ctau (p x) (p y), fun x y => ctau_symm _ _⟩
  have hχ : ∀ x y, χ s(x, y) = ctau (p x) (p y) := fun x y => rfl
  refine ⟨χ, fun C hC => ?_⟩
  obtain ⟨hC1, hC2⟩ := hC
  let I : Finset (Fin n × Fin n) := Finset.univ.filter (fun q => q.1 < q.2 ∧ p q.1 ≠ p q.2)
  have hI : 2 * n ^ 2 / 5 ≤ I.card := by
    have e1 : I.card = ∑ y : Fin n, (Finset.univ.filter (fun x : Fin n => x < y ∧ p x ≠ p y)).card := by
      simp only [I]
      rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.card_filter]
    rw [e1, ← arith5, Finset.sum_range]
    apply Finset.sum_le_sum
    intro y _
    have h1 : (Finset.range y.1).filter (fun m => ¬ m % 5 = y.1 % 5) ⊆
        (Finset.univ.filter (fun x : Fin n => x < y ∧ p x ≠ p y)).image Fin.val := by
      intro m hm
      rw [Finset.mem_filter, Finset.mem_range] at hm
      refine Finset.mem_image.2 ⟨⟨m, hm.1.trans y.2⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hm.1, fun h => hm.2 ?_⟩
      exact congrArg Fin.val h
    have h2 := (Finset.card_le_card h1).trans Finset.card_image_le
    have h3 := Finset.card_filter_add_card_filter_not (s := Finset.range y.1)
      (fun m => m % 5 = y.1 % 5)
    have h4 : ((Finset.range y.1).filter (fun m => m % 5 = y.1 % 5)).card = y.1 / 5 := by
      have := Nat.count_modEq_card y.1 (r := 5) (by norm_num) y.1
      rw [Nat.count_eq_card_filter_range] at this
      rw [if_neg (lt_irrefl _), add_zero] at this
      refine Eq.trans (congrArg Finset.card (Finset.ext fun m => ?_)) this
      constructor
      · intro h
        have h1 := Finset.mem_filter.1 h
        exact Finset.mem_filter.2 ⟨h1.1, h1.2⟩
      · intro h
        have h1 := Finset.mem_filter.1 h
        exact Finset.mem_filter.2 ⟨h1.1, h1.2⟩
    rw [Finset.card_range] at h3
    omega
  have hcr : ∀ K ∈ C, ∀ x ∈ K, ∀ y ∈ K, p x ≠ p y → K = {x, y} := by
    intro K hK x hx y hy hxy
    obtain ⟨-, c, hc⟩ := hC1 K hK
    apply Finset.Subset.antisymm
    · intro z hz
      by_contra hcon
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcon
      have h1 := hc x hx y hy (fun h => hxy (h ▸ rfl))
      have h2 := hc x hx z hz (Ne.symm hcon.1)
      have h3 := hc y hy z hz (Ne.symm hcon.2)
      rw [hχ] at h1 h2 h3
      exact ctau_tri _ _ (p z) hxy ⟨h1.trans h2.symm, h3.trans h2.symm⟩
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
  let u : Fin 5 → Fin n := fun i => ⟨i.1, by omega⟩
  let v : Fin 5 → Fin n := fun i => ⟨i.1 + 5, by omega⟩
  have pu : ∀ i, p (u i) = i := fun i => Fin.ext (by simp [p, u])
  have pv : ∀ i, p (v i) = i := fun i => Fin.ext (by simp [p, v])
  have huv : ∀ i, u i ≠ v i := fun i h => by
    have := congrArg Fin.val h
    simp [u, v] at this
  choose L hL1 hL2 hL3 using fun i => hC2 (u i) (v i) (huv i)
  have hLm : ∀ i, ∀ x ∈ L i, p x = i := by
    intro i x hx
    obtain ⟨-, c, hc⟩ := hC1 _ (hL1 i)
    have h1 := hc _ (hL2 i) _ (hL3 i) (huv i)
    rw [hχ, pu, pv, (ctau_zero i i).2 rfl] at h1
    by_cases hxu : x = u i
    · rw [hxu, pu]
    · have h2 := hc _ hx _ (hL2 i) hxu
      rw [hχ, ← h1, ctau_zero, pu] at h2
      exact h2
  have hLinj : Function.Injective L := by
    intro i j hij
    have := hLm j (u i) (hij ▸ hL2 i)
    rwa [pu] at this
  have hsub : I.image (fun q => ({q.1, q.2} : Finset (Fin n))) ∪ Finset.univ.image L ⊆ C := by
    intro K hK
    rcases Finset.mem_union.1 hK with h | h
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 h
      have hq := (Finset.mem_filter.1 hq).2
      obtain ⟨K, hK, h1, h2⟩ := hC2 q.1 q.2 hq.1.ne
      rw [← hcr K hK _ h1 _ h2 hq.2]; exact hK
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
      exact hL1 i
  have hdis : Disjoint (I.image (fun q => ({q.1, q.2} : Finset (Fin n)))) (Finset.univ.image L) := by
    rw [Finset.disjoint_left]
    intro K h1 h2
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨i, -, h⟩ := Finset.mem_image.1 h2
    have hq := (Finset.mem_filter.1 hq).2
    have a1 := hLm i q.1 (by rw [h]; simp)
    have a2 := hLm i q.2 (by rw [h]; simp)
    exact hq.2 (a1.trans a2.symm)
  have hinj : Set.InjOn (fun q : Fin n × Fin n => ({q.1, q.2} : Finset (Fin n))) I := by
    intro q hq q' hq' h
    have hq := (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).2.1
    have hq' := (Finset.mem_filter.1 (Finset.mem_coe.1 hq')).2.1
    dsimp only at h
    have a1 : q.1 ∈ ({q'.1, q'.2} : Finset (Fin n)) := by rw [← h]; simp
    have a2 : q.2 ∈ ({q'.1, q'.2} : Finset (Fin n)) := by rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at a1 a2
    rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2
    · rw [a1, a2] at hq; exact absurd hq (lt_irrefl _)
    · exact Prod.ext a1 a2
    · rw [a1, a2] at hq; exact absurd (hq.trans hq') (lt_irrefl _)
    · rw [a1, a2] at hq; exact absurd hq (lt_irrefl _)
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis, Finset.card_image_of_injOn hinj,
    Finset.card_image_of_injective _ hLinj] at h1
  simp only [Finset.card_univ, Fintype.card_fin] at h1
  omega

theorem Cov.symm {n : ℕ} {χ : ThreeColoring n} {T : Fin n → Fin n → Prop} {c : ℝ}
    (h : Cov χ T c) : Cov χ (fun x y => T x y ∨ T y x) c := by
  obtain ⟨C, h1, h2, h3⟩ := h
  refine ⟨C, h1, ?_, h3⟩
  rintro x y hxy (h | h)
  · exact h2 x y hxy h
  · obtain ⟨K, hK, a, b⟩ := h2 y x hxy.symm h
    exact ⟨K, hK, b, a⟩

def Invo {n : ℕ} (χ : ThreeColoring n) (g : Fin 3) (ty : Fin n → Option (Fin 5)) (f : Fin n → Fin n) :
    Prop := ∀ x, f (f x) = x ∧ (f x ≠ x → ∃ i, ty x = some i ∧ ty (f x) = some i ∧ χ s(x, f x) ≠ g)

theorem inv1 {n : ℕ} {χ : ThreeColoring n} {g : Fin 3} {ty : Fin n → Option (Fin 5)}
    {f : Fin n → Fin n} (hf : Invo χ g ty f) {x y : Fin n} (hxy : x ≠ y) (hx : f x = x) (hy : f y = y)
    {i : Fin 5} (tx : ty x = some i) (ty' : ty y = some i) (hc : χ s(x, y) ≠ g) :
    ∃ f', Invo χ g ty f' ∧ (Finset.univ.filter (fun x => f x ≠ x)).card <
      (Finset.univ.filter (fun x => f' x ≠ x)).card := by
  classical
  let f' : Fin n → Fin n := fun z => if z = x then y else if z = y then x else f z
  have fx : f' x = y := by simp [f']
  have fy : f' y = x := by simp [f', hxy.symm]
  have fz : ∀ z, z ≠ x → z ≠ y → f' z = f z := fun z h1 h2 => by simp [f', h1, h2]
  refine ⟨f', ?_, ?_⟩
  · intro z
    by_cases h1 : z = x
    · rw [h1, fx, fy]; exact ⟨rfl, fun _ => ⟨i, tx, ty', hc⟩⟩
    by_cases h2 : z = y
    · rw [h2, fy, fx]; exact ⟨rfl, fun _ => ⟨i, ty', tx, by rw [Sym2.eq_swap]; exact hc⟩⟩
    rw [fz z h1 h2]
    have h3 : f z ≠ x := fun h => h1 (by rw [← (hf z).1, h, hx])
    have h4 : f z ≠ y := fun h => h2 (by rw [← (hf z).1, h, hy])
    rw [fz _ h3 h4]
    exact hf z
  · apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨x, by simp [fx, hxy.symm], by simp [hx]⟩
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      have h1 : z ≠ x := by rintro rfl; exact hz hx
      have h2 : z ≠ y := by rintro rfl; exact hz hy
      rw [fz z h1 h2]; exact hz

theorem inv2 {n : ℕ} {χ : ThreeColoring n} {g : Fin 3} {ty : Fin n → Option (Fin 5)}
    {f : Fin n → Fin n} (hf : Invo χ g ty f) {x y y' : Fin n} (hyy : y ≠ y') (hx : f x ≠ x)
    (hy : f y = y) (hy' : f y' = y') {i : Fin 5} (tx : ty x = some i) (tfx : ty (f x) = some i)
    (t1 : ty y = some i) (t2 : ty y' = some i) (hc : χ s(x, y) ≠ g) (hc' : χ s(f x, y') ≠ g) :
    ∃ f', Invo χ g ty f' ∧ (Finset.univ.filter (fun x => f x ≠ x)).card <
      (Finset.univ.filter (fun x => f' x ≠ x)).card := by
  classical
  have ffx := (hf x).1
  have a1 : x ≠ y := by rintro rfl; exact hx hy
  have a2 : x ≠ y' := by rintro rfl; exact hx hy'
  have a3 : f x ≠ y := fun h => hx (by rw [h, hy] at ffx; rw [h, ffx])
  have a4 : f x ≠ y' := fun h => hx (by rw [h, hy'] at ffx; rw [h, ffx])
  let f' : Fin n → Fin n := fun z => if z = x then y else if z = y then x else
    if z = f x then y' else if z = y' then f x else f z
  have fx : f' x = y := by simp [f']
  have fy : f' y = x := by simp [f', a1.symm]
  have fw : f' (f x) = y' := by simp [f', hx, a3]
  have fy' : f' y' = f x := by simp [f', a2.symm, hyy.symm, a4.symm]
  have fz : ∀ z, z ≠ x → z ≠ y → z ≠ f x → z ≠ y' → f' z = f z :=
    fun z h1 h2 h3 h4 => by simp [f', h1, h2, h3, h4]
  refine ⟨f', ?_, ?_⟩
  · intro z
    by_cases h1 : z = x
    · rw [h1, fx, fy]; exact ⟨rfl, fun _ => ⟨i, tx, t1, hc⟩⟩
    by_cases h2 : z = y
    · rw [h2, fy, fx]; exact ⟨rfl, fun _ => ⟨i, t1, tx, by rw [Sym2.eq_swap]; exact hc⟩⟩
    by_cases h3 : z = f x
    · rw [h3, fw, fy']; exact ⟨rfl, fun _ => ⟨i, tfx, t2, hc'⟩⟩
    by_cases h4 : z = y'
    · rw [h4, fy', fw]; exact ⟨rfl, fun _ => ⟨i, t2, tfx, by rw [Sym2.eq_swap]; exact hc'⟩⟩
    rw [fz z h1 h2 h3 h4]
    have b1 : f z ≠ x := fun h => h3 (by rw [← (hf z).1, h])
    have b2 : f z ≠ y := fun h => h2 (by rw [← (hf z).1, h, hy])
    have b3 : f z ≠ f x := fun h => h1 (by rw [← (hf z).1, h, ffx])
    have b4 : f z ≠ y' := fun h => h4 (by rw [← (hf z).1, h, hy'])
    rw [fz _ b1 b2 b3 b4]
    exact hf z
  · apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨y, by simp [fy, a1], by simp [hy]⟩
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      have h2 : z ≠ y := by rintro rfl; exact hz hy
      have h4 : z ≠ y' := by rintro rfl; exact hz hy'
      by_cases h1 : z = x
      · rw [h1, fx]; exact a1.symm
      by_cases h3 : z = f x
      · rw [h3, fw]; exact a4.symm
      rw [fz z h1 h2 h3 h4]; exact hz

theorem maxInv {n : ℕ} (χ : ThreeColoring n) (g : Fin 3) (ty : Fin n → Option (Fin 5)) :
    ∃ f, Invo χ g ty f ∧
      (∀ x y i, x ≠ y → f x = x → f y = y → ty x = some i → ty y = some i → χ s(x, y) = g) ∧
      (∀ x y y' i, y ≠ y' → f x ≠ x → f y = y → f y' = y' → ty x = some i → ty (f x) = some i →
        ty y = some i → ty y' = some i → χ s(x, y) ≠ g → χ s(f x, y') = g) := by
  classical
  obtain ⟨f, hf, hm⟩ := Finset.exists_max_image
    ((Finset.univ : Finset (Fin n → Fin n)).filter (Invo χ g ty))
    (fun f => (Finset.univ.filter (fun x => f x ≠ x)).card)
    ⟨id, by simp [Invo]⟩
  have hf := (Finset.mem_filter.1 hf).2
  refine ⟨f, hf, ?_, ?_⟩
  · intro x y i h1 h2 h3 h4 h5
    by_contra h6
    obtain ⟨f', h7, h8⟩ := inv1 hf h1 h2 h3 h4 h5 h6
    exact absurd (hm f' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h7⟩)) (not_le.2 h8)
  · intro x y y' i h1 h2 h3 h4 h5 h6 h7 h8 h9
    by_contra h10
    obtain ⟨f', h11, h12⟩ := inv2 hf h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    exact absurd (hm f' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h11⟩)) (not_le.2 h12)

theorem pairCard {n : ℕ} (A : Finset (Fin n)) (B : Fin n → Finset (Fin n)) :
    ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ∈ A ∧ p.2 ∈ B p.1)).card =
      ∑ m ∈ A, (B m).card := by
  classical
  rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  rw [← Finset.sum_subset (Finset.subset_univ A)]
  · refine Finset.sum_congr rfl fun x hx => ?_
    simp [hx]
  · intro x _ hx
    simp [hx]

def Crs {n : ℕ} (ty : Fin n → Option (Fin 5)) (x y : Fin n) : Prop :=
  ∃ i j, i ≠ j ∧ ty x = some i ∧ ty y = some j

theorem Crs.symm {n : ℕ} {ty : Fin n → Option (Fin 5)} {x y : Fin n} (h : Crs ty x y) :
    Crs ty y x := by
  obtain ⟨i, j, h1, h2, h3⟩ := h
  exact ⟨j, i, h1.symm, h3, h2⟩

open Classical in
theorem crossCount {n : ℕ} (ty : Fin n → Option (Fin 5)) :
    (((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2 ∧ Crs ty p.1 p.2)).card : ℝ)
      ≤ 2/5 * ((n : ℝ) - (Finset.univ.filter (fun x => ty x = none)).card) ^ 2 := by
  set CP := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2 ∧ Crs ty p.1 p.2)
  let Y : Fin 5 → Finset (Fin n) := fun i => Finset.univ.filter (fun x => ty x = some i)
  let J : Finset (Fin 5 × Fin 5) := Finset.univ.filter (fun q => q.1 ≠ q.2)
  have h1 : CP ∪ CP.image Prod.swap ⊆ J.biUnion (fun q => Y q.1 ×ˢ Y q.2) := by
    intro p hp
    have : Crs ty p.1 p.2 := by
      rcases Finset.mem_union.1 hp with h | h
      · exact (Finset.mem_filter.1 h).2.2
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 h
        exact (Finset.mem_filter.1 hq).2.2.symm
    obtain ⟨i, j, a, b, c⟩ := this
    exact Finset.mem_biUnion.2 ⟨(i, j), by simp [J, a], by simp [Y, b, c]⟩
  have h2 : Disjoint CP (CP.image Prod.swap) := by
    rw [Finset.disjoint_left]
    intro p h h'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 h'
    exact absurd ((Finset.mem_filter.1 h).2.1) (not_lt.2 (Finset.mem_filter.1 hq).2.1.le)
  have h3 := (Finset.card_le_card h1).trans Finset.card_biUnion_le
  rw [Finset.card_union_of_disjoint h2, Finset.card_image_of_injective _ Prod.swap_injective] at h3
  simp only [Finset.card_product] at h3
  have h4 : (Finset.univ.filter (fun x => ty x = none)).card + ∑ i, (Y i).card = n := by
    have := Finset.card_eq_sum_card_fiberwise (f := ty) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    rw [Fintype.sum_option] at this
    simpa using this.symm
  have h5 : ∑ q ∈ J, (Y q.1).card * (Y q.2).card =
      ∑ i : Fin 5, ∑ j : Fin 5, if i ≠ j then (Y i).card * (Y j).card else 0 := by
    simp only [J]
    rw [Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
  rw [h5] at h3
  have h4' : ((Finset.univ.filter (fun x => ty x = none)).card : ℝ) + ∑ i, ((Y i).card : ℝ) = n := by
    exact_mod_cast h4
  have h3' : (CP.card : ℝ) + CP.card ≤
      ∑ i : Fin 5, ∑ j : Fin 5, if i ≠ j then ((Y i).card : ℝ) * (Y j).card else 0 := by
    exact_mod_cast h3
  have h6 : (n : ℝ) - (Finset.univ.filter (fun x => ty x = none)).card = ∑ i, ((Y i).card : ℝ) := by
    linarith
  rw [h6]
  simp [Fin.sum_univ_five] at h3' ⊢
  generalize ((Y 0).card : ℝ) = y0 at *
  generalize ((Y 1).card : ℝ) = y1 at *
  generalize ((Y 2).card : ℝ) = y2 at *
  generalize ((Y 3).card : ℝ) = y3 at *
  generalize ((Y 4).card : ℝ) = y4 at *
  nlinarith [sq_nonneg (y0 - y1), sq_nonneg (y0 - y2), sq_nonneg (y0 - y3), sq_nonneg (y0 - y4),
    sq_nonneg (y1 - y2), sq_nonneg (y1 - y3), sq_nonneg (y1 - y4), sq_nonneg (y2 - y3),
    sq_nonneg (y2 - y4), sq_nonneg (y3 - y4)]

theorem twoIdx : ∀ r b c : Fin 3, ∀ i : Fin 5, r ≠ b → (c = r ∨ c = b) →
    ∃ j k, j ≠ k ∧ j ≠ i ∧ k ≠ i ∧ tau r b i j = c ∧ tau r b i k = c := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem finalCover {n : ℕ} (χ : ThreeColoring n) (hn : (10:ℝ)^7 ≤ n)
    (hcore : Core χ (1/100000)) : Cov χ (fun _ _ => True) (2/5 * n ^ 2 + 5) := by
  classical
  obtain ⟨r, b, g, hrb, hgr, hgb, X, x1, x2, x3, x4⟩ := hcore
  have hn0 : (0:ℝ) < n := lt_of_lt_of_le (by norm_num) hn
  have hty : ∀ x : Fin n, ∃ t : Option (Fin 5), (∀ i, x ∈ X i → t = some i) ∧
      (∀ i, t = some i → ∀ j, j ≠ i →
        (((X j).filter fun y => χ s(x, y) ≠ tau r b i j).card : ℝ) ≤ 1/200 * n) ∧
      (t = none → Cov χ (fun a y => a = x ∧ ∃ i, y ∈ X i) (7999/10000 * n)) := by
    intro x
    by_cases hx : ∃ i, x ∈ X i
    · obtain ⟨i, hi⟩ := hx
      refine ⟨some i, fun j hj => by rw [x1 i j x hi hj], ?_, by simp⟩
      intro k hk j hj
      obtain rfl : i = k := Option.some.inj hk
      exact (x4 i j hj.symm x hi).trans (by linarith)
    · rcases starLemma χ hn r b g hrb hgr hgb X x2 x3 x4 x with ⟨i, hi⟩ | h
      · refine ⟨some i, fun j hj => absurd ⟨j, hj⟩ hx, ?_, by simp⟩
        intro k hk
        obtain rfl : i = k := Option.some.inj hk
        exact hi
      · exact ⟨none, fun j hj => absurd ⟨j, hj⟩ hx, by simp, fun _ => h⟩
  choose ty ty1 ty2 ty3 using hty
  obtain ⟨f, hf, P1, P2⟩ := maxInv χ g ty
  set Mat := (Finset.univ : Finset (Fin n)).filter (fun x => f x ≠ x) with hMat
  have mMat : ∀ x, x ∈ Mat ↔ f x ≠ x := fun x => by simp [hMat]
  have fMat : ∀ x ∈ Mat, f x ∈ Mat := by
    intro x hx
    rw [mMat] at hx ⊢
    rw [(hf x).1]; exact hx.symm
  set V := (Finset.univ : Finset (Fin n)).filter (fun x => ∀ i, x ∉ X i) with hV
  have mV : ∀ x, x ∈ V ↔ ∀ i, x ∉ X i := fun x => by simp [hV]
  set F := (Finset.univ : Finset (Fin n)).filter (fun x => ty x = none) with hF
  have mF : ∀ x, x ∈ F ↔ ty x = none := fun x => by simp [hF]
  -- sizes
  have hVc : (V.card : ℝ) ≤ 5/100000 * n := by
    have h1 : V.card + (Finset.univ.biUnion X).card = n := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (fun x => ∀ i, x ∉ X i)
      have h' : (Finset.univ : Finset (Fin n)).filter (fun x => ¬ ∀ i, x ∉ X i) =
          Finset.univ.biUnion X := by
        ext x; simp
      rw [h'] at h
      simpa using h
    rw [Finset.card_biUnion (fun i _ j _ hij => Finset.disjoint_left.2
      (fun x hx hy => hij (x1 i j x hx hy)))] at h1
    have h1' : (V.card : ℝ) + ∑ i, ((X i).card : ℝ) = n := by exact_mod_cast h1
    rw [Fin.sum_univ_five] at h1'
    linarith [(x2 0).2, (x2 1).2, (x2 2).2, (x2 3).2, (x2 4).2]
  have hFV : F ⊆ V := by
    intro x hx
    rw [mF] at hx
    rw [mV]
    intro i hi
    rw [ty1 x i hi] at hx
    exact absurd hx (by simp)
  have hFc : (F.card : ℝ) ≤ 5/100000 * n :=
    le_trans (by exact_mod_cast Finset.card_le_card hFV) hVc
  have hYc : ∀ i, (((Finset.univ : Finset (Fin n)).filter (fun x => ty x = some i)).card : ℝ) ≤
      (1/5 + 6/100000) * n := by
    intro i
    have h1 : (Finset.univ : Finset (Fin n)).filter (fun x => ty x = some i) ⊆ X i ∪ V := by
      intro x hx
      have hx := (Finset.mem_filter.1 hx).2
      rw [Finset.mem_union, mV]
      by_cases h : ∃ j, x ∈ X j
      · obtain ⟨j, hj⟩ := h
        have := ty1 x j hj
        rw [hx] at this
        obtain rfl : i = j := Option.some.inj this
        exact Or.inl hj
      · push Not at h; exact Or.inr h
    have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    have h2' : (((Finset.univ : Finset (Fin n)).filter (fun x => ty x = some i)).card : ℝ) ≤
      (X i).card + V.card := by exact_mod_cast h2
    linarith [(x2 i).1]
  have hMc : (Mat.card : ℝ) ≤ 1/10000 * n := by
    have h1 : Mat ⊆ V ∪ V.image f := by
      intro x hx
      rw [Finset.mem_union]
      by_contra hcon
      push Not at hcon
      obtain ⟨c1, c2⟩ := hcon
      have c3 : f x ∉ V := fun h => c2 (Finset.mem_image.2 ⟨f x, h, (hf x).1⟩)
      rw [mV] at c1 c3
      push Not at c1 c3
      obtain ⟨i, hi⟩ := c1
      obtain ⟨j, hj⟩ := c3
      rw [mMat] at hx
      obtain ⟨k, k1, k2, k3⟩ := (hf x).2 hx
      rw [ty1 x i hi] at k1
      rw [ty1 _ j hj] at k2
      obtain rfl : i = j := Option.some.inj (k1.trans k2.symm)
      exact k3 (x3 i x hi _ hj hx.symm)
    have h2 := (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left Finset.card_image_le _))
    have h2' : (Mat.card : ℝ) ≤ V.card + V.card := by exact_mod_cast h2
    linarith
  -- the sets
  let N : Fin n → Finset (Fin n) := fun m =>
    Finset.univ.filter (fun z => f z = z ∧ ty z = ty m ∧ χ s(m, z) ≠ g)
  let S : Fin n → Finset (Fin n) := fun m =>
    Finset.univ.filter (fun z => f z = z ∧ Crs ty m z ∧ χ s(m, z) = χ s(m, f m) ∧
      χ s(f m, z) = χ s(m, f m))
  have mN : ∀ m z, z ∈ N m ↔ f z = z ∧ ty z = ty m ∧ χ s(m, z) ≠ g := fun m z => by simp [N]
  have mS : ∀ m z, z ∈ S m ↔ f z = z ∧ Crs ty m z ∧ χ s(m, z) = χ s(m, f m) ∧
      χ s(f m, z) = χ s(m, f m) := fun m z => by simp [S]
  have tyf : ∀ m ∈ Mat, ty (f m) = ty m := by
    intro m hm
    obtain ⟨k, k1, k2, k3⟩ := (hf m).2 ((mMat m).1 hm)
    rw [k1, k2]
  have Sf : ∀ m ∈ Mat, ∀ z ∈ S m, z ∈ S (f m) := by
    intro m hm z hz
    rw [mS] at hz ⊢
    obtain ⟨h1, h2, h3, h4⟩ := hz
    rw [(hf m).1, show s(f m, m) = s(m, f m) from Sym2.eq_swap]
    refine ⟨h1, ?_, h4, h3⟩
    unfold Crs at h2 ⊢
    rw [tyf m hm]; exact h2
  -- N bound
  have hNb : ∀ m ∈ Mat, ((N m).card : ℝ) + (N (f m)).card ≤ (1/5 + 7/100000) * n := by
    intro m hm
    obtain ⟨i, k1, k2, k3⟩ := (hf m).2 ((mMat m).1 hm)
    have s1 : N m ⊆ (Finset.univ : Finset (Fin n)).filter (fun x => ty x = some i) := by
      intro z hz; rw [mN] at hz; simp [hz.2.1, k1]
    have s2 : N (f m) ⊆ (Finset.univ : Finset (Fin n)).filter (fun x => ty x = some i) := by
      intro z hz; rw [mN] at hz; simp [hz.2.1, k2]
    have s1' : ((N m).card : ℝ) ≤ _ := le_trans (by exact_mod_cast Finset.card_le_card s1) (hYc i)
    have s2' : ((N (f m)).card : ℝ) ≤ _ := le_trans (by exact_mod_cast Finset.card_le_card s2) (hYc i)
    rcases Finset.eq_empty_or_nonempty (N m) with h0 | ⟨y, hy⟩
    · rw [h0]; simp only [Finset.card_empty, Nat.cast_zero]; linarith
    rcases Finset.eq_empty_or_nonempty (N (f m)) with h0 | ⟨y', hy'⟩
    · rw [h0]; simp only [Finset.card_empty, Nat.cast_zero]; linarith
    have key : ∀ z ∈ N m, ∀ z' ∈ N (f m), z = z' := by
      intro z hz z' hz'
      by_contra hne
      rw [mN] at hz hz'
      exact hz'.2.2 (P2 m z z' i hne ((mMat m).1 hm) hz.1 hz'.1 k1 k2 (hz.2.1.trans k1)
        (hz'.2.1.trans k2) hz.2.2)
    have t1 : (N m).card ≤ 1 := Finset.card_le_one.2 fun a ha c hc =>
      (key a ha y' hy').trans (key c hc y' hy').symm
    have t2 : (N (f m)).card ≤ 1 := Finset.card_le_one.2 fun a ha c hc =>
      (key y hy a ha).symm.trans (key y hy c hc)
    have t1' : ((N m).card : ℝ) ≤ 1 := by exact_mod_cast t1
    have t2' : ((N (f m)).card : ℝ) ≤ 1 := by exact_mod_cast t2
    linarith
  have hNs : (∑ m ∈ Mat, ((N m).card : ℝ)) ≤ Mat.card * ((1/10 + 4/100000) * n) := by
    have e1 : ∑ m ∈ Mat, ((N (f m)).card : ℝ) = ∑ m ∈ Mat, ((N m).card : ℝ) :=
      Finset.sum_nbij' f f fMat fMat (fun a _ => (hf a).1) (fun a _ => (hf a).1) (fun _ _ => rfl)
    have e2 := Finset.sum_le_sum hNb
    rw [Finset.sum_add_distrib, e1, Finset.sum_const, nsmul_eq_mul] at e2
    have : (0:ℝ) ≤ Mat.card * n := by positivity
    nlinarith
  -- S bound
  have hSb : ∀ m ∈ Mat, (37/100 : ℝ) * n ≤ (S m).card := by
    intro m hm
    obtain ⟨i, k1, k2, k3⟩ := (hf m).2 ((mMat m).1 hm)
    have hc : χ s(m, f m) = r ∨ χ s(m, f m) = b := by
      rcases fin3cases r b g (χ s(m, f m)) hrb hgr hgb with h | h | h
      exacts [Or.inl h, Or.inr h, absurd h k3]
    obtain ⟨j, k, hjk, hj, hk, tj, tk⟩ := twoIdx r b _ i hrb hc
    have key : ∀ j, j ≠ i → tau r b i j = χ s(m, f m) →
        (1/5 - 1/100000 - 1/100 - 1/10000) * (n:ℝ) ≤ ((X j).filter (fun z => z ∈ S m)).card := by
      intro j hj tj
      have h1 : X j ⊆ ((X j).filter (fun z => z ∈ S m)) ∪ (((X j).filter fun y => χ s(m, y) ≠ tau r b i j)
          ∪ (((X j).filter fun y => χ s(f m, y) ≠ tau r b i j) ∪ Mat)) := by
        intro z hz
        by_contra hcon
        simp only [Finset.mem_union, Finset.mem_filter, hz, true_and, not_or, not_not, mMat] at hcon
        obtain ⟨c1, c2, c3, c4⟩ := hcon
        exact c1 ((mS m z).2 ⟨c4, ⟨i, j, hj.symm, k1, ty1 z j hz⟩, c2.trans tj, c3.trans tj⟩)
      have h2 := (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_left (Finset.card_union_le _ _) _)) _))
      have h2' : ((X j).card : ℝ) ≤ ((X j).filter (fun z => z ∈ S m)).card +
        (((X j).filter fun y => χ s(m, y) ≠ tau r b i j).card +
        (((X j).filter fun y => χ s(f m, y) ≠ tau r b i j).card + Mat.card)) := by exact_mod_cast h2
      linarith [ty2 m i k1 j hj, ty2 (f m) i k2 j hj, (x2 j).2]
    have h3 : ((X j).filter (fun z => z ∈ S m)).card + ((X k).filter (fun z => z ∈ S m)).card ≤
        (S m).card := by
      rw [← Finset.card_union_of_disjoint]
      · apply Finset.card_le_card
        intro z hz
        rcases Finset.mem_union.1 hz with h | h
        exacts [(Finset.mem_filter.1 h).2, (Finset.mem_filter.1 h).2]
      · rw [Finset.disjoint_left]
        intro z h1 h2
        exact hjk (x1 j k z (Finset.mem_filter.1 h1).1 (Finset.mem_filter.1 h2).1)
    have h3' : (((X j).filter (fun z => z ∈ S m)).card : ℝ) + ((X k).filter (fun z => z ∈ S m)).card ≤
        (S m).card := by exact_mod_cast h3
    linarith [key j hj tj, key k hk tk]
  have hSs : Mat.card * ((37/100 : ℝ) * n) ≤ ∑ m ∈ Mat, ((S m).card : ℝ) := by
    have := Finset.sum_le_sum hSb
    rwa [Finset.sum_const, nsmul_eq_mul] at this
  -- pair sets
  set CP := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2 ∧ Crs ty p.1 p.2)
    with hCP
  let sv : Fin n × Fin n → Prop := fun p => (p.1 ∈ Mat ∧ p.2 ∈ S p.1) ∨ (p.2 ∈ Mat ∧ p.1 ∈ S p.2)
  set PS := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ∈ Mat ∧ p.2 ∈ S p.1) with hPS
  have mPS : ∀ p, p ∈ PS ↔ p.1 ∈ Mat ∧ p.2 ∈ S p.1 := fun p => by simp [hPS]
  set TT := PS.filter (fun p => p.1 < f p.1) with hTT
  have hPSc : PS.card = ∑ m ∈ Mat, (S m).card := pairCard Mat S
  have hTTc : 2 * TT.card ≤ PS.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := PS) (fun p => p.1 < f p.1)
    have h2 : TT.card ≤ (PS.filter (fun p => ¬ p.1 < f p.1)).card := by
      apply Finset.card_le_card_of_injOn (fun p => (f p.1, p.2))
      · intro p hp
        obtain ⟨h3, h4⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hp)
        rw [mPS] at h3
        refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨(mPS _).2 ⟨fMat _ h3.1, Sf _ h3.1 _ h3.2⟩, ?_⟩)
        simp only [(hf p.1).1]
        exact not_lt.2 h4.le
      · intro p _ q _ h
        have h1 := (Prod.mk.inj h).1
        have h2 := (Prod.mk.inj h).2
        refine Prod.ext ?_ h2
        rw [← (hf p.1).1, h1, (hf q.1).1]
    rw [← hTT] at h1
    omega
  have hSPc : PS.card ≤ (CP.filter sv).card := by
    apply Finset.card_le_card_of_injOn (fun p => if p.1 < p.2 then p else p.swap)
    · intro p hp
      have h3 := (mPS p).1 (Finset.mem_coe.1 hp)
      have h4 := ((mS _ _).1 h3.2).2.1
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ?_)
      by_cases hlt : p.1 < p.2
      · simp only [if_pos hlt]
        exact ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt, h4⟩, Or.inl h3⟩
      · simp only [if_neg hlt]
        have hne : p.2 ≠ p.1 := by
          intro h
          obtain ⟨i, j, a1, a2, a3⟩ := h4
          rw [h, a2] at a3
          exact a1 (Option.some.inj a3)
        exact ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_of_le_of_ne (not_lt.1 hlt) hne, h4.symm⟩,
          Or.inr h3⟩
    · intro p hp q hq h
      have hp1 := (mPS p).1 (Finset.mem_coe.1 hp)
      have hq1 := (mPS q).1 (Finset.mem_coe.1 hq)
      have a1 := (mMat _).1 hp1.1
      have a2 := ((mS _ _).1 hp1.2).1
      have b1 := (mMat _).1 hq1.1
      have b2 := ((mS _ _).1 hq1.2).1
      dsimp only at h
      split_ifs at h with h1 h2 h2
      · exact h
      · rw [h] at a1; exact absurd b2 a1
      · rw [← h] at b1; exact absurd a2 b1
      · exact Prod.swap_injective h
  have hCPsplit := Finset.card_filter_add_card_filter_not (s := CP) sv
  have hCPb : (CP.card : ℝ) ≤ 2/5 * ((n : ℝ) - F.card) ^ 2 := by
    have := crossCount ty
    convert this using 2
  -- covers
  have C1 := Cov.sum F (fun x a y => a = x ∧ ∃ i, y ∈ X i) (fun _ => 7999/10000 * (n:ℝ))
    (fun x hx => ty3 x ((mF x).1 hx))
  have C2 := Cov.pairs χ (F ×ˢ V)
  have C3 := Cov.idx (χ := χ) (Finset.univ : Finset (Fin 5))
    (fun i => Finset.univ.filter (fun x => ty x = some i ∧ f x = x)) (by
      intro i _
      refine ⟨g, ?_⟩
      intro x hx y hy hxy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      exact P1 x y i hxy hx.2 hy.2 hx.1 hy.1)
  have C4 := Cov.idx (χ := χ) Mat
    (fun m => insert m (Finset.univ.filter (fun z => f z = z ∧ ty z = ty m ∧ χ s(m, z) = g))) (by
      intro m hm
      obtain ⟨i, k1, k2, k3⟩ := (hf m).2 ((mMat m).1 hm)
      refine ⟨g, ?_⟩
      intro x hx y hy hxy
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact absurd (hx.trans hy.symm) hxy
      · rw [hx]; exact hy.2.2
      · rw [hy, Sym2.eq_swap]; exact hx.2.2
      · exact P1 x y i hxy hx.1 hy.1 (hx.2.1.trans k1) (hy.2.1.trans k1))
  have C5 := Cov.pairs χ (Mat ×ˢ Mat)
  have C6 := Cov.pairs χ ((Finset.univ : Finset (Fin n × Fin n)).filter
    (fun p => p.1 ∈ Mat ∧ p.2 ∈ N p.1))
  have C7 := Cov.pairs χ (CP.filter (fun p => ¬ sv p))
  have C8 := Cov.idx (χ := χ) TT (fun p => {p.1, f p.1, p.2}) (by
    intro p hp
    have h3 := (mPS p).1 (Finset.mem_filter.1 hp).1
    have h4 := (mS _ _).1 h3.2
    exact mono_triple χ _ _ _ h4.2.2.1.symm (h4.2.2.2.trans h4.2.2.1.symm))
  rw [pairCard] at C6
  refine ((((((((C1.union C2).union C3).union C4).union C5).union C6).union C7).union C8).symm).mono
    ?_ ?_
  · intro x y hxy _
    -- half of the cases
    have half : ∀ x y : Fin n, x ≠ y → ty x = none → (∃ i ∈ F, x = i ∧ ∃ j, y ∈ X j) ∨
        ((x, y) ∈ F ×ˢ V ∨ (y, x) ∈ F ×ˢ V) := by
      intro x y hxy hx
      by_cases hy : ∃ j, y ∈ X j
      · exact Or.inl ⟨x, (mF x).2 hx, rfl, hy⟩
      · push Not at hy
        exact Or.inr (Or.inl (Finset.mem_product.2 ⟨(mF x).2 hx, (mV y).2 hy⟩))
    rcases hx : ty x with _ | i
    · left
      rcases half x y hxy hx with h | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
    rcases hy : ty y with _ | j
    · right
      rcases half y x hxy.symm hy with h | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
    by_cases hij : i = j
    · subst hij
      have mixed : ∀ x y : Fin n, x ∈ Mat → f y = y → ty y = ty x →
          (∃ m ∈ Mat, x ∈ insert m (Finset.univ.filter (fun z => f z = z ∧ ty z = ty m ∧ χ s(m, z) = g))
            ∧ y ∈ insert m (Finset.univ.filter (fun z => f z = z ∧ ty z = ty m ∧ χ s(m, z) = g))) ∨
          (x, y) ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ∈ Mat ∧ p.2 ∈ N p.1) := by
        intro x y hx hy hty
        by_cases hc : χ s(x, y) = g
        · exact Or.inl ⟨x, hx, by simp, by simp [hy, hty, hc]⟩
        · exact Or.inr (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx, (mN _ _).2 ⟨hy, hty, hc⟩⟩)
      by_cases fx : f x = x <;> by_cases fy : f y = y
      · left
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, Finset.mem_univ _,
          by simp [hx, fx], by simp [hy, fy]⟩)))))
      · right
        rcases mixed y x ((mMat y).2 fy) fx (hx.trans hy.symm) with h | h
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
        · exact Or.inl (Or.inl (Or.inr (Or.inl h)))
      · left
        rcases mixed x y ((mMat x).2 fx) fy (hy.trans hx.symm) with h | h
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
        · exact Or.inl (Or.inl (Or.inr (Or.inl h)))
      · left
        exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl
          (Finset.mem_product.2 ⟨(mMat x).2 fx, (mMat y).2 fy⟩)))))
    · have tri : ∀ x y : Fin n, x ∈ Mat → y ∈ S x → ∃ p ∈ TT, x ∈ ({p.1, f p.1, p.2} : Finset (Fin n)) ∧
          y ∈ ({p.1, f p.1, p.2} : Finset (Fin n)) := by
        intro x y hx hy
        by_cases hlt : x < f x
        · exact ⟨(x, y), Finset.mem_filter.2 ⟨(mPS _).2 ⟨hx, hy⟩, hlt⟩, by simp, by simp⟩
        · refine ⟨(f x, y), Finset.mem_filter.2 ⟨(mPS _).2 ⟨fMat x hx, Sf x hx y hy⟩, ?_⟩, ?_, by simp⟩
          · simp only [(hf x).1]
            exact lt_of_le_of_ne (not_lt.1 hlt) ((mMat x).1 hx)
          · simp [(hf x).1]
      have main : ∀ x y : Fin n, x < y → Crs ty x y →
          ((x, y) ∈ CP.filter (fun p => ¬ sv p)) ∨
          (∃ p ∈ TT, x ∈ ({p.1, f p.1, p.2} : Finset (Fin n)) ∧
            y ∈ ({p.1, f p.1, p.2} : Finset (Fin n))) := by
        intro x y hlt hcr
        by_cases hs : sv (x, y)
        · right
          rcases hs with h | h
          · exact tri x y h.1 h.2
          · obtain ⟨p, h1, h2, h3⟩ := tri y x h.1 h.2
            exact ⟨p, h1, h3, h2⟩
        · left
          exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt, hcr⟩, hs⟩
      have hcr : Crs ty x y := ⟨i, j, hij, hx, hy⟩
      rcases lt_or_gt_of_ne hxy with hlt | hlt
      · left
        rcases main x y hlt hcr with h | h
        · exact Or.inl (Or.inr (Or.inl h))
        · exact Or.inr h
      · right
        rcases main y x hlt hcr.symm with h | h
        · exact Or.inl (Or.inr (Or.inl h))
        · exact Or.inr h
  · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Finset.card_product]
    simp only [Finset.card_univ, Fintype.card_fin]
    have e1 : ((CP.filter sv).card : ℝ) + (CP.filter (fun p => ¬ sv p)).card = CP.card := by
      exact_mod_cast hCPsplit
    have e2 : 2 * (TT.card : ℝ) ≤ PS.card := by exact_mod_cast hTTc
    have e3 : (PS.card : ℝ) ≤ (CP.filter sv).card := by exact_mod_cast hSPc
    have e4 : (PS.card : ℝ) = ∑ m ∈ Mat, ((S m).card : ℝ) := by exact_mod_cast hPSc
    have h5 : ((5:ℕ):ℝ) = 5 := by norm_num
    rw [h5]
    push_cast
    have m0 : (0:ℝ) ≤ Mat.card := Nat.cast_nonneg _
    have f0 : (0:ℝ) ≤ F.card := Nat.cast_nonneg _
    have q1 : (F.card : ℝ) * V.card ≤ F.card * (5/100000 * n) := mul_le_mul_of_nonneg_left hVc f0
    have q2 : (F.card : ℝ) * F.card ≤ F.card * (5/100000 * n) := mul_le_mul_of_nonneg_left hFc f0
    have q3 : (Mat.card : ℝ) * Mat.card ≤ Mat.card * (1/10000 * n) := mul_le_mul_of_nonneg_left hMc m0
    have q4 : (Mat.card : ℝ) * 1 ≤ Mat.card * (1/10000 * n) :=
      mul_le_mul_of_nonneg_left (by linarith) m0
    have q5 : (0:ℝ) ≤ Mat.card * n := by positivity
    have q6 : (0:ℝ) ≤ F.card * n := by positivity
    have q7 : ((n : ℝ) - F.card) ^ 2 = n ^ 2 - 2 * (F.card * n) + F.card * F.card := by ring
    rw [q7] at hCPb
    linarith

theorem upperBound : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ χ : ThreeColoring n,
    coverNumber χ ≤ (2 * n ^ 2) / 5 + 5 := by
  obtain ⟨N, hN⟩ := coreExists
  refine ⟨N + 10^7, fun n hn χ => ?_⟩
  have hnR : (10:ℝ)^7 ≤ n := by
    have : 10^7 ≤ n := by omega
    exact_mod_cast this
  have h : (coverNumber χ : ℝ) ≤ 2/5 * n ^ 2 + 5 := by
    rcases hN n (by omega) χ with h | h
    · linarith [h.cn]
    · exact (finalCover χ hnR h).cn
  have h2 : 5 * coverNumber χ ≤ 2 * n ^ 2 + 25 := by
    have : 5 * (coverNumber χ : ℝ) ≤ 2 * n ^ 2 + 25 := by linarith
    exact_mod_cast this
  omega

end Prove2MeErdosThreeColorCliqueCover.Proof_eventual_maximum

open Prove2MeErdosThreeColorCliqueCover.Proof_eventual_maximum

theorem Prove2MeErdosThreeColorCliqueCover.eventual_maximum :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (∀ χ : ThreeColoring n, coverNumber χ ≤ (2 * n ^ 2) / 5 + 5) ∧
      (∃ χ : ThreeColoring n, coverNumber χ = (2 * n ^ 2) / 5 + 5) := by
  obtain ⟨N, hN⟩ := upperBound
  refine ⟨N + 10, fun n hn => ⟨hN n (by omega), ?_⟩⟩
  obtain ⟨χ, hχ⟩ := lowerBound n (by omega)
  refine ⟨χ, le_antisymm (hN n (by omega) χ) ?_⟩
  have hne : {k : ℕ | ∃ C, IsMonochromaticCover χ C ∧ C.card = k}.Nonempty := by
    by_contra h
    obtain ⟨C, hC1, hC2, -⟩ := Cov.pairs χ (Finset.univ : Finset (Fin n × Fin n))
    exact h ⟨C.card, C, ⟨hC1, fun x y hxy => hC2 x y hxy (Or.inl (Finset.mem_univ _))⟩, rfl⟩
  obtain ⟨C, hC, hk⟩ := Nat.sInf_mem hne
  unfold coverNumber
  rw [← hk]
  exact hχ C hC
