-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeCircularMinusEdges.Proof_index_eleven.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeCircularMinusEdges

open Prove2MeCircularMinusEdges

open scoped BigOperators

namespace Prove2MeCircularMinusEdges.Proof_index_eleven

def sup (e : Sym2 (Fin 11)) : Finset (Fin 11) := Finset.univ.filter (· ∈ e)

theorem sup_card (e : Sym2 (Fin 11)) (h : ¬ e.IsDiag) : (sup e).card = 2 := by
  revert e; decide +kernel

theorem mem_sup (e : Sym2 (Fin 11)) (x) : x ∈ sup e ↔ x ∈ e := by simp [sup]

theorem sup_inj (e f : Sym2 (Fin 11)) (h : sup e = sup f) : e = f := by
  ext x; rw [← mem_sup, h, mem_sup]

/-- real part: a colouring with r < 32/3 gives a perfect sequencing -/
theorem seq_real (r : ℝ) (hr : r < 32/3) (g : ℤ → ℝ) (hg : Monotone g) (hp : ∀ j, g (j+53) = g j + r)
    (e : ℤ → Sym2 (Fin 11)) (hd : ∀ j, ¬ (e j).IsDiag)
    (hc : ∀ i j, i < j → j < i + 53 → (∃ v, v ∈ e i ∧ v ∈ e j) → g i + 1 ≤ g j) :
    ∀ i j, i < j → j < i + 5 → Disjoint (sup (e i)) (sup (e j)) := by
  have h5 : ∀ i, g i + 1 ≤ g (i+5) := by
    intro i
    by_contra hcon
    have hdis : ∀ a ∈ Finset.Icc i (i+5), ∀ b ∈ Finset.Icc i (i+5), a ≠ b →
        Disjoint (sup (e a)) (sup (e b)) := by
      have key : ∀ a b, i ≤ a → a < b → b ≤ i+5 → Disjoint (sup (e a)) (sup (e b)) := by
        intro a b h1 h2 h3
        rw [Finset.disjoint_left]
        intro v hv hv'
        have := hc a b h2 (by omega) ⟨v, (mem_sup _ _).1 hv, (mem_sup _ _).1 hv'⟩
        have h4 := hg h1
        have h5 := hg h3
        apply hcon; linarith
      intro a ha b hb hab
      rw [Finset.mem_Icc] at ha hb
      rcases lt_or_gt_of_ne hab with h | h
      · exact key a b ha.1 h hb.2
      · exact (key b a hb.1 h ha.2).symm
    have h1 := Finset.card_biUnion hdis
    have h2 := Finset.card_le_univ ((Finset.Icc i (i+5)).biUnion (fun a => sup (e a)))
    rw [h1, Finset.sum_congr rfl (fun a _ => sup_card _ (hd a))] at h2
    simp at h2
    omega
  have hs : ∀ (n : ℕ) i, g i + n ≤ g (i + 5 * n) := by
    intro n i
    induction n with
    | zero => simp
    | succ n ih =>
      have := h5 (i + 5 * n)
      have e1 : i + 5 * ((n+1 : ℕ) : ℤ) = i + 5 * n + 5 := by push_cast; ring
      rw [e1]; push_cast; linarith
  intro i j h1 h2
  rw [Finset.disjoint_left]
  intro v hv hv'
  have a1 := hc i j h1 (by omega) ⟨v, (mem_sup _ _).1 hv, (mem_sup _ _).1 hv'⟩
  have a2 := hg (show j ≤ i + 4 by omega)
  have a3 := hs 31 (i+4)
  have a4 := hp i
  have a5 := hp (i+53)
  have a6 := hp (i+53+53)
  have e2 : i + 4 + 5 * ((31:ℕ):ℤ) = i + 53 + 53 + 53 := by push_cast; ring
  rw [e2] at a3
  push_cast at a3
  linarith

theorem three (A B1 B2 B3 B4 C : Finset (Fin 11))
    (h1 : B1.card = 2) (h2 : B2.card = 2) (h3 : B3.card = 2) (h4 : B4.card = 2)
    (h12 : Disjoint B1 B2) (h13 : Disjoint B1 B3) (h14 : Disjoint B1 B4) (h23 : Disjoint B2 B3)
    (h24 : Disjoint B2 B4) (h34 : Disjoint B3 B4)
    (a1 : Disjoint A B1) (a2 : Disjoint A B2) (a3 : Disjoint A B3) (a4 : Disjoint A B4)
    (c1 : Disjoint C B1) (c2 : Disjoint C B2) (c3 : Disjoint C B3) (c4 : Disjoint C B4) :
    (A ∪ C).card ≤ 3 := by
  have hB : (B1 ∪ B2 ∪ B3 ∪ B4).card = 8 := by
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint h12]
    · omega
    · simp [*]
    · simp [*]
  have hd : Disjoint (A ∪ C) (B1 ∪ B2 ∪ B3 ∪ B4) := by simp [*]
  have := Finset.card_le_univ ((A ∪ C) ∪ (B1 ∪ B2 ∪ B3 ∪ B4))
  rw [Finset.card_union_of_disjoint hd, hB] at this
  simp at this
  omega

/-- a 53-periodic set of integers with gaps 5/6 and 9 elements per period -/
theorem gaps (S : ℤ → Prop) (hper : ∀ j, S j ↔ S (j+53)) (hne : ∃ j, S j)
    (hno : ∀ j, S j → ¬ S (j+1))
    (hgap : ∀ j, S j → S (j+5) ∨ S (j+6))
    (hcard : ∀ p : ℤ, ∃ T : Finset ℤ, T.card = 9 ∧ ∀ j, j ∈ T ↔ (p ≤ j ∧ j < p + 53 ∧ S j)) :
    ∃ p : ℤ, ∀ j, S j ↔ ∃ i : ℤ, 0 ≤ i ∧ i ≤ 8 ∧ (j - p - 6 * i) % 53 = 0 := by
  classical
  have hperk : ∀ (k : ℕ) j, S j ↔ S (j + 53 * k) := by
    intro k; induction k with
    | zero => simp
    | succ k ih => intro j; rw [ih, hper]; push_cast; ring_nf
  have hperz : ∀ i j : ℤ, (i - j) % 53 = 0 → (S i ↔ S j) := by
    intro i j h
    rcases le_total i j with h1 | h1
    · have := hperk ((j-i)/53).toNat i
      rw [this]; congr! 1; omega
    · have := hperk ((i-j)/53).toNat j
      rw [this]; congr! 1; omega
  have hmove : ∃ q, S q ∧ S (q+5) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨j, hj⟩ := hne
    have h6 : ∀ n : ℕ, S (j + 6 * n) := by
      intro n; induction n with
      | zero => simpa using hj
      | succ n ih =>
        have := (hgap _ ih).resolve_left (hcon _ ih)
        push_cast; convert this using 1; ring
    have := h6 9
    have h2 := (hperz (j + 6 * (9:ℕ)) (j+1) (by push_cast; omega)).1 this
    exact hno j hj h2
  obtain ⟨q, hq, hq5⟩ := hmove
  let s : ℕ → ℤ := fun n => Nat.rec (q+5) (fun _ x => if S (x+5) then x+5 else x+6) n
  have s0 : s 0 = q+5 := rfl
  have ss : ∀ n, s (n+1) = if S (s n+5) then s n+5 else s n+6 := fun n => rfl
  have sS : ∀ n, S (s n) := by
    intro n; induction n with
    | zero => exact hq5
    | succ n ih =>
      rw [ss]; split_ifs with h
      · exact h
      · exact (hgap _ ih).resolve_left h
  have s1 : ∀ n, s n + 5 ≤ s (n+1) := by intro n; rw [ss]; split_ifs <;> omega
  have s2 : ∀ n, s (n+1) ≤ s n + 6 := by intro n; rw [ss]; split_ifs <;> omega
  have smono : StrictMono s := strictMono_nat_of_lt_succ (fun n => by have := s1 n; omega)
  obtain ⟨T, hT, hTm⟩ := hcard (q+5)
  have b0 := s2 0
  have b1 := s2 1
  have b2 := s2 2
  have b3 := s2 3
  have b4 := s2 4
  have b5 := s2 5
  have b6 := s2 6
  have b7 := s2 7
  simp only [Nat.reduceAdd, zero_add] at b0 b1 b2 b3 b4 b5 b6 b7
  have him : (Finset.range 9).image s = T := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hx
      rw [Finset.mem_range] at hn
      rw [hTm]
      have h1 : s 0 ≤ s n := smono.monotone (Nat.zero_le n)
      have h2 : s n ≤ s 8 := smono.monotone (show n ≤ 8 by omega)
      exact ⟨by omega, by omega, sS n⟩
    · rw [Finset.card_image_of_injective _ smono.injective, hT]; simp
  have hlast : q + 53 ∈ T := by
    rw [hTm]; exact ⟨by omega, by omega, (hper q).1 hq⟩
  rw [← him] at hlast
  obtain ⟨n, hn, hn2⟩ := Finset.mem_image.1 hlast
  rw [Finset.mem_range] at hn
  have h8 : s n ≤ s 8 := smono.monotone (show n ≤ 8 by omega)
  have hval : ∀ i : ℕ, i < 9 → s i = q + 5 + 6 * i := by
    intro i hi
    interval_cases i <;> push_cast <;> omega
  refine ⟨q+5, fun j => ⟨fun hj => ?_, ?_⟩⟩
  · have hj' : S (q + 5 + (j - (q+5)) % 53) := (hperz _ _ (by omega)).1 hj
    have : q + 5 + (j - (q+5)) % 53 ∈ T := by rw [hTm]; exact ⟨by omega, by omega, hj'⟩
    rw [← him] at this
    obtain ⟨i, hi, hi2⟩ := Finset.mem_image.1 this
    rw [Finset.mem_range] at hi
    rw [hval i hi] at hi2
    exact ⟨i, by omega, by omega, by omega⟩
  · rintro ⟨i, h0, h1, h2⟩
    have := sS i.toNat
    rw [hval _ (by omega)] at this
    exact (hperz _ _ (by omega)).1 this

theorem meet (e : ℤ → Sym2 (Fin 11)) (hd : ∀ j, ¬ (e j).IsDiag)
    (hinj : ∀ i j, i < j → j < i + 53 → e i ≠ e j)
    (hdis : ∀ i j, i < j → j < i + 5 → Disjoint (sup (e i)) (sup (e j))) (j : ℤ) (x y : Fin 11)
    (hxy : e j = s(x,y)) : (x ∈ sup (e (j+5)) ∧ y ∉ sup (e (j+5))) ∨ (y ∈ sup (e (j+5)) ∧ x ∉ sup (e (j+5))) := by
  have h3 := three (sup (e j)) (sup (e (j+1))) (sup (e (j+2))) (sup (e (j+3))) (sup (e (j+4))) (sup (e (j+5)))
    (sup_card _ (hd _)) (sup_card _ (hd _)) (sup_card _ (hd _)) (sup_card _ (hd _))
    (hdis _ _ (by omega) (by omega)) (hdis _ _ (by omega) (by omega)) (hdis _ _ (by omega) (by omega))
    (hdis _ _ (by omega) (by omega)) (hdis _ _ (by omega) (by omega)) (hdis _ _ (by omega) (by omega))
    (hdis _ _ (by omega) (by omega)) (hdis _ _ (by omega) (by omega)) (hdis _ _ (by omega) (by omega))
    (hdis _ _ (by omega) (by omega)) (hdis _ _ (by omega) (by omega)).symm (hdis _ _ (by omega) (by omega)).symm
    (hdis _ _ (by omega) (by omega)).symm (hdis _ _ (by omega) (by omega)).symm
  have hne := hinj j (j+5) (by omega) (by omega)
  have hd1 := hd j
  have hd2 := hd (j+5)
  rw [hxy] at h3 hne hd1
  generalize e (j+5) = f at *
  clear hxy hdis hinj hd
  revert x y f
  decide +kernel

theorem meet' (e : ℤ → Sym2 (Fin 11)) (hd : ∀ j, ¬ (e j).IsDiag)
    (hinj : ∀ i j, i < j → j < i + 53 → e i ≠ e j)
    (hdis : ∀ i j, i < j → j < i + 5 → Disjoint (sup (e i)) (sup (e j))) (j : ℤ) (x y : Fin 11)
    (hxy : e j = s(x,y)) : (x ∈ sup (e (j-5)) ∧ y ∉ sup (e (j-5))) ∨ (y ∈ sup (e (j-5)) ∧ x ∉ sup (e (j-5))) := by
  have := meet (fun i => e (-i)) (fun _ => hd _) (fun i j h1 h2 => (hinj (-j) (-i) (by omega) (by omega)).symm)
    (fun i j h1 h2 => (hdis (-j) (-i) (by omega) (by omega)).symm) (-j) x y (by simpa using hxy)
  have h : -(-j + 5) = j - 5 := by ring
  simpa only [h] using this

theorem stay (e : ℤ → Sym2 (Fin 11)) (hd : ∀ j, ¬ (e j).IsDiag)
    (hinj : ∀ i j, i < j → j < i + 53 → e i ≠ e j)
    (hdis : ∀ i j, i < j → j < i + 5 → Disjoint (sup (e i)) (sup (e j))) (j : ℤ) (x : Fin 11)
    (hx : x ∈ sup (e j)) : x ∈ sup (e (j+5)) ∨ x ∈ sup (e (j+6)) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨n5, n6⟩ := hcon
  have nn : ∀ k, j < k → k < j + 5 → x ∉ sup (e k) := fun k h1 h2 =>
    Finset.disjoint_left.1 (hdis j k h1 h2) hx
  have hB : ((sup (e (j+2)) ∪ sup (e (j+3)) ∪ sup (e (j+4)) ∪ sup (e (j+5)))).card = 8 := by
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint
      (hdis _ _ (by omega) (by omega)), sup_card _ (hd _), sup_card _ (hd _), sup_card _ (hd _), sup_card _ (hd _)]
    · rw [Finset.disjoint_union_left]
      exact ⟨hdis _ _ (by omega) (by omega), hdis _ _ (by omega) (by omega)⟩
    · rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
      exact ⟨⟨hdis _ _ (by omega) (by omega), hdis _ _ (by omega) (by omega)⟩, hdis _ _ (by omega) (by omega)⟩
  have hdA : Disjoint (sup (e (j+1)) ∪ sup (e (j+6))) (sup (e (j+2)) ∪ sup (e (j+3)) ∪ sup (e (j+4)) ∪ sup (e (j+5))) := by
    have l : ∀ k, j + 1 < k → k < j + 6 → Disjoint (sup (e (j+1)) ∪ sup (e (j+6))) (sup (e k)) := fun k h1 h2 =>
      Finset.disjoint_union_left.2 ⟨hdis _ _ (by omega) (by omega), (hdis _ _ (by omega) (by omega)).symm⟩
    exact Finset.disjoint_union_right.2 ⟨Finset.disjoint_union_right.2 ⟨Finset.disjoint_union_right.2
      ⟨l _ (by omega) (by omega), l _ (by omega) (by omega)⟩, l _ (by omega) (by omega)⟩, l _ (by omega) (by omega)⟩
  have hsub : (sup (e (j+1)) ∪ sup (e (j+6))) ∪ (sup (e (j+2)) ∪ sup (e (j+3)) ∪ sup (e (j+4)) ∪ sup (e (j+5))) ⊆ Finset.univ.erase x := by
    intro z hz
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    rintro rfl
    simp only [Finset.mem_union] at hz
    have q1 := nn (j+1) (by omega) (by omega)
    have q2 := nn (j+2) (by omega) (by omega)
    have q3 := nn (j+3) (by omega) (by omega)
    have q4 := nn (j+4) (by omega) (by omega)
    tauto
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdA, hB, Finset.card_erase_of_mem (Finset.mem_univ _)] at hc
  simp at hc
  have h1 := sup_card _ (hd (j+1))
  have h6 := sup_card _ (hd (j+6))
  have e1 := Finset.eq_of_subset_of_card_le (Finset.subset_union_left (s₁ := sup (e (j+1))) (s₂ := sup (e (j+6)))) (by omega)
  have e2 := Finset.eq_of_subset_of_card_le (Finset.subset_union_right (s₁ := sup (e (j+1))) (s₂ := sup (e (j+6)))) (by omega)
  exact hinj (j+1) (j+6) (by omega) (by omega) (sup_inj _ _ (e1.trans e2.symm))

theorem lastpos (j p i i' : ℤ) (h0 : 0 ≤ i) (h1 : i ≤ 8) (h : (j - p - 6 * i) % 53 = 0)
    (h0' : 0 ≤ i') (h1' : i' ≤ 8) (h' : (j + 5 - p - 6 * i') % 53 = 0) : i = 8 ∧ i' = 0 := by
  have : (6 * i + 5 - 6 * i') % 53 = 0 := by omega
  clear h h'
  interval_cases i <;> interval_cases i' <;> simp_all

theorem comb (e : ℤ → Sym2 (Fin 11)) (hd : ∀ j, ¬ (e j).IsDiag)
    (hper : ∀ j, e (j+53) = e j)
    (hinj : ∀ i j, i < j → j < i + 53 → e i ≠ e j)
    (h01 : ∀ j, e j ≠ s(0,1)) (h23 : ∀ j, e j ≠ s(2,3))
    (hsurj : ∀ f : Sym2 (Fin 11), ¬ f.IsDiag → f ≠ s(0,1) → f ≠ s(2,3) → ∃ j, e j = f)
    (hdis : ∀ i j, i < j → j < i + 5 → Disjoint (sup (e i)) (sup (e j)))
    (hcard : ∀ x : Fin 11, x.val < 4 → ∀ p : ℤ, ∃ T : Finset ℤ, T.card = 9 ∧ ∀ j, j ∈ T ↔ (p ≤ j ∧ j < p + 53 ∧ x ∈ sup (e j))) : False := by
  have hS : ∀ x : Fin 11, x.val < 4 → ∃ p : ℤ, ∀ j, x ∈ sup (e j) ↔ ∃ i : ℤ, 0 ≤ i ∧ i ≤ 8 ∧ (j - p - 6 * i) % 53 = 0 := by
    intro x hx
    apply gaps (fun j => x ∈ sup (e j))
    · intro j; simp only [hper]
    · obtain ⟨T, hT, hT2⟩ := hcard x hx 0
      obtain ⟨j, hj⟩ := Finset.card_pos.1 (show 0 < T.card by omega)
      exact ⟨j, ((hT2 j).1 hj).2.2⟩
    · intro j hj
      exact Finset.disjoint_left.1 (hdis j (j+1) (by omega) (by omega)) hj
    · intro j hj; exact stay e hd hinj hdis j x hj
    · exact hcard x hx
  have hadj : ∀ x y : Fin 11, s(x,y) ≠ s(0,1) → s(x,y) ≠ s(2,3) → x ≠ y → ∀ p q : ℤ,
      (∀ j, x ∈ sup (e j) ↔ ∃ i : ℤ, 0 ≤ i ∧ i ≤ 8 ∧ (j - p - 6 * i) % 53 = 0) →
      (∀ j, y ∈ sup (e j) ↔ ∃ i : ℤ, 0 ≤ i ∧ i ≤ 8 ∧ (j - q - 6 * i) % 53 = 0) →
      (q - p - 48) % 53 = 0 ∨ (p - q - 48) % 53 = 0 := by
    intro x y h1 h2 h3 p q hp hq
    obtain ⟨j, hj⟩ := hsurj s(x,y) (by simpa using h3) h1 h2
    have m1 := meet e hd hinj hdis j x y hj
    have m2 := meet' e hd hinj hdis j x y hj
    have xj : x ∈ sup (e j) := by rw [hj, mem_sup]; simp
    have yj : y ∈ sup (e j) := by rw [hj, mem_sup]; simp
    have last : ∀ z p, z ∈ sup (e j) → z ∈ sup (e (j+5)) →
        (∀ j, z ∈ sup (e j) ↔ ∃ i : ℤ, 0 ≤ i ∧ i ≤ 8 ∧ (j - p - 6 * i) % 53 = 0) → (j - p - 48) % 53 = 0 := by
      intro z p a b h
      obtain ⟨i, i0, i1, i2⟩ := (h _).1 a
      obtain ⟨k, k0, k1, k2⟩ := (h _).1 b
      have := lastpos j p i k i0 i1 i2 k0 k1 k2
      omega
    have first : ∀ z p, z ∈ sup (e j) → z ∈ sup (e (j-5)) →
        (∀ j, z ∈ sup (e j) ↔ ∃ i : ℤ, 0 ≤ i ∧ i ≤ 8 ∧ (j - p - 6 * i) % 53 = 0) → (j - p) % 53 = 0 := by
      intro z p a b h
      obtain ⟨i, i0, i1, i2⟩ := (h _).1 a
      obtain ⟨k, k0, k1, k2⟩ := (h _).1 b
      have := lastpos (j-5) p k i k0 k1 k2 i0 i1 (by rw [← i2]; congr 1; ring)
      omega
    rcases m1 with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases m2 with ⟨b, _⟩ | ⟨b, _⟩
    · have := last x p xj a hp
      have := first x p xj b hp
      omega
    · have := last x p xj a hp
      have := first y q yj b hq
      omega
    · have := last y q yj a hq
      have := first x p xj b hp
      omega
    · have := last y q yj a hq
      have := first y q yj b hq
      omega
  have hnon : ∀ x y : Fin 11, x ≠ y → (∀ j, e j ≠ s(x,y)) → ∀ p q : ℤ,
      (∀ j, x ∈ sup (e j) ↔ ∃ i : ℤ, 0 ≤ i ∧ i ≤ 8 ∧ (j - p - 6 * i) % 53 = 0) →
      (∀ j, y ∈ sup (e j) ↔ ∃ i : ℤ, 0 ≤ i ∧ i ≤ 8 ∧ (j - q - 6 * i) % 53 = 0) →
      (q - p) % 53 ≠ 0 := by
    intro x y hxy h p q hp hq hpq
    have a : x ∈ sup (e p) := (hp p).2 ⟨0, by simp⟩
    have b : y ∈ sup (e p) := (hq p).2 ⟨0, by omega, by omega, by omega⟩
    rw [mem_sup] at a b
    exact h p ((Sym2.mem_and_mem_iff hxy).1 ⟨a, b⟩)
  obtain ⟨a, ha⟩ := hS 0 (by decide)
  obtain ⟨b, hb⟩ := hS 1 (by decide)
  obtain ⟨c, hc⟩ := hS 2 (by decide)
  obtain ⟨d, hd'⟩ := hS 3 (by decide)
  have n1 := hnon 0 1 (by decide) h01 a b ha hb
  have n2 := hnon 2 3 (by decide) h23 c d hc hd'
  have a1 := hadj 0 2 (by decide) (by decide) (by decide) a c ha hc
  have a2 := hadj 0 3 (by decide) (by decide) (by decide) a d ha hd'
  have a3 := hadj 1 2 (by decide) (by decide) (by decide) b c hb hc
  have a4 := hadj 1 3 (by decide) (by decide) (by decide) b d hb hd'
  omega

def PE (e : Sym2 (Fin 11)) : Prop := ¬ e.IsDiag ∧ e ≠ s(0,1) ∧ e ≠ s(2,3)

instance : DecidablePred PE := fun e => by unfold PE; infer_instance

theorem mem_edge (e : Sym2 (Fin 11)) :
    e ∈ (deleted 11 {s((0 : Fin 11),1), s((2 : Fin 11),3)}).edgeSet ↔ PE e := by
  induction e with | _ x y
  simp [deleted, PE]

theorem card_PE : Fintype.card {e : Sym2 (Fin 11) // PE e} = 53 := by decide +kernel

theorem card_star : ∀ x : Fin 11, x.val < 4 →
    (Finset.univ.filter (fun f : Sym2 (Fin 11) => PE f ∧ x ∈ sup f)).card = 9 := by decide +kernel

def idx (j : ℤ) : Fin 53 := ⟨(j % 53).toNat, by omega⟩

theorem lower (r : ℝ) (h : Colorable (deleted 11 {s((0 : Fin 11),1), s((2 : Fin 11),3)}) r) :
    (32 : ℝ)/3 ≤ r := by
  classical
  by_contra hr
  push Not at hr
  obtain ⟨-, c, hc1, hc2⟩ := h
  let col : Sym2 (Fin 11) → ℝ := fun e => if h : PE e then c ⟨e, (mem_edge e).2 h⟩ else 0
  have col1 : ∀ e, PE e → 0 ≤ col e ∧ col e < r := by
    intro e he
    simp only [col, dif_pos he]
    exact hc1 _
  have col2 : ∀ e f, PE e → PE f → e ≠ f → (∃ v, v ∈ e ∧ v ∈ f) →
      1 ≤ |col e - col f| ∧ |col e - col f| ≤ r - 1 := by
    intro e f he hf hef hv
    simp only [col, dif_pos he, dif_pos hf]
    exact hc2 _ _ (by simpa using hef) hv
  let φ : Fin 53 ≃ {e : Sym2 (Fin 11) // PE e} := (Fintype.equivFinOfCardEq card_PE).symm
  let σ := Tuple.sort (fun i => col (φ i).1)
  let E : Fin 53 → Sym2 (Fin 11) := fun i => (φ (σ i)).1
  have Emono : Monotone (fun i => col (E i)) := Tuple.monotone_sort (fun i => col (φ i).1)
  have EP : ∀ i, PE (E i) := fun i => (φ (σ i)).2
  have Einj : Function.Injective E := fun i j h => σ.injective (φ.injective (Subtype.ext h))
  have Esurj : ∀ f, PE f → ∃ i, E i = f := by
    intro f hf
    refine ⟨σ.symm (φ.symm ⟨f, hf⟩), ?_⟩
    simp [E]
  let e : ℤ → Sym2 (Fin 11) := fun j => E (idx j)
  let g : ℤ → ℝ := fun j => col (e j) + r * ((j / 53 : ℤ) : ℝ)
  have eP : ∀ j, PE (e j) := fun j => EP _
  have hidx : ∀ i j, i < j → j < i + 53 → idx i ≠ idx j := by
    intro i j h1 h2 h3
    have := congrArg Fin.val h3
    simp only [idx] at this
    omega
  have hinj : ∀ i j, i < j → j < i + 53 → e i ≠ e j := fun i j h1 h2 h3 => hidx i j h1 h2 (Einj h3)
  have hrpos : 0 < r := by have := col1 _ (eP 0); linarith
  have hsurjp : ∀ p : ℤ, ∀ f, PE f → ∃ j, p ≤ j ∧ j < p + 53 ∧ e j = f := by
    intro p f hf
    obtain ⟨k, hk⟩ := Esurj f hf
    refine ⟨p + ((k.val : ℤ) - p) % 53, by omega, by omega, ?_⟩
    rw [← hk]
    show E (idx _) = E k
    congr 1
    apply Fin.ext
    simp only [idx]
    have := k.isLt
    omega
  -- same block / next block
  have hord : ∀ i j, i < j → j < i + 53 →
      (g j - g i = col (e j) - col (e i) ∧ col (e i) ≤ col (e j)) ∨ (g j - g i = col (e j) - col (e i) + r) := by
    intro i j h1 h2
    have : j / 53 = i / 53 ∨ j / 53 = i / 53 + 1 := by omega
    rcases this with h | h
    · left
      refine ⟨by simp only [g, h]; ring, ?_⟩
      apply Emono
      rw [Fin.le_def]
      simp only [idx]
      omega
    · right
      simp only [g, h]; push_cast; ring
  have hg : Monotone g := by
    apply monotone_int_of_le_succ
    intro n
    have a := col1 _ (eP n)
    have b := col1 _ (eP (n+1))
    rcases hord n (n+1) (by omega) (by omega) with ⟨h1, h2⟩ | h1 <;> linarith
  have hgp : ∀ j, g (j+53) = g j + r := by
    intro j
    have h1 : idx (j+53) = idx j := by apply Fin.ext; simp only [idx]; omega
    have h2 : (j+53)/53 = j/53 + 1 := by omega
    simp only [g, e, h1, h2]; push_cast; ring
  have hcc : ∀ i j, i < j → j < i + 53 → (∃ v, v ∈ e i ∧ v ∈ e j) → g i + 1 ≤ g j := by
    intro i j h1 h2 hv
    obtain ⟨a, b⟩ := col2 _ _ (eP i) (eP j) (hinj i j h1 h2) hv
    rcases hord i j h1 h2 with ⟨h3, h4⟩ | h3
    · rw [abs_of_nonpos (by linarith)] at a
      linarith
    · have := le_abs_self (col (e i) - col (e j))
      linarith
  have hdis := seq_real r hr g hg hgp e (fun j => (eP j).1) hcc
  refine comb e (fun j => (eP j).1) ?_ hinj (fun j => (eP j).2.1) (fun j => (eP j).2.2) ?_ hdis ?_
  · intro j
    show E _ = E _
    congr 1
    apply Fin.ext; simp only [idx]; omega
  · intro f h1 h2 h3
    obtain ⟨j, -, -, hj⟩ := hsurjp 0 f ⟨h1, h2, h3⟩
    exact ⟨j, hj⟩
  · intro x hx p
    refine ⟨(Finset.Ico p (p+53)).filter (fun j => x ∈ sup (e j)), ?_, ?_⟩
    · rw [← card_star x hx]
      apply Finset.card_bij (fun j _ => e j)
      · intro j hj
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨Finset.mem_univ _, eP j, hj.2⟩
      · intro i hi j hj hij
        rw [Finset.mem_filter, Finset.mem_Ico] at hi hj
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · exact hinj i j h (by omega) hij
        · exact hinj j i h (by omega) hij.symm
      · intro f hf
        rw [Finset.mem_filter] at hf
        obtain ⟨j, h1, h2, h3⟩ := hsurjp p f hf.2.1
        refine ⟨j, ?_, h3⟩
        rw [Finset.mem_filter, Finset.mem_Ico, h3]
        exact ⟨⟨h1, h2⟩, hf.2.2⟩
    · intro j
      rw [Finset.mem_filter, Finset.mem_Ico]
      tauto

def tab : Fin 11 → Fin 11 → ℤ := ![![0, 0, 5, 11, 29, 18, 8, 15, 1, 22, 26],
  ![0, 0, 8, 14, 0, 21, 11, 18, 4, 25, 29],
  ![5, 8, 0, 0, 26, 15, 2, 12, 30, 19, 23],
  ![11, 14, 0, 0, 3, 24, 17, 21, 7, 28, 0],
  ![29, 0, 26, 3, 0, 12, 23, 9, 20, 16, 6],
  ![18, 21, 15, 24, 12, 0, 5, 30, 27, 2, 9],
  ![8, 11, 2, 17, 23, 5, 0, 27, 14, 31, 20],
  ![15, 18, 12, 21, 9, 30, 27, 0, 24, 6, 3],
  ![1, 4, 30, 7, 20, 27, 14, 24, 0, 10, 17],
  ![22, 25, 19, 28, 16, 2, 31, 6, 10, 0, 13],
  ![26, 29, 23, 0, 6, 9, 20, 3, 17, 13, 0]]

theorem tab_symm : ∀ x y, tab x y = tab y x := by decide +kernel

def tabS (e : Sym2 (Fin 11)) : ℤ := Sym2.lift ⟨tab, tab_symm⟩ e

theorem tab_range : ∀ e, 0 ≤ tabS e ∧ tabS e < 32 := by decide +kernel

theorem tab_ok : ∀ x y z : Fin 11, PE s(x,y) → PE s(x,z) → y ≠ z →
    3 ≤ |tab x y - tab x z| ∧ |tab x y - tab x z| ≤ 29 := by decide +kernel

theorem upper : Colorable (deleted 11 {s((0 : Fin 11),1), s((2 : Fin 11),3)}) (32/3) := by
  refine ⟨by norm_num, fun e => (tabS e.1 : ℝ) / 3, ?_, ?_⟩
  · intro e
    obtain ⟨h1, h2⟩ := tab_range e.1
    have h1' : (0:ℝ) ≤ (tabS e.1 : ℝ) := by exact_mod_cast h1
    have h2' : (tabS e.1 : ℝ) < 32 := by exact_mod_cast h2
    constructor
    · positivity
    · linarith
  · rintro ⟨e, he⟩ ⟨f, hf⟩ hef ⟨v, hv1, hv2⟩
    rw [mem_edge] at he hf
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hv1
    obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 hv2
    have hyz : y ≠ z := by rintro rfl; exact hef rfl
    obtain ⟨h1, h2⟩ := tab_ok v y z he hf hyz
    have h1' : (3:ℝ) ≤ |(tab v y : ℝ) - tab v z| := by exact_mod_cast h1
    have h2' : |(tab v y : ℝ) - tab v z| ≤ 29 := by exact_mod_cast h2
    have h3 : (tabS s(v,y) : ℝ) / 3 - (tabS s(v,z) : ℝ) / 3 = ((tab v y : ℝ) - tab v z) / 3 := by
      simp only [tabS, Sym2.lift_mk]; ring
    show 1 ≤ |(tabS s(v,y) : ℝ) / 3 - (tabS s(v,z) : ℝ) / 3| ∧ |(tabS s(v,y) : ℝ) / 3 - (tabS s(v,z) : ℝ) / 3| ≤ 32/3 - 1
    rw [h3, abs_div, abs_of_pos (show (0:ℝ) < 3 by norm_num)]
    constructor <;> linarith

end Prove2MeCircularMinusEdges.Proof_index_eleven

open Prove2MeCircularMinusEdges.Proof_index_eleven

theorem Prove2MeCircularMinusEdges.index_eleven :
    circleIndex (deleted 11 {s((0 : Fin 11),1), s((2 : Fin 11),3)}) = (32 : ℝ)/3 := by
  apply le_antisymm
  · exact csInf_le ⟨32/3, fun r hr => lower r hr⟩ upper
  · exact le_csInf ⟨_, upper⟩ (fun r hr => lower r hr)
