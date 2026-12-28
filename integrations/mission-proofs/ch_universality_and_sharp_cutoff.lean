-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeErdosHajnalCountableCliques.Proof_ch_universality_and_sharp_cutoff.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeErdosHajnalCountableCliques

open Prove2MeErdosHajnalCountableCliques

namespace Prove2MeErdosHajnalCountableCliques.Proof_ch_universality_and_sharp_cutoff

abbrev Lab (V : Type*) := V × V × Finset V
abbrev WW (V : Type*) := Finset (V × Option (Lab V))

def Adj {V : Type*} (L : V → V → Option (Lab V)) (a b : V) : Prop := L a b ≠ none ∨ L b a ≠ none

def Tri {V : Type*} (L : V → V → Option (Lab V)) (b b' c : V) (lb lb' lc : Lab V) : Prop :=
  ∀ m, L b b' = some m → (b' = c ∨ L b' c ≠ none) → L b c ≠ none → b ∉ lc.2.2 →
    lb.1 = m.1 ∧ lb'.1 = m.2.1 ∧ lb.2.1 = lb'.2.1

def Leg {V : Type*} [LinearOrder V] (L : V → V → Option (Lab V)) (p : Set (V × Option (Lab V))) : Prop :=
  (∀ x l l', (x, l) ∈ p → (x, l') ∈ p → l = l') ∧
  (∀ x l, (x, some l) ∈ p → l.1 < x ∧ l.2.1 < x ∧ ∀ t ∈ l.2.2, t < x) ∧
  (∀ b b' c lb lb' lc, (b, some lb) ∈ p → (b', some lb') ∈ p → (c, some lc) ∈ p →
    Tri L b b' c lb lb' lc)

def Good {V : Type*} (L : V → V → Option (Lab V)) (B F : Set V) : Prop :=
  ∀ Z N : Finset V, (∀ z ∈ Z, z ∉ F) → ∃ x ∈ B, x ∉ N ∧ ∀ z ∈ Z, ¬ Adj L x z

def Av {V : Type*} (L : V → V → Option (Lab V)) (d r : WW V) (Z : Finset V) : Prop :=
  ∀ x l, (x, some l) ∈ d → (x, some l) ∉ r → ∀ z ∈ Z, ¬ Adj L x z

def Bd {V : Type*} [LinearOrder V] (y : V) : Set (V × Option (Lab V)) :=
  {e | e.1 < y ∧ ∀ l, e.2 = some l → l.1 < y ∧ l.2.1 < y ∧ ∀ t ∈ l.2.2, t < y}

theorem leg_mono {V : Type*} [LinearOrder V] {L : V → V → Option (Lab V)} {p q : Set (V × Option (Lab V))}
    (h : p ⊆ q) (hq : Leg L q) : Leg L p :=
  ⟨fun x l l' h1 h2 => hq.1 x l l' (h h1) (h h2), fun x l h1 => hq.2.1 x l (h h1),
   fun b b' c lb lb' lc h1 h2 h3 => hq.2.2 b b' c lb lb' lc (h h1) (h h2) (h h3)⟩

theorem leg_empty {V : Type*} [LinearOrder V] (L : V → V → Option (Lab V)) : Leg L ∅ :=
  ⟨by simp, by simp, by simp⟩

theorem prop_help (P1 Q1 P2 Q2 P3 Q3 : Prop) (h1 : P1 ∨ Q1) (h2 : P2 ∨ Q2) (h3 : P3 ∨ Q3)
    (i1 : P1 → ¬ Q1 → Q2 → ¬ P2 → False) (i2 : P2 → ¬ Q2 → Q1 → ¬ P1 → False)
    (i3 : P1 → ¬ Q1 → Q3 → ¬ P3 → False) (i4 : P3 → ¬ Q3 → Q1 → ¬ P1 → False)
    (i5 : P2 → ¬ Q2 → Q3 → ¬ P3 → False) (i6 : P3 → ¬ Q3 → Q2 → ¬ P2 → False) :
    (P1 ∧ P2 ∧ P3) ∨ (Q1 ∧ Q2 ∧ Q3) := by
  by_cases P1 <;> by_cases Q1 <;> by_cases P2 <;> by_cases Q2 <;> by_cases P3 <;> by_cases Q3 <;> simp_all

theorem leg_union {V : Type*} [LinearOrder V] {L : V → V → Option (Lab V)} {p q : Set (V × Option (Lab V))}
    (hp : Leg L p) (hq : Leg L q)
    (hf : ∀ x l l', (x, l) ∈ p → (x, l') ∈ q → l = l')
    (ha : ∀ x l x' l', (x, some l) ∈ p → (x, some l) ∉ q → (x', some l') ∈ q → (x', some l') ∉ p →
      ¬ Adj L x x') : Leg L (p ∪ q) := by
  have fn : ∀ x l l', (x, l) ∈ p ∪ q → (x, l') ∈ p ∪ q → l = l' := by
    rintro x l l' (h1 | h1) (h2 | h2)
    · exact hp.1 x l l' h1 h2
    · exact hf x l l' h1 h2
    · exact (hf x l' l h2 h1).symm
    · exact hq.1 x l l' h1 h2
  refine ⟨fn, ?_, ?_⟩
  · rintro x l (h1 | h1)
    · exact hp.2.1 x l h1
    · exact hq.2.1 x l h1
  · intro b b' c lb lb' lc h1 h2 h3 m hm hbc hc ht
    have a1 : Adj L b b' := Or.inl (by simp [hm])
    have a2 : Adj L b c := Or.inl hc
    have key := prop_help ((b, some lb) ∈ p) ((b, some lb) ∈ q) ((b', some lb') ∈ p) ((b', some lb') ∈ q)
      ((c, some lc) ∈ p) ((c, some lc) ∈ q) h1 h2 h3
      (fun u1 u2 u3 u4 => ha _ _ _ _ u1 u2 u3 u4 a1)
      (fun u1 u2 u3 u4 => ha _ _ _ _ u1 u2 u3 u4 a1.symm)
      (fun u1 u2 u3 u4 => ha _ _ _ _ u1 u2 u3 u4 a2)
      (fun u1 u2 u3 u4 => ha _ _ _ _ u1 u2 u3 u4 a2.symm)
      (fun u1 u2 u3 u4 => by
        rcases hbc with h | h
        · subst h
          rw [fn _ _ _ h2 h3] at u1
          exact u4 u1
        · exact ha _ _ _ _ u1 u2 u3 u4 (Or.inl h))
      (fun u1 u2 u3 u4 => by
        rcases hbc with h | h
        · subst h
          rw [fn _ _ _ h2 h3] at u3
          exact u2 u3
        · exact ha _ _ _ _ u1 u2 u3 u4 (Or.inr h))
    rcases key with ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩
    · exact hp.2.2 b b' c lb lb' lc k1 k2 k3 m hm hbc hc ht
    · exact hq.2.2 b b' c lb lb' lc k1 k2 k3 m hm hbc hc ht

theorem leg_nones {V : Type*} [LinearOrder V] {L : V → V → Option (Lab V)} {p q : Set (V × Option (Lab V))}
    (hp : Leg L p) (hq : ∀ e ∈ q, e.2 = none) (hd : ∀ e ∈ q, ∀ l, (e.1, l) ∈ p → l = none) :
    Leg L (p ∪ q) := by
  apply leg_union hp
  · refine ⟨fun x l l' h1 h2 => (hq _ h1).trans (hq _ h2).symm, fun x l h => ?_, fun b b' c lb lb' lc h => ?_⟩
    · have := hq _ h; simp at this
    · have := hq _ h; simp at this
  · intro x l l' h1 h2
    exact (hd _ h2 l h1).trans (hq _ h2).symm
  · intro x l x' l' _ _ h
    have := hq _ h; simp at this

theorem fin_countable {T : Type*} {A : Set T} (hA : A.Countable) : Countable {Z : Finset T // ∀ z ∈ Z, z ∈ A} := by
  have : ({Z : Set T | Z.Finite ∧ Z ⊆ A}).Countable := Set.countable_setOf_finite_subset hA
  have := this.to_subtype
  let f : {Z : Finset T // ∀ z ∈ Z, z ∈ A} → {Z : Set T | Z.Finite ∧ Z ⊆ A} :=
    fun Z => ⟨(Z.1 : Set T), Z.1.finite_toSet, fun z hz => Z.2 z (by simpa using hz)⟩
  refine Function.Injective.countable (f := f) ?_
  intro a b h
  have := congrArg Subtype.val h
  exact Subtype.ext (Finset.coe_injective this)

theorem bd_countable {V : Type*} [LinearOrder V] (hc : ∀ y : V, (Set.Iio y).Countable) (y : V) :
    (Bd y).Countable := by
  have h1 := (hc y).to_subtype
  have h2 := fin_countable (hc y)
  let f : Set.Iio y × Option (Set.Iio y × Set.Iio y × {Z : Finset V // ∀ z ∈ Z, z ∈ Set.Iio y}) → V × Option (Lab V) :=
    fun e => (e.1.1, e.2.map fun l => (l.1.1, l.2.1.1, l.2.2.1))
  refine (Set.countable_range f).mono ?_
  rintro ⟨x, l⟩ ⟨h, h'⟩
  cases l with
  | none => exact ⟨(⟨x, h⟩, none), rfl⟩
  | some l =>
    obtain ⟨a, b, c⟩ := h' l rfl
    exact ⟨(⟨x, h⟩, some (⟨_, a⟩, ⟨_, b⟩, ⟨_, c⟩)), rfl⟩

theorem generic_seq {W ι : Type*} [Countable ι] (P : Finset W → Prop) (h0 : P ∅) (D : ι → Finset W → Prop)
    (hD : ∀ i p, P p → ∃ q, p ⊆ q ∧ P q ∧ D i q) :
    ∃ s : ℕ → Finset W, Monotone s ∧ (∀ n, P (s n)) ∧ ∀ i, ∃ n, D i (s n) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨fun _ => ∅, monotone_const, fun _ => h0, fun i => isEmptyElim i⟩
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  choose! f hf using hD
  let s : ℕ → Finset W := fun n => Nat.rec ∅ (fun n p => f (e n) p) n
  have hs : ∀ n, P (s n) := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih => exact (hf (e n) _ ih).2.1
  refine ⟨s, monotone_nat_of_le_succ fun n => (hf (e n) _ (hs n)).1, hs, fun i => ?_⟩
  obtain ⟨n, rfl⟩ := he i
  exact ⟨n+1, (hf (e n) _ (hs n)).2.2⟩

def S1 {V : Type*} [LinearOrder V] (eD : V → Set (WW V)) (L : V → V → Option (Lab V)) (g : V → Option (Lab V))
    (ξ δ : V) (r : WW V) (Z : Finset V) : Prop :=
  Leg L (r : Set _) → (∀ e ∈ r, e.1 < δ) →
  (∀ r' : WW V, r ⊆ r' → Leg L (r' : Set _) → (∀ e ∈ r', e.1 < δ) →
    ∃ d ∈ eD ξ, r' ⊆ d ∧ Leg L (d : Set _) ∧ (∀ e ∈ d, e.1 < δ) ∧ Av L d r' Z) →
  ∃ d ∈ eD ξ, r ⊆ d ∧ Leg L (d : Set _) ∧ (∀ e ∈ d, e.1 < δ) ∧ Av L d r Z ∧
    ∀ x l, (x, some l) ∈ d → (x, some l) ∉ r → g x = none

def BB {V : Type*} (eB : V → Set V) (L : V → V → Option (Lab V)) (ξ : V) (g0 : WW V) : Set V :=
  {x | x ∈ eB ξ ∧ ∀ e ∈ g0, L x e.1 = e.2}

def FF {V : Type*} [LinearOrder V] (β : V) (F0 : Finset V) : Set V := {x | x < β ∨ x ∈ F0}

def S2 {V : Type*} [LinearOrder V] (eB : V → Set V) (L : V → V → Option (Lab V)) (y : V) (g : V → Option (Lab V))
    (ξ β : V) (F0 : Finset V) (g0 : WW V) (Z N : Finset V) (l : Option (Lab V)) : Prop :=
  (∀ x ∈ BB eB L ξ g0, x < y) → Good L (BB eB L ξ g0) (FF β F0) → (∀ z ∈ Z, z ∉ FF β F0) →
  (l = none ∨ ∀ x ∈ BB eB L ξ g0, Leg L (insert (x, l) {e | g e.1 = e.2 ∧ e.1 ∈ FF β F0})) →
  ∃ x ∈ BB eB L ξ g0, x ∉ N ∧ (∀ z ∈ Z, ¬ Adj L x z) ∧ g x = l

def S3 {V : Type*} [LinearOrder V] (eD : V → Set (WW V)) (L : V → V → Option (Lab V)) (y : V)
    (g : V → Option (Lab V)) (ξ : V) : Prop :=
  (∀ p : WW V, Leg L (p : Set _) → (∀ e ∈ p, e.1 < y) →
    ∃ d ∈ eD ξ, (∀ e ∈ d, e.1 < y) ∧ Leg L ((p : Set _) ∪ (d : Set _))) →
  ∃ d ∈ eD ξ, ∀ e ∈ d, g e.1 = e.2

def Step {V : Type*} [LinearOrder V] (eB : V → Set V) (eD : V → Set (WW V)) (L : V → V → Option (Lab V)) (y : V)
    (g : V → Option (Lab V)) : Prop :=
  (∀ x, g x ≠ none → x < y) ∧ Leg L {e | g e.1 = e.2} ∧
  (∀ ξ < y, ∀ δ < y, ∀ r : WW V, (∀ e ∈ r, e ∈ Bd y) → ∀ Z : Finset V, (∀ z ∈ Z, z < y) → S1 eD L g ξ δ r Z) ∧
  (∀ ξ < y, ∀ β ≤ y, ∀ F0 : Finset V, (∀ z ∈ F0, z < y) → ∀ g0 : WW V, (∀ e ∈ g0, e ∈ Bd y) →
    ∀ Z : Finset V, (∀ z ∈ Z, z < y) → ∀ N : Finset V, (∀ z ∈ N, z < y) →
    ∀ x0 l, (x0, l) ∈ Bd y → S2 eB L y g ξ β F0 g0 Z N l) ∧
  (∀ ξ < y, S3 eD L y g ξ)

theorem dens1 {V : Type*} [LinearOrder V] (eD : V → Set (WW V)) (L : V → V → Option (Lab V)) (y ξ δ : V)
    (hδ : δ < y) (r : WW V) (Z : Finset V) (hr : Leg L (r : Set _)) (hrδ : ∀ e ∈ r, e.1 < δ)
    (H : ∀ r' : WW V, r ⊆ r' → Leg L (r' : Set _) → (∀ e ∈ r', e.1 < δ) →
      ∃ d ∈ eD ξ, r' ⊆ d ∧ Leg L (d : Set _) ∧ (∀ e ∈ d, e.1 < δ) ∧ Av L d r' Z)
    (p : WW V) (hp : Leg L (p : Set _)) (hpy : ∀ e ∈ p, e.1 < y) :
    ∃ q : WW V, p ⊆ q ∧ (Leg L (q : Set _) ∧ ∀ e ∈ q, e.1 < y) ∧
      ∃ d ∈ eD ξ, r ⊆ d ∧ Leg L (d : Set _) ∧ (∀ e ∈ d, e.1 < δ) ∧ Av L d r Z ∧
      ∀ x l, (x, some l) ∈ d → (x, some l) ∉ r → (x, none) ∈ q := by
  classical
  obtain ⟨d, hd, hrd, hdL, hdδ, hAv⟩ := H
    (r ∪ (((p.image Prod.fst).filter (fun e => e < δ ∧ e ∉ r.image Prod.fst)).image (fun e => (e, none))))
    Finset.subset_union_left
    (by
      rw [Finset.coe_union]
      apply leg_nones hr
      · intro e he
        simp only [Finset.coe_image, Finset.coe_filter, Set.mem_image] at he
        obtain ⟨a, _, rfl⟩ := he; rfl
      · intro e he l hl
        simp only [Finset.coe_image, Finset.coe_filter, Set.mem_image] at he
        obtain ⟨a, ⟨_, _, h⟩, rfl⟩ := he
        exact absurd (Finset.mem_image_of_mem Prod.fst (Finset.mem_coe.1 hl)) h)
    (by
      intro e he
      rcases Finset.mem_union.1 he with he | he
      · exact hrδ e he
      · obtain ⟨a, h, rfl⟩ := Finset.mem_image.1 he
        exact (Finset.mem_filter.1 h).2.1)
  refine ⟨p ∪ (((d.image Prod.fst).filter (fun e => e ∉ p.image Prod.fst)).image (fun e => (e, none))),
    Finset.subset_union_left, ⟨?_, ?_⟩, d, hd, Finset.subset_union_left.trans hrd, hdL, hdδ, ?_, ?_⟩
  · rw [Finset.coe_union]
    apply leg_nones hp
    · intro e he
      simp only [Finset.coe_image, Finset.coe_filter, Set.mem_image] at he
      obtain ⟨a, _, rfl⟩ := he; rfl
    · intro e he l hl
      simp only [Finset.coe_image, Finset.coe_filter, Set.mem_image] at he
      obtain ⟨a, ⟨_, h⟩, rfl⟩ := he
      exact absurd (Finset.mem_image_of_mem Prod.fst (Finset.mem_coe.1 hl)) h
  · intro e he
    rcases Finset.mem_union.1 he with he | he
    · exact hpy e he
    · obtain ⟨a, h, rfl⟩ := Finset.mem_image.1 he
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 h).1
      exact (hdδ b hb).trans hδ
  · intro x l h1 h2 z hz
    refine hAv x l h1 ?_ z hz
    intro h
    rcases Finset.mem_union.1 h with h | h
    · exact h2 h
    · obtain ⟨a, _, h⟩ := Finset.mem_image.1 h
      simp at h
  · intro x l h1 h2
    apply Finset.mem_union_right
    refine Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨_, h1, rfl⟩, fun hx => ?_⟩, rfl⟩
    by_cases hxr : x ∈ r.image Prod.fst
    · obtain ⟨⟨x', l'⟩, h3, h4⟩ := Finset.mem_image.1 hxr
      simp only at h4; subst h4
      have := hdL.1 _ _ _ h1 (hrd (Finset.mem_union_left _ h3))
      rw [← this] at h3; exact h2 h3
    · have : (x, none) ∈ d := hrd (Finset.mem_union_right _ (Finset.mem_image.2
        ⟨x, Finset.mem_filter.2 ⟨hx, hdδ _ h1, hxr⟩, rfl⟩))
      have := hdL.1 _ _ _ h1 this
      simp at this

theorem dens2 {V : Type*} [LinearOrder V] (B F : Set V) (L : V → V → Option (Lab V)) (y : V)
    (Z N : Finset V) (l : Option (Lab V)) (hB : ∀ x ∈ B, x < y) (hG : Good L B F) (hZ : ∀ z ∈ Z, z ∉ F)
    (p : WW V) (hp : Leg L (p : Set _)) (hpy : ∀ e ∈ p, e.1 < y) :
    ∃ q : WW V, p ⊆ q ∧ (Leg L (q : Set _) ∧ ∀ e ∈ q, e.1 < y) ∧
      ((l ≠ none ∧ ∃ x ∈ B, ∃ s ⊆ q, (∀ e ∈ s, e.1 ∈ F) ∧ ¬ Leg L (insert (x, l) (s : Set _))) ∨
        ∃ x ∈ B, x ∉ N ∧ (∀ z ∈ Z, ¬ Adj L x z) ∧ (x, l) ∈ q) := by
  classical
  by_cases hbad : (l ≠ none ∧ ∃ x ∈ B, ∃ s ⊆ p, (∀ e ∈ s, e.1 ∈ F) ∧ ¬ Leg L (insert (x, l) (s : Set _)))
  · exact ⟨p, subset_rfl, ⟨hp, hpy⟩, Or.inl hbad⟩
  obtain ⟨x, hxB, hxN, hxZ⟩ := hG (Z ∪ (p.image Prod.fst).filter (fun e => e ∉ F)) (N ∪ p.image Prod.fst) (by
    intro z hz
    rcases Finset.mem_union.1 hz with h | h
    · exact hZ z h
    · exact (Finset.mem_filter.1 h).2)
  have hxp : ∀ l', (x, l') ∉ p := fun l' h => hxN (Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.fst h))
  refine ⟨p ∪ {(x, l)}, Finset.subset_union_left, ⟨?_, ?_⟩, Or.inr ⟨x, hxB, fun h => hxN (Finset.mem_union_left _ h),
    fun z hz => hxZ z (Finset.mem_union_left _ hz), by simp⟩⟩
  · rw [Finset.coe_union, Finset.coe_singleton]
    by_cases hl : l = none
    · apply leg_nones hp
      · rintro e rfl; exact hl
      · rintro e rfl l' h; exact absurd h (hxp l')
    · have h1 : Leg L (insert (x, l) ((p.filter (fun e => e.1 ∈ F) : WW V) : Set _)) := by
        by_contra hcon
        exact hbad ⟨hl, x, hxB, _, Finset.filter_subset _ _, fun e he => (Finset.mem_filter.1 he).2, hcon⟩
      refine leg_mono ?_ (leg_union hp h1 ?_ ?_)
      · rintro e (he | he)
        · exact Or.inl he
        · exact Or.inr (Or.inl he)
      · rintro a la lb h (h' | h')
        · simp only [Prod.mk.injEq] at h'
          rw [h'.1] at h; exact absurd h (hxp _)
        · exact hp.1 _ _ _ h (Finset.filter_subset _ _ h')
      · rintro a la b lb h2 h3 (h4 | h4) h5 hadj
        · simp only [Prod.mk.injEq] at h4
          have haF : a ∉ F := fun haF => h3 (Or.inr (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨h2, haF⟩)))
          refine hxZ a (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem Prod.fst h2, haF⟩)) ?_
          rw [← h4.1]; exact hadj.symm
        · exact h5 (Finset.filter_subset _ _ h4)
  · intro e he
    rcases Finset.mem_union.1 he with he | he
    · exact hpy e he
    · rw [Finset.mem_singleton.1 he]; exact hB x hxB

theorem step_exists {V : Type*} [LinearOrder V] (hc : ∀ y : V, (Set.Iio y).Countable)
    (eB : V → Set V) (eD : V → Set (WW V)) (L : V → V → Option (Lab V)) (y : V) :
    ∃ g, Step eB eD L y g := by
  classical
  have c1 := (hc y).to_subtype
  have c2 := fin_countable (hc y)
  have c3 := (bd_countable hc y).to_subtype
  have c4 := fin_countable (bd_countable hc y)
  have c5 : Countable (Set.Iic y) := by
    have : (Set.Iic y).Countable := by
      rw [← Set.Iio_insert]; exact (hc y).insert y
    exact this.to_subtype
  let ι := (Set.Iio y × Set.Iio y × {r : WW V // ∀ e ∈ r, e ∈ Bd y} × {Z : Finset V // ∀ z ∈ Z, z ∈ Set.Iio y}) ⊕
    (Set.Iio y × Set.Iic y × {Z : Finset V // ∀ z ∈ Z, z ∈ Set.Iio y} × {r : WW V // ∀ e ∈ r, e ∈ Bd y} ×
      {Z : Finset V // ∀ z ∈ Z, z ∈ Set.Iio y} × {Z : Finset V // ∀ z ∈ Z, z ∈ Set.Iio y} × Bd y) ⊕ Set.Iio y
  let D : ι → WW V → Prop := fun i q => match i with
    | Sum.inl (ξ, δ, r, Z) => Leg L (r.1 : Set _) → (∀ e ∈ r.1, e.1 < δ.1) →
        (∀ r' : WW V, r.1 ⊆ r' → Leg L (r' : Set _) → (∀ e ∈ r', e.1 < δ.1) →
          ∃ d ∈ eD ξ.1, r' ⊆ d ∧ Leg L (d : Set _) ∧ (∀ e ∈ d, e.1 < δ.1) ∧ Av L d r' Z.1) →
        ∃ d ∈ eD ξ.1, r.1 ⊆ d ∧ Leg L (d : Set _) ∧ (∀ e ∈ d, e.1 < δ.1) ∧ Av L d r.1 Z.1 ∧
          ∀ x l, (x, some l) ∈ d → (x, some l) ∉ r.1 → (x, none) ∈ q
    | Sum.inr (Sum.inl (ξ, β, F0, g0, Z, N, l)) =>
        (∀ x ∈ BB eB L ξ.1 g0.1, x < y) → Good L (BB eB L ξ.1 g0.1) (FF β.1 F0.1) → (∀ z ∈ Z.1, z ∉ FF β.1 F0.1) →
        ((l.1.2 ≠ none ∧ ∃ x ∈ BB eB L ξ.1 g0.1, ∃ s ⊆ q, (∀ e ∈ s, e.1 ∈ FF β.1 F0.1) ∧ ¬ Leg L (insert (x, l.1.2) (s : Set _))) ∨
        ∃ x ∈ BB eB L ξ.1 g0.1, x ∉ N.1 ∧ (∀ z ∈ Z.1, ¬ Adj L x z) ∧ (x, l.1.2) ∈ q)
    | Sum.inr (Sum.inr ξ) => (∀ p : WW V, Leg L (p : Set _) → (∀ e ∈ p, e.1 < y) →
        ∃ d ∈ eD ξ.1, (∀ e ∈ d, e.1 < y) ∧ Leg L ((p : Set _) ∪ (d : Set _))) → ∃ d ∈ eD ξ.1, d ⊆ q
  obtain ⟨s, hsm, hsP, hsD⟩ := generic_seq (ι := ι) (fun p : WW V => Leg L (p : Set _) ∧ ∀ e ∈ p, e.1 < y)
    ⟨by simpa using leg_empty L, by simp⟩ D (by
      rintro (⟨ξ, δ, r, Z⟩ | ⟨ξ, β, F0, g0, Z, N, l⟩ | ξ) p ⟨hp, hpy⟩
      · by_cases h : Leg L (r.1 : Set _) ∧ (∀ e ∈ r.1, e.1 < δ.1) ∧
          (∀ r' : WW V, r.1 ⊆ r' → Leg L (r' : Set _) → (∀ e ∈ r', e.1 < δ.1) →
          ∃ d ∈ eD ξ.1, r' ⊆ d ∧ Leg L (d : Set _) ∧ (∀ e ∈ d, e.1 < δ.1) ∧ Av L d r' Z.1)
        · obtain ⟨q, h1, h2, h3⟩ := dens1 eD L y ξ.1 δ.1 δ.2 r.1 Z.1 h.1 h.2.1 h.2.2 p hp hpy
          exact ⟨q, h1, h2, fun _ _ _ => h3⟩
        · exact ⟨p, subset_rfl, ⟨hp, hpy⟩, fun a b c => absurd ⟨a, b, c⟩ h⟩
      · by_cases h : (∀ x ∈ BB eB L ξ.1 g0.1, x < y) ∧ Good L (BB eB L ξ.1 g0.1) (FF β.1 F0.1) ∧ (∀ z ∈ Z.1, z ∉ FF β.1 F0.1)
        · obtain ⟨q, h1, h2, h3⟩ := dens2 (BB eB L ξ.1 g0.1) (FF β.1 F0.1) L y Z.1 N.1 l.1.2 h.1 h.2.1 h.2.2 p hp hpy
          exact ⟨q, h1, h2, fun _ _ _ => h3⟩
        · exact ⟨p, subset_rfl, ⟨hp, hpy⟩, fun a b c => absurd ⟨a, b, c⟩ h⟩
      · by_cases h : (∀ p : WW V, Leg L (p : Set _) → (∀ e ∈ p, e.1 < y) →
          ∃ d ∈ eD ξ.1, (∀ e ∈ d, e.1 < y) ∧ Leg L ((p : Set _) ∪ (d : Set _)))
        · obtain ⟨d, h1, h2, h3⟩ := h p hp hpy
          refine ⟨p ∪ d, Finset.subset_union_left, ⟨by rw [Finset.coe_union]; exact h3, ?_⟩,
            fun _ => ⟨d, h1, Finset.subset_union_right⟩⟩
          intro e he
          rcases Finset.mem_union.1 he with he | he
          · exact hpy e he
          · exact h2 e he
        · exact ⟨p, subset_rfl, ⟨hp, hpy⟩, fun a => absurd a h⟩)
  let g : V → Option (Lab V) := fun x => if h : ∃ l : Lab V, ∃ n, (x, some l) ∈ s n then some h.choose else none
  have hg1 : ∀ x l, g x = some l → ∃ n, (x, some l) ∈ s n := by
    intro x l h
    by_cases h' : ∃ l : Lab V, ∃ n, (x, some l) ∈ s n
    · have : g x = some h'.choose := dif_pos h'
      rw [this] at h
      rw [← Option.some.inj h]; exact h'.choose_spec
    · have : g x = none := dif_neg h'
      simp [this] at h
  have hg2 : ∀ n x l, (x, l) ∈ s n → g x = l := by
    intro n x l h
    have fn : ∀ l', g x = some l' → l = some l' := by
      intro l' h'
      obtain ⟨m, hm⟩ := hg1 x l' h'
      exact (hsP (max n m)).1.1 x _ _ (hsm (le_max_left n m) h) (hsm (le_max_right n m) hm)
    cases hgx : g x with
    | some l' => exact (fn l' hgx).symm
    | none =>
      cases l with
      | none => rfl
      | some l =>
        have h' : ∃ l : Lab V, ∃ n, (x, some l) ∈ s n := ⟨l, n, h⟩
        have : g x = some h'.choose := dif_pos h'
        simp [this] at hgx
  refine ⟨g, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1 hx
    obtain ⟨n, hn⟩ := hg1 x l hl
    exact (hsP n).2 _ hn
  · intro x l l' h1 h2
    exact h1.symm.trans h2
  · intro x l h
    obtain ⟨n, hn⟩ := hg1 x l h
    exact (hsP n).1.2.1 _ _ hn
  · intro b b' c lb lb' lc h1 h2 h3
    obtain ⟨n1, hn1⟩ := hg1 _ _ h1
    obtain ⟨n2, hn2⟩ := hg1 _ _ h2
    obtain ⟨n3, hn3⟩ := hg1 _ _ h3
    exact (hsP (max n1 (max n2 n3))).1.2.2 _ _ _ _ _ _ (hsm (le_max_left _ _) hn1)
      (hsm ((le_max_left _ _).trans (le_max_right _ _)) hn2) (hsm ((le_max_right _ _).trans (le_max_right _ _)) hn3)
  · intro ξ hξ δ hδ r hr Z hZ a b c
    obtain ⟨n, hn⟩ := hsD (Sum.inl (⟨ξ, hξ⟩, ⟨δ, hδ⟩, ⟨r, hr⟩, ⟨Z, hZ⟩))
    obtain ⟨d, h1, h2, h3, h4, h5, h6⟩ := hn a b c
    exact ⟨d, h1, h2, h3, h4, h5, fun x l u v => hg2 n _ _ (h6 x l u v)⟩
  · intro ξ hξ β hβ F0 hF0 g0 hg0 Z hZ N hN x0 l hl a b c d
    obtain ⟨n, hn⟩ := hsD (Sum.inr (Sum.inl (⟨ξ, hξ⟩, ⟨β, hβ⟩, ⟨F0, hF0⟩, ⟨g0, hg0⟩, ⟨Z, hZ⟩, ⟨N, hN⟩, ⟨_, hl⟩)))
    rcases hn a b c with ⟨h1, x, hx, t, ht, h2, h3⟩ | ⟨x, h1, h2, h3, h4⟩
    · rcases d with d | d
      · exact absurd d h1
      · refine absurd (leg_mono ?_ (d x hx)) h3
        apply Set.insert_subset_insert
        intro e he
        exact ⟨hg2 n _ _ (ht he), h2 e he⟩
    · exact ⟨x, h1, h2, h3, hg2 n _ _ h4⟩
  · intro ξ hξ a
    obtain ⟨n, hn⟩ := hsD (Sum.inr (Sum.inr ⟨ξ, hξ⟩))
    obtain ⟨d, h1, h2⟩ := hn a
    exact ⟨d, h1, fun e he => hg2 n _ _ (h2 he)⟩

def Lr {V : Type*} [LinearOrder V] (L : V → V → Option (Lab V)) (y : V) : V → V → Option (Lab V) :=
  fun x z => if z < y then L x z else none

theorem rec_exists {V : Type*} [LinearOrder V] [WellFoundedLT V] (hc : ∀ y : V, (Set.Iio y).Countable)
    (eB : V → Set V) (eD : V → Set (WW V)) :
    ∃ L : V → V → Option (Lab V), ∀ y, Step eB eD (Lr L y) y (fun x => L x y) := by
  classical
  let F : ∀ y : V, (∀ z : V, z < y → (V → Option (Lab V))) → (V → Option (Lab V)) := fun y f =>
    (step_exists hc eB eD (fun x z => if h : z < y then f z h x else none) y).choose
  let col : V → V → Option (Lab V) := (wellFounded_lt (α := V)).fix F
  refine ⟨fun x y => col y x, fun y => ?_⟩
  have h := (step_exists hc eB eD (fun x z => if h : z < y then col z x else none) y).choose_spec
  have h2 : col y = F y (fun z _ => col z) := (wellFounded_lt (α := V)).fix_eq F y
  have h3 : (fun x => col y x) = (step_exists hc eB eD (fun x z => if h : z < y then col z x else none) y).choose := h2
  rw [h3]
  convert h using 1
  funext x z
  by_cases hz : z < y <;> simp [Lr, hz]

theorem adj_of_Lr {V : Type*} [LinearOrder V] {L : V → V → Option (Lab V)} {y a b : V}
    (h : Adj (Lr L y) a b) : Adj L a b := by
  rcases h with h | h
  · left; intro h'; apply h; simp [Lr, h']
  · right; intro h'; apply h; simp [Lr, h']

theorem adj_Lr {V : Type*} [LinearOrder V] {L : V → V → Option (Lab V)} {y a b : V} (ha : a < y) (hb : b < y) :
    Adj (Lr L y) a b ↔ Adj L a b := by simp [Adj, Lr, ha, hb]

theorem leg_Lr {V : Type*} [LinearOrder V] {L : V → V → Option (Lab V)} {y : V} {p : Set (V × Option (Lab V))}
    (h : ∀ e ∈ p, e.1 < y) : Leg (Lr L y) p ↔ Leg L p := by
  unfold Leg
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro H b b' c lb lb' lc h1 h2 h3
    have := H b b' c lb lb' lc h1 h2 h3
    have k2 := h _ h2
    have k3 := h _ h3
    simpa [Tri, Lr, show b' < y from k2, show c < y from k3] using this
  · intro H b b' c lb lb' lc h1 h2 h3
    have := H b b' c lb lb' lc h1 h2 h3
    have k2 := h _ h2
    have k3 := h _ h3
    simpa [Tri, Lr, show b' < y from k2, show c < y from k3] using this

theorem BB_Lr {V : Type*} [LinearOrder V] {eB : V → Set V} {L : V → V → Option (Lab V)} {y ξ : V} {g0 : WW V}
    (h : ∀ e ∈ g0, e ∈ Bd y) : BB eB (Lr L y) ξ g0 = BB eB L ξ g0 := by
  ext x
  refine and_congr_right fun _ => ?_
  refine forall_congr' fun e => forall_congr' fun he => ?_
  simp [Lr, (h e he).1]

theorem L_up {V : Type*} [LinearOrder V] {eB : V → Set V} {eD : V → Set (WW V)} {L : V → V → Option (Lab V)}
    (hL : ∀ y, Step eB eD (Lr L y) y (fun x => L x y)) {a b : V} (h : L a b ≠ none) : a < b :=
  (hL b).1 a h

theorem type_leg {V : Type*} [LinearOrder V] {eB : V → Set V} {eD : V → Set (WW V)} {L : V → V → Option (Lab V)}
    (hL : ∀ y, Step eB eD (Lr L y) y (fun x => L x y)) (y : V) : Leg L {e | L e.1 y = e.2 ∧ e.1 < y} := by
  rw [← leg_Lr (y := y) (fun e he => he.2)]
  exact leg_mono (fun e he => he.1) (hL y).2.1

theorem pres {V : Type*} [LinearOrder V] [WellFoundedLT V] [NoMaxOrder V] {eB : V → Set V} {eD : V → Set (WW V)}
    {L : V → V → Option (Lab V)}
    (hL : ∀ y, Step eB eD (Lr L y) y (fun x => L x y)) (ξ β y1 : V) (F0 : Finset V) (g0 : WW V)
    (h1 : ξ ≤ y1) (h2 : β ≤ y1) (h3 : ∀ z ∈ F0, z ≤ y1) (h4 : ∀ e ∈ g0, ∀ m > y1, e ∈ Bd m)
    (h5 : ∀ x ∈ BB eB L ξ g0, x ≤ y1)
    (base : ∀ Z N : Finset V, (∀ z ∈ Z, z ∉ FF β F0) → (∀ z ∈ Z, z ≤ y1) →
      ∃ x ∈ BB eB L ξ g0, x ∉ N ∧ ∀ z ∈ Z, ¬ Adj L x z) : Good L (BB eB L ξ g0) (FF β F0) := by
  classical
  have claim : ∀ y, ∀ Z N : Finset V, (∀ z ∈ Z, z ∉ FF β F0) → (∀ z ∈ Z, z < y) →
      ∃ x ∈ BB eB L ξ g0, x ∉ N ∧ ∀ z ∈ Z, ¬ Adj L x z := by
    intro y
    induction y using WellFoundedLT.induction with
    | ind y ih =>
    intro Z N hZF hZy
    by_cases hb : ∀ z ∈ Z, z ≤ y1
    · exact base Z N hZF hb
    push Not at hb
    obtain ⟨z0, hz0, hz01⟩ := hb
    obtain ⟨m, hmZ, hmax⟩ : ∃ m ∈ Z, ∀ z ∈ Z, z ≤ m :=
      ⟨Z.max' ⟨z0, hz0⟩, Z.max'_mem _, fun z hz => Z.le_max' z hz⟩
    have hm1 : y1 < m := hz01.trans_le (hmax z0 hz0)
    have hs := (hL m).2.2.2.1 ξ (h1.trans_lt hm1) β (h2.trans hm1.le) F0 (fun z hz => (h3 z hz).trans_lt hm1) g0
      (fun e he => h4 e he m hm1) (Z.erase m)
      (fun z hz => lt_of_le_of_ne (hmax z (Finset.mem_of_mem_erase hz)) (Finset.ne_of_mem_erase hz))
      (N.filter (fun z => z < m)) (fun z hz => (Finset.mem_filter.1 hz).2) ξ none
      ⟨h1.trans_lt hm1, by simp⟩
    unfold S2 at hs
    rw [BB_Lr (fun e he => h4 e he m hm1)] at hs
    obtain ⟨x, hx, hxN, hxZ, hxm⟩ := hs (fun x hx => (h5 x hx).trans_lt hm1) (by
        intro Z' N' hZ'
        obtain ⟨x, hx, hxN, hxZ⟩ := ih m (hZy m hmZ) (Z'.filter (fun z => z < m)) N'
          (fun z hz => hZ' z (Finset.mem_filter.1 hz).1) (fun z hz => (Finset.mem_filter.1 hz).2)
        refine ⟨x, hx, hxN, fun z hz hadj => ?_⟩
        by_cases hzm : z < m
        · exact hxZ z (Finset.mem_filter.2 ⟨hz, hzm⟩) (adj_of_Lr hadj)
        · rcases hadj with hadj | hadj
          · simp [Lr, hzm] at hadj
          · have : z < x := L_up hL (a := z) (b := x) (by intro h'; apply hadj; simp [Lr, h'])
            exact hzm (this.trans ((h5 x hx).trans_lt hm1)))
      (fun z hz => hZF z (Finset.mem_of_mem_erase hz)) (Or.inl rfl)
    have hxm' := (h5 x hx).trans_lt hm1
    refine ⟨x, hx, fun h => hxN (Finset.mem_filter.2 ⟨h, hxm'⟩), fun z hz hadj => ?_⟩
    rcases eq_or_ne z m with rfl | hzm
    · rcases hadj with hadj | hadj
      · exact hadj hxm
      · exact absurd (L_up hL hadj) (not_lt.2 hxm'.le)
    · exact hxZ z (Finset.mem_erase.2 ⟨hzm, hz⟩)
        ((adj_Lr hxm' (lt_of_le_of_ne (hmax z hz) hzm)).2 hadj)
  intro Z N hZ
  haveI : Nonempty V := ⟨ξ⟩
  obtain ⟨M, hM⟩ := Z.exists_le
  obtain ⟨M', hM'⟩ := exists_gt M
  exact claim M' Z N hZ (fun z hz => (hM z hz).trans_lt hM')

theorem extend {V : Type*} [LinearOrder V] [WellFoundedLT V] [NoMaxOrder V] {eB : V → Set V} {eD : V → Set (WW V)}
    {L : V → V → Option (Lab V)} [DecidableEq V]
    (hL : ∀ y, Step eB eD (Lr L y) y (fun x => L x y)) (ξ o y : V) (ho : ∀ x, o ≤ x) (F0 : Finset V) (g0 : WW V)
    (l : Lab V)
    (h1 : ξ < y) (h3 : ∀ z ∈ F0, z < y) (h4 : ∀ e ∈ g0, e ∈ Bd y) (hl : (ξ, some l) ∈ Bd y)
    (h5 : ∀ x ∈ BB eB L ξ g0, x < y) (hG : Good L (BB eB L ξ g0) (F0 : Set V))
    (hleg : ∀ x ∈ BB eB L ξ g0, Leg L (insert (x, some l) {e | L e.1 y = e.2 ∧ e.1 ∈ F0})) :
    Good L (BB eB L ξ (insert (y, some l) g0)) (insert y F0 : Finset V) := by
  have hFF : ∀ F : Finset V, FF o F = (F : Set V) := by
    intro F; ext x; simp [FF, not_lt.2 (ho x)]
  rw [← hFF] at hG ⊢
  have hsub : ∀ x ∈ BB eB L ξ (insert (y, some l) g0), x ∈ BB eB L ξ g0 := by
    intro x hx
    exact ⟨hx.1, fun e he => hx.2 e (Finset.mem_insert_of_mem he)⟩
  have hBd : ∀ e : V × Option (Lab V), e ∈ Bd y → ∀ m ≥ y, e ∈ Bd m := by
    intro e he m hm
    refine ⟨he.1.trans_le hm, fun l hl => ?_⟩
    obtain ⟨a, b, c⟩ := he.2 l hl
    exact ⟨a.trans_le hm, b.trans_le hm, fun t ht => (c t ht).trans_le hm⟩
  apply pres hL ξ o y _ _ h1.le (ho y)
  · intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact le_rfl
    · exact (h3 z hz).le
  · intro e he m hm
    rcases Finset.mem_insert.1 he with rfl | he
    · refine ⟨hm, fun l' hl' => ?_⟩
      exact (hBd _ hl m hm.le).2 l' hl'
    · exact hBd e (h4 e he) m hm.le
  · intro x hx
    exact (h5 x (hsub x hx)).le
  · intro Z N hZ hZy
    have hZy' : ∀ z ∈ Z, z < y := by
      intro z hz
      refine lt_of_le_of_ne (hZy z hz) ?_
      rintro rfl
      exact hZ z hz (Or.inr (Finset.mem_insert_self _ _))
    have hs := (hL y).2.2.2.1 ξ h1 o (ho y) F0 h3 g0 h4 Z hZy' (N.filter (fun z => z < y))
      (fun z hz => (Finset.mem_filter.1 hz).2) ξ (some l) hl
    unfold S2 at hs
    rw [BB_Lr h4] at hs
    obtain ⟨x, hx, hxN, hxZ, hxm⟩ := hs h5 (by
        intro Z' N' hZ'
        obtain ⟨x, hx, hxN, hxZ⟩ := hG Z' N' hZ'
        exact ⟨x, hx, hxN, fun z hz hadj => hxZ z hz (adj_of_Lr hadj)⟩)
      (fun z hz hz' => hZ z hz (by
        rcases hz' with h | h
        · exact Or.inl h
        · exact Or.inr (Finset.mem_insert_of_mem h)))
      (Or.inr (fun x hx => by
        rw [leg_Lr]
        · refine leg_mono (Set.insert_subset_insert ?_) (hleg x hx)
          rintro e ⟨h, h'⟩
          exact ⟨h, h'.resolve_left (not_lt.2 (ho _))⟩
        · rintro e (rfl | ⟨h, h'⟩)
          · exact h5 x hx
          · exact h3 _ (h'.resolve_left (not_lt.2 (ho _)))))
    refine ⟨x, ⟨hx.1, fun e he => ?_⟩, fun h => hxN (Finset.mem_filter.2 ⟨h, h5 x hx⟩), fun z hz hadj =>
      hxZ z hz ((adj_Lr (h5 x hx) (hZy' z hz)).2 hadj)⟩
    rcases Finset.mem_insert.1 he with rfl | he
    · exact hxm
    · exact hx.2 e he

theorem avoid {V : Type*} [LinearOrder V] {eB : V → Set V} {eD : V → Set (WW V)} {L : V → V → Option (Lab V)}
    (hL : ∀ y, Step eB eD (Lr L y) y (fun x => L x y)) (ξ δ : V)
    (base : ∀ r : WW V, Leg L (r : Set _) → (∀ e ∈ r, e.1 < δ) →
      ∃ d ∈ eD ξ, r ⊆ d ∧ Leg L (d : Set _) ∧ (∀ e ∈ d, e.1 < δ)) (Z : Finset V) :
    (∀ z ∈ Z, ξ < z ∧ δ < z) → ∀ r : WW V, Leg L (r : Set _) → (∀ e ∈ r, e.1 < δ) →
      ∃ d ∈ eD ξ, r ⊆ d ∧ Leg L (d : Set _) ∧ (∀ e ∈ d, e.1 < δ) ∧ Av L d r Z := by
  classical
  induction Z using Finset.induction_on_max with
  | empty =>
    intro _ r h1 h2
    obtain ⟨d, a, b, c, e⟩ := base r h1 h2
    exact ⟨d, a, b, c, e, by intro x l _ _ z hz; simp at hz⟩
  | insert m Z hm ih =>
    intro hZ r h1 h2
    obtain ⟨hξ, hδ⟩ := hZ m (Finset.mem_insert_self _ _)
    have ih' := ih (fun z hz => hZ z (Finset.mem_insert_of_mem hz))
    have cv : ∀ d : WW V, (∀ e ∈ d, e.1 < δ) → (Leg (Lr L m) (d : Set _) ↔ Leg L (d : Set _)) := fun d hd =>
      leg_Lr (fun e he => (hd e he).trans hδ)
    have hs := (hL m).2.2.1 ξ hξ δ hδ r (fun e he => ⟨(h2 e he).trans hδ, fun l hl => by
      have he1 := (h2 e he).trans hδ
      obtain ⟨a, b, c⟩ := h1.2.1 e.1 l (by rw [← hl]; exact he)
      exact ⟨a.trans he1, b.trans he1, fun t ht => (c t ht).trans he1⟩⟩) Z hm ((cv r h2).2 h1) h2 (by
        intro r' _ h3 h4
        obtain ⟨d, a, b, c, e, f⟩ := ih' r' ((cv r' h4).1 h3) h4
        exact ⟨d, a, b, (cv d e).2 c, e, fun x l u v z hz hadj => f x l u v z hz (adj_of_Lr hadj)⟩)
    obtain ⟨d, a, b, c, e, f, g⟩ := hs
    refine ⟨d, a, b, (cv d e).1 c, e, fun x l u v z hz hadj => ?_⟩
    have hx := (e _ u).trans hδ
    rcases Finset.mem_insert.1 hz with rfl | hz
    · rcases hadj with h | h
      · exact h (g x l u v)
      · exact absurd (L_up hL h) (not_lt.2 hx.le)
    · exact f x l u v z hz ((adj_Lr hx (hm z hz)).2 hadj)

theorem ctbl_bdd {V : Type*} [LinearOrder V] [Uncountable V] (hc : ∀ y : V, (Set.Iio y).Countable)
    {A : Set V} (hA : A.Countable) : ∃ b, ∀ a ∈ A, a < b := by
  by_contra h
  push Not at h
  have : (Set.univ : Set V) ⊆ ⋃ a ∈ A, Set.Iic a := by
    intro b _
    obtain ⟨a, ha, hb⟩ := h b
    exact Set.mem_biUnion ha hb
  refine Set.not_countable_univ (α := V) ((hA.biUnion fun a _ => ?_).mono this)
  rw [← Set.Iio_insert]; exact (hc a).insert a

theorem club {V : Type*} [LinearOrder V] [WellFoundedLT V] [Uncountable V] (hc : ∀ y : V, (Set.Iio y).Countable)
    (h : V → V) (a : V) : ∃ δ, a < δ ∧ ∀ Z : Finset V, (∀ z ∈ Z, z < δ) →
      ∃ x < δ, a ≤ x ∧ (∀ z ∈ Z, z < x) ∧ h x < δ := by
  classical
  have nx : ∀ x, ∃ y, x < y ∧ h x < y := by
    intro x
    obtain ⟨b, hb⟩ := ctbl_bdd hc (A := {x, h x}) (by simp)
    exact ⟨b, hb x (by simp), hb _ (by simp)⟩
  choose nxt hn1 hn2 using nx
  let u : ℕ → V := fun n => Nat.rec a (fun _ x => nxt x) n
  have hu : StrictMono u := strictMono_nat_of_lt_succ fun n => hn1 (u n)
  obtain ⟨b, hb⟩ := ctbl_bdd hc (Set.countable_range u)
  obtain ⟨δ, hδ, hmin⟩ := (wellFounded_lt (α := V)).has_min {b | ∀ n, u n < b} ⟨b, fun n => hb _ ⟨n, rfl⟩⟩
  refine ⟨δ, hδ 0, fun Z hZ => ?_⟩
  have : ∀ z ∈ Z, ∃ n, z ≤ u n := by
    intro z hz
    by_contra hcon
    push Not at hcon
    exact hmin z hcon (hZ z hz)
  choose! k hk using this
  refine ⟨u (Z.sup k + 1), hδ (Z.sup k + 1), hu.monotone (Nat.zero_le (Z.sup k + 1)), fun z hz => ?_, (hn2 _).trans (hδ (Z.sup k + 2))⟩
  exact (hk z hz).trans_lt (hu (Nat.lt_succ_of_le (Finset.le_sup hz)))

def RS {V : Type*} [LinearOrder V] (L : V → V → Option (Lab V)) (S : Set V) (q : WW V) : Set V :=
  {y | y ∈ S ∧ ∀ e ∈ q, e.1 < y ∧ L e.1 y = e.2}

theorem Q_ctbl {V : Type*} [LinearOrder V] (hc : ∀ y : V, (Set.Iio y).Countable) (L : V → V → Option (Lab V)) (δ : V) :
    {r : WW V | Leg L (r : Set _) ∧ ∀ e ∈ r, e.1 < δ}.Countable := by
  have h : {r : WW V | ∀ e ∈ r, e ∈ Bd δ}.Countable := Set.countable_coe_iff.1 (fin_countable (bd_countable hc δ))
  refine h.mono ?_
  rintro r ⟨h1, h2⟩ e he
  refine ⟨h2 e he, fun l hl => ?_⟩
  obtain ⟨a, b, c⟩ := h1.2.1 e.1 l (by rw [← hl]; exact he)
  exact ⟨a.trans (h2 e he), b.trans (h2 e he), fun t ht => (c t ht).trans (h2 e he)⟩

theorem lemma3 {V : Type*} [LinearOrder V] [WellFoundedLT V] [Uncountable V]
    (hc : ∀ y : V, (Set.Iio y).Countable) {eB : V → Set V} {eD : V → Set (WW V)} {L : V → V → Option (Lab V)}
    (heD : ∀ A : Set (WW V), A.Countable → ∃ ξ, eD ξ = A)
    (hL : ∀ y, Step eB eD (Lr L y) y (fun x => L x y)) (S : Set V) (hS : ¬ S.Countable) :
    ∃ r : WW V, Leg L (r : Set _) ∧ ∀ q : WW V, r ⊆ q → Leg L (q : Set _) → ¬ (RS L S q).Countable := by
  classical
  by_contra hcon
  push Not at hcon
  choose! f hf1 hf2 hf3 using hcon
  let Q : V → Set (WW V) := fun δ => {r | Leg L (r : Set _) ∧ ∀ e ∈ r, e.1 < δ}
  have hQ : ∀ δ, (Q δ).Countable := Q_ctbl hc L
  have a1 : ∀ x, ∃ b, ∀ r ∈ Q x, ∀ e ∈ f r, e.1 < b := by
    intro x
    obtain ⟨b, hb⟩ := ctbl_bdd hc (A := ⋃ r ∈ Q x, Prod.fst '' ((f r : WW V) : Set (V × Option (Lab V))))
      ((hQ x).biUnion fun r _ => (Finset.countable_toSet _).image _)
    exact ⟨b, fun r hr e he => hb _ (Set.mem_biUnion hr ⟨e, he, rfl⟩)⟩
  choose h1 hh1 using a1
  have a2 : ∀ x, ∃ δ, x < δ ∧ ∀ r ∈ Q δ, f r ∈ Q δ := by
    intro x
    obtain ⟨δ, h, h'⟩ := club hc h1 x
    refine ⟨δ, h, fun r hr => ⟨hf2 r hr.1, fun e he => ?_⟩⟩
    obtain ⟨x', _, _, h3, h4⟩ := h' (r.image Prod.fst) (by
      intro z hz; obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hz; exact hr.2 e he)
    exact (hh1 x' r ⟨hr.1, fun e he => h3 _ (Finset.mem_image_of_mem _ he)⟩ e he).trans h4
  choose δ1 hδ1 hδ2 using a2
  have a3 : ∀ x, ∃ ξ, eD ξ = f '' (Q (δ1 x)) := fun x => heD _ ((hQ _).image f)
  choose ξ1 hξ1 using a3
  have a4 : ∀ x, ∃ b, δ1 x < b ∧ ξ1 x < b := by
    intro x
    obtain ⟨b, hb⟩ := ctbl_bdd hc (A := {δ1 x, ξ1 x}) (by simp)
    exact ⟨b, hb _ (by simp), hb _ (by simp)⟩
  choose h2 hh2 hh2' using a4
  obtain ⟨a0⟩ : Nonempty V := inferInstance
  obtain ⟨δ, _, hδ⟩ := club hc h2 a0
  obtain ⟨ξ, hξ⟩ := heD _ ((hQ δ).image f)
  have main : ∀ y, δ < y → ξ < y → y ∈ S → y ∈ ⋃ r ∈ Q δ, RS L S (f r) := by
    intro y hy1 hy2 hyS
    have hcl : ∀ r ∈ Q δ, ∀ e ∈ f r, e.1 < δ := by
      intro r hr e he
      obtain ⟨x, _, _, h3, h4⟩ := hδ (r.image Prod.fst) (by
        intro z hz; obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hz; exact hr.2 e he)
      exact ((hδ2 x r ⟨hr.1, fun e he => (h3 _ (Finset.mem_image_of_mem _ he)).trans (hδ1 x)⟩).2 e he).trans
        ((hh2 x).trans h4)
    obtain ⟨d, hd, hdy⟩ := (hL y).2.2.2.2 ξ hy2 (by
      intro p hp hpy
      rw [leg_Lr (fun e he => hpy e he)] at hp
      let r := p.filter (fun e => e.1 < δ)
      have hrL : Leg L (r : Set _) := leg_mono (Finset.coe_subset.2 (Finset.filter_subset _ _)) hp
      obtain ⟨x, _, _, h3, h4⟩ := hδ (r.image Prod.fst) (by
        intro z hz; obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hz; exact (Finset.mem_filter.1 he).2)
      obtain ⟨d, d1, d2, d3, d4, d5⟩ := avoid hL (ξ1 x) (δ1 x) (by
          intro r hr hr'
          exact ⟨f r, by rw [hξ1]; exact ⟨r, ⟨hr, hr'⟩, rfl⟩, hf1 r hr, (hδ2 x r ⟨hr, hr'⟩).1, (hδ2 x r ⟨hr, hr'⟩).2⟩)
        ((p.image Prod.fst).filter (fun z => ¬ z < δ)) (by
          intro z hz
          have := not_lt.1 (Finset.mem_filter.1 hz).2
          exact ⟨((hh2' x).trans h4).trans_le this, ((hh2 x).trans h4).trans_le this⟩) r hrL
        (fun e he => (h3 _ (Finset.mem_image_of_mem _ he)).trans (hδ1 x))
      have hd4 : ∀ e ∈ d, e.1 < δ := fun e he => (d4 e he).trans ((hh2 x).trans h4)
      refine ⟨d, ?_, fun e he => (hd4 e he).trans hy1, ?_⟩
      · rw [hξ]; rw [hξ1] at d1
        obtain ⟨r0, hr0, rfl⟩ := d1
        exact ⟨r0, ⟨hr0.1, fun e he => (hr0.2 e he).trans ((hh2 x).trans h4)⟩, rfl⟩
      · rw [leg_Lr]
        · apply leg_union hp d3
          · intro a l l' h5 h6
            have : (a, l) ∈ r := Finset.mem_filter.2 ⟨h5, hd4 (a, l') h6⟩
            exact d3.1 _ _ _ (d2 this) h6
          · intro a l b l' h5 h6 h7 h8 hadj
            have haδ : ¬ a < δ := fun h => h6 (d2 (Finset.mem_filter.2 ⟨h5, h⟩))
            exact d5 b l' h7 (fun h => h8 (Finset.mem_filter.1 h).1) a
              (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem Prod.fst h5, haδ⟩) hadj.symm
        · rintro e (he | he)
          · exact hpy e he
          · exact (hd4 e he).trans hy1)
    rw [hξ] at hd
    obtain ⟨r, hr, rfl⟩ := hd
    exact Set.mem_biUnion hr ⟨hyS, fun e he => ⟨(hcl r hr e he).trans hy1, hdy e he⟩⟩
  apply hS
  have k1 : (⋃ r ∈ Q δ, RS L S (f r)).Countable := (hQ δ).biUnion fun r hr => hf3 r hr.1
  have ic : ∀ y : V, (Set.Iic y).Countable := fun y => by rw [← Set.Iio_insert]; exact (hc y).insert y
  refine ((k1.union (ic δ)).union (ic ξ)).mono ?_
  intro y hy
  by_cases h1 : δ < y
  · by_cases h2 : ξ < y
    · exact Or.inl (Or.inl (main y h1 h2 hy))
    · exact Or.inr (not_lt.1 h2)
  · exact Or.inl (Or.inr (not_lt.1 h1))

theorem lemma4 {V : Type*} [LinearOrder V] [WellFoundedLT V] [Uncountable V] [NoMaxOrder V]
    (hc : ∀ y : V, (Set.Iio y).Countable) {eB : V → Set V} {eD : V → Set (WW V)} {L : V → V → Option (Lab V)}
    (heB : ∀ A : Set V, A.Countable → ∃ ξ, eB ξ = A)
    (hL : ∀ y, Step eB eD (Lr L y) y (fun x => L x y)) (S : Set V) (r : WW V)
    (hr : ∀ q : WW V, r ⊆ q → Leg L (q : Set _) → ¬ (RS L S q).Countable)
    (q : WW V) (hrq : r ⊆ q) (hq : Leg L (q : Set _)) (η : V) :
    ∃ ξ, (∃ b, ∀ x ∈ eB ξ, x ∈ RS L S q ∧ η < x ∧ x < b) ∧ Good L (eB ξ) {z | ∃ e ∈ q, e.1 = z} := by
  classical
  have ic : ∀ y : V, (Set.Iic y).Countable := fun y => by rw [← Set.Iio_insert]; exact (hc y).insert y
  let Q : V → Set (WW V) := fun δ => {r | Leg L (r : Set _) ∧ ∀ e ∈ r, e.1 < δ}
  have hQ : ∀ δ, (Q δ).Countable := Q_ctbl hc L
  have a1 : ∀ (x : V) (q' : WW V), ∃ ξ, r ⊆ q' → Leg L (q' : Set _) →
      (eB ξ).Countable ∧ (eB ξ).Infinite ∧ ∀ z ∈ eB ξ, z ∈ RS L S q' ∧ x < z := by
    intro x q'
    by_cases h : r ⊆ q' ∧ Leg L (q' : Set _)
    · have : (RS L S q' \ Set.Iic x).Infinite := by
        intro hfin
        apply hr q' h.1 h.2
        refine (hfin.countable.union (ic x)).mono ?_
        intro z hz
        by_cases hzx : z ≤ x
        · exact Or.inr hzx
        · exact Or.inl ⟨hz, hzx⟩
      obtain ⟨A, hA1, hA2, hA3⟩ : ∃ A ⊆ (RS L S q' \ Set.Iic x), A.Countable ∧ A.Infinite := by
        refine ⟨Set.range (fun n => (this.natEmbedding _ n).1), ?_, Set.countable_range _, ?_⟩
        · rintro _ ⟨n, rfl⟩; exact (this.natEmbedding _ n).2
        · exact Set.infinite_range_of_injective (Subtype.val_injective.comp (this.natEmbedding _).injective)
      obtain ⟨ξ, hξ⟩ := heB A hA2
      refine ⟨ξ, fun _ _ => ?_⟩
      rw [hξ]
      exact ⟨hA2, hA3, fun z hz => ⟨(hA1 hz).1, not_le.1 (hA1 hz).2⟩⟩
    · exact ⟨x, fun a b => absurd ⟨a, b⟩ h⟩
  choose ix hix using a1
  have a2 : ∀ x, ∃ b, ∀ q' ∈ Q x, r ⊆ q' → ix x q' < b ∧ ∀ z ∈ eB (ix x q'), z < b := by
    intro x
    obtain ⟨b, hb⟩ := ctbl_bdd hc (A := ⋃ q' ∈ Q x ∩ {q' | r ⊆ q'}, insert (ix x q') (eB (ix x q')))
      (((hQ x).mono Set.inter_subset_left).biUnion fun q' h => Set.Countable.insert _ (hix x q' h.2 h.1.1).1)
    exact ⟨b, fun q' hq' h => ⟨hb _ (Set.mem_biUnion (show q' ∈ _ from ⟨hq', h⟩) (Set.mem_insert _ _)),
      fun z hz => hb _ (Set.mem_biUnion (show q' ∈ _ from ⟨hq', h⟩) (Set.mem_insert_of_mem _ hz))⟩⟩
  choose hb hhb using a2
  obtain ⟨a0, ha0⟩ := ctbl_bdd hc (A := insert η (Prod.fst '' (q : Set (V × Option (Lab V)))))
    (((Finset.countable_toSet _).image _).insert _)
  obtain ⟨δ, hδa, hδ⟩ := club hc hb a0
  obtain ⟨ξ, hξ⟩ := heB (RS L S q ∩ {x | η < x ∧ x < δ}) ((hc δ).mono fun x hx => hx.2.2)
  refine ⟨ξ, ⟨δ, by rw [hξ]; exact fun x hx => hx⟩, ?_⟩
  intro W N hW
  rw [hξ]
  obtain ⟨x, hxδ, hax, hWx, hbx⟩ := hδ (W.filter (fun w => w < δ)) (fun z hz => (Finset.mem_filter.1 hz).2)
  let q' : WW V := q ∪ (W.filter (fun w => w < δ)).image (fun w => (w, none))
  have hqq' : q ⊆ q' := Finset.subset_union_left
  have hq'L : Leg L (q' : Set _) := by
    rw [Finset.coe_union]
    apply leg_nones hq
    · intro e he
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 he); rfl
    · intro e he l hl
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 he)
      exact absurd ⟨_, hl, rfl⟩ (hW w (Finset.mem_filter.1 hw).1)
  have hq'Q : q' ∈ Q x := by
    refine ⟨hq'L, fun e he => ?_⟩
    rcases Finset.mem_union.1 he with he | he
    · exact (ha0 _ (Or.inr ⟨e, he, rfl⟩)).trans_le hax
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 he
      exact hWx w hw
  obtain ⟨_, k2, k3⟩ := hix x q' (hrq.trans hqq') hq'L
  obtain ⟨k4, k5⟩ := hhb x q' hq'Q (hrq.trans hqq')
  have BB0 : ∀ ξ, BB eB L ξ ∅ = eB ξ := by intro ξ; ext; simp [BB]
  have hG := pres hL (ix x q') (hb x) (hb x) {hb x} ∅ k4.le le_rfl (by simp) (by simp)
    (by rw [BB0]; exact fun z hz => (k5 z hz).le) (by
      intro Z N hZ hZ'
      rw [BB0]
      obtain ⟨z, hz, hzN⟩ := k2.exists_notMem_finset N
      refine ⟨z, hz, hzN, fun w hw => ?_⟩
      refine absurd ?_ (hZ w hw)
      rcases (hZ' w hw).lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr (Finset.mem_singleton.2 h))
  rw [BB0] at hG
  obtain ⟨z, hz, hzN, hzW⟩ := hG (W.filter (fun w => ¬ w < δ)) N (by
    intro w hw hw'
    have h1 := not_lt.1 (Finset.mem_filter.1 hw).2
    rcases hw' with h | h
    · exact absurd (h.trans hbx) (not_lt.2 h1)
    · rw [Finset.mem_singleton.1 h] at h1; exact absurd hbx (not_lt.2 h1))
  obtain ⟨k6, k7⟩ := k3 z hz
  refine ⟨z, ⟨⟨k6.1, fun e he => k6.2 e (hqq' he)⟩, ((ha0 _ (Or.inl rfl)).trans_le hax).trans k7, (k5 z hz).trans hbx⟩,
    hzN, fun w hw => ?_⟩
  by_cases hwδ : w < δ
  · have hw' : w ∈ W.filter (fun w => w < δ) := Finset.mem_filter.2 ⟨hw, hwδ⟩
    obtain ⟨k8, k9⟩ := k6.2 (w, none) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw'))
    rintro (h | h)
    · exact absurd (L_up hL h) (not_lt.2 k8.le)
    · exact h k9
  · exact hzW w (Finset.mem_filter.2 ⟨hw, hwδ⟩)

def Cfg {V I : Type*} [LinearOrder V] [LinearOrder I] (L : V → V → Option (Lab V)) (S : Set V) (r : WW V)
    (δ ε ρ : I → V) (R : Finset V) (p : Finset (I × V)) : Prop :=
  (∀ a ∈ p, a.2 ∈ RS L S r ∧ δ a.1 < a.2 ∧ a.2 < ε a.1) ∧ (∀ a ∈ p, ∀ b ∈ p, a.1 = b.1 → a = b) ∧
  ∀ a ∈ p, ∀ b ∈ p, a.1 < b.1 → L a.2 b.2 = some (ρ a.1, ρ b.1, R)

theorem cfg_mono {V I : Type*} [LinearOrder V] [LinearOrder I] {L : V → V → Option (Lab V)} {S : Set V} {r : WW V}
    {δ ε ρ : I → V} {R : Finset V} {p p' : Finset (I × V)} (h : p ⊆ p') (H : Cfg L S r δ ε ρ R p') :
    Cfg L S r δ ε ρ R p :=
  ⟨fun a ha => H.1 a (h ha), fun a ha b hb => H.2.1 a (h ha) b (h hb), fun a ha b hb => H.2.2 a (h ha) b (h hb)⟩

theorem cfg_insert {V I : Type*} [LinearOrder V] [LinearOrder I] [DecidableEq (I × V)] {L : V → V → Option (Lab V)} {S : Set V} {r : WW V}
    {δ ε ρ : I → V} {R : Finset V} {p : Finset (I × V)} (H : Cfg L S r δ ε ρ R p) (i : I) (x : V)
    (hi : ∀ a ∈ p, a.1 ≠ i) (hx : x ∈ RS L S r ∧ δ i < x ∧ x < ε i)
    (h1 : ∀ b ∈ p, b.1 < i → L b.2 x = some (ρ b.1, ρ i, R))
    (h2 : ∀ b ∈ p, i < b.1 → L x b.2 = some (ρ i, ρ b.1, R)) : Cfg L S r δ ε ρ R (insert (i, x) p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact hx
    · exact H.1 a ha
  · intro a ha b hb hab
    rcases Finset.mem_insert.1 ha with rfl | ha <;> rcases Finset.mem_insert.1 hb with rfl | hb
    · rfl
    · exact absurd hab.symm (hi b hb)
    · exact absurd hab (hi a ha)
    · exact H.2.1 a ha b hb hab
  · intro a ha b hb hab
    rcases Finset.mem_insert.1 ha with rfl | ha <;> rcases Finset.mem_insert.1 hb with rfl | hb
    · exact absurd hab (lt_irrefl _)
    · exact h2 b hb hab
    · exact h1 a ha hab
    · exact H.2.2 a ha b hb hab

theorem cfg_leg {V I : Type*} [LinearOrder V] [LinearOrder I] {eB : V → Set V} {eD : V → Set (WW V)}
    {L : V → V → Option (Lab V)}
    (hL : ∀ y, Step eB eD (Lr L y) y (fun x => L x y)) {S : Set V} {r : WW V}
    {δ ε ρ : I → V} {R : Finset V} {p : Finset (I × V)} (H : Cfg L S r δ ε ρ R p) (hr : Leg L (r : Set _))
    (a0 : V) (hr0 : ∀ e ∈ r, e.1 < a0) (hR0 : ∀ e ∈ R, e < a0) (hrR : ∀ e ∈ r, e.1 ∈ R)
    (hρ : ∀ i, ρ i < a0) (hδ : ∀ i, a0 ≤ δ i) (j : I) :
    Leg L ((r : Set (V × Option (Lab V))) ∪ {e | ∃ a ∈ p, e = (a.2, some (ρ a.1, ρ j, R))}) := by
  have big : ∀ a ∈ p, a0 < a.2 := fun a ha => (hδ _).trans_lt (H.1 a ha).2.1
  have inj : ∀ a ∈ p, ∀ b ∈ p, a.2 = b.2 → a = b := by
    intro a ha b hb hab
    rcases lt_trichotomy a.1 b.1 with h | h | h
    · have := L_up hL (a := a.2) (b := b.2) (by rw [H.2.2 a ha b hb h]; simp)
      exact absurd hab this.ne
    · exact H.2.1 a ha b hb h
    · have := L_up hL (a := b.2) (b := a.2) (by rw [H.2.2 b hb a ha h]; simp)
      exact absurd hab.symm this.ne
  refine ⟨?_, ?_, ?_⟩
  · rintro x l l' (h1 | ⟨a, ha, h1⟩) (h2 | ⟨b, hb, h2⟩)
    · exact hr.1 _ _ _ h1 h2
    · simp only [Prod.mk.injEq] at h2
      exact absurd (hr0 _ h1) (by rw [h2.1]; exact not_lt.2 (big b hb).le)
    · simp only [Prod.mk.injEq] at h1
      exact absurd (hr0 _ h2) (by rw [h1.1]; exact not_lt.2 (big a ha).le)
    · simp only [Prod.mk.injEq] at h1 h2
      have := inj a ha b hb (h1.1.symm.trans h2.1)
      rw [h1.2, h2.2, this]
  · rintro x l (h | ⟨a, ha, h⟩)
    · exact hr.2.1 _ _ h
    · simp only [Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := big a ha
      exact ⟨(hρ _).trans this, (hρ _).trans this, fun t ht => (hR0 t ht).trans this⟩
  · intro b b' c lb lb' lc h1 h2 h3 m hm hbc hc ht
    have lbb : b < b' := L_up hL (by rw [hm]; simp)
    have lbc : b < c := L_up hL hc
    have lbc' : b' ≤ c := by
      rcases hbc with h | h
      · exact h.le
      · exact (L_up hL h).le
    rcases h3 with h3 | ⟨a3, ha3, h3⟩
    · have hc0 : c < a0 := hr0 _ h3
      have k1 : (b, some lb) ∈ (r : Set (V × Option (Lab V))) := by
        rcases h1 with h | ⟨a, ha, h⟩
        · exact h
        · simp only [Prod.mk.injEq] at h
          have := big a ha
          rw [← h.1] at this
          exact absurd (this.trans lbc) (not_lt.2 hc0.le)
      have k2 : (b', some lb') ∈ (r : Set (V × Option (Lab V))) := by
        rcases h2 with h | ⟨a, ha, h⟩
        · exact h
        · simp only [Prod.mk.injEq] at h
          have := big a ha
          rw [← h.1] at this
          exact absurd (this.trans_le lbc') (not_lt.2 hc0.le)
      exact hr.2.2 _ _ _ _ _ _ k1 k2 h3 m hm hbc hc ht
    · simp only [Prod.mk.injEq, Option.some.injEq] at h3
      obtain ⟨rfl, rfl⟩ := h3
      rcases h1 with h1 | ⟨a1, ha1, h1⟩
      · exact absurd (hrR _ h1) ht
      simp only [Prod.mk.injEq, Option.some.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      rcases h2 with h2 | ⟨a2, ha2, h2⟩
      · exact absurd ((big a1 ha1).trans lbb) (not_lt.2 (hr0 _ h2).le)
      simp only [Prod.mk.injEq, Option.some.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      rcases lt_trichotomy a1.1 a2.1 with h | h | h
      · rw [H.2.2 a1 ha1 a2 ha2 h] at hm
        rw [← Option.some.inj hm]
        exact ⟨rfl, rfl, rfl⟩
      · rw [H.2.1 a1 ha1 a2 ha2 h] at lbb
        exact absurd lbb (lt_irrefl _)
      · have := L_up hL (a := a2.2) (b := a1.2) (by rw [H.2.2 a2 ha2 a1 ha1 h]; simp)
        exact absurd lbb (not_lt.2 this.le)

theorem embed {V I : Type*} [LinearOrder V] [WellFoundedLT V] [Uncountable V] [NoMaxOrder V]
    [LinearOrder I] [WellFoundedLT I] [Countable I]
    (hc : ∀ y : V, (Set.Iio y).Countable) {eB : V → Set V} {eD : V → Set (WW V)} {L : V → V → Option (Lab V)}
    (heB : ∀ A : Set V, A.Countable → ∃ ξ, eB ξ = A)
    (heD : ∀ A : Set (WW V), A.Countable → ∃ ξ, eD ξ = A)
    (hL : ∀ y, Step eB eD (Lr L y) y (fun x => L x y)) (S : Set V) (hS : ¬ S.Countable) (ρ : I → V) :
    ∃ f : I → V, StrictMono f ∧ (∀ i, f i ∈ S) ∧ ∀ i j, i < j → ∃ T, L (f i) (f j) = some (ρ i, ρ j, T) := by
  classical
  obtain ⟨r, hrL, hr⟩ := lemma3 hc heD hL S hS
  obtain ⟨o, ho⟩ : ∃ o : V, ∀ x, o ≤ x := by
    obtain ⟨o, _, ho⟩ := (wellFounded_lt (α := V)).has_min Set.univ Set.univ_nonempty
    exact ⟨o, fun x => not_lt.1 (ho x trivial)⟩
  let R : Finset V := r.image Prod.fst
  obtain ⟨a0, ha0⟩ := ctbl_bdd hc (A := (R : Set V) ∪ Set.range ρ) ((Finset.countable_toSet _).union (Set.countable_range _))
  have hR0 : ∀ e ∈ R, e < a0 := fun e he => ha0 _ (Or.inl he)
  have hρ : ∀ i, ρ i < a0 := fun i => ha0 _ (Or.inr ⟨i, rfl⟩)
  have hrR : ∀ e ∈ r, e.1 ∈ R := fun e he => Finset.mem_image_of_mem _ he
  have hr0 : ∀ e ∈ r, e.1 < a0 := fun e he => hR0 _ (hrR e he)
  let Q : V → Set (WW V) := fun δ => {r | Leg L (r : Set _) ∧ ∀ e ∈ r, e.1 < δ}
  have hQ : ∀ δ, (Q δ).Countable := Q_ctbl hc L
  have a1 : ∀ (η : V) (q : WW V), ∃ ξ, ∃ b, r ⊆ q → Leg L (q : Set _) →
      (∀ x ∈ eB ξ, x ∈ RS L S q ∧ η < x ∧ x < b) ∧ Good L (eB ξ) {z | ∃ e ∈ q, e.1 = z} := by
    intro η q
    by_cases h : r ⊆ q ∧ Leg L (q : Set _)
    · obtain ⟨ξ, ⟨b, hb⟩, h2⟩ := lemma4 hc heB hL S r hr q h.1 h.2 η
      exact ⟨ξ, b, fun _ _ => ⟨hb, h2⟩⟩
    · exact ⟨η, η, fun a b => absurd ⟨a, b⟩ h⟩
  choose ix bb hix using a1
  have a2 : ∀ x, ∃ b, ∀ q ∈ Q x, ix x q < b ∧ bb x q < b := by
    intro x
    obtain ⟨b, hb⟩ := ctbl_bdd hc (A := (ix x '' Q x) ∪ (bb x '' Q x)) (((hQ x).image _).union ((hQ x).image _))
    exact ⟨b, fun q hq => ⟨hb _ (Or.inl ⟨q, hq, rfl⟩), hb _ (Or.inr ⟨q, hq, rfl⟩)⟩⟩
  choose nx hnx1 using a2
  obtain ⟨δ, hδ0, hδ1⟩ : ∃ δ : I → V, (∀ i, a0 ≤ δ i) ∧ ∀ j i, j < i → nx (δ j) ≤ δ i := by
    have ex : ∀ (i : I) (g : ∀ j : I, j < i → V), ∃ b, a0 < b ∧ ∀ j (h : j < i), nx (g j h) < b := by
      intro i g
      obtain ⟨b, hb⟩ := ctbl_bdd hc (A := insert a0 (Set.range fun j : {j // j < i} => nx (g j.1 j.2)))
        ((Set.countable_range _).insert _)
      exact ⟨b, hb _ (Or.inl rfl), fun j h => hb _ (Or.inr ⟨⟨j, h⟩, rfl⟩)⟩
    choose F hF1 hF2 using ex
    let δ : I → V := (wellFounded_lt (α := I)).fix F
    have hδ : ∀ i, δ i = F i (fun j _ => δ j) := fun i => (wellFounded_lt (α := I)).fix_eq F i
    refine ⟨δ, fun i => by rw [hδ]; exact (hF1 _ _).le, fun j i h => ?_⟩
    rw [hδ i]; exact (hF2 i (fun j _ => δ j) j h).le
  let ε : I → V := fun i => nx (δ i)
  obtain ⟨s, hsm, hsP, hsD⟩ := generic_seq (ι := I) (Cfg L S r δ ε ρ R) (by simp [Cfg])
    (fun i p => ∃ x, (i, x) ∈ p) (by
      intro i p hp
      by_cases hip : ∃ x, (i, x) ∈ p
      · exact ⟨p, subset_rfl, hp, hip⟩
      have hi : ∀ a ∈ p, a.1 ≠ i := by
        rintro ⟨a, b⟩ ha rfl; exact hip ⟨b, ha⟩
      suffices h : ∃ x, Cfg L S r δ ε ρ R (insert (i, x) p) by
        obtain ⟨x, hx⟩ := h
        exact ⟨_, Finset.subset_insert _ _, hx, x, Finset.mem_insert_self _ _⟩
      have mono : ∀ a ∈ p, ∀ b ∈ p, a.1 < b.1 → a.2 < b.2 := fun a ha b hb h =>
        L_up hL (by rw [hp.2.2 a ha b hb h]; simp)
      let low := p.filter (fun a => a.1 < i)
      let q : WW V := r ∪ low.image (fun a => (a.2, some (ρ a.1, ρ i, R)))
      have hqL : Leg L (q : Set _) := by
        refine leg_mono ?_ (cfg_leg hL hp hrL a0 hr0 hR0 hrR hρ hδ0 i)
        intro e he
        rcases Finset.mem_union.1 (Finset.mem_coe.1 he) with he | he
        · exact Or.inl he
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 he
          exact Or.inr ⟨a, (Finset.mem_filter.1 ha).1, rfl⟩
      have hqδ : ∀ e ∈ q, e.1 < δ i := by
        intro e he
        rcases Finset.mem_union.1 he with he | he
        · exact (hr0 e he).trans_le (hδ0 i)
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 he
          obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ha
          exact (hp.1 a h1).2.2.trans_le (hδ1 _ _ h2)
      obtain ⟨hB, hG⟩ := hix (δ i) q Finset.subset_union_left hqL
      obtain ⟨hξ, hbb⟩ := hnx1 (δ i) q ⟨hqL, hqδ⟩
      generalize ix (δ i) q = ξ at hB hG hξ
      let g : Finset (I × V) → WW V := fun T => T.image (fun a => (a.2, some (ρ i, ρ a.1, R)))
      have slot : ∀ x ∈ eB ξ, x ∈ RS L S r ∧ δ i < x ∧ x < ε i := by
        intro x hx
        obtain ⟨h1, h2, h3⟩ := hB x hx
        exact ⟨⟨h1.1, fun e he => h1.2 e (Finset.mem_union_left _ he)⟩, h2, h3.trans hbb⟩
      have hlow : ∀ x ∈ eB ξ, ∀ b ∈ p, b.1 < i → L b.2 x = some (ρ b.1, ρ i, R) := by
        intro x hx b hb hbi
        exact ((hB x hx).1.2 (b.2, some (ρ b.1, ρ i, R)) (Finset.mem_union_right _
          (Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨hb, hbi⟩, rfl⟩))).2
      have hhi : ∀ T : Finset (I × V), ∀ x ∈ BB eB L ξ (g T), ∀ b ∈ T, L x b.2 = some (ρ i, ρ b.1, R) := by
        intro T x hx b hb
        exact hx.2 (b.2, some (ρ i, ρ b.1, R)) (Finset.mem_image.2 ⟨b, hb, rfl⟩)
      have claim : ∀ T : Finset (I × V), T ⊆ p.filter (fun a => i < a.1) →
          Good L (BB eB L ξ (g T)) (q.image Prod.fst ∪ T.image Prod.snd : Finset V) := by
        intro T
        refine Finset.induction_on_max_value (motive := fun T => T ⊆ p.filter (fun a => i < a.1) →
          Good L (BB eB L ξ (g T)) (q.image Prod.fst ∪ T.image Prod.snd : Finset V)) (fun a : I × V => a.2) T ?_ ?_
        · intro _ Z N hZ
          obtain ⟨x, h1, h2, h3⟩ := hG Z N (fun z hz ⟨e, he, h⟩ => hZ z hz (by
            rw [← h]; exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he))))
          exact ⟨x, ⟨h1, by simp [g]⟩, h2, h3⟩
        · intro a T haT hmax ih hT
          have hT' := (Finset.subset_insert _ _).trans hT
          have ih' := ih hT'
          obtain ⟨hap, hia⟩ := Finset.mem_filter.1 (hT (Finset.mem_insert_self _ _))
          have hTp : ∀ b ∈ T, b ∈ p := fun b hb => (Finset.mem_filter.1 (hT' hb)).1
          have hTi : ∀ b ∈ T, i < b.1 := fun b hb => (Finset.mem_filter.1 (hT' hb)).2
          have hT1 : ∀ b ∈ T, b.1 < a.1 := by
            intro b hb
            rcases lt_trichotomy b.1 a.1 with h | h | h
            · exact h
            · exact absurd (hp.2.1 b (hTp b hb) a hap h ▸ hb) haT
            · exact absurd (mono a hap b (hTp b hb) h) (not_lt.2 (hmax b hb))
          have hεa : ε i < a.2 := (hδ1 i a.1 hia).trans_lt (hp.1 a hap).2.1
          have hδa : δ i < a.2 := by
            obtain ⟨x, hx, _⟩ := hG ∅ ∅ (by simp)
            exact (slot x hx).2.1.trans ((slot x hx).2.2.trans hεa)
          have ha0a : a0 < a.2 := (hδ0 i).trans_lt hδa
          have e1 : g (insert a T) = insert (a.2, some (ρ i, ρ a.1, R)) (g T) := Finset.image_insert _ _ _
          have e2 : (q.image Prod.fst ∪ (insert a T).image Prod.snd : Finset V) =
            insert a.2 (q.image Prod.fst ∪ T.image Prod.snd) := by
              rw [Finset.image_insert, Finset.union_insert]
          rw [e1, e2]
          apply extend hL ξ o a.2 ho _ _ _ (hξ.trans hεa)
          · intro z hz
            rcases Finset.mem_union.1 hz with hz | hz
            · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hz
              exact (hqδ e he).trans hδa
            · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hz
              exact mono b (hTp b hb) a hap (hT1 b hb)
          · intro e he
            obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 he
            refine ⟨mono b (hTp b hb) a hap (hT1 b hb), fun l hl => ?_⟩
            rw [← Option.some.inj hl]
            exact ⟨(hρ _).trans ha0a, (hρ _).trans ha0a, fun t ht => (hR0 t ht).trans ha0a⟩
          · refine ⟨hξ.trans hεa, fun l hl => ?_⟩
            rw [← Option.some.inj hl]
            exact ⟨(hρ _).trans ha0a, (hρ _).trans ha0a, fun t ht => (hR0 t ht).trans ha0a⟩
          · intro x hx
            exact (slot x hx.1).2.2.trans hεa
          · exact ih'
          · intro x hx
            have hsub : low ∪ T ⊆ p := Finset.union_subset (Finset.filter_subset _ _) hTp
            have hcfg := cfg_insert (cfg_mono hsub hp) i x (fun a ha => hi a (hsub ha)) (slot x hx.1)
              (fun b hb => hlow x hx.1 b (hsub hb)) (fun b hb hib => by
                rcases Finset.mem_union.1 hb with hb | hb
                · exact absurd (Finset.mem_filter.1 hb).2 (not_lt.2 hib.le)
                · exact hhi T x hx b hb)
            refine leg_mono ?_ (cfg_leg hL hcfg hrL a0 hr0 hR0 hrR hρ hδ0 a.1)
            have fromp : ∀ b ∈ low ∪ T, b.1 < a.1 → ∀ e : V × Option (Lab V), L e.1 a.2 = e.2 → b.2 = e.1 →
                e ∈ ((r : Set (V × Option (Lab V))) ∪ {e | ∃ a' ∈ insert (i, x) (low ∪ T), e = (a'.2, some (ρ a'.1, ρ a.1, R))}) := by
              intro b hb hba e h1 h2
              refine Or.inr ⟨b, Finset.mem_insert_of_mem hb, ?_⟩
              have := hp.2.2 b (hsub hb) a hap hba
              rw [h2, h1] at this
              exact Prod.ext h2.symm this
            rintro e (rfl | ⟨h1, h2⟩)
            · exact Or.inr ⟨_, Finset.mem_insert_self _ _, rfl⟩
            · rcases Finset.mem_union.1 h2 with h2 | h2
              · obtain ⟨e', he', h3⟩ := Finset.mem_image.1 h2
                rcases Finset.mem_union.1 he' with he' | he'
                · left
                  have := ((hp.1 a hap).1.2 e' he').2
                  rw [h3, h1] at this
                  rw [show e = e' from Prod.ext h3.symm this]
                  exact he'
                · obtain ⟨b, hb, h4⟩ := Finset.mem_image.1 he'
                  exact fromp b (Finset.mem_union_left _ hb) ((Finset.mem_filter.1 hb).2.trans hia) e h1
                    (by rw [← h3, ← h4])
              · obtain ⟨b, hb, h3⟩ := Finset.mem_image.1 h2
                exact fromp b (Finset.mem_union_right _ hb) (hT1 b hb) e h1 h3
      obtain ⟨x, hx, _⟩ := claim _ subset_rfl ∅ ∅ (by simp)
      exact ⟨x, cfg_insert hp i x hi (slot x hx.1) (hlow x hx.1)
        (fun b hb hib => hhi _ x hx b (Finset.mem_filter.2 ⟨hb, hib⟩))⟩)
  choose n f hf using hsD
  have key : ∀ i j, i < j → L (f i) (f j) = some (ρ i, ρ j, R) := by
    intro i j hij
    exact (hsP (max (n i) (n j))).2.2 (i, f i) (hsm (le_max_left _ _) (hf i)) (j, f j) (hsm (le_max_right _ _) (hf j)) hij
  exact ⟨f, fun i j hij => L_up hL (by rw [key i j hij]; simp), fun i => ((hsP (n i)).1 _ (hf i)).1.1,
    fun i j hij => ⟨R, key i j hij⟩⟩

theorem maxind {V : Type*} [LinearOrder V] (E : V → V → Prop) (D : Set V) :
    ∃ M ⊆ D, (∀ x ∈ M, ∀ y ∈ M, x < y → ¬ E x y) ∧
      ∀ v ∈ D, (∀ x ∈ M, x < v ∧ ¬ E x v) → v ∈ M := by
  obtain ⟨M, hM⟩ := zorn_subset {M : Set V | M ⊆ D ∧ ∀ x ∈ M, ∀ y ∈ M, x < y → ¬ E x y} (by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨Set.sUnion_subset fun s hs => (hc hs).1, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    rintro x ⟨s, hs, hxs⟩ y ⟨t, ht, hyt⟩ hxy
    rcases hch.total hs ht with h | h
    · exact (hc ht).2 x (h hxs) y hyt hxy
    · exact (hc hs).2 x hxs y (h hyt) hxy)
  refine ⟨M, hM.prop.1, hM.prop.2, fun v hv h => ?_⟩
  refine hM.le_of_ge (y := insert v M) ⟨Set.insert_subset hv hM.prop.1, ?_⟩ (Set.subset_insert _ _) (Set.mem_insert _ _)
  rintro x (rfl | hx) y (rfl | hy) hxy
  · exact absurd hxy (lt_irrefl _)
  · exact absurd hxy (not_lt.2 (h y hy).1.le)
  · exact (h x hx).2
  · exact hM.prop.2 x hx y hy hxy

theorem omega_one {V : Type*} [LinearOrder V] [Uncountable V] (hc : ∀ y : V, (Set.Iio y).Countable)
    (E : V → V → Prop) (U : Set V) (hU : ¬ U.Countable)
    (hE : ∀ S ⊆ U, ¬ S.Countable → ∃ x ∈ S, ∃ y ∈ S, x < y ∧ E x y) :
    ∃ (x : ℕ → V) (v : V), StrictMono x ∧ (∀ n, x n < v ∧ E (x n) v) ∧ ∀ m n, m < n → E (x m) (x n) := by
  classical
  have ind : ∀ M ⊆ U, (∀ x ∈ M, ∀ y ∈ M, x < y → ¬ E x y) → M.Countable := by
    intro M hM h
    by_contra hcon
    obtain ⟨x, hx, y, hy, hxy, h'⟩ := hE M hM hcon
    exact h x hx y hy hxy h'
  have ic : ∀ y : V, (Set.Iic y).Countable := fun y => by rw [← Set.Iio_insert]; exact (hc y).insert y
  let N : V → Set V := fun x => {y | x < y ∧ E x y}
  have step : ∀ A : Set V, ∃ (M : Set V) (b : V), A ⊆ U → M.Countable ∧ M ⊆ A ∧
      (∀ x ∈ M, ¬ (A ∩ N x).Countable) ∧ ∀ v ∈ A, b ≤ v → ∃ x ∈ M, v ∈ N x := by
    intro A
    by_cases hA : A ⊆ U
    swap
    · obtain ⟨b⟩ : Nonempty V := inferInstance
      exact ⟨∅, b, fun h => absurd h hA⟩
    have hD : {x ∈ A | (A ∩ N x).Countable}.Countable := by
      obtain ⟨M, h1, h2, h3⟩ := maxind E {x ∈ A | (A ∩ N x).Countable}
      have hMc := ind M (fun x hx => hA (h1 hx).1) h2
      obtain ⟨b, hb⟩ := ctbl_bdd hc hMc
      refine (((ic b).union (hMc.biUnion fun x hx => (h1 hx).2)).union hMc).mono ?_
      intro v hv
      by_cases hvb : v ≤ b
      · exact Or.inl (Or.inl hvb)
      by_cases hex : ∃ x ∈ M, E x v
      · obtain ⟨x, hx, hxv⟩ := hex
        exact Or.inl (Or.inr (Set.mem_biUnion hx ⟨hv.1, (hb x hx).trans (not_le.1 hvb), hxv⟩))
      · push Not at hex
        exact Or.inr (h3 v hv fun x hx => ⟨(hb x hx).trans (not_le.1 hvb), hex x hx⟩)
    obtain ⟨M, h1, h2, h3⟩ := maxind E {x ∈ A | ¬ (A ∩ N x).Countable}
    have hMc := ind M (fun x hx => hA (h1 hx).1) h2
    obtain ⟨b, hb⟩ := ctbl_bdd hc (hMc.union hD)
    refine ⟨M, b, fun _ => ⟨hMc, fun x hx => (h1 hx).1, fun x hx => (h1 hx).2, fun v hv hbv => ?_⟩⟩
    by_contra hcon
    push Not at hcon
    have hv' : ¬ (A ∩ N v).Countable := fun h => absurd (hb v (Or.inr ⟨hv, h⟩)) (not_lt.2 hbv)
    have : v ∈ M := h3 v ⟨hv, hv'⟩ fun x hx =>
      ⟨(hb x (Or.inl hx)).trans_le hbv, fun h => hcon x hx ⟨(hb x (Or.inl hx)).trans_le hbv, h⟩⟩
    exact absurd (hb v (Or.inl this)) (not_lt.2 hbv)
  choose M b hMb using step
  let F : ℕ → Set (Set V) := fun n => Nat.rec {U} (fun _ F => ⋃ A ∈ F, (fun x => A ∩ N x) '' (M A)) n
  have hF : ∀ n, (F n).Countable ∧ ∀ A ∈ F n, A ⊆ U := by
    intro n
    induction n with
    | zero => exact ⟨Set.countable_singleton _, fun A hA => (show A = U from hA).subset⟩
    | succ n ih =>
      refine ⟨ih.1.biUnion fun A hA => ((hMb A (ih.2 A hA)).1).image _, ?_⟩
      intro B hB
      obtain ⟨A, hA, x, hx, rfl⟩ := Set.mem_iUnion₂.1 hB
      exact Set.inter_subset_left.trans (ih.2 A hA)
  obtain ⟨b0, hb0⟩ := ctbl_bdd hc (A := b '' (⋃ n, F n)) ((Set.countable_iUnion fun n => (hF n).1).image _)
  obtain ⟨v, hvU, hv⟩ : ∃ v ∈ U, b0 ≤ v := by
    by_contra hcon
    push Not at hcon
    exact hU ((hc b0).mono hcon)
  have next : ∀ A : Set V, ∃ x, A ∈ (⋃ n, F n) → v ∈ A → x ∈ A ∧ v ∈ N x ∧ A ∩ N x ∈ (⋃ n, F n) := by
    intro A
    by_cases h : A ∈ (⋃ n, F n) ∧ v ∈ A
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 h.1
      obtain ⟨_, h2, _, h4⟩ := hMb A ((hF n).2 A hn)
      obtain ⟨x, hx, hxv⟩ := h4 v h.2 ((hb0 _ ⟨A, h.1, rfl⟩).le.trans hv)
      exact ⟨x, fun _ _ => ⟨h2 hx, hxv, Set.mem_iUnion.2 ⟨n+1, Set.mem_biUnion hn ⟨x, hx, rfl⟩⟩⟩⟩
    · exact ⟨v, fun a b => absurd ⟨a, b⟩ h⟩
  choose nx hnx using next
  let A : ℕ → Set V := fun n => Nat.rec U (fun _ A => A ∩ N (nx A)) n
  have hA : ∀ n, A n ∈ (⋃ n, F n) ∧ v ∈ A n := by
    intro n
    induction n with
    | zero => exact ⟨Set.mem_iUnion.2 ⟨0, rfl⟩, hvU⟩
    | succ n ih =>
      obtain ⟨_, h2, h3⟩ := hnx (A n) ih.1 ih.2
      exact ⟨h3, ih.2, h2⟩
  have anti : Antitone A := antitone_nat_of_succ_le fun n => Set.inter_subset_left
  have key : ∀ m n, m < n → nx (A n) ∈ N (nx (A m)) := by
    intro m n hmn
    have h1 := (hnx (A n) (hA n).1 (hA n).2).1
    have h2 : A n ⊆ A (m+1) := anti hmn
    exact (h2 h1).2
  exact ⟨fun n => nx (A n), v, fun m n h => (key m n h).1, fun n => (hnx (A n) (hA n).1 (hA n).2).2.1,
    fun m n h => (key m n h).2⟩

theorem below_ctbl (α : Ordinal.{0}) (h : α < omegaOne) : Countable (Below α) := by
  have h1 : Cardinal.mk (Below α) = Cardinal.lift.{1} α.card := Ordinal.mk_Iio_ordinal α
  rw [← Cardinal.mk_le_aleph0_iff, h1, Cardinal.lift_le_aleph0]
  have : α.card < Cardinal.aleph 1 := Cardinal.lt_ord.1 (by rw [Cardinal.ord_aleph]; exact h)
  rwa [← Order.lt_succ_iff, Cardinal.succ_aleph0]

theorem below_mk : Cardinal.mk (Below omegaOne) = Cardinal.aleph 1 := by
  have h1 : Cardinal.mk (Below omegaOne) = Cardinal.lift.{1} (omegaOne).card := Ordinal.mk_Iio_ordinal _
  rw [h1]; simp

theorem below_iio (y : Below omegaOne) : (Set.Iio y).Countable := by
  have := below_ctbl y.1 y.2
  let f : Set.Iio y → Below y.1 := fun x => ⟨x.1.1, x.2⟩
  have hf : Function.Injective f := by
    intro a b h
    have := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext this)
  exact Set.countable_coe_iff.1 hf.countable

theorem below_unc : Uncountable (Below omegaOne) := by
  rw [← Cardinal.aleph0_lt_mk_iff, below_mk]
  exact Cardinal.aleph0_lt_aleph_one

theorem part2 (k : ℕ) (G : PairMarking k omegaOne)
    (hG : ∀ S : Set (Below omegaOne), ¬ S.Countable →
        ∃ x ∈ S, ∃ y ∈ S, ∃ h : x < y, G x y h ≠ none) :
      ∃ c : Fin k, HasClique G Set.univ (Ordinal.omega 0 + 1) (· = some c) := by
  classical
  haveI := below_unc
  have thin : ∀ s : Finset (Fin k), (∃ (c : Fin k) (U : Set (Below omegaOne)), ¬ U.Countable ∧ ∀ S ⊆ U, ¬ S.Countable →
      ∃ x ∈ S, ∃ y ∈ S, x < y ∧ ∃ h : x < y, G x y h = some c) ∨
      ∃ U : Set (Below omegaOne), ¬ U.Countable ∧ ∀ x ∈ U, ∀ y ∈ U, ∀ h : x < y, ∀ c ∈ s, G x y h ≠ some c := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact Or.inr ⟨Set.univ, Set.not_countable_univ, by simp⟩
    | insert c s hcs ih =>
      rcases ih with ih | ⟨U, hU, h⟩
      · exact Or.inl ih
      by_cases h' : ∀ S ⊆ U, ¬ S.Countable → ∃ x ∈ S, ∃ y ∈ S, x < y ∧ ∃ h : x < y, G x y h = some c
      · exact Or.inl ⟨c, U, hU, h'⟩
      · push Not at h'
        obtain ⟨S, hSU, hS, h2⟩ := h'
        refine Or.inr ⟨S, hS, fun x hx y hy hxy d hd => ?_⟩
        rcases Finset.mem_insert.1 hd with rfl | hd
        · exact h2 x hx y hy hxy hxy
        · exact h x (hSU hx) y (hSU hy) hxy d hd
  rcases thin Finset.univ with ⟨c, U, hU, h⟩ | ⟨U, hU, h⟩
  swap
  · obtain ⟨x, hx, y, hy, hxy, h'⟩ := hG U hU
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 h'
    exact absurd hc (h x hx y hy hxy c (Finset.mem_univ _))
  obtain ⟨x, v, hx, hv, hxx⟩ := omega_one below_iio (fun x y => ∃ h : x < y, G x y h = some c) U hU h
  refine ⟨c, ?_⟩
  have nat : ∀ i : Below (Ordinal.omega 0 + 1), i.1 < Ordinal.omega 0 → ∃ n : ℕ, i.1 = n := by
    intro i hi
    exact Ordinal.lt_omega0.1 (hi.trans_eq Ordinal.omega_zero)
  let f : Below (Ordinal.omega 0 + 1) → Below omegaOne := fun i =>
    if h : i.1 < Ordinal.omega 0 then x (nat i h).choose else v
  have hf : ∀ i j, i < j → ∃ h : f i < f j, G (f i) (f j) h = some c := by
    intro i j hij
    have hi : i.1 < Ordinal.omega 0 := by
      have h1 : i.1 < j.1 := hij
      have h2 : j.1 < Order.succ (Ordinal.omega 0) := by rw [← Ordinal.add_one_eq_succ]; exact j.2
      exact h1.trans_le (Order.lt_succ_iff.1 h2)
    have fi : f i = x (nat i hi).choose := dif_pos hi
    by_cases hj : j.1 < Ordinal.omega 0
    · have fj : f j = x (nat j hj).choose := dif_pos hj
      rw [fi, fj]
      apply hxx
      have h1 : i.1 < j.1 := hij
      rw [(nat i hi).choose_spec, (nat j hj).choose_spec] at h1
      exact_mod_cast h1
    · have fj : f j = v := dif_neg hj
      rw [fi, fj]
      exact (hv _).2
  exact ⟨f, fun i j h => (hf i j h).1, fun _ => trivial, fun i j h => (hf i j h).2⟩

theorem enum (hCH : Cardinal.mk (Set ℕ) = Cardinal.aleph 1) (W : Type 1) (hW : Cardinal.mk W ≤ Cardinal.aleph 1) :
    ∃ e : Below omegaOne → Set W, ∀ A : Set W, A.Countable → ∃ ξ, e ξ = A := by
  classical
  have h2 : (2 : Cardinal.{1}) ^ Cardinal.aleph0 = Cardinal.aleph 1 := by
    rw [Cardinal.mk_set, Cardinal.mk_nat] at hCH
    have := congrArg Cardinal.lift.{1} hCH
    simpa using this
  have h3 : Cardinal.mk (ℕ → Option W) ≤ Cardinal.mk (Below omegaOne) := by
    have h4 : Cardinal.mk (Option W) ≤ Cardinal.aleph 1 := by
      rw [Cardinal.mk_option]
      exact Cardinal.add_le_of_le (Cardinal.aleph0_le_aleph 1) hW
        ((Cardinal.one_le_aleph0).trans (Cardinal.aleph0_le_aleph 1))
    have h5 : Cardinal.mk (ℕ → Option W) = Cardinal.mk (Option W) ^ Cardinal.aleph0 := by simp
    rw [below_mk, h5]
    calc Cardinal.mk (Option W) ^ Cardinal.aleph0 ≤ (Cardinal.aleph 1) ^ Cardinal.aleph0 :=
          Cardinal.power_le_power_right h4
      _ = Cardinal.aleph 1 := by
          rw [← h2, ← Cardinal.power_mul, Cardinal.aleph0_mul_aleph0]
  obtain ⟨c⟩ := (Cardinal.le_def _ _).1 h3
  haveI : Nonempty (ℕ → Option W) := ⟨fun _ => none⟩
  refine ⟨fun ξ => {w | ∃ n, Function.invFun c ξ n = some w}, fun A hA => ?_⟩
  haveI := hA.to_subtype
  letI := Encodable.ofCountable A
  let g : ℕ → Option W := fun n => (Encodable.decode (α := A) n).map Subtype.val
  refine ⟨c g, ?_⟩
  show {w | ∃ n, Function.invFun c (c g) n = some w} = A
  rw [Function.leftInverse_invFun c.injective g]
  ext w
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.1 hn
    exact a.2
  · intro hw
    exact ⟨Encodable.encode (⟨w, hw⟩ : A), by simp [g]⟩

def TG (A : Set (Below omegaOne × Below omegaOne × Fin 2)) : Prop :=
  (∀ i j k, (i, j, k) ∈ A → i < j) ∧ (∀ i j k k', (i, j, k) ∈ A → (i, j, k') ∈ A → k = k') ∧
  ∀ k, ¬ ∃ f : Below (Ordinal.omega 0 + 2) → Below omegaOne, StrictMono f ∧ ∀ i j, i < j → (f i, f j, k) ∈ A

theorem shift (T : Finset (Below omegaOne)) (f : Below (Ordinal.omega 0 + 2) → Below omegaOne) (hf : StrictMono f) :
    ∃ g : Below (Ordinal.omega 0 + 2) → Below (Ordinal.omega 0 + 2), StrictMono g ∧
      (∀ x, x.1 < Ordinal.omega 0 → (g x).1 < Ordinal.omega 0 ∧ f (g x) ∉ T) ∧
      ∀ x, ¬ x.1 < Ordinal.omega 0 → g x = x := by
  classical
  have w0 : Ordinal.omega 0 = Ordinal.omega0 := Ordinal.omega_zero
  have lt2 : ∀ n : ℕ, (n : Ordinal.{0}) < Ordinal.omega 0 + 2 := fun n =>
    ((Ordinal.natCast_lt_omega0 n).trans_eq w0.symm).trans_le le_self_add
  let u : ℕ → Below omegaOne := fun n => f ⟨n, lt2 n⟩
  have hu : Function.Injective u := by
    intro a b h
    have : (a : Ordinal.{0}) = (b : Ordinal.{0}) := congrArg Subtype.val (hf.injective h)
    exact_mod_cast this
  obtain ⟨N, hN⟩ := (T.finite_toSet.preimage hu.injOn).bddAbove
  have hlt : ∀ x : Below (Ordinal.omega 0 + 2), x.1 < Ordinal.omega 0 → ((N+1 : ℕ) : Ordinal.{0}) + x.1 < Ordinal.omega 0 := by
    intro x hx
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 (hx.trans_eq w0)
    rw [hn, ← Nat.cast_add]
    exact (Ordinal.natCast_lt_omega0 _).trans_eq w0.symm
  let g : Below (Ordinal.omega 0 + 2) → Below (Ordinal.omega 0 + 2) := fun x =>
    if h : x.1 < Ordinal.omega 0 then ⟨((N+1 : ℕ) : Ordinal.{0}) + x.1, (hlt x h).trans_le le_self_add⟩ else x
  have g1 : ∀ x, x.1 < Ordinal.omega 0 → (g x).1 = ((N+1 : ℕ) : Ordinal.{0}) + x.1 := by
    intro x hx; simp only [g, dif_pos hx]
  have g2 : ∀ x, ¬ x.1 < Ordinal.omega 0 → g x = x := by
    intro x hx; simp only [g, dif_neg hx]
  refine ⟨g, ?_, ?_, g2⟩
  · intro x y hxy
    have hxy' : x.1 < y.1 := hxy
    show (g x).1 < (g y).1
    by_cases hy : y.1 < Ordinal.omega 0
    · rw [g1 x (hxy'.trans hy), g1 y hy]
      exact (add_lt_add_iff_left _).2 hxy'
    · rw [g2 y hy]
      by_cases hx : x.1 < Ordinal.omega 0
      · rw [g1 x hx]; exact (hlt x hx).trans_le (not_lt.1 hy)
      · rw [g2 x hx]; exact hxy'
  · intro x hx
    refine ⟨by rw [g1 x hx]; exact hlt x hx, fun h => ?_⟩
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 (hx.trans_eq w0)
    have h3 : g x = ⟨((N+1+n : ℕ) : Ordinal.{0}), lt2 _⟩ := by
      apply Subtype.ext
      rw [g1 x hx, hn, ← Nat.cast_add]
    rw [h3] at h
    have : N + 1 + n ≤ N := hN h
    omega

theorem avoid_final {eB : Below omegaOne → Set (Below omegaOne)} {eD : Below omegaOne → Set (WW (Below omegaOne))}
    {L : Below omegaOne → Below omegaOne → Option (Lab (Below omegaOne))}
    (hL : ∀ y, Step eB eD (Lr L y) y (fun x => L x y)) (Rel : Below omegaOne → Below omegaOne → Fin 2 → Prop)
    (k : Fin 2) (f : Below (Ordinal.omega 0 + 2) → Below omegaOne) (hf : StrictMono f)
    (h : ∀ i j, i < j → ∃ l, L (f i) (f j) = some l ∧ Rel l.1 l.2.1 k) :
    ∃ ρ : Below (Ordinal.omega 0 + 2) → Below omegaOne, ∀ i j, i < j → Rel (ρ i) (ρ j) k := by
  classical
  let a : Below (Ordinal.omega 0 + 2) := ⟨Ordinal.omega 0, by
    exact lt_add_of_pos_right _ (by norm_num)⟩
  let b : Below (Ordinal.omega 0 + 2) := ⟨Ordinal.omega 0 + 1, by
    exact (add_lt_add_iff_left _).2 (by norm_num)⟩
  have hab : a < b := by
    show Ordinal.omega 0 < Ordinal.omega 0 + 1
    exact lt_add_of_pos_right _ (by norm_num)
  have tri : ∀ x : Below (Ordinal.omega 0 + 2), x.1 < Ordinal.omega 0 ∨ x = a ∨ x = b := by
    intro x
    have hx : x.1 < Ordinal.omega 0 + 2 := x.2
    rcases lt_trichotomy x.1 (Ordinal.omega 0) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (Subtype.ext h))
    · refine Or.inr (Or.inr (Subtype.ext ?_))
      have h1 : Ordinal.omega 0 + 1 ≤ x.1 := by
        rw [Ordinal.add_one_eq_succ]; exact Order.succ_le_of_lt h
      have h2 : x.1 ≤ Ordinal.omega 0 + 1 := by
        have : (Ordinal.omega 0 + 2 : Ordinal.{0}) = Order.succ (Ordinal.omega 0 + 1) := by
          rw [← Ordinal.add_one_eq_succ, add_assoc, one_add_one_eq_two]
        exact Order.lt_succ_iff.1 (hx.trans_eq this)
      exact le_antisymm h2 h1
  have h' : ∀ i j, ∃ l : Lab (Below omegaOne), i < j → L (f i) (f j) = some l ∧ Rel l.1 l.2.1 k := by
    intro i j
    by_cases hij : i < j
    · obtain ⟨l, hl⟩ := h i j hij
      exact ⟨l, fun _ => hl⟩
    · exact ⟨(f i, f i, ∅), fun h => absurd h hij⟩
  choose l hl' using h'
  have hl := fun i j h => (hl' i j h).1
  have hR := fun i j h => (hl' i j h).2
  obtain ⟨g, hg, hg1, hg2⟩ := shift (l a b).2.2 f hf
  have ga : g a = a := hg2 a (lt_irrefl _)
  have gb : g b = b := hg2 b (not_lt.2 (le_of_lt hab))
  have leg := type_leg hL (f b)
  have mem : ∀ x, x < b → (f x, some (l x b)) ∈ {e : Below omegaOne × Option (Lab (Below omegaOne)) | L e.1 (f b) = e.2 ∧ e.1 < f b} :=
    fun x hx => ⟨hl x b hx, hf hx⟩
  have T1 : ∀ x y, x < y → y ≤ a → f x ∉ (l a b).2.2 → l x y = (( (l x b).1, (l y b).1, (l x y).2.2) : Lab _) ∧ (l x b).2.1 = (l y b).2.1 := by
    intro x y hxy hya hxT
    have hxa := hxy.trans_le hya
    have := leg.2.2 (f x) (f y) (f a) _ _ _ (mem x (hxa.trans hab)) (mem y (hya.trans_lt hab)) (mem a hab)
      (l x y) (hl x y hxy) (by
        rcases hya.eq_or_lt with h | h
        · exact Or.inl (by rw [h])
        · exact Or.inr (by rw [hl y a h]; simp)) (by rw [hl x a hxa]; simp) hxT
    exact ⟨Prod.ext this.1.symm (Prod.ext this.2.1.symm rfl), this.2.2⟩
  refine ⟨fun x => if x = b then (l a b).2.1 else (l (g x) b).1, fun x y hxy => ?_⟩
  have hxb : x ≠ b := by
    rintro rfl
    rcases tri y with h | h | h
    · have h5 : a.1 < y.1 := hab.trans hxy
      exact absurd (h5.trans h) (lt_irrefl _)
    · rw [h] at hxy; exact absurd hxy (not_lt.2 hab.le)
    · rw [h] at hxy; exact absurd hxy (lt_irrefl _)
  have xa : x.1 < Ordinal.omega 0 ∨ x = a := by
    rcases tri x with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hxb
  simp only [if_neg hxb]
  by_cases hyb : y = b
  · simp only [if_pos hyb]
    rcases xa with h | rfl
    · have h1 : g x < a := (hg1 x h).1
      have := (T1 (g x) a h1 le_rfl (hg1 x h).2).2
      rw [← this]
      exact hR _ _ (h1.trans hab)
    · rw [ga]; exact hR _ _ hab
  · simp only [if_neg hyb]
    have hya : y ≤ a := by
      rcases tri y with h | h | h
      · exact le_of_lt h
      · exact h.le
      · exact absurd h hyb
    have hx : x.1 < Ordinal.omega 0 := hxy.trans_le hya
    have hgya : g y ≤ a := by rw [← ga]; exact hg.monotone hya
    have h1 := (T1 (g x) (g y) (hg hxy) hgya (hg1 x hx).2).1
    have h2 := hR (g x) (g y) (hg hxy)
    rw [h1] at h2
    exact h2

theorem sierp (α : Ordinal.{0}) (hα : α < omegaOne) :
    ∃ H : PairMarking 2 α, AvoidsOmegaPlusTwo H ∧ ∀ i j h, H i j h ≠ none := by
  classical
  haveI := below_ctbl α hα
  obtain ⟨e, he⟩ := exists_injective_nat (Below α)
  refine ⟨fun i j _ => if e i < e j then some 0 else some 1, ?_, fun i j h => by
    by_cases h' : e i < e j <;> simp [h']⟩
  rintro c ⟨f, hf, _, h⟩
  have w0 : Ordinal.omega 0 = Ordinal.omega0 := Ordinal.omega_zero
  let a : Below (Ordinal.omega 0 + 2) := ⟨Ordinal.omega 0, by
    exact lt_add_of_pos_right _ (by norm_num)⟩
  let u : ℕ → Below (Ordinal.omega 0 + 2) := fun n => ⟨n,
    ((Ordinal.natCast_lt_omega0 n).trans_eq w0.symm).trans_le le_self_add⟩
  have hu : StrictMono u := by
    intro m n hmn
    show (m : Ordinal.{0}) < n
    exact_mod_cast hmn
  have hua : ∀ n, u n < a := fun n => (Ordinal.natCast_lt_omega0 n).trans_eq w0.symm
  by_cases hc : c = 0
  · subst hc
    have h1 : ∀ n, e (f (u n)) < e (f a) := by
      intro n
      have := h (u n) a (hua n)
      by_contra hcon
      simp [hcon] at this
    have h2 : Function.Injective (fun n => e (f (u n))) := he.comp (hf.injective.comp hu.injective)
    exact Set.infinite_range_of_injective h2 ((Set.finite_Iio (e (f a))).subset (by rintro _ ⟨n, rfl⟩; exact h1 n))
  · have h1 : ∀ m n, m < n → e (f (u n)) < e (f (u m)) := by
      intro m n hmn
      have := h (u m) (u n) (hu hmn)
      have h3 : ¬ e (f (u m)) < e (f (u n)) := by
        intro hcon
        simp [hcon] at this
        exact hc this.symm
      refine lt_of_le_of_ne (not_lt.1 h3) fun h4 => ?_
      exact absurd (hu.injective (hf.injective (he h4))) hmn.ne'
    exact (WellFounded.not_rel_apply_succ (r := (· < · : ℕ → ℕ → Prop)) (fun n => e (f (u n)))).elim fun n hn =>
      hn (h1 n (n+1) (Nat.lt_succ_self n))

theorem part1 (hCH : Cardinal.mk (Set ℕ) = Cardinal.aleph 1) :
      ∃ G : PairMarking 2 omegaOne, AvoidsOmegaPlusTwo G ∧
        ∀ S : Set (Below omegaOne), ¬ S.Countable →
          ∀ α : Ordinal.{0}, α < omegaOne →
            HasClique G S α (· ≠ none) ∧
            ∀ H : PairMarking 2 α, AvoidsOmegaPlusTwo H → ContainsInduced G S H := by
  classical
  haveI := below_unc
  haveI : Infinite (Below omegaOne) := inferInstance
  haveI : NoMaxOrder (Below omegaOne) := ⟨fun a => by
    obtain ⟨b, hb⟩ := ctbl_bdd below_iio (A := {a}) (by simp)
    exact ⟨b, hb a rfl⟩⟩
  have al : Cardinal.aleph0 ≤ (Cardinal.aleph 1 : Cardinal.{1}) := Cardinal.aleph0_le_aleph 1
  have cVV : Cardinal.mk (Below omegaOne × Below omegaOne) = Cardinal.aleph 1 := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, below_mk, Cardinal.mul_eq_self al]
  have cLab : Cardinal.mk (Option (Lab (Below omegaOne))) ≤ Cardinal.aleph 1 := by
    rw [Cardinal.mk_option]
    refine Cardinal.add_le_of_le al ?_ (Cardinal.one_le_aleph0.trans al)
    simp only [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mk_finset_of_infinite, below_mk, Cardinal.mul_eq_self al, le_refl]
  have cW : Cardinal.mk (WW (Below omegaOne)) ≤ Cardinal.aleph 1 := by
    rw [Cardinal.mk_finset_of_infinite, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, below_mk]
    exact Cardinal.mul_le_of_le al le_rfl cLab
  have cT : Cardinal.mk (Below omegaOne × Below omegaOne × Fin 2) ≤ Cardinal.aleph 1 := by
    have : Cardinal.mk (Below omegaOne × Fin 2) ≤ Cardinal.aleph 1 := by
      rw [Cardinal.mk_prod, below_mk]
      refine Cardinal.mul_le_of_le al (by simp) ?_
      exact le_trans (by simpa using (Cardinal.nat_lt_aleph0 2).le) al
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, below_mk]
    exact Cardinal.mul_le_of_le al le_rfl this
  obtain ⟨eB, heB⟩ := enum hCH (Below omegaOne) below_mk.le
  obtain ⟨eD, heD⟩ := enum hCH (WW (Below omegaOne)) cW
  obtain ⟨eT, heT⟩ := enum hCH _ cT
  obtain ⟨cd⟩ := (Cardinal.le_def _ _).1 (cVV.trans below_mk.symm).le
  obtain ⟨L, hL⟩ := rec_exists below_iio eB eD
  let Rel : Below omegaOne → Below omegaOne → Fin 2 → Prop := fun u v k =>
    ∃ ξ i j, u = cd (ξ, i) ∧ v = cd (ξ, j) ∧ TG (eT ξ) ∧ (i, j, k) ∈ eT ξ
  have Relf : ∀ u v k k', Rel u v k → Rel u v k' → k = k' := by
    rintro u v k k' ⟨ξ, i, j, rfl, rfl, h1, h2⟩ ⟨ξ', i', j', h3, h4, h5, h6⟩
    have h3 := cd.injective h3
    have h4 := cd.injective h4
    simp only [Prod.mk.injEq] at h3 h4
    obtain ⟨rfl, rfl⟩ := h3
    obtain ⟨_, rfl⟩ := h4
    exact h1.2.1 _ _ _ _ h2 h6
  let G : PairMarking 2 omegaOne := fun x y _ =>
    if h : ∃ k, ∃ l, L x y = some l ∧ Rel l.1 l.2.1 k then some h.choose else none
  have hG : ∀ x y h k, G x y h = some k ↔ ∃ l, L x y = some l ∧ Rel l.1 l.2.1 k := by
    intro x y h k
    constructor
    · intro hk
      by_cases h' : ∃ k, ∃ l, L x y = some l ∧ Rel l.1 l.2.1 k
      · have : G x y h = some h'.choose := dif_pos h'
        rw [this] at hk
        rw [← Option.some.inj hk]; exact h'.choose_spec
      · have : G x y h = none := dif_neg h'
        rw [this] at hk; simp at hk
    · intro hk
      have h' : ∃ k, ∃ l, L x y = some l ∧ Rel l.1 l.2.1 k := ⟨k, hk⟩
      have h2 : G x y h = some h'.choose := dif_pos h'
      rw [h2]
      obtain ⟨l, h3, h4⟩ := hk
      obtain ⟨l', h5, h6⟩ := h'.choose_spec
      rw [h3] at h5
      rw [← Option.some.inj h5] at h6
      rw [Relf _ _ _ _ h6 h4]
  have ind : ∀ S : Set (Below omegaOne), ¬ S.Countable → ∀ α : Ordinal.{0}, α < omegaOne →
      ∀ H : PairMarking 2 α, AvoidsOmegaPlusTwo H → ContainsInduced G S H := by
    intro S hS α hα H hH
    haveI := below_ctbl α hα
    let em : Below α → Below omegaOne := fun i => ⟨i.1, lt_trans i.2 hα⟩
    have hem : ∀ i j, em i = em j → i = j := fun i j h => by
      have h' : (em i).1 = (em j).1 := congrArg Subtype.val h
      exact Subtype.ext h'
    let A : Set (Below omegaOne × Below omegaOne × Fin 2) := {t | ∃ i j h, t.1 = em i ∧ t.2.1 = em j ∧ H i j h = some t.2.2}
    have hA : A.Countable := by
      refine (Set.countable_range (fun t : Below α × Below α × Fin 2 => (em t.1, em t.2.1, t.2.2))).mono ?_
      rintro ⟨x, y, k⟩ ⟨i, j, h, h1, h2, h3⟩
      exact ⟨(i, j, k), by simp only at h1 h2; rw [h1, h2]⟩
    have hTG : TG A := by
      refine ⟨?_, ?_, ?_⟩
      · rintro i j k ⟨i', j', h, h1, h2, h3⟩
        simp only at h1 h2
        rw [h1, h2]; exact h
      · rintro i j k k' ⟨i', j', h, h1, h2, h3⟩ ⟨i'', j'', h', h1', h2', h3'⟩
        simp only at h1 h2 h3 h1' h2' h3'
        obtain rfl := hem _ _ (h1.symm.trans h1')
        obtain rfl := hem _ _ (h2.symm.trans h2')
        exact Option.some.inj (h3.symm.trans h3')
      · rintro k ⟨f, hf, h⟩
        have ex : ∀ i, ∃ i', f i = em i' := by
          intro i
          let z : Below (Ordinal.omega 0 + 2) := ⟨Ordinal.omega 0 + 1, (add_lt_add_iff_left _).2 (by norm_num)⟩
          let z' : Below (Ordinal.omega 0 + 2) := ⟨Ordinal.omega 0, lt_add_of_pos_right _ (by norm_num)⟩
          have hz : z' < z := by
            show Ordinal.omega 0 < Ordinal.omega 0 + 1
            exact lt_add_of_pos_right _ (by norm_num)
          rcases lt_trichotomy i z with h1 | h1 | h1
          · obtain ⟨i', _, _, h2, _⟩ := h _ _ h1; exact ⟨i', h2⟩
          · rw [h1]; obtain ⟨_, j', _, _, h2, _⟩ := h _ _ hz; exact ⟨j', h2⟩
          · obtain ⟨_, j', _, _, h2, _⟩ := h _ _ h1; exact ⟨j', h2⟩
        choose f' hf' using ex
        have mono' : StrictMono f' := by
          intro i j hij
          have := hf hij
          rw [hf', hf'] at this
          exact this
        refine hH k ⟨f', mono', fun _ => trivial, fun i j hij => ?_⟩
        obtain ⟨i', j', h', h1, h2, h3⟩ := h i j hij
        simp only [hf'] at h1 h2 h3
        obtain rfl := hem _ _ h1
        obtain rfl := hem _ _ h2
        exact h3
    obtain ⟨ξ, hξ⟩ := heT A hA
    obtain ⟨f, hf, hfS, hfL⟩ := embed (I := Below α) below_iio heB heD hL S hS (fun i => cd (ξ, em i))
    refine ⟨f, hf, hfS, fun i j hij => ?_⟩
    apply Option.ext
    intro k
    refine (hG _ _ (hf hij) k).trans ?_
    obtain ⟨T, hT⟩ := hfL i j hij
    constructor
    · rintro ⟨l, h1, ξ', i', j', h2, h3, h4, h5⟩
      rw [hT] at h1
      rw [← Option.some.inj h1] at h2 h3
      have h2 := cd.injective h2
      have h3 := cd.injective h3
      simp only [Prod.mk.injEq] at h2 h3
      obtain ⟨rfl, rfl⟩ := h2
      obtain ⟨_, rfl⟩ := h3
      rw [hξ] at h5
      obtain ⟨i', j', h', h6, h7, h8⟩ := h5
      obtain rfl := hem _ _ h6
      obtain rfl := hem _ _ h7
      exact h8
    · intro hk
      exact ⟨_, hT, ξ, em i, em j, rfl, rfl, by rw [hξ]; exact hTG, by rw [hξ]; exact ⟨i, j, hij, rfl, rfl, hk⟩⟩
  refine ⟨G, ?_, fun S hS α hα => ⟨?_, ind S hS α hα⟩⟩
  · rintro k ⟨f, hf, _, h⟩
    obtain ⟨ρ, hρ⟩ := avoid_final hL Rel k f hf (fun i j hij => (hG _ _ (hf hij) k).1 (h i j hij))
    let z : Below (Ordinal.omega 0 + 2) := ⟨Ordinal.omega 0 + 1, (add_lt_add_iff_left _).2 (by norm_num)⟩
    let z' : Below (Ordinal.omega 0 + 2) := ⟨Ordinal.omega 0, lt_add_of_pos_right _ (by norm_num)⟩
    have hz : z' < z := by
      show Ordinal.omega 0 < Ordinal.omega 0 + 1
      exact lt_add_of_pos_right _ (by norm_num)
    have dec : ∀ i, ∃ p, ρ i = cd p := by
      intro i
      rcases lt_trichotomy i z with h1 | h1 | h1
      · obtain ⟨ξ, a, b, h2, h3, _⟩ := hρ _ _ h1; exact ⟨_, h2⟩
      · rw [h1]; obtain ⟨ξ, a, b, h2, h3, _⟩ := hρ _ _ hz; exact ⟨_, h3⟩
      · obtain ⟨ξ, a, b, h2, h3, _⟩ := hρ _ _ h1; exact ⟨_, h3⟩
    choose p hp using dec
    have h1 : ∀ i j, i < j → (p i).1 = (p j).1 ∧ TG (eT (p i).1) ∧ ((p i).2, (p j).2, k) ∈ eT (p i).1 := by
      intro i j hij
      obtain ⟨ξ, a, b, h2, h3, h4, h5⟩ := hρ i j hij
      rw [hp] at h2 h3
      rw [cd.injective h2, cd.injective h3]
      exact ⟨rfl, h4, h5⟩
    have h2 : ∀ i, (p i).1 = (p z).1 := by
      intro i
      rcases lt_trichotomy i z with h | h | h
      · exact (h1 _ _ h).1
      · rw [h]
      · exact (h1 _ _ h).1.symm
    have h3 : TG (eT (p z).1) := by rw [← h2 z']; exact (h1 _ _ hz).2.1
    have h4 : ∀ i j, i < j → ((p i).2, (p j).2, k) ∈ eT (p z).1 := by
      intro i j hij; rw [← h2 i]; exact (h1 _ _ hij).2.2
    exact h3.2.2 k ⟨fun i => (p i).2, fun i j hij => h3.1 _ _ _ (h4 i j hij), h4⟩
  · obtain ⟨H, h1, h2⟩ := sierp α hα
    obtain ⟨f, hf, h3, h4⟩ := ind S hS α hα H h1
    exact ⟨f, hf, h3, fun i j h hc => h2 i j h ((h4 i j h).symm.trans hc)⟩

end Prove2MeErdosHajnalCountableCliques.Proof_ch_universality_and_sharp_cutoff

open Prove2MeErdosHajnalCountableCliques.Proof_ch_universality_and_sharp_cutoff

theorem Prove2MeErdosHajnalCountableCliques.ch_universality_and_sharp_cutoff :
    (Cardinal.mk (Set ℕ) = Cardinal.aleph 1 →
      ∃ G : PairMarking 2 omegaOne, AvoidsOmegaPlusTwo G ∧
        ∀ S : Set (Below omegaOne), ¬ S.Countable →
          ∀ α : Ordinal.{0}, α < omegaOne →
            HasClique G S α (· ≠ none) ∧
            ∀ H : PairMarking 2 α, AvoidsOmegaPlusTwo H → ContainsInduced G S H) ∧
    (∀ (k : ℕ) (G : PairMarking k omegaOne),
      (∀ S : Set (Below omegaOne), ¬ S.Countable →
        ∃ x ∈ S, ∃ y ∈ S, ∃ h : x < y, G x y h ≠ none) →
      ∃ c : Fin k, HasClique G Set.univ (Ordinal.omega 0 + 1) (· = some c)) := by
  exact ⟨part1, part2⟩
