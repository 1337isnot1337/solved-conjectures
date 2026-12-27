-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeSecondSmallestTerminalAvoidance.Proof_explicit_leading_term.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 and Claude Opus 5.5 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeSecondSmallestTerminalAvoidance

open Prove2MeSecondSmallestTerminalAvoidance

open scoped BigOperators

namespace Prove2MeSecondSmallestTerminalAvoidance.Proof_explicit_leading_term

/-- `1234`-avoidance. -/
def Av4 {n : ℕ} (p : Fin n → Fin n) : Prop :=
  ∀ a b c d : Fin n, a < b → b < c → c < d → p a < p b → p b < p c → p c < p d → False

/-- pattern form of `Allowed p 4 2`. -/
def Good {n : ℕ} (p : Fin n → Fin n) : Prop :=
  ∀ a b c d e : Fin n, a < b → b < c → c < d → d < e → p a < p b → p b < p c → p c < p d →
    p a < p e ∧ p e < p b

/-- front (all but last entry) contains `1234`. -/
def BadFront {n : ℕ} (p : Fin n → Fin n) : Prop :=
  ∃ a b c d e : Fin n, a < b ∧ b < c ∧ c < d ∧ d < e ∧ p a < p b ∧ p b < p c ∧ p c < p d

noncomputable def f4 (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : Equiv.Perm (Fin n) => Av4 p)).card

noncomputable def R4 (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : Equiv.Perm (Fin n) => Good p ∧ BadFront p)).card

theorem allowed_iff {n : ℕ} (p : Equiv.Perm (Fin n)) :
    Prove2MeSecondSmallestTerminalAvoidance.Allowed p 4 2 ↔ Good p := by
  constructor
  · intro h a b c d e hab hbc hcd hde h1 h2 h3
    have hm : StrictMono ![a,b,c,d,e] := by
      rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i <;> simpa
    have h4 := h (OrderEmbedding.ofStrictMono _ hm)
      (by rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i <;> simpa)
    rw [Finset.card_filter, Fin.sum_univ_five] at h4
    have hne : p e ≠ p b := fun h => absurd (p.injective h) (by omega)
    have e4 : (OrderEmbedding.ofStrictMono _ hm) (Fin.last 4) = e := rfl
    have e0 : (OrderEmbedding.ofStrictMono _ hm) 0 = a := rfl
    have e1 : (OrderEmbedding.ofStrictMono _ hm) 1 = b := rfl
    have e2 : (OrderEmbedding.ofStrictMono _ hm) 2 = c := rfl
    have e3 : (OrderEmbedding.ofStrictMono _ hm) 3 = d := rfl
    have e5 : (OrderEmbedding.ofStrictMono _ hm) 4 = e := rfl
    rw [e4, e0, e1, e2, e3, e5] at h4
    split_ifs at h4 <;> omega
  · intro h pos hs
    have h01 : pos 0 < pos 1 := pos.strictMono (by decide)
    have h12 : pos 1 < pos 2 := pos.strictMono (by decide)
    have h23 : pos 2 < pos 3 := pos.strictMono (by decide)
    have h34 : pos 3 < pos 4 := pos.strictMono (by decide)
    have g1 : p (pos 0) < p (pos 1) := hs (show (0 : Fin 4) < 1 by decide)
    have g2 : p (pos 1) < p (pos 2) := hs (show (1 : Fin 4) < 2 by decide)
    have g3 : p (pos 2) < p (pos 3) := hs (show (2 : Fin 4) < 3 by decide)
    have := h _ _ _ _ _ h01 h12 h23 h34 g1 g2 g3
    rw [Finset.card_filter, Fin.sum_univ_five]
    have e4 : pos (Fin.last 4) = pos 4 := rfl
    rw [e4]
    split_ifs <;> omega

/-- append a last value. -/
def extFun {n : ℕ} (s : Equiv.Perm (Fin n)) (v : Fin (n+1)) : Fin (n+1) → Fin (n+1) :=
  fun i => Fin.lastCases (motive := fun _ => Fin (n+1)) v (fun j => v.succAbove (s j)) i

theorem extFun_last {n : ℕ} (s : Equiv.Perm (Fin n)) (v : Fin (n+1)) :
    extFun s v (Fin.last n) = v := by simp [extFun]

theorem extFun_cast {n : ℕ} (s : Equiv.Perm (Fin n)) (v : Fin (n+1)) (j : Fin n) :
    extFun s v j.castSucc = v.succAbove (s j) := by simp [extFun]

theorem extFun_inj {n : ℕ} (s : Equiv.Perm (Fin n)) (v : Fin (n+1)) :
    Function.Injective (extFun s v) := by
  intro i j h
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => rfl
    | cast j =>
      rw [extFun_last, extFun_cast] at h
      exact absurd h.symm (Fin.succAbove_ne _ _)
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      rw [extFun_last, extFun_cast] at h
      exact absurd h (Fin.succAbove_ne _ _)
    | cast j =>
      rw [extFun_cast, extFun_cast] at h
      have := s.injective (Fin.succAbove_right_injective h)
      rw [this]

noncomputable def ext {n : ℕ} (x : Equiv.Perm (Fin n) × Fin (n+1)) : Equiv.Perm (Fin (n+1)) :=
  Equiv.ofBijective (extFun x.1 x.2) (Finite.injective_iff_bijective.mp (extFun_inj x.1 x.2))

theorem ext_last {n : ℕ} (x : Equiv.Perm (Fin n) × Fin (n+1)) :
    ext x (Fin.last n) = x.2 := extFun_last _ _

theorem ext_cast {n : ℕ} (x : Equiv.Perm (Fin n) × Fin (n+1)) (j : Fin n) :
    ext x j.castSucc = x.2.succAbove (x.1 j) := extFun_cast _ _ _

theorem ext_bij (n : ℕ) : Function.Bijective (ext (n := n)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨s, v⟩ ⟨s', v'⟩ h
    have h1 : v = v' := by
      have := ext_last (s, v)
      rw [h, ext_last] at this
      exact this.symm
    subst h1
    have h2 : s = s' := by
      ext j
      have := ext_cast (s, v) j
      rw [h, ext_cast] at this
      have := Fin.succAbove_right_injective this
      simp only at this
      rw [this]
    rw [h2]
  · simp [Fintype.card_perm, Nat.factorial_succ, mul_comm]

noncomputable def extEquiv (n : ℕ) : Equiv.Perm (Fin n) × Fin (n+1) ≃ Equiv.Perm (Fin (n+1)) :=
  Equiv.ofBijective ext (ext_bij n)

theorem cast_lift {n : ℕ} (a : Fin (n+1)) (h : (a:ℕ) < n) : ∃ a' : Fin n, a = a'.castSucc := ⟨⟨a, h⟩, rfl⟩

theorem ext_lt {n : ℕ} (s : Equiv.Perm (Fin n)) (v : Fin (n+1)) (i j : Fin n) :
    ext (s, v) i.castSucc < ext (s, v) j.castSucc ↔ s i < s j := by
  rw [ext_cast, ext_cast, Fin.succAbove_lt_succAbove_iff]

theorem badfront_ext {n : ℕ} (s : Equiv.Perm (Fin n)) (v : Fin (n+1)) :
    BadFront (ext (s, v)) ↔ ¬ Av4 s := by
  unfold BadFront Av4
  push Not
  constructor
  · rintro ⟨a, b, c, d, e, h1, h2, h3, h4, h5, h6, h7⟩
    obtain ⟨a, rfl⟩ := cast_lift a (by omega)
    obtain ⟨b, rfl⟩ := cast_lift b (by omega)
    obtain ⟨c, rfl⟩ := cast_lift c (by omega)
    obtain ⟨d, rfl⟩ := cast_lift d (by omega)
    rw [ext_lt] at h5 h6 h7
    exact ⟨a, b, c, d, by simpa using h1, by simpa using h2, by simpa using h3, h5, h6, h7, trivial⟩
  · rintro ⟨a, b, c, d, h1, h2, h3, h5, h6, h7, -⟩
    exact ⟨a.castSucc, b.castSucc, c.castSucc, d.castSucc, Fin.last n, by simpa using h1, by simpa using h2, by simpa using h3, Fin.castSucc_lt_last _, (ext_lt _ _ _ _).mpr h5, (ext_lt _ _ _ _).mpr h6, (ext_lt _ _ _ _).mpr h7⟩

theorem good_of_nbf {n : ℕ} {p : Fin n → Fin n} (h : ¬ BadFront p) : Good p :=
  fun a b c d e h1 h2 h3 h4 h5 h6 h7 => absurd ⟨a, b, c, d, e, h1, h2, h3, h4, h5, h6, h7⟩ h

noncomputable def Hx : (t : ℕ) → {n : ℕ} → Equiv.Perm (Fin n) → ℕ
  | 0, _, p => by classical exact if Good p then 1 else 0
  | t+1, n, p => ∑ v : Fin (n+1), Hx t (ext (p, v))

theorem count_split (n : ℕ) :
    Prove2MeSecondSmallestTerminalAvoidance.avoidanceCount (n+1) 4 2 = (n+1) * f4 n + R4 (n+1) := by
  classical
  unfold Prove2MeSecondSmallestTerminalAvoidance.avoidanceCount f4 R4
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter]
  rw [← (extEquiv n).sum_comp, ← (extEquiv n).sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  have e : (n+1) * (if Av4 s then 1 else 0) = ∑ v : Fin (n+1), (if Av4 s then 1 else 0) := by simp
  rw [e, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  have e2 : extEquiv n (s, v) = ext (s, v) := rfl
  rw [e2, allowed_iff, badfront_ext]
  by_cases h : Av4 s
  · have : Good (ext (s, v)) := good_of_nbf (by rw [badfront_ext]; exact not_not.mpr h)
    simp [h, this]
  · simp [h]

theorem R4_J (n : ℕ) : R4 (n+1) = ∑ s : Equiv.Perm (Fin n), (by classical exact if Av4 s then 0 else Hx 1 s) := by
  classical
  unfold R4
  rw [Finset.card_filter]
  rw [← (extEquiv n).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  have e2 : ∀ v, extEquiv n (s, v) = ext (s, v) := fun _ => rfl
  simp only [e2, badfront_ext, Hx]
  by_cases h : Av4 s <;> simp [h]

/-- generating tree counts (0-indexed values). -/
def Ftree : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | k+1, X, Y => Ftree k (X+1) (Y+1) + ∑ j ∈ Finset.Ico 1 (X+1), Ftree k j (Y+1)
      + ∑ j ∈ Finset.Ico (X+1) (Y+1), Ftree k X j

def E2 {n : ℕ} (s : Equiv.Perm (Fin n)) (w : ℕ) : Prop :=
  ∃ i j : Fin n, i < j ∧ s i < s j ∧ (s j : ℕ) < w

def E3 {n : ℕ} (s : Equiv.Perm (Fin n)) (w : ℕ) : Prop :=
  ∃ i j k : Fin n, i < j ∧ j < k ∧ s i < s j ∧ s j < s k ∧ (s k : ℕ) < w

/-- `X`, `Y` are the least values ending a `12`, a `123` (or `n` if none). -/
def Stat {n : ℕ} (s : Equiv.Perm (Fin n)) (X Y : ℕ) : Prop :=
  X ≤ Y ∧ Y ≤ n ∧ (∀ w ≤ n, E2 s w ↔ X < w) ∧ (∀ w ≤ n, E3 s w ↔ Y < w)

def shv (v k : ℕ) : ℕ := if k < v then k else k+1

theorem val_succAbove {n : ℕ} (v : Fin (n+1)) (j : Fin n) :
    ((v.succAbove j : Fin (n+1)) : ℕ) = shv v j := by
  unfold shv Fin.succAbove
  simp only [Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp

theorem E2_ext {n : ℕ} (s : Equiv.Perm (Fin n)) (v : Fin (n+1)) (w : ℕ) :
    E2 (ext (s, v)) w ↔ (∃ i j : Fin n, i < j ∧ s i < s j ∧ shv v (s j) < w) ∨
      ((v:ℕ) < w ∧ 0 < (v:ℕ)) := by
  constructor
  · rintro ⟨i, j, hij, h1, h2⟩
    have hi : (i:ℕ) < n := by have := j.isLt; omega
    have ei : i = (⟨i, hi⟩ : Fin n).castSucc := rfl
    induction j using Fin.lastCases with
    | last =>
      right
      rw [ext_last] at h1 h2
      have := Fin.lt_def.mp h1
      simp only at this
      exact ⟨h2, by omega⟩
    | cast j =>
      left
      rw [ei, ext_cast, ext_cast, Fin.succAbove_lt_succAbove_iff] at h1
      rw [ext_cast, val_succAbove] at h2
      exact ⟨_, j, by rw [Fin.lt_def] at hij ⊢; simpa using hij, h1, h2⟩
  · rintro (⟨i, j, hij, h1, h2⟩ | ⟨h1, h2⟩)
    · refine ⟨i.castSucc, j.castSucc, by simpa using hij, ?_, ?_⟩
      · rw [ext_cast, ext_cast, Fin.succAbove_lt_succAbove_iff]; exact h1
      · rw [ext_cast, val_succAbove]; exact h2
    · have hn : 0 < n := by have := v.isLt; omega
      refine ⟨(s.symm ⟨0, hn⟩).castSucc, Fin.last n, Fin.castSucc_lt_last _, ?_, ?_⟩
      · rw [ext_cast, ext_last, Fin.lt_def, val_succAbove]
        simp [shv, h2]
      · rw [ext_last]; exact h1

theorem E3_ext {n : ℕ} (s : Equiv.Perm (Fin n)) (v : Fin (n+1)) (w : ℕ) :
    E3 (ext (s, v)) w ↔ (∃ i j k : Fin n, i < j ∧ j < k ∧ s i < s j ∧ s j < s k ∧ shv v (s k) < w) ∨
      ((v:ℕ) < w ∧ E2 s v) := by
  constructor
  · rintro ⟨i, j, k, hij, hjk, h1, h2, h3⟩
    have hj : (j:ℕ) < n := by have := k.isLt; omega
    have hi : (i:ℕ) < n := by omega
    have ei : i = (⟨i, hi⟩ : Fin n).castSucc := rfl
    have ej : j = (⟨j, hj⟩ : Fin n).castSucc := rfl
    rw [ei, ej, ext_cast, ext_cast, Fin.succAbove_lt_succAbove_iff] at h1
    induction k using Fin.lastCases with
    | last =>
      right
      rw [ext_last] at h2 h3
      refine ⟨h3, _, _, ?_, h1, ?_⟩
      · rw [Fin.lt_def] at hij ⊢; exact hij
      · rw [ej, ext_cast, Fin.succAbove_lt_iff_castSucc_lt, Fin.lt_def] at h2
        simpa using h2
    | cast k =>
      left
      rw [ej, ext_cast, ext_cast, Fin.succAbove_lt_succAbove_iff] at h2
      rw [ext_cast, val_succAbove] at h3
      exact ⟨_, _, k, by rw [Fin.lt_def] at hij ⊢; exact hij, by rw [Fin.lt_def] at hjk ⊢; simpa using hjk, h1, h2, h3⟩
  · rintro (⟨i, j, k, hij, hjk, h1, h2, h3⟩ | ⟨h1, i, j, hij, h2, h3⟩)
    · refine ⟨i.castSucc, j.castSucc, k.castSucc, by simpa using hij, by simpa using hjk, ?_, ?_, ?_⟩
      · rw [ext_cast, ext_cast, Fin.succAbove_lt_succAbove_iff]; exact h1
      · rw [ext_cast, ext_cast, Fin.succAbove_lt_succAbove_iff]; exact h2
      · rw [ext_cast, val_succAbove]; exact h3
    · refine ⟨i.castSucc, j.castSucc, Fin.last n, by simpa using hij, Fin.castSucc_lt_last _, ?_, ?_, ?_⟩
      · rw [ext_cast, ext_cast, Fin.succAbove_lt_succAbove_iff]; exact h2
      · rw [ext_cast, ext_last, Fin.succAbove_lt_iff_castSucc_lt, Fin.lt_def]; simpa using h3
      · rw [ext_last]; exact h1

theorem Av4_ext {n : ℕ} (s : Equiv.Perm (Fin n)) (v : Fin (n+1)) :
    Av4 (ext (s, v)) ↔ Av4 s ∧ ¬ E3 s v := by
  constructor
  · intro h
    constructor
    · intro a b c d hab hbc hcd h1 h2 h3
      refine h a.castSucc b.castSucc c.castSucc d.castSucc (by simpa using hab) (by simpa using hbc)
        (by simpa using hcd) ?_ ?_ ?_ <;>
      · rw [ext_cast, ext_cast, Fin.succAbove_lt_succAbove_iff]; assumption
    · rintro ⟨i, j, k, hij, hjk, h1, h2, h3⟩
      refine h i.castSucc j.castSucc k.castSucc (Fin.last n) (by simpa using hij) (by simpa using hjk)
        (Fin.castSucc_lt_last _) ?_ ?_ ?_
      · rw [ext_cast, ext_cast, Fin.succAbove_lt_succAbove_iff]; exact h1
      · rw [ext_cast, ext_cast, Fin.succAbove_lt_succAbove_iff]; exact h2
      · rw [ext_cast, ext_last, Fin.succAbove_lt_iff_castSucc_lt, Fin.lt_def]; simpa using h3
  · rintro ⟨h, h'⟩ a b c d hab hbc hcd h1 h2 h3
    have hc : (c:ℕ) < n := by have := d.isLt; omega
    have hb : (b:ℕ) < n := by omega
    have ha : (a:ℕ) < n := by omega
    have ea : a = (⟨a, ha⟩ : Fin n).castSucc := rfl
    have eb : b = (⟨b, hb⟩ : Fin n).castSucc := rfl
    have ec : c = (⟨c, hc⟩ : Fin n).castSucc := rfl
    rw [ea, eb, ext_cast, ext_cast, Fin.succAbove_lt_succAbove_iff] at h1
    rw [eb, ec, ext_cast, ext_cast, Fin.succAbove_lt_succAbove_iff] at h2
    have hab' : (⟨a, ha⟩ : Fin n) < ⟨b, hb⟩ := by rw [Fin.lt_def] at hab ⊢; exact hab
    have hbc' : (⟨b, hb⟩ : Fin n) < ⟨c, hc⟩ := by rw [Fin.lt_def] at hbc ⊢; exact hbc
    induction d using Fin.lastCases with
    | last =>
      apply h'
      rw [ec, ext_cast, ext_last, Fin.succAbove_lt_iff_castSucc_lt, Fin.lt_def] at h3
      exact ⟨_, _, _, hab', hbc', h1, h2, by simpa using h3⟩
    | cast d =>
      rw [ec, ext_cast, ext_cast, Fin.succAbove_lt_succAbove_iff] at h3
      exact h _ _ _ d hab' hbc' (by rw [Fin.lt_def] at hcd ⊢; simpa using hcd) h1 h2 h3

theorem Stat_ext {n : ℕ} {s : Equiv.Perm (Fin n)} {X Y : ℕ} (h : Stat s X Y) (v : Fin (n+1))
    (hv : (v:ℕ) ≤ Y) :
    Stat (ext (s, v)) (if (v:ℕ) = 0 then X+1 else if (v:ℕ) ≤ X then v else X)
      (if (v:ℕ) ≤ X then Y+1 else v) := by
  obtain ⟨hXY, hYn, h2, h3⟩ := h
  refine ⟨by split_ifs <;> omega, by split_ifs <;> omega, ?_, ?_⟩
  · intro w hw
    rw [E2_ext]
    constructor
    · rintro (⟨i, j, hij, a, b⟩ | ⟨a, b⟩)
      · have hx : X < (s j:ℕ) + 1 := (h2 _ (s j).isLt).mp ⟨i, j, hij, a, Nat.lt_succ_self _⟩
        unfold shv at b
        split_ifs at b ⊢ <;> omega
      · split_ifs <;> omega
    · intro hx
      by_cases hc : (v:ℕ) < w ∧ 0 < (v:ℕ)
      · exact Or.inr hc
      · left
        have : E2 s (X+1) := (h2 _ (by split_ifs at hx <;> omega)).mpr (Nat.lt_succ_self _)
        obtain ⟨i, j, hij, a, b⟩ := this
        refine ⟨i, j, hij, a, ?_⟩
        unfold shv
        split_ifs at hx ⊢ <;> omega
  · intro w hw
    rw [E3_ext, h2 v (by omega)]
    constructor
    · rintro (⟨i, j, k, hij, hjk, a, b, c⟩ | ⟨a, b⟩)
      · have hx : Y < (s k:ℕ) + 1 := (h3 _ (s k).isLt).mp ⟨i, j, k, hij, hjk, a, b, Nat.lt_succ_self _⟩
        unfold shv at c
        split_ifs at c ⊢ <;> omega
      · split_ifs <;> omega
    · intro hx
      by_cases hc : (v:ℕ) < w ∧ X < (v:ℕ)
      · exact Or.inr hc
      · left
        have : E3 s (Y+1) := (h3 _ (by split_ifs at hx <;> omega)).mpr (Nat.lt_succ_self _)
        obtain ⟨i, j, k, hij, hjk, a, b, c⟩ := this
        refine ⟨i, j, k, hij, hjk, a, b, ?_⟩
        unfold shv
        split_ifs at hx ⊢ <;> omega

/-- number of `1234`-avoiding extensions by `k` further entries. -/
noncomputable def Gx : (k : ℕ) → {n : ℕ} → Equiv.Perm (Fin n) → ℕ
  | 0, _, s => by classical exact if Av4 s then 1 else 0
  | k+1, n, s => ∑ v : Fin (n+1), Gx k (ext (s, v))

theorem Gx_zero {k n : ℕ} {s : Equiv.Perm (Fin n)} (h : ¬ Av4 s) : Gx k s = 0 := by
  induction k generalizing n with
  | zero => simp [Gx, h]
  | succ k ih =>
    rw [Gx]
    apply Finset.sum_eq_zero
    intro v _
    exact ih (fun h' => h ((Av4_ext s v).mp h').1)

theorem Gx_eq {k n : ℕ} {s : Equiv.Perm (Fin n)} {X Y : ℕ} (h : Stat s X Y) (hs : Av4 s) :
    Gx k s = Ftree k X Y := by
  induction k generalizing n X Y with
  | zero => simp [Gx, hs, Ftree]
  | succ k ih =>
    rw [Gx]
    obtain ⟨g, hg⟩ : ∃ g : ℕ → ℕ, ∀ v, g v = if v ≤ Y then
        Ftree k (if v = 0 then X+1 else if v ≤ X then v else X) (if v ≤ X then Y+1 else v) else 0 :=
      ⟨_, fun _ => rfl⟩
    have h1 : ∀ v : Fin (n+1), Gx k (ext (s, v)) = g v := by
      intro v
      rw [hg]
      have hE := h.2.2.2 v (by omega)
      by_cases hv : (v:ℕ) ≤ Y
      · rw [if_pos hv]
        exact ih (Stat_ext h v hv) ((Av4_ext s v).mpr ⟨hs, by rw [hE]; omega⟩)
      · rw [if_neg hv]
        exact Gx_zero (fun h' => ((Av4_ext s v).mp h').2 (hE.mpr (by omega)))
    rw [Finset.sum_congr rfl (fun v _ => h1 v), Fin.sum_univ_eq_sum_range g (n+1)]
    have hXY := h.1
    have hYn := h.2.1
    rw [← Finset.sum_subset (s₁ := Finset.range (Y+1)) (by intro a; simp; omega)
      (by intro a _ ha; simp at ha; rw [hg, if_neg (by omega)])]
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le (X+1)) (by omega : X+1 ≤ Y+1),
      Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos X)]
    rw [Ftree]
    congr 1
    · congr 1
      · rw [hg]; simp
      · apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_Ico] at hj
        rw [hg, if_pos (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]
    · apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_Ico] at hj
      rw [hg, if_pos (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem sum_Gx (k n : ℕ) : ∑ s : Equiv.Perm (Fin n), Gx k s = f4 (n+k) := by
  classical
  induction k generalizing n with
  | zero =>
    unfold f4
    rw [Finset.card_filter]
    rfl
  | succ k ih =>
    rw [show n + (k+1) = (n+1) + k by omega, ← ih (n+1), ← (extEquiv n).sum_comp, Fintype.sum_prod_type]
    rfl

theorem f4_eq (m : ℕ) : f4 m = Ftree m 0 0 := by
  have h := sum_Gx m 0
  rw [Fintype.sum_unique, zero_add] at h
  rw [← h]
  apply Gx_eq
  · refine ⟨le_rfl, le_rfl, ?_, ?_⟩
    · intro w hw
      constructor
      · rintro ⟨i, -⟩; exact i.elim0
      · omega
    · intro w hw
      constructor
      · rintro ⟨i, -⟩; exact i.elim0
      · omega
  · intro a; exact a.elim0

/-- weight algebra for the generating tree: λ·w(X,Y) minus the children weights. -/
theorem children_weight (a t : ℂ) (ha : a ≠ 0) (ht : t ≠ 0) (X Y : ℕ) (hXY : X ≤ Y) :
    (1+a)^(X+1)*(1+t)^(Y+1) + ∑ j ∈ Finset.Ico 1 (X+1), (1+a)^j*(1+t)^(Y+1)
      + ∑ j ∈ Finset.Ico (X+1) (Y+1), (1+a)^X*(1+t)^j
    = (1+t)*((1+a)^2/a + 1/t) * ((1+a)^X*(1+t)^Y) - (1+t)^(Y+1)*(1+a)/a
      - (1+a)^X*(1+t)^(X+1)/t := by
  rw [← Finset.sum_mul, ← Finset.mul_sum, geom_sum_Ico (by intro h; apply ha; linear_combination h) (by omega),
    geom_sum_Ico (by intro h; apply ht; linear_combination h) (by omega)]
  simp only [add_sub_cancel_left, pow_one]
  field_simp
  ring

theorem ext_val {n : ℕ} (s : Equiv.Perm (Fin n)) (v : Fin (n+1)) (i : Fin n) :
    ((ext (s, v) i.castSucc : Fin (n+1)) : ℕ) = shv v (s i) := by
  rw [ext_cast, val_succAbove]

theorem ext_lt_last {n : ℕ} (s : Equiv.Perm (Fin n)) (v : Fin (n+1)) (i : Fin n) :
    ext (s, v) i.castSucc < ext (s, v) (Fin.last n) ↔ (s i : ℕ) < v := by
  rw [ext_last, Fin.lt_def, ext_val]
  unfold shv; split_ifs <;> simp <;> omega

theorem ext_last_lt {n : ℕ} (s : Equiv.Perm (Fin n)) (v : Fin (n+1)) (i : Fin n) :
    ext (s, v) (Fin.last n) < ext (s, v) i.castSucc ↔ (v:ℕ) ≤ (s i : ℕ) := by
  rw [ext_last, Fin.lt_def, ext_val]
  unfold shv; split_ifs <;> simp <;> omega

theorem Good_ext {n : ℕ} {s : Equiv.Perm (Fin n)} {v : Fin (n+1)} (h : Good (ext (s, v))) : Good s := by
  intro a b c d e h1 h2 h3 h4 h5 h6 h7
  have := h a.castSucc b.castSucc c.castSucc d.castSucc e.castSucc (by simpa using h1) (by simpa using h2)
    (by simpa using h3) (by simpa using h4) ((ext_lt _ _ _ _).mpr h5) ((ext_lt _ _ _ _).mpr h6) ((ext_lt _ _ _ _).mpr h7)
  exact ⟨(ext_lt _ _ _ _).mp this.1, (ext_lt _ _ _ _).mp this.2⟩

theorem Hx_zero {t n : ℕ} {p : Equiv.Perm (Fin n)} (h : ¬ Good p) : Hx t p = 0 := by
  induction t generalizing n with
  | zero => simp [Hx, h]
  | succ t ih =>
    rw [Hx]
    exact Finset.sum_eq_zero (fun v _ => ih (fun h' => h (Good_ext h')))

def Asc {n : ℕ} (p : Equiv.Perm (Fin n)) (a b c d : Fin n) : Prop :=
  a < b ∧ b < c ∧ c < d ∧ p a < p b ∧ p b < p c ∧ p c < p d

theorem Asc_ext {n : ℕ} {p : Equiv.Perm (Fin n)} {a b c d : Fin n} (h : Asc p a b c d) (v : Fin (n+1)) :
    Asc (ext (p, v)) a.castSucc b.castSucc c.castSucc d.castSucc := by
  obtain ⟨h1, h2, h3, h5, h6, h7⟩ := h
  exact ⟨by simpa using h1, by simpa using h2, by simpa using h3, (ext_lt _ _ _ _).mpr h5, (ext_lt _ _ _ _).mpr h6, (ext_lt _ _ _ _).mpr h7⟩

theorem Asc_good {n : ℕ} {p : Equiv.Perm (Fin n)} {a b c d : Fin n} (h : Asc p a b c d) (v : Fin (n+1))
    (hg : Good (ext (p, v))) : (p a : ℕ) < v ∧ (v : ℕ) ≤ p b := by
  obtain ⟨h1, h2, h3, h5, h6, h7⟩ := Asc_ext h v
  have := hg _ _ _ _ (Fin.last n) h1 h2 h3 (Fin.castSucc_lt_last _) h5 h6 h7
  exact ⟨(ext_lt_last _ _ _).mp this.1, (ext_last_lt _ _ _).mp this.2⟩

def Band {n : ℕ} (p : Equiv.Perm (Fin n)) (l x u : ℕ) : Prop :=
  l ≤ x ∧ x ≤ u ∧ ∃ a b c d, Asc p a b c d ∧ (p a : ℕ) + 1 = l ∧ (∃ a' b' c' d', Asc p a' b' c' d' ∧ (p b' : ℕ) = u) ∧
    (∀ y, l ≤ (p y : ℕ) → (p y : ℕ) < u → a < y) ∧
    (x = u ∨ ∃ e1 e2, a < e1 ∧ e1 < e2 ∧ l ≤ (p e1 : ℕ) ∧ p e1 < p e2 ∧ (p e2 : ℕ) = x)

theorem Band_ext {n : ℕ} {p : Equiv.Perm (Fin n)} {l x u : ℕ} (h : Band p l x u) (v : Fin (n+1))
    (hg : Good (ext (p, v))) : l ≤ v ∧ (v:ℕ) ≤ u ∧
      (((v:ℕ) = l ∧ Band (ext (p, v)) l (x+1) (u+1)) ∨ (l < v ∧ (v:ℕ) ≤ x ∧ Band (ext (p, v)) l v (u+1)) ∨
        (x < v ∧ ∃ u', u' < x ∧ l ≤ u' ∧ Band (ext (p, v)) l u' u')) := by
  obtain ⟨hlx, hxu, a, b, c, d, hA, hl, ⟨a', b', c', d', hA', hu⟩, h3, hx⟩ := h
  have g1 := (Asc_good hA v hg).1
  have g2 := (Asc_good hA' v hg).2
  have hlv : l ≤ v := by omega
  have hvu : (v:ℕ) ≤ u := by omega
  have ea : ((ext (p, v) a.castSucc : Fin (n+1)) : ℕ) + 1 = l := by
    rw [ext_val]; unfold shv; split_ifs <;> omega
  have eb : ((ext (p, v) b'.castSucc : Fin (n+1)) : ℕ) = u + 1 := by
    rw [ext_val]; unfold shv; split_ifs <;> omega
  have h3' : ∀ y, l ≤ ((ext (p, v) y : Fin (n+1)) : ℕ) → ((ext (p, v) y : Fin (n+1)) : ℕ) < u + 1 → a.castSucc < y := by
    intro y
    induction y using Fin.lastCases with
    | last => intro _ _; exact Fin.castSucc_lt_last _
    | cast y =>
      intro h4 h5
      rw [ext_val] at h4 h5
      have := h3 y (by unfold shv at h4; split_ifs at h4 <;> omega) (by unfold shv at h5; split_ifs at h5 <;> omega)
      simpa using this
  refine ⟨hlv, hvu, ?_⟩
  rcases Nat.lt_or_ge x v with hxv | hxv
  · right; right
    refine ⟨hxv, ?_⟩
    rcases hx with hx | ⟨e1, e2, k1, k2, k3, k4, k5⟩
    · omega
    have k4' := Fin.lt_def.mp k4
    have ee : ((ext (p, v) e1.castSucc : Fin (n+1)) : ℕ) = p e1 := by
      rw [ext_val]; unfold shv; split_ifs <;> omega
    refine ⟨p e1, by omega, k3, k3, le_rfl, a.castSucc, b.castSucc, c.castSucc, d.castSucc, Asc_ext hA v, ea,
      ⟨a.castSucc, e1.castSucc, e2.castSucc, Fin.last n, ⟨by simpa using k1, by simpa using k2, Fin.castSucc_lt_last _,
        (ext_lt _ _ _ _).mpr (by rw [Fin.lt_def]; omega), (ext_lt _ _ _ _).mpr k4, (ext_lt_last _ _ _).mpr (by omega)⟩, ee⟩,
      fun y h4 h5 => h3' y h4 (by omega), Or.inl rfl⟩
  · rcases Nat.eq_or_lt_of_le hlv with hv | hv
    · left
      refine ⟨hv.symm, by omega, by omega, _, _, _, _, Asc_ext hA v, ea, ⟨_, _, _, _, Asc_ext hA' v, eb⟩, h3', ?_⟩
      rcases hx with hx | ⟨e1, e2, k1, k2, k3, k4, k5⟩
      · left; omega
      · right
        have k4' := Fin.lt_def.mp k4
        refine ⟨e1.castSucc, e2.castSucc, by simpa using k1, by simpa using k2, ?_, (ext_lt _ _ _ _).mpr k4, ?_⟩
        · rw [ext_val]; unfold shv; split_ifs <;> omega
        · rw [ext_val]; unfold shv; split_ifs <;> omega
    · right; left
      refine ⟨hv, hxv, by omega, by omega, _, _, _, _, Asc_ext hA v, ea, ⟨_, _, _, _, Asc_ext hA' v, eb⟩, h3', Or.inr ?_⟩
      have hln : l < n := by have := v.isLt; omega
      have hp : (p (p.symm ⟨l, hln⟩) : ℕ) = l := by simp
      have := h3 (p.symm ⟨l, hln⟩) (by omega) (by omega)
      refine ⟨(p.symm ⟨l, hln⟩).castSucc, Fin.last n, by simpa using this, Fin.castSucc_lt_last _, ?_, ?_, ?_⟩
      · rw [ext_val, hp]; unfold shv; split_ifs <;> omega
      · rw [ext_lt_last, hp]; exact hv
      · rw [ext_last]

theorem sumG {X A : ℕ} (h : X ≤ A) : ∑ i ∈ Finset.range (A+1), (if i = 0 then (2:ℝ)^(X+1)*(5/4)^(A+1) else
    if i ≤ X then 2^i*(5/4)^(A+1) else 2^X*(5/4)^X) ≤ 7*(2^X*(5/4)^A) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have hd : (d:ℝ) ≤ 2*(5/4)^d := by
    rcases Nat.lt_or_ge d 4 with h | h
    · interval_cases d <;> norm_num
    · induction d, h using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        have ih := ih (by omega)
        have : (4:ℝ) ≤ m := by exact_mod_cast hm
        rw [pow_succ]; push_cast; linarith
  rw [show X + d + 1 = (X + 1) + d by ring, Finset.sum_range_add, Finset.sum_range_succ']
  have e1 : ∀ i ∈ Finset.range X, (if i + 1 = 0 then (2:ℝ)^(X+1)*(5/4)^((X + 1) + d) else
      if i + 1 ≤ X then 2^(i+1)*(5/4)^((X + 1) + d) else 2^X*(5/4)^X) = 2^i * (2*(5/4)^((X + 1) + d)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [if_neg (by omega), if_pos (by omega)]; ring
  have e2 : ∀ i ∈ Finset.range d, (if X + 1 + i = 0 then (2:ℝ)^(X+1)*(5/4)^((X + 1) + d) else
      if X + 1 + i ≤ X then 2^(X + 1 + i)*(5/4)^((X + 1) + d) else 2^X*(5/4)^X) = 2^X*(5/4)^X := by
    intro i hi
    rw [if_neg (by omega), if_neg (by omega)]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, ← Finset.sum_mul, geom_sum_eq (by norm_num)]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, if_true]
  have h2 : (0:ℝ) < 2^X := by positivity
  have h3 : (0:ℝ) < (5/4)^X := by positivity
  have h4 : (0:ℝ) < (5/4)^d := by positivity
  have h5 : (d:ℝ) * (2^X*(5/4)^X) ≤ 2*(5/4)^d * (2^X*(5/4)^X) := mul_le_mul_of_nonneg_right hd (by positivity)
  have e : (5/4:ℝ)^(X+1+d) = (5/4)^X*(5/4)^d*(5/4) := by ring
  have e' : (5/4:ℝ)^(X+d) = (5/4)^X*(5/4)^d := by ring
  rw [e, e', pow_succ]
  nlinarith [mul_pos (mul_pos h2 h3) h4, mul_pos h3 h4]

theorem sum_shift {n l A : ℕ} (h : Fin (n+1) → ℝ) (G : ℕ → ℝ) (hG : ∀ i, 0 ≤ G i)
    (hh : ∀ v : Fin (n+1), h v ≤ if l ≤ (v:ℕ) ∧ (v:ℕ) ≤ l + A then G (v - l) else 0) :
    ∑ v, h v ≤ ∑ i ∈ Finset.range (A+1), G i := by
  refine (Finset.sum_le_sum (fun v _ => hh v)).trans ?_
  rw [Fin.sum_univ_eq_sum_range (fun v => if l ≤ v ∧ v ≤ l + A then G (v - l) else 0) (n+1), ← Finset.sum_filter]
  rw [← Finset.sum_image (s := (Finset.range (n+1)).filter (fun v => l ≤ v ∧ v ≤ l + A)) (g := fun v => v - l) (f := G)
    (by intro a ha b hb hab; simp at ha hb hab; omega)]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi; simp at hi ⊢; omega
  · intro i _ _; exact hG i

theorem Hx_band (t : ℕ) : ∀ {n : ℕ} (p : Equiv.Perm (Fin n)) (l x u : ℕ), Band p l x u →
    (Hx t p : ℝ) ≤ 7^t * (2^(x-l) * (5/4)^(u-l)) := by
  induction t with
  | zero =>
    intro n p l x u _
    have : (1:ℝ) ≤ 2^(x-l) * (5/4)^(u-l) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
    unfold Hx
    split_ifs
    · simpa using this
    · simp only [Nat.cast_zero]; positivity
  | succ t ih =>
    intro n p l x u hB
    rw [Hx]; push_cast
    have h1 := hB.1
    have h2 := hB.2.1
    refine (sum_shift (l := l) (A := u - l) _ (fun i => 7^t * (if i = 0 then (2:ℝ)^(x-l+1)*(5/4)^(u-l+1) else
      if i ≤ x-l then 2^i*(5/4)^(u-l+1) else 2^(x-l)*(5/4)^(x-l))) (fun i => by positivity) ?_).trans ?_
    · intro v
      by_cases hg : Good (ext (p, v))
      · obtain ⟨g1, g2, g3⟩ := Band_ext hB v hg
        rw [if_pos (by omega)]
        rcases g3 with ⟨g3, g4⟩ | ⟨g3, g3', g4⟩ | ⟨g3, u', g5, g6, g4⟩
        · rw [if_pos (by omega)]
          have := ih _ _ _ _ g4
          rwa [show x + 1 - l = x - l + 1 by omega, show u + 1 - l = u - l + 1 by omega] at this
        · rw [if_neg (by omega), if_pos (by omega)]
          have := ih _ _ _ _ g4
          rwa [show u + 1 - l = u - l + 1 by omega] at this
        · rw [if_neg (by omega), if_neg (by omega)]
          refine (ih _ _ _ _ g4).trans ?_
          gcongr <;> first | norm_num | omega
      · rw [Hx_zero hg]
        split_ifs <;> simp <;> positivity
    · rw [← Finset.mul_sum, pow_succ]
      have := sumG (X := x-l) (A := u-l) (by omega)
      calc _ ≤ (7:ℝ)^t * (7*(2^(x-l)*(5/4)^(u-l))) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring

open MeasureTheory

theorem gint {b : ℝ} (hb : 0 < b) (k : ℕ) : Integrable (fun x : ℝ => x^k * Real.exp (-b*x^2)) := by
  have := integrable_rpow_mul_exp_neg_mul_sq hb (s := (k:ℝ)) (by have : (0:ℝ) ≤ k := by positivity
                                                                 linarith)
  simpa [Real.rpow_natCast] using this

theorem comb3 {f g h : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) (hh : Integrable h) (A B C : ℝ) :
    ∫ x, (A * f x - B * g x + C * h x) = A * (∫ x, f x) - B * (∫ x, g x) + C * ∫ x, h x := by
  have h1 : Integrable (fun x => A * f x - B * g x) := (hf.const_mul A).sub (hg.const_mul B)
  rw [integral_add h1 (hh.const_mul C), integral_sub (hf.const_mul A) (hg.const_mul B),
    integral_const_mul, integral_const_mul, integral_const_mul]

theorem gmom {b : ℝ} (hb : 0 < b) (k : ℕ) :
    ∫ x : ℝ, x^(k+2) * Real.exp (-b*x^2) = (k+1)/(2*b) * ∫ x : ℝ, x^k * Real.exp (-b*x^2) := by
  have h := integral_eq_zero_of_hasDerivAt_of_integrable
    (f := fun x : ℝ => x^(k+1) * Real.exp (-b*x^2))
    (f' := fun x : ℝ => (k+1) * (x^k * Real.exp (-b*x^2)) - (2*b) * (x^(k+2) * Real.exp (-b*x^2)))
    (by
      intro x
      have h1 := (hasDerivAt_pow (k+1) x).mul (((hasDerivAt_pow 2 x).const_mul (-b)).exp)
      refine HasDerivAt.congr_deriv h1 ?_
      push_cast
      ring)
    (((gint hb k).const_mul _).sub ((gint hb (k+2)).const_mul _)) (gint hb (k+1))
  rw [integral_sub ((gint hb k).const_mul _) ((gint hb (k+2)).const_mul _),
    integral_const_mul, integral_const_mul] at h
  generalize (∫ x : ℝ, x^(k+2) * Real.exp (-b*x^2)) = U at *
  generalize (∫ x : ℝ, x^k * Real.exp (-b*x^2)) = V at *
  field_simp
  linarith

theorem cos_lim (s : ℝ) : Filter.Tendsto (fun m : ℕ => (m:ℝ) * (2 - 2*Real.cos (s/Real.sqrt m)))
    Filter.atTop (nhds (s^2)) := by
  have hl : Filter.Tendsto (fun m : ℕ => s^2 - (5/48) * s^4 * (1/(m:ℝ))) Filter.atTop (nhds (s^2 - (5/48) * s^4 * 0)) :=
    tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat.const_mul _)
  rw [mul_zero, sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (s^2) + 1)] with m hm
    have hm1 : s^2 ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hm)
    have hm0 : (0:ℝ) < m := by
      have : 0 < m := by omega
      exact_mod_cast this
    have hq : (s/Real.sqrt m)^2 = s^2/m := by rw [div_pow, Real.sq_sqrt hm0.le]
    have hle : |s/Real.sqrt m| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one, hq, div_le_one hm0]; exact hm1
    have h := (abs_le.mp (Real.cos_bound hle)).2
    have h4 : |s/Real.sqrt m|^4 = s^4/m^2 := by
      rw [show |s/Real.sqrt m|^4 = (|s/Real.sqrt m|^2)^2 by ring, sq_abs, hq]; ring
    rw [h4, hq] at h
    have : (m:ℝ) * (2 - 2*Real.cos (s/Real.sqrt m)) ≥ m * (s^2/m - 2*(s^4/m^2*(5/96))) := by
      apply mul_le_mul_of_nonneg_left _ hm0.le
      linarith
    refine le_trans (le_of_eq ?_) this
    field_simp
    ring
  · filter_upwards [Filter.eventually_gt_atTop 0] with m hm
    have hm0 : (0:ℝ) < m := by exact_mod_cast hm
    have hq : (s/Real.sqrt m)^2 = s^2/m := by rw [div_pow, Real.sq_sqrt hm0.le]
    have h := Real.one_sub_sq_div_two_le_cos (x := s/Real.sqrt m)
    rw [hq] at h
    have : (m:ℝ) * (2 - 2*Real.cos (s/Real.sqrt m)) ≤ m * (s^2/m) := by
      apply mul_le_mul_of_nonneg_left _ hm0.le
      linarith
    refine this.trans (le_of_eq ?_)
    field_simp

theorem gauss_inner (t : ℝ) : ∫ s : ℝ, s^2*t^2*(s-t)^2*Real.exp (-(1/9)*(s^2+t^2+(s-t)^2)) =
    Real.sqrt (Real.pi/(2/9)) * ((243/16)*(t^2*Real.exp (-(1/6)*t^2)) - (9/8)*(t^4*Real.exp (-(1/6)*t^2))
      + (1/16)*(t^6*Real.exp (-(1/6)*t^2))) := by
  have hb : (0:ℝ) < 2/9 := by norm_num
  rw [← integral_add_right_eq_self _ (t/2)]
  have e : (fun s : ℝ => (s+t/2)^2*t^2*((s+t/2)-t)^2*Real.exp (-(1/9)*((s+t/2)^2+t^2+((s+t/2)-t)^2))) =
     fun s => (t^2*Real.exp (-(1/6)*t^2)) * (s^4 * Real.exp (-(2/9)*s^2))
       - (t^4*Real.exp (-(1/6)*t^2)/2) * (s^2 * Real.exp (-(2/9)*s^2))
       + (t^6*Real.exp (-(1/6)*t^2)/16) * (s^0 * Real.exp (-(2/9)*s^2)) := by
    funext s
    rw [show -(1/9)*((s+t/2)^2+t^2+((s+t/2)-t)^2) = -(1/6)*t^2 + -(2/9)*s^2 by ring, Real.exp_add]
    ring
  rw [e, comb3 (gint hb 4) (gint hb 2) (gint hb 0), gmom hb 2, gmom hb 0]
  have h0 : ∫ x : ℝ, x^0 * Real.exp (-(2/9)*x^2) = Real.sqrt (Real.pi/(2/9)) := by
    simpa using integral_gaussian (2/9)
  rw [h0]
  push_cast
  ring

theorem gauss_outer : ∫ t : ℝ, ∫ s : ℝ, s^2*t^2*(s-t)^2*Real.exp (-(1/9)*(s^2+t^2+(s-t)^2)) =
    243*Real.sqrt 3*Real.pi/2 := by
  have hb : (0:ℝ) < 1/6 := by norm_num
  simp_rw [gauss_inner]
  rw [integral_const_mul, comb3 (gint hb 2) (gint hb 4) (gint hb 6), gmom hb 4, gmom hb 2, gmom hb 0]
  have h0 : ∫ x : ℝ, x^0 * Real.exp (-(1/6)*x^2) = Real.sqrt (Real.pi/(1/6)) := by
    simpa using integral_gaussian (1/6)
  rw [h0]
  have h1 : Real.sqrt (Real.pi/(2/9)) * Real.sqrt (Real.pi/(1/6)) = 3*Real.sqrt 3*Real.pi := by
    rw [← Real.sqrt_mul (by positivity), show Real.pi/(2/9)*(Real.pi/(1/6)) = 3*(3*Real.pi)^2 by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
    ring
  push_cast
  linear_combination (81/2) * h1

noncomputable def Lf (z : ℝ × ℝ) : ℝ := 3 + 2*Real.cos z.1 + 2*Real.cos z.2 + 2*Real.cos (z.1 - z.2)
noncomputable def Df (z : ℝ × ℝ) : ℝ :=
  (2 - 2*Real.cos z.1) * (2 - 2*Real.cos z.2) * (2 - 2*Real.cos (z.1 - z.2))

theorem Lf_nonneg (z : ℝ × ℝ) : 0 ≤ Lf z := by
  have : Lf z = (1 + Real.cos z.1 + Real.cos z.2)^2 + (Real.sin z.1 + Real.sin z.2)^2 := by
    unfold Lf
    rw [Real.cos_sub]
    nlinarith [Real.sin_sq_add_cos_sq z.1, Real.sin_sq_add_cos_sq z.2]
  rw [this]; positivity

theorem cosub (x : ℝ) : 2 - 2*Real.cos x ≤ x^2 := by
  linarith [Real.one_sub_sq_div_two_le_cos (x := x)]

theorem cosub0 (x : ℝ) : 0 ≤ 2 - 2*Real.cos x := by linarith [Real.cos_le_one x]

theorem coslb {x : ℝ} (hx : |x| ≤ Real.pi) : 4/Real.pi^2 * x^2 ≤ 2 - 2*Real.cos x := by
  have h : |x/2| ≤ Real.pi/2 := by rw [abs_div, abs_two]; linarith
  have h1 := Real.mul_abs_le_abs_sin h
  have h2 : (2/Real.pi*|x/2|)^2 ≤ |Real.sin (x/2)|^2 := by
    apply pow_le_pow_left₀ _ h1
    have := Real.pi_pos
    positivity
  rw [mul_pow, sq_abs, sq_abs] at h2
  have h3 : Real.cos x = 1 - 2*Real.sin (x/2)^2 := by
    have := Real.cos_two_mul (x/2)
    rw [show 2*(x/2) = x by ring] at this
    nlinarith [Real.sin_sq_add_cos_sq (x/2)]
  rw [h3]
  have h4 : 4/Real.pi^2 * x^2 = 4*((2/Real.pi)^2*(x/2)^2) := by ring
  rw [h4]; linarith

theorem Lf_le {z : ℝ × ℝ} (h1 : |z.1| ≤ Real.pi) (h2 : |z.2| ≤ Real.pi) :
    Lf z / 9 ≤ Real.exp (-(4/(9*Real.pi^2)) * (z.1^2+z.2^2)) := by
  refine le_trans ?_ (Real.add_one_le_exp _)
  have a := coslb h1
  have b := coslb h2
  have c := cosub0 (z.1 - z.2)
  have e : (4/(9*Real.pi^2)) * (z.1^2+z.2^2) = (4/Real.pi^2*z.1^2 + 4/Real.pi^2*z.2^2)/9 := by
    have := Real.pi_ne_zero
    field_simp
  rw [neg_mul, e]
  unfold Lf
  linarith

noncomputable def Sq : Set (ℝ × ℝ) := Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi

noncomputable def Gm (m : ℕ) (z : ℝ × ℝ) : ℝ :=
  ((m:ℝ)^3/9^m) * Sq.indicator (fun w => Df w * Lf w^m) ((1/Real.sqrt m) • z)

theorem Sq_meas : MeasurableSet Sq := measurableSet_Icc.prod measurableSet_Icc

theorem Gm_bound (m : ℕ) (z : ℝ × ℝ) : ‖Gm m z‖ ≤
    z.1^2*z.2^2*(2*z.1^2+2*z.2^2) * Real.exp (-(4/(9*Real.pi^2)) * (z.1^2+z.2^2)) := by
  unfold Gm
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp; positivity
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hs : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm0.le
  have hsp : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm0
  set w := (1/Real.sqrt m) • z with hw
  have w1 : w.1^2 = z.1^2/m := by simp [hw, mul_pow, hs]; ring
  have w2 : w.2^2 = z.2^2/m := by simp [hw, mul_pow, hs]; ring
  have w3 : (w.1-w.2)^2 = (z.1-z.2)^2/m := by
    have : w.1 - w.2 = (z.1-z.2)*(Real.sqrt m)⁻¹ := by simp [hw]; ring
    rw [this, mul_pow, inv_pow, hs]; ring
  by_cases h : w ∈ Sq
  · rw [Set.indicator_of_mem h]
    have hL := Lf_nonneg w
    have hD : 0 ≤ Df w := mul_nonneg (mul_nonneg (cosub0 _) (cosub0 _)) (cosub0 _)
    rw [Real.norm_of_nonneg (by positivity)]
    have hD2 : Df w ≤ (z.1^2/m)*(z.2^2/m)*((z.1-z.2)^2/m) := by
      rw [← w1, ← w2, ← w3]
      unfold Df
      exact mul_le_mul (mul_le_mul (cosub _) (cosub _) (cosub0 _) (by positivity)) (cosub _) (cosub0 _) (by positivity)
    have hE : (Lf w/9)^m ≤ Real.exp (-(4/(9*Real.pi^2)) * (z.1^2+z.2^2)) := by
      have := pow_le_pow_left₀ (by positivity) (Lf_le (abs_le.mpr h.1) (abs_le.mpr h.2)) m
      rw [← Real.exp_nat_mul, w1, w2] at this
      refine this.trans (le_of_eq ?_)
      congr 1
      field_simp
    have e : (m:ℝ)^3/9^m*(Df w*Lf w^m) = (m^3*Df w)*(Lf w/9)^m := by rw [div_pow]; ring
    rw [e]
    apply mul_le_mul _ hE (by positivity) (by positivity)
    calc (m:ℝ)^3*Df w ≤ m^3*((z.1^2/m)*(z.2^2/m)*((z.1-z.2)^2/m)) := by gcongr
      _ = z.1^2*z.2^2*(z.1-z.2)^2 := by field_simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith [sq_nonneg (z.1+z.2)]
  · rw [Set.indicator_of_notMem h]
    simp; positivity

theorem bound_int : Integrable (fun z : ℝ × ℝ =>
    z.1^2*z.2^2*(2*z.1^2+2*z.2^2) * Real.exp (-(4/(9*Real.pi^2)) * (z.1^2+z.2^2))) := by
  have hb : 0 < 4/(9*Real.pi^2) := by have := Real.pi_pos; positivity
  have h1 := ((gint hb 4).mul_prod (gint hb 2)).const_mul 2
  have h2 := ((gint hb 2).mul_prod (gint hb 4)).const_mul 2
  refine (h1.add h2).congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [Pi.add_apply]
  rw [mul_add (-(4/(9*Real.pi^2))), Real.exp_add]
  ring

theorem Gm_lim (z : ℝ × ℝ) : Filter.Tendsto (fun m => Gm m z) Filter.atTop
    (nhds (z.1^2*z.2^2*(z.1-z.2)^2*Real.exp (-(1/9)*(z.1^2+z.2^2+(z.1-z.2)^2)))) := by
  have a := cos_lim z.1
  have b := cos_lim z.2
  have c := cos_lim (z.1-z.2)
  have d : Filter.Tendsto (fun m : ℕ => (m:ℝ) * (-(1/9)*((2 - 2*Real.cos (z.1/Real.sqrt m)) + (2 - 2*Real.cos (z.2/Real.sqrt m)) + (2 - 2*Real.cos ((z.1-z.2)/Real.sqrt m)))))
      Filter.atTop (nhds (-(1/9)*(z.1^2+z.2^2+(z.1-z.2)^2))) := by
    refine (((a.add b).add c).const_mul (-(1/9))).congr fun m => ?_
    ring
  have e := ((a.mul b).mul c).mul (Real.tendsto_one_add_pow_exp_of_tendsto d)
  refine e.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (z.1^2+z.2^2) + 1)] with m hm
  have hm1 : z.1^2+z.2^2 ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hm)
  have hm0 : (0:ℝ) < m := by
    have : 0 < m := by omega
    exact_mod_cast this
  have hs : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm0.le
  have hsp : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm0
  have key : ∀ x : ℝ, x^2 ≤ m → x/Real.sqrt m ∈ Set.Icc (-Real.pi) Real.pi := by
    intro x hx
    rw [Set.mem_Icc, ← abs_le]
    refine le_trans ?_ (by linarith [Real.pi_gt_three] : (1:ℝ) ≤ Real.pi)
    rw [← sq_le_one_iff_abs_le_one, div_pow, hs, div_le_one hm0]; exact hx
  have ew : (1/Real.sqrt m) • z = (z.1/Real.sqrt m, z.2/Real.sqrt m) := by
    ext <;> simp <;> ring
  unfold Gm
  rw [ew, Set.indicator_of_mem (show (z.1/Real.sqrt m, z.2/Real.sqrt m) ∈ Sq from
    ⟨key _ (by nlinarith [sq_nonneg z.2]), key _ (by nlinarith [sq_nonneg z.1])⟩)]
  have e2 : 1 + -(1/9)*((2 - 2*Real.cos (z.1/Real.sqrt m)) + (2 - 2*Real.cos (z.2/Real.sqrt m)) + (2 - 2*Real.cos ((z.1-z.2)/Real.sqrt m))) = Lf (z.1/Real.sqrt m, z.2/Real.sqrt m) / 9 := by
    unfold Lf
    simp only
    rw [← sub_div]; ring
  rw [e2]
  unfold Df
  simp only
  rw [← sub_div, div_pow]
  ring

theorem Lf_cont : Continuous Lf := by unfold Lf; fun_prop
theorem Df_cont : Continuous Df := by unfold Df; fun_prop

theorem laplace : Filter.Tendsto (fun m : ℕ => (m:ℝ)^4/9^m * ∫ z in Sq, Df z * Lf z^m)
    Filter.atTop (nhds (243*Real.sqrt 3*Real.pi/2)) := by
  have hmeas : ∀ m, AEStronglyMeasurable (Gm m) volume := by
    intro m
    unfold Gm
    have h1 : Measurable (Sq.indicator (fun w => Df w * Lf w^m)) :=
      ((Df_cont.mul (Lf_cont.pow m)).measurable).indicator Sq_meas
    exact ((h1.comp (measurable_const_smul (1/Real.sqrt m))).const_mul _).aestronglyMeasurable
  have h := tendsto_integral_of_dominated_convergence _ hmeas bound_int
    (fun m => Filter.Eventually.of_forall (Gm_bound m)) (Filter.Eventually.of_forall Gm_lim)
  have hint : Integrable (fun z : ℝ × ℝ => z.1^2*z.2^2*(z.1-z.2)^2*Real.exp (-(1/9)*(z.1^2+z.2^2+(z.1-z.2)^2))) := by
    refine bound_int.mono' (by fun_prop) (Filter.Eventually.of_forall fun z => ?_)
    exact le_of_tendsto (Gm_lim z).norm (Filter.Eventually.of_forall fun m => Gm_bound m z)
  have hv : ∫ z : ℝ × ℝ, z.1^2*z.2^2*(z.1-z.2)^2*Real.exp (-(1/9)*(z.1^2+z.2^2+(z.1-z.2)^2)) = 243*Real.sqrt 3*Real.pi/2 := by
    rw [← gauss_outer]
    rw [Measure.volume_eq_prod] at hint ⊢
    rw [integral_prod_symm _ hint]
  rw [hv] at h
  refine h.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with m hm
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hs : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm0.le
  unfold Gm
  rw [integral_const_mul, Measure.integral_comp_smul, integral_indicator Sq_meas]
  have : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  rw [this, one_div, inv_pow, inv_inv, hs, abs_of_pos hm0, smul_eq_mul]
  ring


/-! Torus integrals. -/
noncomputable def Ee (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)

noncomputable def TI (g : ℂ → ℂ → ℂ) : ℂ :=
  ∫ θ in (0:ℝ)..2*Real.pi, ∫ φ in (0:ℝ)..2*Real.pi, g (Ee θ) (Ee φ)

theorem Ee_periodic : Function.Periodic Ee (2*Real.pi) := by
  intro θ
  unfold Ee
  rw [show ((θ + 2*Real.pi : ℝ) : ℂ) * Complex.I = θ * Complex.I + 2*Real.pi*Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem Ee_neg (θ : ℝ) : Ee (-θ) = (Ee θ)⁻¹ := by
  unfold Ee; rw [← Complex.exp_neg]; push_cast; ring_nf

theorem Ee_sub (a b : ℝ) : Ee (a - b) = Ee a * (Ee b)⁻¹ := by
  unfold Ee; rw [← Complex.exp_neg, ← Complex.exp_add]; push_cast; ring_nf

theorem Ee_cont : Continuous Ee := by unfold Ee; fun_prop

theorem TI_swap (g : ℂ → ℂ → ℂ) (hg : Continuous (fun z : ℝ × ℝ => g (Ee z.1) (Ee z.2))) :
    TI g = TI (fun u v => g v u) := by
  unfold TI
  rw [MeasureTheory.intervalIntegral_intervalIntegral_swap]
  have h : Set.uIoc 0 (2*Real.pi) ⊆ Set.Icc 0 (2*Real.pi) := by
    rw [Set.uIoc_of_le (by positivity)]; exact Set.Ioc_subset_Icc_self
  refine (ContinuousOn.integrableOn_compact (K := Set.Icc 0 (2*Real.pi) ×ˢ Set.Icc 0 (2*Real.pi))
    (isCompact_Icc.prod isCompact_Icc) ?_).mono_set ?_
  · exact hg.continuousOn
  · exact Set.prod_mono h h

theorem per_shift {f : ℝ → ℂ} (hf : Function.Periodic f (2*Real.pi)) (c : ℝ) :
    ∫ x in c..c + 2*Real.pi, f x = ∫ x in (0:ℝ)..2*Real.pi, f x := by
  have := hf.intervalIntegral_add_eq c 0
  rw [zero_add] at this
  exact this

theorem TI_shear (g : ℂ → ℂ → ℂ) :
    TI g = TI (fun u v => g u⁻¹ (v * u⁻¹)) := by
  unfold TI
  have h1 : ∀ θ : ℝ, (∫ φ in (0:ℝ)..2*Real.pi, g (Ee θ)⁻¹ (Ee φ * (Ee θ)⁻¹)) =
      ∫ φ in (0:ℝ)..2*Real.pi, g (Ee θ)⁻¹ (Ee φ) := by
    intro θ
    have hp : Function.Periodic (fun φ => g (Ee θ)⁻¹ (Ee φ)) (2*Real.pi) := by
      intro φ; simp only [Ee_periodic φ]
    have := intervalIntegral.integral_comp_sub_right (fun φ => g (Ee θ)⁻¹ (Ee φ)) θ (a := 0) (b := 2*Real.pi)
    simp only [Ee_sub] at this
    rw [this, show (2*Real.pi - θ) = (0 - θ) + 2*Real.pi by ring, per_shift hp]
  simp_rw [h1, ← Ee_neg]
  have hp : Function.Periodic (fun θ => ∫ φ in (0:ℝ)..2*Real.pi, g (Ee θ) (Ee φ)) (2*Real.pi) := by
    intro θ; simp only [Ee_periodic θ]
  rw [intervalIntegral.integral_comp_neg (fun θ => ∫ φ in (0:ℝ)..2*Real.pi, g (Ee θ) (Ee φ)), neg_zero]
  have := per_shift hp (-(2*Real.pi))
  rw [neg_add_cancel] at this
  exact this.symm


theorem TI_cont_inner (f : ℂ → ℂ → ℂ) (hf : Continuous (fun z : ℝ × ℝ => f (Ee z.1) (Ee z.2))) :
    Continuous (fun θ : ℝ => ∫ φ in (0:ℝ)..2*Real.pi, f (Ee θ) (Ee φ)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun θ φ => f (Ee θ) (Ee φ))
    (hf.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1, p.2))) _ _

theorem TI_add (f g : ℂ → ℂ → ℂ) (hf : Continuous (fun z : ℝ × ℝ => f (Ee z.1) (Ee z.2)))
    (hg : Continuous (fun z : ℝ × ℝ => g (Ee z.1) (Ee z.2))) :
    TI (fun u v => f u v + g u v) = TI f + TI g := by
  unfold TI
  have h1 : ∀ θ : ℝ, (∫ φ in (0:ℝ)..2*Real.pi, (f (Ee θ) (Ee φ) + g (Ee θ) (Ee φ))) =
      (∫ φ in (0:ℝ)..2*Real.pi, f (Ee θ) (Ee φ)) + ∫ φ in (0:ℝ)..2*Real.pi, g (Ee θ) (Ee φ) := by
    intro θ
    apply intervalIntegral.integral_add
    · exact (hf.comp (by fun_prop : Continuous fun φ : ℝ => (θ, φ))).intervalIntegrable _ _
    · exact (hg.comp (by fun_prop : Continuous fun φ : ℝ => (θ, φ))).intervalIntegrable _ _
  simp_rw [h1]
  exact intervalIntegral.integral_add ((TI_cont_inner f hf).intervalIntegrable _ _)
    ((TI_cont_inner g hg).intervalIntegrable _ _)

theorem TI_neg (f : ℂ → ℂ → ℂ) : TI (fun u v => -f u v) = -TI f := by
  unfold TI
  simp_rw [intervalIntegral.integral_neg]

theorem TI_const_mul (f : ℂ → ℂ → ℂ) (c : ℂ) :
    TI (fun u v => c * f u v) = c * TI f := by
  unfold TI
  simp_rw [intervalIntegral.integral_const_mul]

theorem TI_congr {f g : ℂ → ℂ → ℂ} (h : ∀ θ φ : ℝ, f (Ee θ) (Ee φ) = g (Ee θ) (Ee φ)) : TI f = TI g := by
  unfold TI
  simp_rw [h]

theorem Ee_ne_zero (θ : ℝ) : Ee θ ≠ 0 := Complex.exp_ne_zero _
noncomputable def Lc (u v : ℂ) : ℂ := (1+u+v)*(1+u⁻¹+v⁻¹)
def Dc (u v : ℂ) : ℂ := (1-u)*(1-v)*(u-v)

theorem Lc_shear (u v : ℂ) (hu : u ≠ 0) (hv : v ≠ 0) : Lc u⁻¹ (v*u⁻¹) = Lc u v := by
  unfold Lc; field_simp; ring

theorem cont_piece (m : ℕ) (M : ℂ → ℂ → ℂ) (hM : Continuous (fun z : ℝ × ℝ => M (Ee z.1) (Ee z.2))) :
    Continuous (fun z : ℝ × ℝ => Lc (Ee z.1) (Ee z.2) ^ m * Dc (Ee z.1) (Ee z.2) * M (Ee z.1) (Ee z.2)) := by
  have h1 : Continuous (fun z : ℝ × ℝ => (Ee z.1)⁻¹) :=
    (Ee_cont.comp continuous_fst).inv₀ (fun z => Ee_ne_zero _)
  have h2 : Continuous (fun z : ℝ × ℝ => (Ee z.2)⁻¹) :=
    (Ee_cont.comp continuous_snd).inv₀ (fun z => Ee_ne_zero _)
  have e1 : Continuous (fun z : ℝ × ℝ => Ee z.1) := Ee_cont.comp continuous_fst
  have e2 : Continuous (fun z : ℝ × ℝ => Ee z.2) := Ee_cont.comp continuous_snd
  unfold Lc Dc
  exact (((((continuous_const.add e1).add e2).mul ((continuous_const.add h1).add h2)).pow m).mul
    (((continuous_const.sub e1).mul (continuous_const.sub e2)).mul (e1.sub e2))).mul hM

theorem cont_inv (i j : ℕ) : Continuous (fun z : ℝ × ℝ => ((Ee z.1)^i * (Ee z.2)^j)⁻¹) :=
  (((Ee_cont.comp continuous_fst).pow i).mul ((Ee_cont.comp continuous_snd).pow j)).inv₀
    (fun _ => mul_ne_zero (pow_ne_zero _ (Ee_ne_zero _)) (pow_ne_zero _ (Ee_ne_zero _)))

noncomputable def Pc (m i j : ℕ) : ℂ := TI (fun u v => Lc u v ^ m * Dc u v * (u^i * v^j)⁻¹)

theorem Pc_cont (m i j : ℕ) : Continuous (fun z : ℝ × ℝ =>
    Lc (Ee z.1) (Ee z.2) ^ m * Dc (Ee z.1) (Ee z.2) * ((Ee z.1)^i * (Ee z.2)^j)⁻¹) :=
  cont_piece m (fun u v => (u^i*v^j)⁻¹) (cont_inv i j)

theorem Pc_swap (m i j : ℕ) : Pc m i j = - Pc m j i := by
  unfold Pc
  rw [TI_swap _ (Pc_cont m i j), ← TI_neg]
  apply TI_congr
  intro θ φ
  unfold Lc Dc
  ring

theorem Pc_shear20 (m : ℕ) : Pc m 2 0 = - Pc m 1 0 := by
  unfold Pc
  rw [TI_shear, ← TI_neg]
  apply TI_congr
  intro θ φ
  have hu := Ee_ne_zero θ
  have hv := Ee_ne_zero φ
  rw [Lc_shear _ _ hu hv]
  unfold Dc
  field_simp
  ring

theorem Pc_shear12 (m : ℕ) : Pc m 1 2 = - Pc m 0 2 := by
  unfold Pc
  rw [TI_shear, ← TI_neg]
  apply TI_congr
  intro θ φ
  have hu := Ee_ne_zero θ
  have hv := Ee_ne_zero φ
  rw [Lc_shear _ _ hu hv]
  unfold Dc
  field_simp
  ring

/-- S3 symmetrisation: the six signed pieces all equal `Pc m 1 0`. -/
theorem sym_six (m : ℕ) :
    Pc m 1 0 - Pc m 0 1 - Pc m 2 0 + Pc m 0 2 + Pc m 2 1 - Pc m 1 2 = 6 * Pc m 1 0 := by
  have a1 := Pc_swap m 0 1
  have a2 := Pc_swap m 0 2
  have a3 := Pc_swap m 2 1
  have b1 := Pc_shear20 m
  have b2 := Pc_shear12 m
  rw [a1, a2, a3, b1, b2, Pc_swap m 0 2, b1]
  ring


theorem Ee_eq (θ : ℝ) : Ee θ = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
  unfold Ee; rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem Ee_inv (θ : ℝ) : (Ee θ)⁻¹ = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
  rw [← Ee_neg, Ee_eq, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]; ring

theorem Lc_Ee (θ φ : ℝ) : Lc (Ee θ) (Ee φ) = ((Lf (θ, φ) : ℝ) : ℂ) := by
  unfold Lc Lf
  rw [Ee_inv, Ee_inv, Ee_eq, Ee_eq]
  simp only
  rw [Real.cos_sub]
  have h1 := Real.sin_sq_add_cos_sq θ
  have h2 := Real.sin_sq_add_cos_sq φ
  generalize Real.cos θ = a at *
  generalize Real.sin θ = b at *
  generalize Real.cos φ = c at *
  generalize Real.sin φ = d at *
  have h1' : (b : ℂ)^2 + (a : ℂ)^2 = 1 := by exact_mod_cast h1
  have h2' : (d : ℂ)^2 + (c : ℂ)^2 = 1 := by exact_mod_cast h2
  push_cast
  linear_combination (h1' + h2') - ((b:ℂ) + d)^2 * Complex.I_sq

theorem Df_Ee (θ φ : ℝ) : Dc (Ee θ) (Ee φ) * ((Ee θ)^1 * (Ee φ)^0)⁻¹ - Dc (Ee θ) (Ee φ) * ((Ee θ)^0 * (Ee φ)^1)⁻¹
    - Dc (Ee θ) (Ee φ) * ((Ee θ)^2 * (Ee φ)^0)⁻¹ + Dc (Ee θ) (Ee φ) * ((Ee θ)^0 * (Ee φ)^2)⁻¹
    + Dc (Ee θ) (Ee φ) * ((Ee θ)^2 * (Ee φ)^1)⁻¹ - Dc (Ee θ) (Ee φ) * ((Ee θ)^1 * (Ee φ)^2)⁻¹
    = ((Df (θ, φ) : ℝ) : ℂ) := by
  have e : ∀ u v : ℂ, u ≠ 0 → v ≠ 0 →
      Dc u v * (u^1 * v^0)⁻¹ - Dc u v * (u^0 * v^1)⁻¹ - Dc u v * (u^2 * v^0)⁻¹ + Dc u v * (u^0 * v^2)⁻¹
      + Dc u v * (u^2 * v^1)⁻¹ - Dc u v * (u^1 * v^2)⁻¹ = (1-u)*(1-v)*(u-v)*((1-u⁻¹)*(1-v⁻¹)*(u⁻¹-v⁻¹)) := by
    intro u v hu hv
    unfold Dc
    field_simp
    ring
  rw [e _ _ (Ee_ne_zero θ) (Ee_ne_zero φ)]
  unfold Df
  simp only
  rw [Ee_inv, Ee_inv, Ee_eq, Ee_eq, Real.cos_sub]
  have h1 := Real.sin_sq_add_cos_sq θ
  have h2 := Real.sin_sq_add_cos_sq φ
  generalize Real.cos θ = a at *
  generalize Real.sin θ = b at *
  generalize Real.cos φ = c at *
  generalize Real.sin φ = d at *
  have h1' : (b : ℂ)^2 + (a : ℂ)^2 = 1 := by exact_mod_cast h1
  have h2' : (d : ℂ)^2 + (c : ℂ)^2 = 1 := by exact_mod_cast h2
  push_cast
  have hI := Complex.I_sq
  linear_combination (-Complex.I^4*(b:ℂ)^4*(d:ℂ)^2 + 2*Complex.I^4*(b:ℂ)^3*(d:ℂ)^3 - Complex.I^4*(b:ℂ)^2*(d:ℂ)^4 + 2*Complex.I^2*(a:ℂ)^2*(b:ℂ)^2*(d:ℂ)^2 - 2*Complex.I^2*(a:ℂ)^2*(b:ℂ)*(d:ℂ)^3 + Complex.I^2*(a:ℂ)^2*(d:ℂ)^4 - 2*Complex.I^2*(a:ℂ)*(b:ℂ)^2*(c:ℂ)*(d:ℂ)^2 - 2*Complex.I^2*(a:ℂ)*(b:ℂ)^2*(d:ℂ)^2 + 4*Complex.I^2*(a:ℂ)*(b:ℂ)*(d:ℂ)^3 - 2*Complex.I^2*(a:ℂ)*(d:ℂ)^4 + Complex.I^2*(b:ℂ)^4*(c:ℂ)^2 - 2*Complex.I^2*(b:ℂ)^4*(c:ℂ) + Complex.I^2*(b:ℂ)^4*(d:ℂ)^2 + Complex.I^2*(b:ℂ)^4 - 2*Complex.I^2*(b:ℂ)^3*(c:ℂ)^2*(d:ℂ) + 4*Complex.I^2*(b:ℂ)^3*(c:ℂ)*(d:ℂ) - 2*Complex.I^2*(b:ℂ)^3*(d:ℂ)^3 - 2*Complex.I^2*(b:ℂ)^3*(d:ℂ) + 2*Complex.I^2*(b:ℂ)^2*(c:ℂ)^2*(d:ℂ)^2 - 2*Complex.I^2*(b:ℂ)^2*(c:ℂ)*(d:ℂ)^2 + Complex.I^2*(b:ℂ)^2*(d:ℂ)^4 + 2*Complex.I^2*(b:ℂ)^2*(d:ℂ)^2 - 2*Complex.I^2*(b:ℂ)*(d:ℂ)^3 + Complex.I^2*(d:ℂ)^4 - (a:ℂ)^4*(d:ℂ)^2 + 2*(a:ℂ)^3*(c:ℂ)*(d:ℂ)^2 + 2*(a:ℂ)^3*(d:ℂ)^2 - 2*(a:ℂ)^2*(b:ℂ)^2*(c:ℂ)^2 + 4*(a:ℂ)^2*(b:ℂ)^2*(c:ℂ) - 2*(a:ℂ)^2*(b:ℂ)^2*(d:ℂ)^2 - 2*(a:ℂ)^2*(b:ℂ)^2 + 2*(a:ℂ)^2*(b:ℂ)*(c:ℂ)^2*(d:ℂ) - 4*(a:ℂ)^2*(b:ℂ)*(c:ℂ)*(d:ℂ) + 2*(a:ℂ)^2*(b:ℂ)*(d:ℂ)^3 + 2*(a:ℂ)^2*(b:ℂ)*(d:ℂ) - 2*(a:ℂ)^2*(c:ℂ)^2*(d:ℂ)^2 - 2*(a:ℂ)^2*(c:ℂ)*(d:ℂ)^2 - (a:ℂ)^2*(d:ℂ)^4 - 2*(a:ℂ)^2*(d:ℂ)^2 + 2*(a:ℂ)*(b:ℂ)^2*(c:ℂ)^3 - 2*(a:ℂ)*(b:ℂ)^2*(c:ℂ)^2 + 2*(a:ℂ)*(b:ℂ)^2*(c:ℂ)*(d:ℂ)^2 - 2*(a:ℂ)*(b:ℂ)^2*(c:ℂ) + 2*(a:ℂ)*(b:ℂ)^2*(d:ℂ)^2 + 2*(a:ℂ)*(b:ℂ)^2 - 4*(a:ℂ)*(b:ℂ)*(c:ℂ)^2*(d:ℂ) + 8*(a:ℂ)*(b:ℂ)*(c:ℂ)*(d:ℂ) - 4*(a:ℂ)*(b:ℂ)*(d:ℂ)^3 - 4*(a:ℂ)*(b:ℂ)*(d:ℂ) + 4*(a:ℂ)*(c:ℂ)^2*(d:ℂ)^2 - 2*(a:ℂ)*(c:ℂ)*(d:ℂ)^2 + 2*(a:ℂ)*(d:ℂ)^4 + 2*(a:ℂ)*(d:ℂ)^2 - (b:ℂ)^4*(c:ℂ)^2 + 2*(b:ℂ)^4*(c:ℂ) - (b:ℂ)^4*(d:ℂ)^2 - (b:ℂ)^4 + 2*(b:ℂ)^3*(c:ℂ)^2*(d:ℂ) - 4*(b:ℂ)^3*(c:ℂ)*(d:ℂ) + 2*(b:ℂ)^3*(d:ℂ)^3 + 2*(b:ℂ)^3*(d:ℂ) - (b:ℂ)^2*(c:ℂ)^4 + 2*(b:ℂ)^2*(c:ℂ)^3 - 2*(b:ℂ)^2*(c:ℂ)^2*(d:ℂ)^2 - 2*(b:ℂ)^2*(c:ℂ)^2 + 2*(b:ℂ)^2*(c:ℂ)*(d:ℂ)^2 + 2*(b:ℂ)^2*(c:ℂ) - (b:ℂ)^2*(d:ℂ)^4 - 2*(b:ℂ)^2*(d:ℂ)^2 - (b:ℂ)^2 + 2*(b:ℂ)*(c:ℂ)^2*(d:ℂ) - 4*(b:ℂ)*(c:ℂ)*(d:ℂ) + 2*(b:ℂ)*(d:ℂ)^3 + 2*(b:ℂ)*(d:ℂ) - 2*(c:ℂ)^2*(d:ℂ)^2 + 2*(c:ℂ)*(d:ℂ)^2 - (d:ℂ)^4 - (d:ℂ)^2) * hI + ((a:ℂ)^2*(c:ℂ)^2 - 2*(a:ℂ)^2*(c:ℂ) + (a:ℂ)^2*(d:ℂ)^2 + (a:ℂ)^2 - 2*(a:ℂ)*(c:ℂ)^3 + 2*(a:ℂ)*(c:ℂ)^2 - 2*(a:ℂ)*(c:ℂ)*(d:ℂ)^2 + 2*(a:ℂ)*(c:ℂ) - 2*(a:ℂ)*(d:ℂ)^2 - 2*(a:ℂ) + (b:ℂ)^2*(c:ℂ)^2 - 2*(b:ℂ)^2*(c:ℂ) + (b:ℂ)^2*(d:ℂ)^2 + (b:ℂ)^2 - 2*(b:ℂ)*(c:ℂ)^2*(d:ℂ) + 4*(b:ℂ)*(c:ℂ)*(d:ℂ) - 2*(b:ℂ)*(d:ℂ)^3 - 2*(b:ℂ)*(d:ℂ) + (c:ℂ)^4 - 2*(c:ℂ)^3 + 2*(c:ℂ)^2*(d:ℂ)^2 + 3*(c:ℂ)^2 - 2*(c:ℂ)*(d:ℂ)^2 - 4*(c:ℂ) + (d:ℂ)^4 + 3*(d:ℂ)^2 + 2) * h1' + (4*(a:ℂ)^2*(c:ℂ) + 4*(a:ℂ)*(b:ℂ)*(d:ℂ) - 2*(a:ℂ)*(c:ℂ)^2 - 2*(a:ℂ)*(d:ℂ)^2 - 6*(a:ℂ) - 4*(b:ℂ)*(d:ℂ) + 2*(c:ℂ)^2 - 4*(c:ℂ) + 2*(d:ℂ)^2 + 6) * h2'


theorem TI_sub (f g : ℂ → ℂ → ℂ) (hf : Continuous (fun z : ℝ × ℝ => f (Ee z.1) (Ee z.2)))
    (hg : Continuous (fun z : ℝ × ℝ => g (Ee z.1) (Ee z.2))) :
    TI (fun u v => f u v - g u v) = TI f - TI g := by
  have := TI_add f (fun u v => - g u v) hf hg.neg
  rw [TI_neg, ← sub_eq_add_neg] at this
  rw [← this]
  apply TI_congr; intro θ φ; ring

theorem TI_six (m : ℕ) :
    TI (fun u v => Lc u v ^ m * (Dc u v * (u^1 * v^0)⁻¹ - Dc u v * (u^0 * v^1)⁻¹ - Dc u v * (u^2 * v^0)⁻¹
      + Dc u v * (u^0 * v^2)⁻¹ + Dc u v * (u^2 * v^1)⁻¹ - Dc u v * (u^1 * v^2)⁻¹)) = 6 * Pc m 1 0 := by
  rw [← sym_six]
  have e : (fun u v => Lc u v ^ m * (Dc u v * (u^1 * v^0)⁻¹ - Dc u v * (u^0 * v^1)⁻¹ - Dc u v * (u^2 * v^0)⁻¹
      + Dc u v * (u^0 * v^2)⁻¹ + Dc u v * (u^2 * v^1)⁻¹ - Dc u v * (u^1 * v^2)⁻¹)) =
      fun u v => ((((Lc u v ^ m * Dc u v * (u^1 * v^0)⁻¹ - Lc u v ^ m * Dc u v * (u^0 * v^1)⁻¹)
        - Lc u v ^ m * Dc u v * (u^2 * v^0)⁻¹) + Lc u v ^ m * Dc u v * (u^0 * v^2)⁻¹)
        + Lc u v ^ m * Dc u v * (u^2 * v^1)⁻¹) - Lc u v ^ m * Dc u v * (u^1 * v^2)⁻¹ := by
    funext u v; ring
  rw [e]
  have c1 := Pc_cont m 1 0
  have c2 := Pc_cont m 0 1
  have c3 := Pc_cont m 2 0
  have c4 := Pc_cont m 0 2
  have c5 := Pc_cont m 2 1
  have c6 := Pc_cont m 1 2
  rw [TI_sub _ _ ((((c1.sub c2).sub c3).add c4).add c5) c6,
    TI_add _ _ (((c1.sub c2).sub c3).add c4) c5,
    TI_add _ _ ((c1.sub c2).sub c3) c4,
    TI_sub _ _ (c1.sub c2) c3,
    TI_sub _ _ c1 c2]
  rfl

theorem TI_real (m : ℕ) : TI (fun u v => Lc u v ^ m * (Dc u v * (u^1 * v^0)⁻¹ - Dc u v * (u^0 * v^1)⁻¹ - Dc u v * (u^2 * v^0)⁻¹
      + Dc u v * (u^0 * v^2)⁻¹ + Dc u v * (u^2 * v^1)⁻¹ - Dc u v * (u^1 * v^2)⁻¹)) =
    ((∫ θ in (0:ℝ)..2*Real.pi, ∫ φ in (0:ℝ)..2*Real.pi, Df (θ, φ) * Lf (θ, φ)^m : ℝ) : ℂ) := by
  unfold TI
  simp_rw [Df_Ee, Lc_Ee]
  rw [← intervalIntegral.integral_ofReal]
  congr 1; funext θ
  rw [← intervalIntegral.integral_ofReal]
  congr 1; funext φ
  push_cast; ring


theorem per_shiftR {f : ℝ → ℝ} (hf : Function.Periodic f (2*Real.pi)) :
    ∫ x in (-Real.pi)..Real.pi, f x = ∫ x in (0:ℝ)..2*Real.pi, f x := by
  have := hf.intervalIntegral_add_eq (-Real.pi) 0
  rw [zero_add, show -Real.pi + 2*Real.pi = Real.pi by ring] at this
  exact this

theorem Sq_iter (F : ℝ × ℝ → ℝ) (hF : Continuous F) (h1 : ∀ x y, F (x + 2*Real.pi, y) = F (x, y))
    (h2 : ∀ x y, F (x, y + 2*Real.pi) = F (x, y)) :
    ∫ z in Sq, F z = ∫ θ in (0:ℝ)..2*Real.pi, ∫ φ in (0:ℝ)..2*Real.pi, F (θ, φ) := by
  unfold Sq
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hK : IsCompact (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi) :=
    isCompact_Icc.prod isCompact_Icc
  have hI : MeasureTheory.IntegrableOn F (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi)
      (MeasureTheory.volume.prod MeasureTheory.volume) := by
    rw [← MeasureTheory.Measure.volume_eq_prod]
    exact (hF.continuousOn).integrableOn_compact hK
  rw [MeasureTheory.Measure.volume_eq_prod]
  rw [MeasureTheory.setIntegral_prod _ hI]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpi]
  have e : ∀ x : ℝ, ∫ y in Set.Icc (-Real.pi) Real.pi, F (x, y) = ∫ y in (0:ℝ)..2*Real.pi, F (x, y) := by
    intro x
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpi]
    exact per_shiftR (f := fun y => F (x, y)) (fun y => h2 x y)
  simp_rw [e]
  exact per_shiftR (f := fun x => ∫ y in (0:ℝ)..2*Real.pi, F (x, y)) (fun x => by simp only [h1])

theorem Sq_eq_Pc (m : ℕ) : (((∫ z in Sq, Df z * Lf z^m) : ℝ) : ℂ) = 6 * Pc m 1 0 := by
  rw [Sq_iter (fun z => Df z * Lf z^m) (Df_cont.mul (Lf_cont.pow m)), ← TI_real, TI_six]
  · intro x y
    simp only [Df, Lf, Real.cos_add_two_pi, show x + 2*Real.pi - y = (x - y) + 2*Real.pi by ring]
  · intro x y
    simp only [Df, Lf, Real.cos_add_two_pi, show x - (y + 2*Real.pi) = (x - y) - 2*Real.pi by ring,
      Real.cos_sub_two_pi]


noncomputable def TR (r : ℝ) (g : ℂ → ℂ → ℂ) : ℂ :=
  ∫ θ in (0:ℝ)..2*Real.pi, ∫ ψ in (0:ℝ)..2*Real.pi, g (Ee θ) (r * Ee ψ)

theorem TR_inv_a (r : ℝ) (g : ℂ → ℂ → ℂ) : TR r g = TR r (fun a t => g a⁻¹ t) := by
  unfold TR
  simp_rw [← Ee_neg]
  have hp : Function.Periodic (fun θ => ∫ ψ in (0:ℝ)..2*Real.pi, g (Ee θ) (r * Ee ψ)) (2*Real.pi) := by
    intro θ; simp only [Ee_periodic θ]
  rw [intervalIntegral.integral_comp_neg (fun θ => ∫ ψ in (0:ℝ)..2*Real.pi, g (Ee θ) (r * Ee ψ)), neg_zero]
  have := per_shift hp (-(2*Real.pi))
  rw [neg_add_cancel] at this
  exact this.symm

theorem TR_antisym (r : ℝ) (g : ℂ → ℂ → ℂ) (h : ∀ θ ψ : ℝ, g (Ee θ)⁻¹ (r * Ee ψ) = - g (Ee θ) (r * Ee ψ)) :
    TR r g = 0 := by
  have h1 := TR_inv_a r g
  have h2 : TR r (fun a t => g a⁻¹ t) = - TR r g := by
    unfold TR
    simp_rw [h, intervalIntegral.integral_neg]
  rw [h2] at h1
  have : (2:ℂ) * TR r g = 0 := by linear_combination h1
  simpa using this


theorem mean_val (f : ℂ → ℂ) (hf : Differentiable ℂ f) (R : ℝ) (hR : 0 < R) :
    ∫ ψ in (0:ℝ)..2*Real.pi, f (R * Ee ψ) = 2 * Real.pi * f 0 := by
  have h := Complex.circleIntegral_sub_center_inv_smul_of_differentiable_on_off_countable
    (c := 0) (R := R) (f := f) (s := ∅) hR Set.countable_empty hf.continuous.continuousOn
    (fun z _ => hf z)
  unfold circleIntegral at h
  have e : ∀ θ : ℝ, deriv (circleMap 0 R) θ • ((circleMap 0 R θ - 0)⁻¹ • f (circleMap 0 R θ)) =
      Complex.I * f (R * Ee θ) := by
    intro θ
    rw [deriv_circleMap]
    have hne : circleMap 0 R θ ≠ 0 := circleMap_ne_center hR.ne'
    simp only [smul_eq_mul, sub_zero]
    field_simp
    simp [circleMap, Ee]
  simp_rw [e] at h
  rw [intervalIntegral.integral_const_mul] at h
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  apply mul_left_cancel₀ hI
  rw [h]; simp; ring

noncomputable def Qw (a t : ℂ) : ℂ := (1-a)*(1-(1+a)*t)*(1-(1+a)*t/a)

theorem TR_base (X Y : ℕ) :
    TR (1/2) (fun a t => (1+a)^X * (1+t)^Y * Qw a t) = 4 * (Real.pi:ℂ)^2 := by
  unfold TR
  have h1 : ∀ θ : ℝ, (∫ ψ in (0:ℝ)..2*Real.pi, (1 + Ee θ)^X * (1 + ((1/2:ℝ):ℂ) * Ee ψ)^Y * Qw (Ee θ) (((1/2:ℝ):ℂ) * Ee ψ))
      = 2 * Real.pi * ((1 + Ee θ)^X * (1 - Ee θ)) := by
    intro θ
    rw [mean_val (fun t => (1 + Ee θ)^X * (1 + t)^Y * Qw (Ee θ) t) (by unfold Qw; fun_prop) (1/2) (by norm_num)]
    simp [Qw]
  simp_rw [h1]
  rw [intervalIntegral.integral_const_mul]
  have h2 := mean_val (fun a => (1 + a)^X * (1 - a)) (by fun_prop) 1 one_pos
  simp only [Complex.ofReal_one, one_mul] at h2
  rw [h2]
  simp; ring


theorem circ_avg (f : ℂ → ℂ) (R : ℝ) (hR : 0 < R) :
    (∮ z in C(0, R), z⁻¹ • f z) = Complex.I * ∫ ψ in (0:ℝ)..2*Real.pi, f (R * Ee ψ) := by
  unfold circleIntegral
  rw [← intervalIntegral.integral_const_mul]
  congr 1; funext θ
  rw [deriv_circleMap]
  have hne : circleMap 0 R θ ≠ 0 := circleMap_ne_center hR.ne'
  simp only [smul_eq_mul]
  field_simp
  simp [circleMap, Ee]

theorem radius_indep (f : ℂ → ℂ) (hf : ∀ z ≠ 0, DifferentiableAt ℂ f z) (r R : ℝ) (hr : 0 < r) (hR : 0 < R) :
    ∫ ψ in (0:ℝ)..2*Real.pi, f (r * Ee ψ) = ∫ ψ in (0:ℝ)..2*Real.pi, f (R * Ee ψ) := by
  wlog hle : r ≤ R generalizing r R
  · exact (this R r hR hr (le_of_not_ge hle)).symm
  have h := Complex.circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable
    (c := 0) (r := r) (R := R) (f := f) (s := ∅) hr hle Set.countable_empty
    (fun z hz => (hf z (by
      intro h0; subst h0; simp at hz; linarith [hz.1])).continuousAt.continuousWithinAt)
    (fun z hz => hf z (by
      intro h0; subst h0; simp at hz; linarith [hz.1]))
  simp only [sub_zero] at h
  rw [circ_avg f R hR, circ_avg f r hr] at h
  exact (mul_left_cancel₀ Complex.I_ne_zero h).symm


theorem rotate_avg (f : ℂ → ℂ) (c : ℂ) (r : ℝ) :
    ∫ ψ in (0:ℝ)..2*Real.pi, f (c * (r * Ee ψ)) = ∫ ψ in (0:ℝ)..2*Real.pi, f (((‖c‖ * r : ℝ) : ℂ) * Ee ψ) := by
  have hc' : c = ((‖c‖ : ℝ) : ℂ) * Ee (Complex.arg c) := by
    unfold Ee
    exact (Complex.norm_mul_exp_arg_mul_I c).symm
  have e : ∀ ψ : ℝ, c * (r * Ee ψ) = ((‖c‖ * r : ℝ) : ℂ) * Ee (ψ + Complex.arg c) := by
    intro ψ
    conv_lhs => rw [hc']
    unfold Ee
    push_cast
    rw [show ((ψ:ℂ) + (Complex.arg c : ℂ)) * Complex.I = ψ * Complex.I + Complex.arg c * Complex.I by ring,
      Complex.exp_add]
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_comp_add_right (fun ψ => f (((‖c‖ * r : ℝ) : ℂ) * Ee ψ))]
  have hp : Function.Periodic (fun ψ => f (((‖c‖ * r : ℝ) : ℂ) * Ee ψ)) (2*Real.pi) := by
    intro ψ; simp only [Ee_periodic ψ]
  rw [zero_add, show 2*Real.pi + Complex.arg c = Complex.arg c + 2*Real.pi by ring]
  exact per_shift hp _

/-- the `t -> b = c t` bridge: circle averages of functions holomorphic off `0`. -/
theorem bridge (f : ℂ → ℂ) (hf : ∀ z ≠ 0, DifferentiableAt ℂ f z) (c : ℂ) (hc : c ≠ 0) (r : ℝ) (hr : 0 < r) :
    ∫ ψ in (0:ℝ)..2*Real.pi, f (c * (r * Ee ψ)) = ∫ ψ in (0:ℝ)..2*Real.pi, f (Ee ψ) := by
  rw [rotate_avg, radius_indep f hf _ 1 (by positivity) one_pos]
  simp


theorem ae_ne_neg_one : ∀ᵐ θ : ℝ ∂MeasureTheory.volume, 1 + Ee θ ≠ 0 := by
  have hc : {θ : ℝ | 1 + Ee θ = 0}.Countable := by
    have : {θ : ℝ | 1 + Ee θ = 0} ⊆ Set.range (fun n : ℤ => Real.pi + n * (2*Real.pi)) := by
      intro θ hθ
      have hθ' : 1 + Ee θ = 0 := hθ
      have h1 : Complex.exp (((θ - Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
        have : Ee θ = -1 := by linear_combination hθ'
        unfold Ee at this
        push_cast
        rw [sub_mul, Complex.exp_sub, this, Complex.exp_pi_mul_I]; norm_num
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
      refine ⟨n, ?_⟩
      have h2 : ((θ - Real.pi : ℝ) : ℂ) = n * (2*Real.pi) := by
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        apply mul_right_cancel₀ hI
        rw [hn]; ring
      have h3 : (θ - Real.pi : ℝ) = n * (2*Real.pi) := by exact_mod_cast h2
      simp only
      linarith
    exact (Set.countable_range _).mono this
  have := hc.measure_zero MeasureTheory.volume
  rw [MeasureTheory.ae_iff]
  simpa using this

/-- `(a,t)`-torus integral of `h(a,(1+a)t)` equals the unit-torus integral of `h`. -/
theorem TR_to_TI (h : ℂ → ℂ → ℂ) (hh : ∀ a : ℂ, 1 + a ≠ 0 → ∀ z ≠ 0, DifferentiableAt ℂ (h a) z)
    (r : ℝ) (hr : 0 < r) : TR r (fun a t => h a ((1+a)*t)) = TI h := by
  unfold TR TI
  apply intervalIntegral.integral_congr_ae
  filter_upwards [ae_ne_neg_one] with θ hθ _
  exact bridge (h (Ee θ)) (hh _ hθ) (1 + Ee θ) hθ r hr


noncomputable def lam (a t : ℂ) : ℂ := (1+t)*((1+a)^2/a + 1/t)

noncomputable def Wk (k X Y : ℕ) : ℂ :=
  TR (1/2) (fun a t => lam a t ^ k * ((1+a)^X * (1+t)^Y) * Qw a t)

/-- first boundary term vanishes (antisymmetry `a -> 1/a`). -/
theorem B1_zero (k Y : ℕ) :
    TR (1/2) (fun a t => lam a t ^ k * Qw a t * ((1+t)^(Y+1)*(1+a)/a)) = 0 := by
  apply TR_antisym
  intro θ ψ
  have ha := Ee_ne_zero θ
  have ht : ((1/2 : ℝ) : ℂ) * Ee ψ ≠ 0 := mul_ne_zero (by norm_num) (Ee_ne_zero ψ)
  generalize Ee θ = a at *
  generalize ((1/2 : ℝ) : ℂ) * Ee ψ = t at *
  have hl : lam a⁻¹ t = lam a t := by unfold lam; field_simp; ring
  rw [hl]
  unfold Qw
  field_simp
  ring

theorem TR_congr_ae {r : ℝ} {f g : ℂ → ℂ → ℂ}
    (h : ∀ θ : ℝ, 1 + Ee θ ≠ 0 → ∀ ψ : ℝ, f (Ee θ) (r * Ee ψ) = g (Ee θ) (r * Ee ψ)) : TR r f = TR r g := by
  unfold TR
  apply intervalIntegral.integral_congr_ae
  filter_upwards [ae_ne_neg_one] with θ hθ _
  simp_rw [h θ hθ]

theorem Wk00 (m : ℕ) : Wk m 0 0 = Pc m 1 0 := by
  unfold Wk Pc
  rw [← TR_to_TI (fun a b => Lc a b ^ m * Dc a b * (a^1 * b^0)⁻¹) _ (1/2) (by norm_num)]
  · apply TR_congr_ae
    intro θ hθ ψ
    have ha := Ee_ne_zero θ
    have hb := Ee_ne_zero ψ
    have ht : ((1/2 : ℝ) : ℂ) * Ee ψ ≠ 0 := mul_ne_zero (by norm_num) hb
    generalize Ee θ = a at *
    generalize ((1/2 : ℝ) : ℂ) * Ee ψ = t at *
    unfold lam Qw Lc Dc
    field_simp
    ring
  · intro a _ z hz
    unfold Lc Dc
    simp only [pow_one, pow_zero, mul_one]
    fun_prop (disch := assumption)

/-- second boundary term vanishes (antisymmetry `a <-> b`, `b = (1+a) t`). -/
theorem B2_zero (k X : ℕ) :
    TR (1/2) (fun a t => lam a t ^ k * Qw a t * ((1+a)^X*(1+t)^(X+1)/t)) = 0 := by
  have e := TR_to_TI (fun a b => Lc a b ^ k * ((1-a)*(1-b)*(a-b)*(1+a+b)^(X+1)/(a*b)))
    (by
      intro a _ z hz
      rcases eq_or_ne a 0 with rfl | ha
      · simp
      · unfold Lc
        have : a * z ≠ 0 := mul_ne_zero ha hz
        fun_prop (disch := assumption)) (1/2) (by norm_num)
  rw [TR_congr_ae (g := fun a t => Lc a ((1+a)*t) ^ k * ((1-a)*(1-(1+a)*t)*(a-(1+a)*t)*(1+a+(1+a)*t)^(X+1)/(a*((1+a)*t)))), e]
  · have hs := TI_swap (fun a b => Lc a b ^ k * ((1-a)*(1-b)*(a-b)*(1+a+b)^(X+1)/(a*b))) (by
      have h1 : Continuous (fun z : ℝ × ℝ => (Ee z.1)⁻¹) :=
        (Ee_cont.comp continuous_fst).inv₀ (fun z => Ee_ne_zero _)
      have h2 : Continuous (fun z : ℝ × ℝ => (Ee z.2)⁻¹) :=
        (Ee_cont.comp continuous_snd).inv₀ (fun z => Ee_ne_zero _)
      have e1 : Continuous (fun z : ℝ × ℝ => Ee z.1) := Ee_cont.comp continuous_fst
      have e2 : Continuous (fun z : ℝ × ℝ => Ee z.2) := Ee_cont.comp continuous_snd
      unfold Lc
      simp only [div_eq_mul_inv, mul_inv]
      fun_prop)
    have hn : TI (fun u v => Lc v u ^ k * ((1-v)*(1-u)*(v-u)*(1+v+u)^(X+1)/(v*u))) =
        - TI (fun a b => Lc a b ^ k * ((1-a)*(1-b)*(a-b)*(1+a+b)^(X+1)/(a*b))) := by
      rw [← TI_neg]; apply TI_congr; intro θ φ; unfold Lc; ring
    rw [hn] at hs
    have : (2:ℂ) * TI (fun a b => Lc a b ^ k * ((1-a)*(1-b)*(a-b)*(1+a+b)^(X+1)/(a*b))) = 0 := by
      linear_combination hs
    simpa using this
  · intro θ hθ ψ
    have ha := Ee_ne_zero θ
    have ht : ((1/2 : ℝ) : ℂ) * Ee ψ ≠ 0 := mul_ne_zero (by norm_num) (Ee_ne_zero ψ)
    generalize Ee θ = a at *
    generalize ((1/2 : ℝ) : ℂ) * Ee ψ = t at *
    have hl : lam a t = Lc a ((1+a)*t) := by unfold lam Lc; field_simp; ring
    rw [hl, show (1+a+(1+a)*t) = (1+a)*(1+t) by ring, mul_pow]
    unfold Qw
    field_simp
    ring

def TC (r : ℝ) (f : ℂ → ℂ → ℂ) : Prop := Continuous (fun z : ℝ × ℝ => f (Ee z.1) (r * Ee z.2))

theorem TR_add (r : ℝ) (f g : ℂ → ℂ → ℂ) (hf : TC r f) (hg : TC r g) :
    TR r (fun u v => f u v + g u v) = TR r f + TR r g :=
  TI_add (fun u v => f u (r * v)) (fun u v => g u (r * v)) hf hg

theorem TR_sum (r : ℝ) (S : Finset ℕ) (f : ℕ → ℂ → ℂ → ℂ) (hf : ∀ j, TC r (f j)) :
    TR r (fun u v => ∑ j ∈ S, f j u v) = ∑ j ∈ S, TR r (f j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [TR]
  | insert a S ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [TR_add r (f a) _ (hf a) _, ih]
    unfold TC
    exact continuous_finsetSum _ (fun j _ => hf j)

theorem TC_lam {r : ℝ} (hr : (r:ℂ) ≠ 0) (k : ℕ) (P : ℂ → ℂ → ℂ) (hP : TC r P) : TC r (fun a t => lam a t ^ k * P a t * Qw a t) := by
  unfold TC at *
  have h1 : Continuous (fun z : ℝ × ℝ => (Ee z.1)⁻¹) :=
    (Ee_cont.comp continuous_fst).inv₀ (fun z => Ee_ne_zero _)
  have h2 : Continuous (fun z : ℝ × ℝ => ((r:ℂ) * Ee z.2)⁻¹) :=
    (continuous_const.mul (Ee_cont.comp continuous_snd)).inv₀ (fun z => mul_ne_zero hr (Ee_ne_zero _))
  have e1 : Continuous (fun z : ℝ × ℝ => Ee z.1) := Ee_cont.comp continuous_fst
  have e2 : Continuous (fun z : ℝ × ℝ => Ee z.2) := Ee_cont.comp continuous_snd
  unfold lam Qw
  simp only [div_eq_mul_inv]
  exact ((((continuous_const.add (continuous_const.mul e2)).mul ((((continuous_const.add e1).pow 2).mul h1).add
    (continuous_const.mul h2))).pow k).mul hP).mul (((continuous_const.sub e1).mul (continuous_const.sub
    ((continuous_const.add e1).mul (continuous_const.mul e2)))).mul (continuous_const.sub
    (((continuous_const.add e1).mul (continuous_const.mul e2)).mul h1)))

theorem half_ne : (((1/2 : ℝ)) : ℂ) ≠ 0 := by norm_num

theorem Wk_rec (k X Y : ℕ) (hXY : X ≤ Y) :
    Wk (k+1) X Y = Wk k (X+1) (Y+1) + ∑ j ∈ Finset.Ico 1 (X+1), Wk k j (Y+1)
      + ∑ j ∈ Finset.Ico (X+1) (Y+1), Wk k X j := by
  have e1 : Continuous (fun z : ℝ × ℝ => Ee z.1) := Ee_cont.comp continuous_fst
  have e2 : Continuous (fun z : ℝ × ℝ => Ee z.2) := Ee_cont.comp continuous_snd
  have h1 : Continuous (fun z : ℝ × ℝ => (Ee z.1)⁻¹) :=
    (Ee_cont.comp continuous_fst).inv₀ (fun z => Ee_ne_zero _)
  have h2 : Continuous (fun z : ℝ × ℝ => (((1/2:ℝ):ℂ) * Ee z.2)⁻¹) :=
    (continuous_const.mul (Ee_cont.comp continuous_snd)).inv₀ (fun z => mul_ne_zero (by norm_num) (Ee_ne_zero _))
  have cw : ∀ i j : ℕ, TC (1/2) (fun a t => lam a t ^ k * ((1+a)^i * (1+t)^j) * Qw a t) := by
    intro i j
    apply TC_lam half_ne k (fun a t => ((1+a)^i * (1+t)^j))
    unfold TC; fun_prop
  have cb1 : TC (1/2) (fun a t => lam a t ^ k * ((1+t)^(Y+1)*(1+a)/a) * Qw a t) := by
    apply TC_lam half_ne k (fun a t => ((1+t)^(Y+1)*(1+a)/a))
    unfold TC; simp only [div_eq_mul_inv] at *; fun_prop
  have cb2 : TC (1/2) (fun a t => lam a t ^ k * ((1+a)^X*(1+t)^(X+1)/t) * Qw a t) := by
    apply TC_lam half_ne k (fun a t => ((1+a)^X*(1+t)^(X+1)/t))
    unfold TC; simp only [div_eq_mul_inv] at *; fun_prop
  have b1 : TR (1/2) (fun a t => lam a t ^ k * ((1+t)^(Y+1)*(1+a)/a) * Qw a t) = 0 := by
    rw [← B1_zero k Y]; congr 1; funext a t; ring
  have b2 : TR (1/2) (fun a t => lam a t ^ k * ((1+a)^X*(1+t)^(X+1)/t) * Qw a t) = 0 := by
    rw [← B2_zero k X]; congr 1; funext a t; ring
  have cs1 : TC (1/2) (fun a t => ∑ j ∈ Finset.Ico 1 (X+1), lam a t ^ k * ((1+a)^j * (1+t)^(Y+1)) * Qw a t) :=
    continuous_finsetSum _ (fun j _ => cw j (Y+1))
  have cs2 : TC (1/2) (fun a t => ∑ j ∈ Finset.Ico (X+1) (Y+1), lam a t ^ k * ((1+a)^X * (1+t)^j) * Qw a t) :=
    continuous_finsetSum _ (fun j _ => cw X j)
  have key : Wk (k+1) X Y = TR (1/2) (fun a t => ((((lam a t ^ k * ((1+a)^(X+1) * (1+t)^(Y+1)) * Qw a t)
      + ∑ j ∈ Finset.Ico 1 (X+1), lam a t ^ k * ((1+a)^j * (1+t)^(Y+1)) * Qw a t)
      + ∑ j ∈ Finset.Ico (X+1) (Y+1), lam a t ^ k * ((1+a)^X * (1+t)^j) * Qw a t)
      + lam a t ^ k * ((1+t)^(Y+1)*(1+a)/a) * Qw a t) + lam a t ^ k * ((1+a)^X*(1+t)^(X+1)/t) * Qw a t) := by
    unfold Wk
    apply TR_congr_ae
    intro θ _ ψ
    have ha := Ee_ne_zero θ
    have ht : ((1/2 : ℝ) : ℂ) * Ee ψ ≠ 0 := mul_ne_zero (by norm_num) (Ee_ne_zero ψ)
    generalize Ee θ = a at *
    generalize ((1/2 : ℝ) : ℂ) * Ee ψ = t at *
    have h := children_weight a t ha ht X Y hXY
    have s1 : ∑ j ∈ Finset.Ico 1 (X+1), lam a t ^ k * ((1+a)^j * (1+t)^(Y+1)) * Qw a t =
        lam a t ^ k * (∑ j ∈ Finset.Ico 1 (X+1), (1+a)^j * (1+t)^(Y+1)) * Qw a t := by
      rw [Finset.mul_sum, Finset.sum_mul]
    have s2 : ∑ j ∈ Finset.Ico (X+1) (Y+1), lam a t ^ k * ((1+a)^X * (1+t)^j) * Qw a t =
        lam a t ^ k * (∑ j ∈ Finset.Ico (X+1) (Y+1), (1+a)^X * (1+t)^j) * Qw a t := by
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [s1, s2]
    have h' : lam a t * ((1+a)^X*(1+t)^Y) = (1+t)*((1+a)^2/a + 1/t) * ((1+a)^X*(1+t)^Y) := rfl
    rw [pow_succ]
    linear_combination (lam a t ^ k * Qw a t) * h' - (lam a t ^ k * Qw a t) * h
  rw [key, TR_add _ _ _ _ cb2, TR_add _ _ _ _ cb1, TR_add _ _ _ _ cs2, TR_add _ _ _ (cw _ _) cs1, b1, b2,
    TR_sum _ _ _ (fun j => cw j (Y+1)), TR_sum _ _ _ (fun j => cw X j)]
  · simp only [add_zero]; rfl
  · exact (cw _ _).add cs1
  · exact ((cw _ _).add cs1).add cs2
  · exact (((cw _ _).add cs1).add cs2).add cb1

theorem Wk_eq (k : ℕ) : ∀ X Y : ℕ, X ≤ Y → (Ftree k X Y : ℂ) * (4 * (Real.pi : ℂ)^2) = Wk k X Y := by
  induction k with
  | zero =>
    intro X Y _
    unfold Wk
    simp only [pow_zero, one_mul, Ftree, Nat.cast_one]
    rw [TR_base]
  | succ k ih =>
    intro X Y hXY
    rw [Wk_rec k X Y hXY, Ftree]
    push_cast
    rw [add_mul, add_mul, Finset.sum_mul, Finset.sum_mul, ih _ _ (by omega)]
    congr 1
    · congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_Ico] at hj
      exact ih _ _ (by omega)
    · apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_Ico] at hj
      exact ih _ _ (by omega)

/-- the constant-term formula `f4 m = CT[L^m (1-u)(1-v)(u-v)/u]`, as a torus integral. -/
theorem f4_Pc (m : ℕ) : (f4 m : ℂ) * (4 * (Real.pi : ℂ)^2) = Pc m 1 0 := by
  rw [f4_eq, Wk_eq m 0 0 le_rfl, Wk00]

theorem f4_integral (m : ℕ) : (f4 m : ℝ) = 1/(24*Real.pi^2) * ∫ z in Sq, Df z * Lf z^m := by
  apply Complex.ofReal_injective
  have h := Sq_eq_Pc m
  rw [← f4_Pc] at h
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  rw [h]
  field_simp
  ring

theorem regev : Filter.Tendsto (fun m : ℕ => (f4 m : ℝ) * (m:ℝ)^4 / 9^m) Filter.atTop
    (nhds (81*Real.sqrt 3/(16*Real.pi))) := by
  have h := laplace.const_mul (1/(24*Real.pi^2))
  have e : 1/(24*Real.pi^2) * (243*Real.sqrt 3*Real.pi/2) = 81*Real.sqrt 3/(16*Real.pi) := by
    have := Real.pi_ne_zero
    field_simp
    ring
  rw [e] at h
  refine h.congr fun m => ?_
  rw [f4_integral]
  ring

def Bw {n : ℕ} (i j s : ℕ) (W : Equiv.Perm (Fin n)) : Prop :=
  (∀ a b c : Fin n, a < b → b < c → (c:ℕ) < i → W a < W b → W b < W c → False) ∧
  (∀ a b : Fin n, i ≤ (a:ℕ) → a < b → (b:ℕ) < j → W b < W a) ∧
  (∀ a b c : Fin n, i ≤ (a:ℕ) → a < b → b < c → (c:ℕ) < s → W a < W b → W b < W c → False)

theorem start_band {m : ℕ} (σ : Equiv.Perm (Fin m)) (x : Fin (m+1)) (h4 : Av4 σ) (h4' : ¬ Av4 (ext (σ, x)))
    (v : Fin (m+1+1)) (hv : Good (ext (ext (σ, x), v))) :
    ∃ i j : ℕ, i ≤ j ∧ j ≤ x ∧ Bw i j x σ.symm ∧ Band (ext (σ, x)) i j j := by
  classical
  have hlast : ∀ a b c d, Asc (ext (σ, x)) a b c d → d = Fin.last m := by
    intro a b c d h
    by_contra hd
    have hd' : (d:ℕ) < m := by
      have := d.isLt
      have : (d:ℕ) ≠ m := fun h => hd (Fin.ext h)
      omega
    obtain ⟨h1, h2, h3, h5, h6, h7⟩ := h
    obtain ⟨a, rfl⟩ := cast_lift a (by omega)
    obtain ⟨b, rfl⟩ := cast_lift b (by omega)
    obtain ⟨c, rfl⟩ := cast_lift c (by omega)
    obtain ⟨d, rfl⟩ := cast_lift d (by omega)
    rw [ext_lt] at h5 h6 h7
    exact h4 a b c d (by simpa using h1) (by simpa using h2) (by simpa using h3) h5 h6 h7
  have hmk : ∀ α β γ : Fin m, α < β → β < γ → σ α < σ β → σ β < σ γ → (σ γ : ℕ) < x →
      Asc (ext (σ, x)) α.castSucc β.castSucc γ.castSucc (Fin.last m) := by
    intro α β γ h1 h2 h3 h5 h6
    exact ⟨by simpa using h1, by simpa using h2, Fin.castSucc_lt_last _, (ext_lt _ _ _ _).mpr h3,
      (ext_lt _ _ _ _).mpr h5, (ext_lt_last _ _ _).mpr h6⟩
  have hval : ∀ α : Fin m, (σ α : ℕ) < x → ((ext (σ, x) α.castSucc : Fin (m+1)) : ℕ) = σ α := by
    intro α h; rw [ext_val]; unfold shv; rw [if_pos h]
  have hne : ∃ a b c d, Asc (ext (σ, x)) a b c d := by
    unfold Av4 at h4'
    push Not at h4'
    obtain ⟨a, b, c, d, h1, h2, h3, h5, h6, h7, -⟩ := h4'
    exact ⟨a, b, c, d, h1, h2, h3, h5, h6, h7⟩
  obtain ⟨a0, b0, c0, d0, h0⟩ := hne
  obtain ⟨a, ha, hamax⟩ := Finset.exists_max_image (Finset.univ.filter (fun a => ∃ b c d, Asc (ext (σ, x)) a b c d))
    (fun a => ext (σ, x) a) ⟨a0, by simpa using ⟨b0, c0, d0, h0⟩⟩
  obtain ⟨b', hb, hbmin⟩ := Finset.exists_min_image (Finset.univ.filter (fun b => ∃ a c d, Asc (ext (σ, x)) a b c d))
    (fun a => ext (σ, x) a) ⟨b0, by simpa using ⟨a0, c0, d0, h0⟩⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hamax hbmin
  obtain ⟨b, c, d, hA⟩ := ha
  obtain ⟨a', c', d', hA'⟩ := hb
  have g1 := (Asc_good hA v hv).1
  have g2 := (Asc_good hA' v hv).2
  have hx' : ((ext (σ, x) (Fin.last m) : Fin (m+1)) : ℕ) = x := by rw [ext_last]
  have hd' := hlast _ _ _ _ hA'
  have hbx : ((ext (σ, x) b' : Fin (m+1)) : ℕ) < x := by
    have h1 := Fin.lt_def.mp hA'.2.2.2.2.1
    have h2 := Fin.lt_def.mp hA'.2.2.2.2.2
    rw [hd', hx'] at h2
    omega
  have hB3 : ∀ y, ((ext (σ, x) a : Fin (m+1)) : ℕ) + 1 ≤ (ext (σ, x) y : ℕ) → ((ext (σ, x) y : Fin (m+1)) : ℕ) < (ext (σ, x) b' : ℕ) → a < y := by
    intro y hy1 hy2
    by_contra hc
    have hya : y ≠ a := by rintro rfl; omega
    have hya' : y < a := lt_of_le_of_ne (not_lt.mp hc) hya
    have hbb := Fin.le_def.mp (hbmin b ⟨a, c, d, hA⟩)
    have := Fin.le_def.mp (hamax y ⟨b, c, d, hya'.trans hA.1, hA.2.1, hA.2.2.1, by rw [Fin.lt_def]; omega, hA.2.2.2.2.1, hA.2.2.2.2.2⟩)
    omega
  have hs : ∀ y : Fin m, σ (σ.symm y) = y := fun y => by simp
  refine ⟨(ext (σ, x) a : ℕ) + 1, (ext (σ, x) b' : ℕ), by omega, by omega, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro α β γ h1 h2 h3 h5 h6
    have h1' := Fin.lt_def.mp h1
    have h2' := Fin.lt_def.mp h2
    have hh := hmk _ _ _ h5 h6 (by rw [hs, hs]; exact h1) (by rw [hs, hs]; exact h2) (by rw [hs]; omega)
    have := Fin.le_def.mp (hbmin _ ⟨_, _, _, hh⟩)
    rw [hval _ (by rw [hs]; omega), hs] at this
    omega
  · intro α β h1 h2 h3
    by_contra hc
    have h2' := Fin.lt_def.mp h2
    have hlt : σ.symm α < σ.symm β := by
      refine lt_of_le_of_ne (not_lt.mp hc) ?_
      intro h; exact absurd (σ.symm.injective h) h2.ne
    have hva := hval (σ.symm α) (by rw [hs]; omega)
    have hvb := hval (σ.symm β) (by rw [hs]; omega)
    rw [hs] at hva hvb
    have ha1 := hB3 (σ.symm α).castSucc (by omega) (by omega)
    have := Fin.le_def.mp (hbmin (σ.symm α).castSucc ⟨a, (σ.symm β).castSucc, Fin.last m, ha1, by simpa using hlt,
      Fin.castSucc_lt_last _, by rw [Fin.lt_def]; omega, by rw [Fin.lt_def]; omega, by rw [Fin.lt_def]; omega⟩)
    omega
  · intro α β γ h0 h1 h2 h3 h5 h6
    have h1' := Fin.lt_def.mp h1
    have h2' := Fin.lt_def.mp h2
    have hh := hmk _ _ _ h5 h6 (by rw [hs, hs]; exact h1) (by rw [hs, hs]; exact h2) (by rw [hs]; omega)
    have := Fin.le_def.mp (hamax _ ⟨_, _, _, hh⟩)
    rw [hval _ (by rw [hs]; omega), hs] at this
    omega
  · exact ⟨by omega, le_rfl, a, b, c, d, hA, rfl, ⟨a', b', c', d', hA', rfl⟩, hB3, Or.inl rfl⟩

theorem Av4_symm {n : ℕ} {p : Equiv.Perm (Fin n)} (h : Av4 p) : Av4 p.symm := by
  intro a b c d h1 h2 h3 h4 h5 h6
  exact h _ _ _ _ h4 h5 h6 (by simpa using h1) (by simpa using h2) (by simpa using h3)

noncomputable def Nw (m i g q : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun W : Equiv.Perm (Fin m) => Av4 W ∧ Bw i (i+g) (i+g+q) W)).card

noncomputable def Jx (n t : ℕ) : ℕ := by
  classical
  exact ∑ s : Equiv.Perm (Fin n), if Av4 s then 0 else Hx t s

noncomputable def Dx (n t : ℕ) : ℕ := by
  classical
  exact ∑ s : Equiv.Perm (Fin n), if Av4 s then ∑ v, (if Av4 (ext (s, v)) then 0 else Hx t (ext (s, v))) else 0

theorem Jx_succ (n t : ℕ) : Jx (n+1) t = Dx n t + Jx n (t+1) := by
  classical
  unfold Jx Dx
  rw [← (extEquiv n).sum_comp, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  have e2 : ∀ v, extEquiv n (s, v) = ext (s, v) := fun _ => rfl
  simp only [e2]
  by_cases h : Av4 s
  · simp [h]
  · have : ∀ v, ¬ Av4 (ext (s, v)) := fun v h' => h ((Av4_ext s v).mp h').1
    simp [h, this, Hx]

theorem Jx_eq (n : ℕ) : ∀ t, Jx n t = ∑ r ∈ Finset.range n, Dx (n-1-r) (t+r) := by
  induction n with
  | zero =>
    intro t
    have : ∀ s : Equiv.Perm (Fin 0), Av4 s := fun s a => a.elim0
    simp [Jx, this]
  | succ n ih =>
    intro t
    rw [Jx_succ, ih, Finset.sum_range_succ', add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    rw [show n + 1 - 1 - (r+1) = n - 1 - r by omega, show t + 1 + r = t + (r+1) by ring]

theorem Dx_le (m t : ℕ) : (Dx m (t+1) : ℝ) ≤ ∑ i ∈ Finset.range (m+1), ∑ g ∈ Finset.range (m+1), ∑ q ∈ Finset.range (m+1),
    if i+g+q ≤ m then (7:ℝ)^(t+1) * (5/2)^g * Nw m i g q else 0 := by
  classical
  have h1 : ∀ (σ : Equiv.Perm (Fin m)), Av4 σ → ∀ x : Fin (m+1),
      ((if Av4 (ext (σ, x)) then 0 else Hx (t+1) (ext (σ, x)) : ℕ) : ℝ) ≤
      ∑ i ∈ Finset.range (m+1), ∑ g ∈ Finset.range (m+1), ∑ q ∈ Finset.range (m+1),
        if i+g+q = (x:ℕ) ∧ Bw i (i+g) (i+g+q) σ.symm then (7:ℝ)^(t+1) * (5/2)^g else 0 := by
    intro σ hσ x
    have hnn : (0:ℝ) ≤ ∑ i ∈ Finset.range (m+1), ∑ g ∈ Finset.range (m+1), ∑ q ∈ Finset.range (m+1),
        if i+g+q = (x:ℕ) ∧ Bw i (i+g) (i+g+q) σ.symm then (7:ℝ)^(t+1) * (5/2)^g else 0 := by positivity
    by_cases h4 : Av4 (ext (σ, x))
    · rw [if_pos h4]; exact_mod_cast hnn
    rw [if_neg h4]
    by_cases hz : Hx (t+1) (ext (σ, x)) = 0
    · rw [hz]; exact_mod_cast hnn
    have hv : ∃ v, Good (ext (ext (σ, x), v)) := by
      by_contra hc
      push Not at hc
      apply hz
      rw [Hx]
      exact Finset.sum_eq_zero (fun v _ => Hx_zero (hc v))
    obtain ⟨v, hv⟩ := hv
    obtain ⟨i, j, hij, hjx, hB, hb⟩ := start_band σ x hσ h4 v hv
    have hx := x.isLt
    have h5 := Hx_band (t+1) _ _ _ _ hb
    have e : (2:ℝ)^(j-i) * (5/4)^(j-i) = (5/2)^(j-i) := by rw [← mul_pow]; norm_num
    rw [e] at h5
    refine h5.trans ?_
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_range.mpr (show i < m+1 by omega)))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_range.mpr (show j - i < m+1 by omega)))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_range.mpr (show (x:ℕ) - j < m+1 by omega)))
    rw [show i + (j-i) = j by omega, show j + ((x:ℕ) - j) = x by omega, if_pos ⟨rfl, hB⟩]
  have h2 : (Dx m (t+1) : ℝ) ≤ ∑ σ : Equiv.Perm (Fin m), if Av4 σ then
      ∑ i ∈ Finset.range (m+1), ∑ g ∈ Finset.range (m+1), ∑ q ∈ Finset.range (m+1),
        (if i+g+q ≤ m ∧ Bw i (i+g) (i+g+q) σ.symm then (7:ℝ)^(t+1) * (5/2)^g else 0) else 0 := by
    unfold Dx
    push_cast
    apply Finset.sum_le_sum
    intro σ _
    by_cases h4 : Av4 σ
    · rw [if_pos h4, if_pos h4]
      refine (Finset.sum_le_sum (fun x _ => by simpa using h1 σ h4 x)).trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum (fun i _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum (fun g _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum (fun q _ => ?_)
      by_cases hc : i+g+q ≤ m ∧ Bw i (i+g) (i+g+q) σ.symm
      · rw [if_pos hc, Finset.sum_eq_single (⟨i+g+q, by omega⟩ : Fin (m+1))]
        · rw [if_pos ⟨rfl, hc.2⟩]
        · intro b _ hb
          rw [if_neg]
          rintro ⟨h, -⟩
          exact hb (Fin.ext h.symm)
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hc]
        apply le_of_eq
        apply Finset.sum_eq_zero
        intro b _
        rw [if_neg]
        rintro ⟨h, h'⟩
        exact hc ⟨by have := b.isLt; omega, h'⟩
    · rw [if_neg h4, if_neg h4]
  refine h2.trans (le_of_eq ?_)
  have h3 : ∀ σ : Equiv.Perm (Fin m), (if Av4 σ then
      ∑ i ∈ Finset.range (m+1), ∑ g ∈ Finset.range (m+1), ∑ q ∈ Finset.range (m+1),
        (if i+g+q ≤ m ∧ Bw i (i+g) (i+g+q) σ.symm then (7:ℝ)^(t+1) * (5/2)^g else 0) else 0) =
      ∑ i ∈ Finset.range (m+1), ∑ g ∈ Finset.range (m+1), ∑ q ∈ Finset.range (m+1),
        (if i+g+q ≤ m then (7:ℝ)^(t+1) * (5/2)^g * (if Av4 σ.symm ∧ Bw i (i+g) (i+g+q) σ.symm then 1 else 0) else 0) := by
    intro σ
    have : Av4 σ.symm ↔ Av4 σ := ⟨fun h => by simpa using Av4_symm h, Av4_symm⟩
    by_cases h4 : Av4 σ
    · simp only [h4, this, if_true, true_and, ite_and, mul_ite, mul_one, mul_zero]
    · simp [h4, this]
  rw [Finset.sum_congr rfl (fun σ _ => h3 σ), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  by_cases hc : i+g+q ≤ m
  · simp only [if_pos hc]
    rw [← Finset.mul_sum]
    congr 1
    unfold Nw
    rw [Finset.card_filter]
    push_cast
    exact Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin m))) (fun σ => if Av4 σ ∧ Bw i (i+g) (i+g+q) σ then (1:ℝ) else 0)
  · simp only [if_neg hc, Finset.sum_const_zero]

theorem R4_le (n : ℕ) : (R4 (n+1) : ℝ) ≤ ∑ r ∈ Finset.range n, ∑ i ∈ Finset.range n, ∑ g ∈ Finset.range n, ∑ q ∈ Finset.range n,
    if r+i+g+q+1 ≤ n then (7:ℝ)^(r+1) * (5/2)^g * Nw (n-1-r) i g q else 0 := by
  have h : R4 (n+1) = Jx n 1 := R4_J n
  rw [h, Jx_eq]
  push_cast
  apply Finset.sum_le_sum
  intro r hr
  rw [Finset.mem_range] at hr
  rw [add_comm 1 r]
  refine (Dx_le _ _).trans ?_
  have hsub : Finset.range (n-1-r+1) ⊆ Finset.range n := by intro a; simp; omega
  have hc : ∀ i g q : ℕ, (i+g+q ≤ n-1-r) = (r+i+g+q+1 ≤ n) := by intro i g q; apply propext; omega
  simp only [hc]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans (Finset.sum_le_sum fun g _ => ?_)
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

theorem Stat_uniq {n : ℕ} {s : Equiv.Perm (Fin n)} {X Y X' Y' : ℕ} (h : Stat s X Y) (h' : Stat s X' Y') : X = X' ∧ Y = Y' := by
  obtain ⟨a1, a2, a3, a4⟩ := h
  obtain ⟨b1, b2, b3, b4⟩ := h'
  constructor
  · rcases Nat.lt_trichotomy X X' with h | h | h
    · have := (b3 X' (by omega)).mp ((a3 X' (by omega)).mpr h); omega
    · exact h
    · have := (a3 X (by omega)).mp ((b3 X (by omega)).mpr h); omega
  · rcases Nat.lt_trichotomy Y Y' with h | h | h
    · have := (b4 Y' (by omega)).mp ((a4 Y' (by omega)).mpr h); omega
    · exact h
    · have := (a4 Y (by omega)).mp ((b4 Y (by omega)).mpr h); omega

theorem Stat_nil (s : Equiv.Perm (Fin 0)) : Stat s 0 0 := by
  refine ⟨le_rfl, le_rfl, ?_, ?_⟩
  · intro w hw
    constructor
    · rintro ⟨i, -⟩; exact i.elim0
    · omega
  · intro w hw
    constructor
    · rintro ⟨i, -⟩; exact i.elim0
    · omega

theorem Stat_exists {n : ℕ} : ∀ (s : Equiv.Perm (Fin n)), Av4 s → ∃ X Y, Stat s X Y := by
  induction n with
  | zero => intro s _; exact ⟨0, 0, Stat_nil s⟩
  | succ n ih =>
    intro s hs
    obtain ⟨⟨s', v⟩, rfl⟩ := (ext_bij n).2 s
    have h := (Av4_ext s' v).mp hs
    obtain ⟨X, Y, hS⟩ := ih s' h.1
    have hv : (v:ℕ) ≤ Y := by
      by_contra hc
      exact h.2 ((hS.2.2.2 v (by have := v.isLt; omega)).mpr (by omega))
    exact ⟨_, _, Stat_ext hS v hv⟩

noncomputable def Xs {n : ℕ} (s : Equiv.Perm (Fin n)) : ℕ := by
  classical
  exact if h : ∃ X Y, Stat s X Y then h.choose else 0
noncomputable def Ys {n : ℕ} (s : Equiv.Perm (Fin n)) : ℕ := by
  classical
  exact if h : ∃ X Y, Stat s X Y then h.choose_spec.choose else 0

theorem Xs_eq {n : ℕ} {s : Equiv.Perm (Fin n)} {X Y : ℕ} (h : Stat s X Y) : Xs s = X ∧ Ys s = Y := by
  have h' : ∃ X Y, Stat s X Y := ⟨X, Y, h⟩
  unfold Xs Ys
  rw [dif_pos h', dif_pos h']
  exact Stat_uniq h'.choose_spec.choose_spec h

noncomputable def wt {n : ℕ} (s : Equiv.Perm (Fin n)) : ℝ := 2^(Xs s) * (3/2)^(Ys s)

theorem wt_pos {n : ℕ} (s : Equiv.Perm (Fin n)) : 0 < wt s := by unfold wt; positivity

theorem sumABC {X Y : ℕ} (h : X ≤ Y) {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    ∑ i ∈ Finset.range (Y+1), (if i = 0 then A*((2:ℝ)^(X+1)*(3/2)^(Y+1)) else
      if i ≤ X then B*(2^i*(3/2)^(Y+1)) else C*(2^X*(3/2)^i)) ≤ (3*A+3*B+3*C)*(2^X*(3/2)^Y) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show X + d + 1 = (X + 1) + d by ring, Finset.sum_range_add, Finset.sum_range_succ']
  have e1 : ∀ i ∈ Finset.range X, (if i + 1 = 0 then A*((2:ℝ)^(X+1)*(3/2)^((X + 1) + d)) else
      if i + 1 ≤ X then B*(2^(i+1)*(3/2)^((X + 1) + d)) else C*(2^X*(3/2)^(i+1))) = 2^i * (B*2*(3/2)^((X + 1) + d)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [if_neg (by omega), if_pos (by omega)]; ring
  have e2 : ∀ i ∈ Finset.range d, (if X + 1 + i = 0 then A*((2:ℝ)^(X+1)*(3/2)^((X + 1) + d)) else
      if X + 1 + i ≤ X then B*(2^(X + 1 + i)*(3/2)^((X + 1) + d)) else C*(2^X*(3/2)^(X+1+i))) = (3/2)^i*(C*2^X*(3/2)^(X+1)) := by
    intro i hi
    rw [if_neg (by omega), if_neg (by omega)]; ring
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, ← Finset.sum_mul, ← Finset.sum_mul, geom_sum_eq (by norm_num), geom_sum_eq (by norm_num)]
  simp only [if_true]
  have e : (3/2:ℝ)^(X+1+d) = (3/2)^X*(3/2)^d*(3/2) := by ring
  have e' : (3/2:ℝ)^(X+d) = (3/2)^X*(3/2)^d := by ring
  rw [e, e', pow_succ, pow_succ]
  have h3 : (0:ℝ) < (3/2)^X := by positivity
  have h4 : (0:ℝ) < (3/2)^d := by positivity
  have h2 : (0:ℝ) < 2^X := by positivity
  have k1 : 0 ≤ B * ((3/2)^X*(3/2)^d) := by positivity
  have k2 : 0 ≤ C * (2^X*(3/2)^X) := by positivity
  rw [show (2:ℝ)-1 = 1 by norm_num, show (3/2:ℝ)-1 = 1/2 by norm_num, div_one]
  have k3 : 0 ≤ A * (2^X * ((3/2)^X*(3/2)^d)) := by positivity
  nlinarith [k1, k2, k3]

theorem step_core {n : ℕ} (s : Equiv.Perm (Fin n)) {X Y : ℕ} (hS : Stat s X Y) (P : Fin (n+1) → Prop)
    (c : Equiv.Perm (Fin (n+1)) → ℝ) {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h1 : ∀ v : Fin (n+1), P v → (v:ℕ) = 0 → c (ext (s, v)) ≤ A)
    (h2 : ∀ v : Fin (n+1), P v → 0 < (v:ℕ) → (v:ℕ) ≤ X → Xs (ext (s, v)) = v → c (ext (s, v)) ≤ B)
    (h3 : ∀ v : Fin (n+1), P v → X < (v:ℕ) → c (ext (s, v)) ≤ C) :
    ∑ v, (by classical exact if Av4 (ext (s, v)) ∧ P v then c (ext (s, v)) * wt (ext (s, v)) else 0) ≤
      (3*A+3*B+3*C) * wt s := by
  classical
  have hw : wt s = 2^X*(3/2)^Y := by unfold wt; rw [(Xs_eq hS).1, (Xs_eq hS).2]
  rw [hw]
  refine (sum_shift (l := 0) (A := Y) _ (fun i => (if i = 0 then A*((2:ℝ)^(X+1)*(3/2)^(Y+1)) else
      if i ≤ X then B*(2^i*(3/2)^(Y+1)) else C*(2^X*(3/2)^i))) (fun i => by positivity) ?_).trans (sumABC hS.1 hA hB hC)
  intro v
  by_cases h : Av4 (ext (s, v)) ∧ P v
  · rw [if_pos h]
    have h' := (Av4_ext s v).mp h.1
    have hv : (v:ℕ) ≤ Y := by
      by_contra hc
      exact h'.2 ((hS.2.2.2 v (by have := v.isLt; omega)).mpr (by omega))
    have hx := Xs_eq (Stat_ext hS v hv)
    rw [if_pos (by omega)]
    simp only [Nat.sub_zero]
    unfold wt
    rw [hx.2]
    by_cases hv0 : (v:ℕ) = 0
    · rw [hx.1, if_pos hv0, if_pos hv0, if_pos (by omega)]
      exact mul_le_mul_of_nonneg_right (h1 v h.2 hv0) (by positivity)
    · rw [if_neg hv0] at hx
      rw [if_neg hv0]
      by_cases hvX : (v:ℕ) ≤ X
      · rw [if_pos hvX] at hx
        rw [hx.1, if_pos hvX, if_pos hvX]
        exact mul_le_mul_of_nonneg_right (h2 v h.2 (by omega) hvX hx.1) (by positivity)
      · rw [if_neg hvX] at hx
        rw [hx.1, if_neg hvX, if_neg hvX]
        exact mul_le_mul_of_nonneg_right (h3 v h.2 (by omega)) (by positivity)
  · rw [if_neg h]
    split_ifs <;> positivity

theorem Bw_res {n i j s : ℕ} {W : Equiv.Perm (Fin n)} {v : Fin (n+1)} (h : Bw i j (s+1) (ext (W, v))) : Bw i j s W := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro a b c k1 k2 k3 k4 k5
    exact h1 a.castSucc b.castSucc c.castSucc (by simpa using k1) (by simpa using k2) (by simpa using k3)
      ((ext_lt _ _ _ _).mpr k4) ((ext_lt _ _ _ _).mpr k5)
  · intro a b k1 k2 k3
    exact (ext_lt _ _ _ _).mp (h2 a.castSucc b.castSucc (by simpa using k1) (by simpa using k2) (by simpa using k3))
  · intro a b c k0 k1 k2 k3 k4 k5
    exact h3 a.castSucc b.castSucc c.castSucc (by simpa using k0) (by simpa using k1) (by simpa using k2) (by simp; omega)
      ((ext_lt _ _ _ _).mpr k4) ((ext_lt _ _ _ _).mpr k5)

noncomputable def Ph (c : (n : ℕ) → Equiv.Perm (Fin n) → ℝ) (i j n : ℕ) : ℝ := by
  classical
  exact ∑ s : Equiv.Perm (Fin n), if Av4 s ∧ Bw i j n s then c n s * wt s else 0

theorem Ph_step (c c' : (n : ℕ) → Equiv.Perm (Fin n) → ℝ) (i j n : ℕ) (R : ℝ)
    (h : ∀ s : Equiv.Perm (Fin n), ∀ X Y, Stat s X Y → Av4 s →
      ∑ v, (by classical exact if Av4 (ext (s, v)) ∧ Bw i j (n+1) (ext (s, v)) then c' (n+1) (ext (s, v)) * wt (ext (s, v)) else 0)
        ≤ R * (c n s * wt s)) : Ph c' i j (n+1) ≤ R * Ph c i j n := by
  classical
  unfold Ph
  rw [← (extEquiv n).sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  have e2 : ∀ v, extEquiv n (s, v) = ext (s, v) := fun _ => rfl
  simp only [e2]
  by_cases hs : Av4 s ∧ Bw i j n s
  · rw [if_pos hs]
    obtain ⟨X, Y, hS⟩ := Stat_exists s hs.1
    exact h s X Y hS hs.1
  · rw [if_neg hs, mul_zero]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro v _
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hs ⟨((Av4_ext s v).mp h1).1, Bw_res h2⟩

def Lz {n : ℕ} (s : Equiv.Perm (Fin n)) : Prop := ∃ a : Fin n, (a:ℕ) + 1 = n ∧ (s a : ℕ) = 0
def L1 {n : ℕ} (s : Equiv.Perm (Fin n)) : Prop := ∃ a : Fin n, (a:ℕ) + 1 = n ∧ (s a : ℕ) ≤ Xs s
def T2 {n : ℕ} (s : Equiv.Perm (Fin n)) : Prop := ∃ a b : Fin n, (b:ℕ) + 1 = n ∧ (a:ℕ) + 2 = n ∧ s a < s b ∧ (s b : ℕ) ≤ Xs s

noncomputable def cQ (n : ℕ) (s : Equiv.Perm (Fin n)) : ℝ := by
  classical
  exact if T2 s then 7/10 else if Lz s then 37/40 else 1
noncomputable def cD (n : ℕ) (s : Equiv.Perm (Fin n)) : ℝ := by
  classical
  exact if Lz s then 1 else if L1 s then 6 else 42

theorem cQ_le (n : ℕ) (s : Equiv.Perm (Fin n)) : cQ n s ≤ 1 := by unfold cQ; split_ifs <;> norm_num
theorem cQ_ge (n : ℕ) (s : Equiv.Perm (Fin n)) : 7/10 ≤ cQ n s := by unfold cQ; split_ifs <;> norm_num
theorem cD_le (n : ℕ) (s : Equiv.Perm (Fin n)) : cD n s ≤ 42 := by unfold cD; split_ifs <;> norm_num
theorem cD_ge (n : ℕ) (s : Equiv.Perm (Fin n)) : 1 ≤ cD n s := by unfold cD; split_ifs <;> norm_num

theorem Lz_ext {n : ℕ} (s : Equiv.Perm (Fin n)) (v : Fin (n+1)) (h : (v:ℕ) = 0) : Lz (ext (s, v)) :=
  ⟨Fin.last n, by simp, by rw [ext_last]; exact h⟩

theorem L1_ext {n : ℕ} (s : Equiv.Perm (Fin n)) (v : Fin (n+1)) (h : Xs (ext (s, v)) = v) : L1 (ext (s, v)) :=
  ⟨Fin.last n, by simp, by rw [ext_last, h]⟩

theorem step_crude (c c' : (n : ℕ) → Equiv.Perm (Fin n) → ℝ) (i j n : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (hc : ∀ s, 7/10 ≤ c n s) (hc' : ∀ s, c' (n+1) s ≤ M) : Ph c' i j (n+1) ≤ 13 * M * Ph c i j n := by
  apply Ph_step
  intro s X Y hS _
  refine (step_core s hS (fun v => Bw i j (n+1) (ext (s, v))) (c' (n+1)) hM hM hM (fun v _ _ => hc' _) (fun v _ _ _ _ => hc' _) (fun v _ _ => hc' _)).trans ?_
  have := mul_le_mul_of_nonneg_right (hc s) (wt_pos s).le
  have h2 := mul_le_mul_of_nonneg_left this hM
  have := mul_nonneg hM (wt_pos s).le
  nlinarith

theorem step_Q (i j n : ℕ) (hn : (2 ≤ n ∧ n < i) ∨ i + 2 ≤ n) : Ph cQ i j (n+1) ≤ 44/5 * Ph cQ i j n := by
  apply Ph_step
  intro s X Y hS _
  have hw := wt_pos s
  by_cases h2 : T2 s
  · have e : cQ n s = 7/10 := by unfold cQ; rw [if_pos h2]
    refine (step_core s hS (fun v => Bw i j (n+1) (ext (s, v))) (cQ (n+1)) (A := 1) (B := 1) (C := 0) (by norm_num) (by norm_num) (by norm_num) (fun v _ _ => cQ_le _ _) (fun v _ _ _ _ => cQ_le _ _) ?_).trans ?_
    · intro v hB hv
      exfalso
      obtain ⟨a, b, hb, ha, hab, hbX⟩ := h2
      rw [(Xs_eq hS).1] at hbX
      have k1 : a.castSucc < b.castSucc := by rw [Fin.lt_def]; simp; omega
      have k2 := (ext_lt s v a b).mpr hab
      have k3 := (ext_lt_last s v b).mpr (by omega)
      rcases hn with hn | hn
      · exact hB.1 a.castSucc b.castSucc (Fin.last n) k1 (Fin.castSucc_lt_last _) (by simp; omega) k2 k3
      · exact hB.2.2 a.castSucc b.castSucc (Fin.last n) (by simp; omega) k1 (Fin.castSucc_lt_last _) (by simp) k2 k3
    · rw [e]; nlinarith
  · by_cases h1 : Lz s
    · have e : cQ n s = 37/40 := by unfold cQ; rw [if_neg h2, if_pos h1]
      refine (step_core s hS (fun v => Bw i j (n+1) (ext (s, v))) (cQ (n+1)) (A := 1) (B := 7/10) (C := 1) (by norm_num) (by norm_num) (by norm_num) (fun v _ _ => cQ_le _ _) ?_ (fun v _ _ => cQ_le _ _)).trans ?_
      · intro v _ hv _ hx
        obtain ⟨a, ha, ha0⟩ := h1
        have : T2 (ext (s, v)) := ⟨a.castSucc, Fin.last n, by simp, by simp; omega, (ext_lt_last _ _ _).mpr (by omega), by rw [ext_last, hx]⟩
        unfold cQ; rw [if_pos this]
      · rw [e]; nlinarith
    · have e : cQ n s = 1 := by unfold cQ; rw [if_neg h2, if_neg h1]
      refine (step_core s hS (fun v => Bw i j (n+1) (ext (s, v))) (cQ (n+1)) (A := 37/40) (B := 1) (C := 1) (by norm_num) (by norm_num) (by norm_num) ?_ (fun v _ _ _ _ => cQ_le _ _) (fun v _ _ => cQ_le _ _)).trans ?_
      · intro v _ hv
        have := Lz_ext s v hv
        unfold cQ; rw [if_pos this]; split_ifs <;> norm_num
      · rw [e]; nlinarith

theorem step_D (i j n : ℕ) (hi : i < n) (hj : n < j) : Ph cD i j (n+1) ≤ 7/2 * Ph cD i j n := by
  apply Ph_step
  intro s X Y hS _
  have hw := wt_pos s
  have hlast : ∀ a : Fin n, (a:ℕ) + 1 = n → ∀ v, Bw i j (n+1) (ext (s, v)) → (v:ℕ) ≤ s a := by
    intro a ha v hB
    exact (ext_last_lt _ _ _).mp (hB.2.1 a.castSucc (Fin.last n) (by simp; omega) (Fin.castSucc_lt_last _) (by simp; omega))
  have hA : ∀ v : Fin (n+1), (v:ℕ) = 0 → cD (n+1) (ext (s, v)) ≤ 1 := by
    intro v hv; unfold cD; rw [if_pos (Lz_ext s v hv)]
  have hB : ∀ v : Fin (n+1), Xs (ext (s, v)) = v → cD (n+1) (ext (s, v)) ≤ 6 := by
    intro v hv; unfold cD; rw [if_pos (L1_ext s v hv)]; split_ifs <;> norm_num
  by_cases h0 : Lz s
  · have e : cD n s = 1 := by unfold cD; rw [if_pos h0]
    obtain ⟨a, ha, ha0⟩ := h0
    refine (step_core s hS (fun v => Bw i j (n+1) (ext (s, v))) (cD (n+1)) (A := 1) (B := 0) (C := 0) (by norm_num) (by norm_num) (by norm_num) (fun v _ hv => hA v hv) ?_ ?_).trans ?_
    · intro v hb hv _ _; have := hlast a ha v hb; omega
    · intro v hb hv; have := hlast a ha v hb; omega
    · rw [e]; nlinarith
  · by_cases h1 : L1 s
    · have e : cD n s = 6 := by unfold cD; rw [if_neg h0, if_pos h1]
      obtain ⟨a, ha, ha0⟩ := h1
      rw [(Xs_eq hS).1] at ha0
      refine (step_core s hS (fun v => Bw i j (n+1) (ext (s, v))) (cD (n+1)) (A := 1) (B := 6) (C := 0) (by norm_num) (by norm_num) (by norm_num) (fun v _ hv => hA v hv) (fun v _ _ _ hx => hB v hx) ?_).trans ?_
      · intro v hb hv; have := hlast a ha v hb; omega
      · rw [e]; nlinarith
    · have e : cD n s = 42 := by unfold cD; rw [if_neg h0, if_neg h1]
      refine (step_core s hS (fun v => Bw i j (n+1) (ext (s, v))) (cD (n+1)) (A := 1) (B := 6) (C := 42) (by norm_num) (by norm_num) (by norm_num) (fun v _ hv => hA v hv) (fun v _ _ _ hx => hB v hx) (fun v _ _ => cD_le _ _)).trans ?_
      rw [e]; nlinarith

theorem Ph_nonneg (c : (n : ℕ) → Equiv.Perm (Fin n) → ℝ) (hc : ∀ n s, 0 ≤ c n s) (i j n : ℕ) : 0 ≤ Ph c i j n := by
  classical
  unfold Ph
  apply Finset.sum_nonneg
  intro s _
  split_ifs
  · exact mul_nonneg (hc _ _) (wt_pos s).le
  · exact le_rfl

theorem cQ_nn (n : ℕ) (s : Equiv.Perm (Fin n)) : 0 ≤ cQ n s := le_trans (by norm_num) (cQ_ge n s)
theorem cD_nn (n : ℕ) (s : Equiv.Perm (Fin n)) : 0 ≤ cD n s := le_trans (by norm_num) (cD_ge n s)

theorem seq_bd (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (q : ℕ) (h1 : ∀ n, a (n+1) ≤ 13 * a n)
    (h2 : ∀ n, 2 ≤ n → n < q → a (n+1) ≤ 44/5 * a n) : a q ≤ 169 * (44/5)^q * a 0 := by
  have key : ∀ n, n ≤ q → a n ≤ 13^(min n 2) * (44/5)^n * a 0 := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have ih := ih (by omega)
      have h0 := ha 0
      rcases Nat.lt_or_ge n 2 with h | h
      · refine (h1 n).trans ?_
        rw [show min (n+1) 2 = min n 2 + 1 by omega, pow_succ, pow_succ]
        have hp : (0:ℝ) ≤ 13^(min n 2) * (44/5)^n * a 0 := by positivity
        nlinarith
      · refine (h2 n h (by omega)).trans ?_
        rw [show min (n+1) 2 = min n 2 by omega, pow_succ]
        nlinarith
  refine (key q le_rfl).trans ?_
  have h0 := ha 0
  have : (13:ℝ)^(min q 2) ≤ 13^2 := pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : (0:ℝ) ≤ (44/5)^q * a 0 := by positivity
  nlinarith

theorem Ph_bound (i g q : ℕ) : Ph cQ i (i+g) (i+g+q) ≤ (169*169*546) * ((44/5)^i * (7/2)^g * (44/5)^q) := by
  have nn := fun n => Ph_nonneg cQ cQ_nn i (i+g) n
  have hcr : ∀ n, Ph cQ i (i+g) (n+1) ≤ 13 * Ph cQ i (i+g) n := by
    intro n
    have := step_crude cQ cQ i (i+g) n 1 (by norm_num) (cQ_ge n) (cQ_le _)
    linarith
  have a0 : Ph cQ i (i+g) 0 ≤ 1 := by
    classical
    unfold Ph
    rw [Fintype.sum_unique]
    have hw : wt (default : Equiv.Perm (Fin 0)) = 1 := by
      unfold wt; rw [(Xs_eq (Stat_nil _)).1, (Xs_eq (Stat_nil _)).2]; simp
    rw [hw]
    split_ifs
    · rw [mul_one]; exact cQ_le _ _
    · norm_num
  have a1 : Ph cQ i (i+g) i ≤ 169 * (44/5)^i := by
    have := seq_bd (Ph cQ i (i+g)) nn i hcr (fun n h1 h2 => step_Q i (i+g) n (Or.inl ⟨h1, h2⟩))
    refine this.trans ?_
    have : (0:ℝ) ≤ 169 * (44/5)^i := by positivity
    nlinarith
  have a2 : Ph cQ i (i+g) (i+g) ≤ 546 * (7/2)^g * Ph cQ i (i+g) i := by
    rcases Nat.eq_zero_or_pos g with hg | hg
    · subst hg
      have := nn i
      simp only [add_zero, pow_zero] at *
      linarith
    · have hd : ∀ g', 1 ≤ g' → g' ≤ g → Ph cD i (i+g) (i+g') ≤ 546 * (7/2)^g' * Ph cQ i (i+g) i := by
        intro g' h1
        induction g', h1 using Nat.le_induction with
        | base =>
          intro _
          have := step_crude cQ cD i (i+g) i 42 (by norm_num) (cQ_ge i) (cD_le _)
          have := nn i
          nlinarith
        | succ g' h1 ih =>
          intro h2
          have := step_D i (i+g) (i+g') (by omega) (by omega)
          have ih := ih (by omega)
          rw [← add_assoc, pow_succ]
          linarith
      refine le_trans ?_ (hd g hg le_rfl)
      classical
      unfold Ph
      apply Finset.sum_le_sum
      intro s _
      split_ifs
      · exact mul_le_mul_of_nonneg_right ((cQ_le _ _).trans (cD_ge _ _)) (wt_pos s).le
      · exact le_rfl
  have a3 : Ph cQ i (i+g) (i+g+q) ≤ 169 * (44/5)^q * Ph cQ i (i+g) (i+g) :=
    seq_bd (fun n => Ph cQ i (i+g) (i+g+n)) (fun n => nn _) q (fun n => hcr _)
      (fun n h1 h2 => step_Q i (i+g) (i+g+n) (Or.inr (by omega)))
  calc _ ≤ _ := a3
    _ ≤ 169 * (44/5)^q * (546 * (7/2)^g * (169 * (44/5)^i)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact a2.trans (mul_le_mul_of_nonneg_left a1 (by positivity))
    _ = _ := by ring

theorem Bw_ext {n i j s : ℕ} (hs : s ≤ n) (hi : i ≤ s) (hj : j ≤ s) (W : Equiv.Perm (Fin n)) (v : Fin (n+1)) :
    Bw i j s (ext (W, v)) ↔ Bw i j s W := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · intro a b c k1 k2 k3 k4 k5
      exact h1 a.castSucc b.castSucc c.castSucc (by simpa using k1) (by simpa using k2) (by simpa using k3)
        ((ext_lt _ _ _ _).mpr k4) ((ext_lt _ _ _ _).mpr k5)
    · intro a b k1 k2 k3
      exact (ext_lt _ _ _ _).mp (h2 a.castSucc b.castSucc (by simpa using k1) (by simpa using k2) (by simpa using k3))
    · intro a b c k0 k1 k2 k3 k4 k5
      exact h3 a.castSucc b.castSucc c.castSucc (by simpa using k0) (by simpa using k1) (by simpa using k2) (by simpa using k3)
        ((ext_lt _ _ _ _).mpr k4) ((ext_lt _ _ _ _).mpr k5)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · intro a b c k1 k2 k3 k4 k5
      obtain ⟨a, rfl⟩ := cast_lift a (by omega)
      obtain ⟨b, rfl⟩ := cast_lift b (by omega)
      obtain ⟨c, rfl⟩ := cast_lift c (by omega)
      exact h1 a b c (by simpa using k1) (by simpa using k2) (by simpa using k3) ((ext_lt _ _ _ _).mp k4) ((ext_lt _ _ _ _).mp k5)
    · intro a b k1 k2 k3
      obtain ⟨a, rfl⟩ := cast_lift a (by omega)
      obtain ⟨b, rfl⟩ := cast_lift b (by omega)
      exact (ext_lt _ _ _ _).mpr (h2 a b (by simpa using k1) (by simpa using k2) (by simpa using k3))
    · intro a b c k0 k1 k2 k3 k4 k5
      obtain ⟨a, rfl⟩ := cast_lift a (by omega)
      obtain ⟨b, rfl⟩ := cast_lift b (by omega)
      obtain ⟨c, rfl⟩ := cast_lift c (by omega)
      exact h3 a b c (by simpa using k0) (by simpa using k1) (by simpa using k2) (by simpa using k3) ((ext_lt _ _ _ _).mp k4) ((ext_lt _ _ _ _).mp k5)

theorem Nw_Gx (i g q k : ℕ) : ∀ n, i+g+q ≤ n →
    Nw (n+k) i g q = ∑ s : Equiv.Perm (Fin n), (by classical exact if Bw i (i+g) (i+g+q) s then Gx k s else 0) := by
  classical
  induction k with
  | zero =>
    intro n _
    unfold Nw
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro s _
    by_cases h1 : Av4 s <;> by_cases h2 : Bw i (i+g) (i+g+q) s <;> simp [Gx, h1, h2]
  | succ k ih =>
    intro n hn
    rw [show n + (k+1) = (n+1) + k by omega, ih (n+1) (by omega), ← (extEquiv n).sum_comp, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro s _
    have e2 : ∀ v, extEquiv n (s, v) = ext (s, v) := fun _ => rfl
    simp only [e2, Bw_ext hn (by omega : i ≤ i+g+q) (by omega : i+g ≤ i+g+q)]
    by_cases h2 : Bw i (i+g) (i+g+q) s <;> simp [Gx, h2]

theorem Nw_le_f4 (m i g q : ℕ) : Nw m i g q ≤ f4 m := by
  classical
  unfold Nw f4
  apply Finset.card_le_card
  intro s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact fun h => h.1

theorem Nw_bound (C : ℝ) (hC : 0 ≤ C) (k : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (h : ∀ X Y : ℕ, X ≤ Y → (Ftree k X Y : ℝ) ≤ C * (X+1) * (2^X*(3/2)^Y) * D) (i g q : ℕ) :
    (Nw (i+g+q+k) i g q : ℝ) ≤ C * (i+g+q+1) * D * ((10/7) * ((169*169*546) * ((44/5)^i * (7/2)^g * (44/5)^q))) := by
  classical
  rw [Nw_Gx i g q k _ le_rfl]
  push_cast
  have h1 : ∑ s : Equiv.Perm (Fin (i+g+q)), ((if Bw i (i+g) (i+g+q) s then Gx k s else 0 : ℕ) : ℝ) ≤
      ∑ s : Equiv.Perm (Fin (i+g+q)), C * (i+g+q+1) * D * (10/7) * (if Av4 s ∧ Bw i (i+g) (i+g+q) s then cQ _ s * wt s else 0) := by
    apply Finset.sum_le_sum
    intro s _
    by_cases h4 : Av4 s
    · by_cases hB : Bw i (i+g) (i+g+q) s
      · rw [if_pos hB, if_pos ⟨h4, hB⟩]
        obtain ⟨X, Y, hS⟩ := Stat_exists s h4
        rw [Gx_eq hS h4]
        refine (h X Y hS.1).trans ?_
        have hw : wt s = 2^X*(3/2)^Y := by unfold wt; rw [(Xs_eq hS).1, (Xs_eq hS).2]
        rw [← hw]
        have hX : (X:ℝ) ≤ i+g+q := by
          have := hS.1.trans hS.2.1
          exact_mod_cast this
        have h5 := mul_le_mul_of_nonneg_right (cQ_ge _ s) (wt_pos s).le
        have h6 : wt s ≤ (10/7) * (cQ _ s * wt s) := by linarith
        have h7 := (wt_pos s).le
        calc C * (X+1) * wt s * D ≤ C * (i+g+q+1) * ((10/7) * (cQ _ s * wt s)) * D := by gcongr
          _ = _ := by ring
      · rw [if_neg hB, if_neg (fun h => hB h.2)]; simp
    · simp [Gx_zero h4, h4]
  have h2 : ∑ s : Equiv.Perm (Fin (i+g+q)), C * (i+g+q+1) * D * (10/7) * (if Av4 s ∧ Bw i (i+g) (i+g+q) s then cQ _ s * wt s else 0)
      = C * (i+g+q+1) * D * (10/7) * Ph cQ i (i+g) (i+g+q) := by
    rw [← Finset.mul_sum]; rfl
  have h3 := Ph_bound i g q
  refine (by simpa using h1 : _ ≤ _).trans ?_
  have h2' := h2
  simp only [ite_and, mul_ite, mul_zero] at h2' ⊢
  rw [h2']
  calc _ ≤ C * (i+g+q+1) * D * (10/7) * ((169*169*546) * ((44/5)^i * (7/2)^g * (44/5)^q)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

theorem Wk_sym (k X Y : ℕ) : 2 * Wk k X Y =
    TR (1/2) (fun a t => lam a t ^ k * ((1+a)^X*(1+t)^Y) * Qw a t * (1 - (a^(X+1))⁻¹)) := by
  have e1 : Continuous (fun z : ℝ × ℝ => Ee z.1) := Ee_cont.comp continuous_fst
  have e2 : Continuous (fun z : ℝ × ℝ => Ee z.2) := Ee_cont.comp continuous_snd
  have hinv : Wk k X Y = TR (1/2) (fun a t => lam a t ^ k * ((1+a)^X*(1+t)^Y) * Qw a t * (-(a^(X+1))⁻¹)) := by
    unfold Wk
    rw [TR_inv_a]
    apply TR_congr_ae
    intro θ _ ψ
    have ha := Ee_ne_zero θ
    have ht : ((1/2 : ℝ) : ℂ) * Ee ψ ≠ 0 := mul_ne_zero (by norm_num) (Ee_ne_zero ψ)
    generalize Ee θ = a at *
    generalize ((1/2 : ℝ) : ℂ) * Ee ψ = t at *
    have hl : lam a⁻¹ t = lam a t := by unfold lam; field_simp; ring
    rw [hl, show 1 + a⁻¹ = (1+a) * a⁻¹ by field_simp; ring, mul_pow, inv_pow]
    unfold Qw
    field_simp
    ring
  have c1 : TC (1/2) (fun a t => lam a t ^ k * ((1+a)^X*(1+t)^Y) * Qw a t) :=
    TC_lam half_ne k (fun a t => ((1+a)^X*(1+t)^Y)) (by unfold TC; fun_prop)
  have c2 : TC (1/2) (fun a t => lam a t ^ k * ((1+a)^X*(1+t)^Y) * Qw a t * (-(a^(X+1))⁻¹)) := by
    unfold TC at c1 ⊢
    have : Continuous (fun z : ℝ × ℝ => (-((Ee z.1)^(X+1))⁻¹)) :=
      ((e1.pow (X+1)).inv₀ (fun z => pow_ne_zero _ (Ee_ne_zero _))).neg
    exact c1.mul this
  have := TR_add (1/2) _ _ c1 c2
  rw [two_mul]
  nth_rewrite 2 [hinv]
  unfold Wk
  rw [← this]
  congr 1
  funext a t
  ring

theorem nEe (θ : ℝ) : ‖Ee θ‖ = 1 := by unfold Ee; exact Complex.norm_exp_ofReal_mul_I θ

theorem nEe1 (x : ℝ) : ‖1 - Ee x‖ ≤ |x| := by
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := x)
  rw [norm_sub_rev]; unfold Ee; rw [mul_comm]; simpa using this

theorem nEeinv (n : ℕ) (x : ℝ) : ‖1 - ((Ee x)^n)⁻¹‖ ≤ n * |x| := by
  have e : ((Ee x)^n)⁻¹ = Ee (-(n*x)) := by
    rw [Ee_neg]; unfold Ee; rw [← Complex.exp_nat_mul]; push_cast; ring_nf
  rw [e]
  refine (nEe1 _).trans (le_of_eq ?_)
  rw [abs_neg, abs_mul, Nat.abs_cast]

theorem nQw (θ ψ : ℝ) : ‖Qw (Ee θ) (((1/2:ℝ):ℂ) * Ee ψ)‖ ≤ 2 * |θ| * (θ^2+ψ^2) := by
  have ha := Ee_ne_zero θ
  have h1 := nEe1 θ
  have h2 := nEe1 ψ
  have h3 : ‖1 - (Ee θ)⁻¹‖ ≤ |θ| := by have := nEeinv 1 θ; simpa using this
  have hs := nEe ψ
  have key : ∀ b : ℂ, ‖1 - b‖ ≤ |θ| → ‖1 - (1+b)*(((1/2:ℝ):ℂ) * Ee ψ)‖ ≤ |ψ| + |θ|/2 := by
    intro b hb
    have e : 1 - (1+b)*(((1/2:ℝ):ℂ) * Ee ψ) = (1 - Ee ψ) + (1-b) * (((1/2:ℝ):ℂ) * Ee ψ) := by
      push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, hs, Complex.norm_real]
    norm_num
    linarith
  have k1 := key _ h1
  have k2 := key _ h3
  have e : Qw (Ee θ) (((1/2:ℝ):ℂ) * Ee ψ) = (1 - Ee θ) * (1 - (1+Ee θ)*(((1/2:ℝ):ℂ) * Ee ψ)) *
      (1 - (1+(Ee θ)⁻¹)*(((1/2:ℝ):ℂ) * Ee ψ)) := by
    unfold Qw; field_simp; ring
  rw [e, norm_mul, norm_mul]
  calc _ ≤ |θ| * (|ψ| + |θ|/2) * (|ψ| + |θ|/2) := by gcongr
    _ ≤ 2 * |θ| * (θ^2+ψ^2) := by
      rw [← sq_abs θ, ← sq_abs ψ]
      have := abs_nonneg θ
      have h : (|ψ| + |θ|/2) * (|ψ| + |θ|/2) ≤ 2*(|θ|^2+|ψ|^2) := by nlinarith [sq_nonneg (|ψ| - |θ|/2), sq_nonneg |θ|]
      nlinarith [mul_le_mul_of_nonneg_left h this]

theorem nlam {θ ψ : ℝ} (h1 : |θ| ≤ Real.pi) (h2 : |ψ| ≤ Real.pi) :
    ‖lam (Ee θ) (((1/2:ℝ):ℂ) * Ee ψ)‖ ≤ 9 * Real.exp (-(4/(9*Real.pi^2)) * (θ^2+ψ^2)) := by
  have a := coslb h1
  have b := coslb h2
  have a1 := Real.neg_one_le_cos θ
  have a2 := Real.cos_le_one θ
  have b1 := Real.neg_one_le_cos ψ
  have b2 := Real.cos_le_one ψ
  have ha := Ee_ne_zero θ
  have hb := Ee_ne_zero ψ
  have e : lam (Ee θ) (((1/2:ℝ):ℂ) * Ee ψ) = (1 + (((1/2:ℝ):ℂ) * Ee ψ)) * ((Ee θ + (Ee θ)⁻¹ + 2) + 2 * (Ee ψ)⁻¹) := by
    unfold lam; push_cast; field_simp; ring
  have n1 : ‖lam (Ee θ) (((1/2:ℝ):ℂ) * Ee ψ)‖^2 =
      (5/4 + Real.cos ψ) * ((2+2*Real.cos θ)^2 + 4 + 4*(2+2*Real.cos θ)*Real.cos ψ) := by
    rw [e, Complex.sq_norm, Complex.normSq_mul, Complex.normSq_apply, Complex.normSq_apply, Ee_inv, Ee_inv, Ee_eq, Ee_eq]
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
    have h := Real.sin_sq_add_cos_sq ψ
    have hs : Real.sin ψ^2 = 1 - Real.cos ψ^2 := by linarith
    congr 1
    · ring_nf; rw [hs]; ring
    · ring_nf; rw [hs]; ring
  have hp : 0 < Real.pi := Real.pi_pos
  set u := 2 - 2*Real.cos θ with hu
  set s := 2 - 2*Real.cos ψ with hs
  have n2 : (5/4 + Real.cos ψ) * ((2+2*Real.cos θ)^2 + 4 + 4*(2+2*Real.cos θ)*Real.cos ψ) ≤
      81 * ((1 - 2*s/9) * (1-u/6)^2) := by
    have hc : Real.cos θ = 1 - u/2 := by rw [hu]; ring
    have hd : Real.cos ψ = 1 - s/2 := by rw [hs]; ring
    rw [hc, hd]
    have hu4 : u ≤ 4 := by linarith
    have hs0 : 0 ≤ s := by linarith
    have hs4 : s ≤ 4 := by linarith
    have : 0 ≤ (9/4 - s/2) * (2*(4-u)*s) := by
      apply mul_nonneg; linarith
      apply mul_nonneg; linarith
      exact hs0
    nlinarith [this]
  have e1 : 1 - 2*s/9 ≤ Real.exp (-(2*s/9)) := by linarith [Real.add_one_le_exp (-(2*s/9))]
  have e2 : 1 - u/6 ≤ Real.exp (-(u/6)) := by linarith [Real.add_one_le_exp (-(u/6))]
  have e3 : (1-u/6)^2 ≤ Real.exp (-(u/6))^2 := pow_le_pow_left₀ (by linarith) e2 2
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [n1]
  refine n2.trans ?_
  calc 81 * ((1 - 2*s/9) * (1-u/6)^2) ≤ 81 * (Real.exp (-(2*s/9)) * Real.exp (-(u/6))^2) := by
        gcongr
    _ = 81 * Real.exp (-(2*s/9) - u/3) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 2; push_cast; ring
    _ ≤ 81 * Real.exp (2 * (-(4/(9*Real.pi^2)) * (θ^2+ψ^2))) := by
        gcongr
        have : 2 * (-(4/(9*Real.pi^2)) * (θ^2+ψ^2)) = -(2/9) * (4/Real.pi^2*θ^2) - 2/9*(4/Real.pi^2*ψ^2) := by
          field_simp; ring
        rw [this]
        have : 0 ≤ 4/Real.pi^2*θ^2 := by positivity
        linarith
    _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; norm_num

theorem iv_le {f : ℝ → ℂ} {g : ℝ → ℝ} (hf : Function.Periodic f (2*Real.pi)) (hg : Integrable g)
    (h0 : ∀ x, 0 ≤ g x) (h : ∀ x, |x| ≤ Real.pi → ‖f x‖ ≤ g x) :
    ‖∫ x in (0:ℝ)..2*Real.pi, f x‖ ≤ ∫ x, g x := by
  have hp := Real.pi_pos
  have e := per_shift hf (-Real.pi)
  rw [show -Real.pi + 2*Real.pi = Real.pi by ring] at e
  rw [← e]
  refine (intervalIntegral.norm_integral_le_of_norm_le (g := g) (by linarith) ?_ hg.intervalIntegrable).trans ?_
  · exact Filter.Eventually.of_forall fun t ht => h t (abs_le.mpr ⟨ht.1.le, ht.2⟩)
  · rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_le_integral hg (Filter.Eventually.of_forall h0)

theorem TR_bound {g : ℂ → ℂ → ℂ} {K β : ℝ} (hK : 0 ≤ K) (hβ : 0 < β)
    (h : ∀ θ ψ : ℝ, |θ| ≤ Real.pi → |ψ| ≤ Real.pi →
      ‖g (Ee θ) (((1/2:ℝ):ℂ) * Ee ψ)‖ ≤ K * (θ^2*(θ^2+ψ^2) * Real.exp (-β*(θ^2+ψ^2)))) :
    ‖TR (1/2) g‖ ≤ K * (Real.pi / β^3) := by
  have m0 : ∫ x : ℝ, x^0 * Real.exp (-β*x^2) = Real.sqrt (Real.pi/β) := by
    simp only [pow_zero, one_mul]; exact integral_gaussian β
  have m2 : ∫ x : ℝ, x^2 * Real.exp (-β*x^2) = 1/(2*β) * Real.sqrt (Real.pi/β) := by
    have := gmom hβ 0
    rw [m0] at this
    rw [this]; norm_num
  have m4 : ∫ x : ℝ, x^4 * Real.exp (-β*x^2) = 3/(2*β) * (1/(2*β) * Real.sqrt (Real.pi/β)) := by
    have := gmom hβ 2
    rw [m2] at this
    rw [this]; norm_num
  have hs : Real.sqrt (Real.pi/β) * Real.sqrt (Real.pi/β) = Real.pi/β := Real.mul_self_sqrt (by have := Real.pi_pos; positivity)
  have i0 := gint hβ 0
  have i2 := gint hβ 2
  have i4 := gint hβ 4
  set S := Real.sqrt (Real.pi/β) with hS
  have inner : ∀ θ : ℝ, |θ| ≤ Real.pi → ‖∫ ψ in (0:ℝ)..2*Real.pi, g (Ee θ) (((1/2:ℝ):ℂ) * Ee ψ)‖ ≤
      (K * S) * (θ^4 * Real.exp (-β*θ^2)) + (K * (1/(2*β)*S)) * (θ^2 * Real.exp (-β*θ^2)) := by
    intro θ hθ
    have ig : Integrable (fun ψ : ℝ => (K*(θ^4*Real.exp (-β*θ^2))) * (ψ^0 * Real.exp (-β*ψ^2)) +
        (K*(θ^2*Real.exp (-β*θ^2))) * (ψ^2 * Real.exp (-β*ψ^2))) := (i0.const_mul _).add (i2.const_mul _)
    refine (iv_le (fun x => by simp only [Ee_periodic x]) ig (fun x => by positivity) ?_).trans (le_of_eq ?_)
    · intro ψ hψ
      refine (h θ ψ hθ hψ).trans (le_of_eq ?_)
      rw [mul_add (-β), Real.exp_add]; ring
    · rw [integral_add (i0.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul, m0, m2]
      ring
  unfold TR
  refine (iv_le (fun x => by simp only [Ee_periodic x]) ((i4.const_mul _).add (i2.const_mul _))
    (fun x => by simp only [Pi.add_apply]; positivity) inner).trans (le_of_eq ?_)
  simp only [Pi.add_apply]
  rw [integral_add (i4.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul, m2, m4]
  have : K * S * (3 / (2 * β) * (1 / (2 * β) * S)) + K * (1 / (2 * β) * S) * (1 / (2 * β) * S) = K * (S*S) * (1/β^2) := by
    field_simp; ring
  rw [this, hs]
  field_simp

theorem Ftree_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ k X Y : ℕ, X ≤ Y →
    (Ftree k X Y : ℝ) ≤ C * (X+1) * (2^X*(3/2)^Y) * (9^k/((k:ℝ)+1)^3) := by
  have hp := Real.pi_pos
  set b : ℝ := 4/(9*Real.pi^2) with hb
  have hb0 : 0 < b := by positivity
  refine ⟨(2*Real.exp 1) * (Real.pi/b^3) / (8*Real.pi^2), by positivity, fun k X Y hXY => ?_⟩
  have hN : (0:ℝ) < (k:ℝ)+1 := by positivity
  have B := TR_bound (g := fun a t => lam a t ^ k * ((1+a)^X*(1+t)^Y) * Qw a t * (1 - (a^(X+1))⁻¹))
    (K := 9^k*(2^X*(3/2)^Y)*(2*((X:ℝ)+1))*Real.exp 1) (β := b*((k:ℝ)+1)) (by positivity) (by positivity) (by
    intro θ ψ h1 h2
    have l1 := nlam h1 h2
    have l2 := nQw θ ψ
    have l3 := nEeinv (X+1) θ
    push_cast at l3
    have l4 : ‖1 + Ee θ‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [nEe]; norm_num
    have l5 : ‖1 + ((1/2:ℝ):ℂ) * Ee ψ‖ ≤ 3/2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, nEe, Complex.norm_real]; norm_num
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
    calc _ ≤ (9 * Real.exp (-b * (θ^2+ψ^2)))^k * (2^X * (3/2)^Y) * (2 * |θ| * (θ^2+ψ^2)) * (((X:ℝ)+1)*|θ|) := by
          gcongr
      _ = 9^k*(2^X*(3/2)^Y)*(2*((X:ℝ)+1)) * (θ^2*(θ^2+ψ^2)) * Real.exp (-b*(θ^2+ψ^2))^k := by
          rw [mul_pow, ← sq_abs θ]; ring
      _ ≤ 9^k*(2^X*(3/2)^Y)*(2*((X:ℝ)+1)) * (θ^2*(θ^2+ψ^2)) * (Real.exp 1 * Real.exp (-(b*((k:ℝ)+1))*(θ^2+ψ^2))) := by
          gcongr
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          gcongr
          have q1 : θ^2 ≤ Real.pi^2 := sq_le_sq' (abs_le.mp h1).1 (abs_le.mp h1).2
          have q2 : ψ^2 ≤ Real.pi^2 := sq_le_sq' (abs_le.mp h2).1 (abs_le.mp h2).2
          have q3 : b*(θ^2+ψ^2) ≤ b*(2*Real.pi^2) := by gcongr; linarith
          have q4 : b*(2*Real.pi^2) = 8/9 := by rw [hb]; field_simp; norm_num
          nlinarith
      _ = _ := by ring)
  rw [← Wk_sym, ← Wk_eq k X Y hXY] at B
  have e : ‖2 * ((Ftree k X Y : ℂ) * (4 * (Real.pi:ℂ)^2))‖ = (Ftree k X Y : ℝ) * (8*Real.pi^2) := by
    rw [show 2 * ((Ftree k X Y : ℂ) * (4 * (Real.pi:ℂ)^2)) = (((Ftree k X Y : ℝ) * (8*Real.pi^2) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [e] at B
  rw [← le_div_iff₀ (by positivity)] at B
  refine B.trans (le_of_eq ?_)
  field_simp

noncomputable def tterm (n : ℕ) (z : ℕ × ℕ × ℕ × ℕ) : ℝ :=
  if z.1 + z.2.1 + z.2.2.1 + z.2.2.2 + 1 ≤ n then
    (7:ℝ)^(z.1+1) * (5/2)^z.2.2.1 * Nw (n-1-z.1) z.2.1 z.2.2.1 z.2.2.2 * ((n:ℝ)+1)^3 / 9^(n+1) else 0

theorem tterm_nn (n : ℕ) (z : ℕ × ℕ × ℕ × ℕ) : 0 ≤ tterm n z := by
  unfold tterm; split_ifs <;> positivity

noncomputable def tbound (K : ℝ) (z : ℕ × ℕ × ℕ × ℕ) : ℝ :=
  K * (((z.1:ℝ)+2)^4 * (7/9)^z.1) * ((((z.2.1:ℝ)+2)^4 * (44/45)^z.2.1) *
    ((((z.2.2.1:ℝ)+2)^4 * (35/36)^z.2.2.1) * (((z.2.2.2:ℝ)+2)^4 * (44/45)^z.2.2.2)))

theorem geo4 (ρ : ℝ) (h0 : 0 ≤ ρ) (h : ρ < 1) : Summable (fun x : ℕ => ((x:ℝ)+2)^4 * ρ^x) := by
  have h1 : ∀ j : ℕ, Summable (fun x : ℕ => (x:ℝ)^j * ρ^x) := fun j =>
    summable_pow_mul_geometric_of_norm_lt_one j (by rw [Real.norm_of_nonneg h0]; exact h)
  have e : (fun x : ℕ => ((x:ℝ)+2)^4 * ρ^x) = fun x : ℕ => (x:ℝ)^4 * ρ^x + 8 * ((x:ℝ)^3 * ρ^x) + 24 * ((x:ℝ)^2 * ρ^x)
      + 32 * ((x:ℝ)^1 * ρ^x) + 16 * ((x:ℝ)^0 * ρ^x) := by
    funext x; ring
  rw [e]
  exact (((((h1 4).add ((h1 3).mul_left 8)).add ((h1 2).mul_left 24)).add ((h1 1).mul_left 32)).add ((h1 0).mul_left 16))

theorem tbound_summable (K : ℝ) : Summable (tbound K) := by
  have g1 := geo4 (7/9) (by norm_num) (by norm_num)
  have g2 := geo4 (44/45) (by norm_num) (by norm_num)
  have g3 := geo4 (35/36) (by norm_num) (by norm_num)
  have n1 : 0 ≤ fun x : ℕ => ((x:ℝ)+2)^4 * (7/9:ℝ)^x := fun x => by positivity
  have n2 : 0 ≤ fun x : ℕ => ((x:ℝ)+2)^4 * (44/45:ℝ)^x := fun x => by positivity
  have n3 : 0 ≤ fun x : ℕ => ((x:ℝ)+2)^4 * (35/36:ℝ)^x := fun x => by positivity
  have s34 := Summable.mul_of_nonneg g3 g2 n3 n2
  have s234 := Summable.mul_of_nonneg g2 s34 n2 (fun z => by positivity)
  have s1234 := Summable.mul_of_nonneg g1 s234 n1 (fun z => by positivity)
  have e : tbound K = fun z : ℕ × ℕ × ℕ × ℕ => K * ((((z.1:ℝ)+2)^4 * (7/9)^z.1) * ((((z.2.1:ℝ)+2)^4 * (44/45)^z.2.1) *
      ((((z.2.2.1:ℝ)+2)^4 * (35/36)^z.2.2.1) * (((z.2.2.2:ℝ)+2)^4 * (44/45)^z.2.2.2)))) := by
    funext z; unfold tbound; ring
  rw [e]
  exact s1234.mul_left K

theorem poly_le (r i g q : ℝ) (hr : 0 ≤ r) (hi : 0 ≤ i) (hg : 0 ≤ g) (hq : 0 ≤ q) :
    (i+g+q+1) * (r+i+g+q+2)^3 ≤ (r+2)^4 * ((i+2)^4 * ((g+2)^4 * (q+2)^4)) := by
  have h1 : r+i+g+q+2 ≤ (r+2)*((i+2)*((g+2)*(q+2))) := by nlinarith [mul_nonneg hr hi, mul_nonneg hg hq, mul_nonneg (mul_nonneg hr hi) (mul_nonneg hg hq), mul_nonneg hi hg, mul_nonneg hr hg, mul_nonneg hi hq, mul_nonneg hr hq, mul_nonneg (mul_nonneg hr hi) hg, mul_nonneg (mul_nonneg hr hi) hq, mul_nonneg (mul_nonneg hr hg) hq, mul_nonneg (mul_nonneg hi hg) hq]
  have h2 : i+g+q+1 ≤ r+i+g+q+2 := by linarith
  calc (i+g+q+1) * (r+i+g+q+2)^3 ≤ (r+i+g+q+2) * (r+i+g+q+2)^3 := by gcongr
    _ = (r+i+g+q+2)^4 := by ring
    _ ≤ ((r+2)*((i+2)*((g+2)*(q+2))))^4 := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
theorem tterm_le : ∃ K : ℝ, ∀ n z, tterm n z ≤ tbound K z := by
  obtain ⟨C, hC, hF⟩ := Ftree_bound
  refine ⟨C * (10/7) * (169*169*546) * 7, fun n z => ?_⟩
  obtain ⟨r, i, g, q⟩ := z
  unfold tterm tbound
  simp only
  split_ifs with h
  swap
  · positivity
  obtain ⟨k, hk⟩ : ∃ k, n = r+i+g+q+k+1 := ⟨n-(r+i+g+q+1), by omega⟩
  subst hk
  rw [show r+i+g+q+k+1-1-r = i+g+q+k by omega]
  have hN := Nw_bound C hC k (9^k/((k:ℝ)+1)^3) (by positivity) (fun X Y h => hF k X Y h) i g q
  have hk0 : (0:ℝ) < (k:ℝ)+1 := by positivity
  have key : ((r+i+g+q+k+1 : ℕ):ℝ)+1 ≤ ((k:ℝ)+1) * ((r:ℝ)+i+g+q+2) := by
    push_cast; nlinarith [(Nat.cast_nonneg (α := ℝ) k), (Nat.cast_nonneg (α := ℝ) r), (Nat.cast_nonneg (α := ℝ) i),
      (Nat.cast_nonneg (α := ℝ) g), (Nat.cast_nonneg (α := ℝ) q)]
  have key3 : (((r+i+g+q+k+1 : ℕ):ℝ)+1)^3 ≤ ((k:ℝ)+1)^3 * ((r:ℝ)+i+g+q+2)^3 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) key 3
  have hp := poly_le r i g q (by positivity) (by positivity) (by positivity) (by positivity)
  have e9 : (9:ℝ)^(r+i+g+q+k+1+1) = 9^(r+1)*9^i*9^g*9^q*9^k*9 := by rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_succ]; ring_nf
  rw [e9]
  have hpos : (0:ℝ) < 9^(r+1)*9^i*9^g*9^q*9^k*9 := by positivity
  rw [div_le_iff₀ hpos]
  calc (7:ℝ)^(r+1) * (5/2)^g * (Nw (i+g+q+k) i g q : ℝ) * (((r+i+g+q+k+1 : ℕ):ℝ)+1)^3
      ≤ (7:ℝ)^(r+1) * (5/2)^g * (C * (i+g+q+1) * (9^k/((k:ℝ)+1)^3) * ((10/7) * ((169*169*546) *
          ((44/5)^i * (7/2)^g * (44/5)^q)))) * (((k:ℝ)+1)^3 * ((r:ℝ)+i+g+q+2)^3) := by
        gcongr
    _ = (C * (10/7) * (169*169*546) * 7) * (((i:ℝ)+g+q+1) * ((r:ℝ)+i+g+q+2)^3) *
          (7^r * (44/5)^i * ((5/2)^g * (7/2)^g) * (44/5)^q) * 9^k := by
        field_simp
        ring
    _ ≤ (C * (10/7) * (169*169*546) * 7) * (((r:ℝ)+2)^4 * (((i:ℝ)+2)^4 * (((g:ℝ)+2)^4 * ((q:ℝ)+2)^4))) *
          (7^r * (44/5)^i * ((5/2)^g * (7/2)^g) * (44/5)^q) * 9^k * 81 := by
        have hW : (0:ℝ) ≤ (C * (10/7) * (169*169*546) * 7) := by positivity
        have hW2 : (0:ℝ) ≤ (7^r * (44/5)^i * ((5/2)^g * (7/2)^g) * (44/5)^q) * 9^k := by positivity
        have := mul_le_mul_of_nonneg_left hp hW
        have h3 := mul_le_mul_of_nonneg_right this hW2
        have h4 : (0:ℝ) ≤ (C * (10/7) * (169*169*546) * 7) * (((r:ℝ)+2)^4 * (((i:ℝ)+2)^4 * (((g:ℝ)+2)^4 * ((q:ℝ)+2)^4))) *
          (7^r * (44/5)^i * ((5/2)^g * (7/2)^g) * (44/5)^q) * 9^k := by positivity
        linarith
    _ = _ := by
        rw [show (7/9:ℝ)^r = 7^r/9^r from div_pow _ _ _, show (44/45:ℝ)^i = (44/5)^i/9^i by rw [← div_pow]; norm_num,
          show (44/45:ℝ)^q = (44/5)^q/9^q by rw [← div_pow]; norm_num,
          show (35/36:ℝ)^g = (5/2)^g*(7/2)^g/9^g by rw [← mul_pow, ← div_pow]; norm_num]
        field_simp
        ring

theorem f4_le : ∃ B : ℝ, 0 ≤ B ∧ ∀ m : ℕ, 1 ≤ m → (f4 m : ℝ) ≤ B * 9^m / (m:ℝ)^4 := by
  obtain ⟨B, hB⟩ := regev.bddAbove_range
  refine ⟨max B 0, le_max_right _ _, fun m hm => ?_⟩
  have h := hB ⟨m, rfl⟩
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hm' : (0:ℝ) < (m:ℝ)^4 := by positivity
  have h9 : (0:ℝ) < 9^m := by positivity
  rw [le_div_iff₀ hm']
  have : (f4 m : ℝ) * (m:ℝ)^4 / 9^m ≤ max B 0 := h.trans (le_max_left _ _)
  rw [div_le_iff₀ h9] at this
  linarith

theorem tterm_lim (z : ℕ × ℕ × ℕ × ℕ) : Filter.Tendsto (fun n => tterm n z) Filter.atTop (nhds 0) := by
  obtain ⟨r, i, g, q⟩ := z
  obtain ⟨B, hB0, hB⟩ := f4_le
  rw [← Filter.tendsto_add_atTop_iff_nat (r+1)]
  set c : ℝ := (7:ℝ)^(r+1) * (5/2)^g * B * ((r:ℝ)+3)^3 / 9^(r+2) with hc
  have hlim : Filter.Tendsto (fun N : ℕ => c / (N:ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Filter.Eventually.of_forall (fun N => tterm_nn _ _)) ?_ hlim
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  unfold tterm
  simp only
  split_ifs with h
  · rw [show N + (r+1) - 1 - r = N by omega]
    have hf := (Nat.cast_le.mpr (Nw_le_f4 N i g q)).trans (hB N hN)
    have e1 : ((N + (r+1) : ℕ) : ℝ) + 1 = N + r + 2 := by push_cast; ring
    have e2 : (9:ℝ)^(N + (r+1) + 1) = 9^N * 9^(r+2) := by rw [← pow_add]; ring_nf
    rw [e1, e2]
    have h3 : ((N:ℝ) + r + 2)^3 ≤ ((r:ℝ)+3)^3 * (N:ℝ)^3 := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      nlinarith
    have hN0 : (0:ℝ) < N := by linarith
    have h9 : (0:ℝ) < 9^N := by positivity
    have h9r : (0:ℝ) < 9^(r+2) := by positivity
    calc (7:ℝ)^(r+1) * (5/2)^g * (Nw N i g q : ℝ) * ((N:ℝ) + r + 2)^3 / (9^N * 9^(r+2))
        ≤ (7:ℝ)^(r+1) * (5/2)^g * (B * 9^N / (N:ℝ)^4) * (((r:ℝ)+3)^3 * (N:ℝ)^3) / (9^N * 9^(r+2)) := by
          gcongr
      _ = c / N := by
          rw [hc]
          field_simp
  · positivity

theorem R4_le_tsum (n : ℕ) (hs : Summable (tterm n)) :
    (R4 (n+1) : ℝ) * ((n:ℝ)+1)^3 / 9^(n+1) ≤ ∑' z, tterm n z := by
  have h := R4_le n
  have h9 : (0:ℝ) < 9^(n+1) := by positivity
  have hS : (∑ r ∈ Finset.range n, ∑ i ∈ Finset.range n, ∑ g ∈ Finset.range n, ∑ q ∈ Finset.range n,
      tterm n (r, i, g, q)) ≤ ∑' z, tterm n z := by
    have e : (∑ r ∈ Finset.range n, ∑ i ∈ Finset.range n, ∑ g ∈ Finset.range n, ∑ q ∈ Finset.range n,
        tterm n (r, i, g, q)) = ∑ z ∈ Finset.range n ×ˢ (Finset.range n ×ˢ (Finset.range n ×ˢ Finset.range n)), tterm n z := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_product]
    rw [e]
    exact hs.sum_le_tsum _ (fun z _ => tterm_nn n z)
  refine le_trans ?_ hS
  rw [div_le_iff₀ h9]
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans (le_of_eq ?_)
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun g _ =>
    Finset.sum_congr rfl (fun q _ => ?_))))
  unfold tterm
  simp only
  split_ifs
  · field_simp
  · simp

theorem tail_small : Filter.Tendsto (fun m : ℕ => (R4 m : ℝ) * (m:ℝ)^3 / 9^m) Filter.atTop
    (nhds 0) := by
  obtain ⟨K, hK⟩ := tterm_le
  have hsum := tbound_summable K
  have hs : ∀ n, Summable (tterm n) := fun n =>
    Summable.of_nonneg_of_le (tterm_nn n) (hK n) hsum
  have ht : Filter.Tendsto (fun n => ∑' z, tterm n z) Filter.atTop (nhds (∑' _z : ℕ × ℕ × ℕ × ℕ, (0:ℝ))) :=
    tendsto_tsum_of_dominated_convergence hsum tterm_lim
      (Filter.Eventually.of_forall (fun n z => by rw [Real.norm_of_nonneg (tterm_nn n z)]; exact hK n z))
  rw [tsum_zero] at ht
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun n => by positivity) (fun n => ?_)
  have := R4_le_tsum n (hs n)
  push_cast
  exact this

end Prove2MeSecondSmallestTerminalAvoidance.Proof_explicit_leading_term

open Prove2MeSecondSmallestTerminalAvoidance.Proof_explicit_leading_term

theorem Prove2MeSecondSmallestTerminalAvoidance.explicit_leading_term :
    Filter.Tendsto (fun n : ℕ => (avoidanceCount n 4 2 : ℝ) /
      scale (9*Real.sqrt 3/(16*Real.pi)) 9 3 n) Filter.atTop (nhds 1) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  have hc : (9*Real.sqrt 3/(16*Real.pi)) ≠ 0 := by positivity
  have h1 := regev
  have h2 := (Filter.tendsto_add_atTop_iff_nat 1).mpr tail_small
  have h3 : Filter.Tendsto (fun m : ℕ => 1 + 1/(m:ℝ)) Filter.atTop (nhds (1+0)) :=
    tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
  have h4 := ((h1.mul (h3.pow 4)).div_const 9).add h2
  have h5 := h4.div_const (9*Real.sqrt 3/(16*Real.pi))
  have e : ((81*Real.sqrt 3/(16*Real.pi)) * (1+0)^4/9 + 0)/(9*Real.sqrt 3/(16*Real.pi)) = 1 := by
    rw [div_eq_one_iff_eq hc]; ring
  rw [e] at h5
  refine h5.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have hn1 : (n:ℝ)+1 ≠ 0 := by positivity
  rw [count_split]
  unfold scale
  have hp : ((n+1 : ℕ):ℝ)^(-3:ℝ) = (((n:ℝ)+1)^3)⁻¹ := by
    rw [Real.rpow_neg (by positivity)]
    norm_cast
  rw [hp]
  push_cast
  have h9 : (9:ℝ)^n ≠ 0 := by positivity
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  have hpi := Real.pi_ne_zero
  field_simp
  ring
