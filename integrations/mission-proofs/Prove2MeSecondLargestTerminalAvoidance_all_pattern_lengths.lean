-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeSecondLargestTerminalAvoidance.Proof_all_pattern_lengths.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeSecondLargestTerminalAvoidance

open Prove2MeSecondLargestTerminalAvoidance

open scoped BigOperators

namespace Prove2MeSecondLargestTerminalAvoidance.Proof_all_pattern_lengths

noncomputable def rk {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Fin n) : ℕ :=
  (Finset.univ.filter (fun y : Fin n => y < x ∧ p y < p x)).attach.sup (fun y => rk p y.1 + 1)
termination_by x.val
decreasing_by
  have := y.2
  simp only [Finset.mem_filter] at this
  exact this.2.1

theorem rk_lt {n : ℕ} (p : Equiv.Perm (Fin n)) {y x : Fin n} (h : y < x) (h' : p y < p x) :
    rk p y < rk p x := by
  rw [rk.eq_1 p x]
  have := Finset.le_sup (f := fun y : {y // y ∈ Finset.univ.filter (fun y : Fin n => y < x ∧ p y < p x)} => rk p y.1 + 1)
    (Finset.mem_attach _ ⟨y, by simp [h, h']⟩)
  exact this

theorem rk_exists {n : ℕ} (p : Equiv.Perm (Fin n)) {x : Fin n} (h : 0 < rk p x) :
    ∃ y, y < x ∧ p y < p x ∧ rk p x = rk p y + 1 := by
  have h0 := rk.eq_1 p x
  by_cases hne : (Finset.univ.filter (fun y : Fin n => y < x ∧ p y < p x)).attach.Nonempty
  · obtain ⟨y, _, hy⟩ := Finset.exists_mem_eq_sup _ hne (fun y => rk p y.1 + 1)
    have := y.2
    simp only [Finset.mem_filter] at this
    exact ⟨y.1, this.2.1, this.2.2, by rw [h0, hy]⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne] at h0
    simp at h0
    omega

theorem rk_le_color {n : ℕ} (p : Equiv.Perm (Fin n)) (c : Fin n → ℕ)
    (hc : ∀ y x, y < x → p y < p x → c y < c x) (x : Fin n) : rk p x ≤ c x := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    rcases Nat.eq_zero_or_pos (rk p x) with h | h
    · omega
    · obtain ⟨y, h1, h2, h3⟩ := rk_exists p h
      have := ih y h1
      have := hc y x h1 h2
      omega

theorem rk_transfer {n m : ℕ} (p : Equiv.Perm (Fin n)) (q : Equiv.Perm (Fin m)) (S : Fin n → Prop)
    (φ : Fin n → Fin m) (hS : ∀ y x, S x → y < x → p y < p x → S y)
    (h1 : ∀ y x, S y → S x → y < x → p y < p x → φ y < φ x ∧ q (φ y) < q (φ x))
    (x : Fin n) (hx : S x) : rk p x ≤ rk q (φ x) := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    rcases Nat.eq_zero_or_pos (rk p x) with h | h
    · omega
    · obtain ⟨y, h2, h3, h4⟩ := rk_exists p h
      have hy := hS y x hx h2 h3
      have := ih y h2 hy
      have := rk_lt q (h1 y x hy hx h2 h3).1 (h1 y x hy hx h2 h3).2
      omega

theorem rk_anti {n : ℕ} (p : Equiv.Perm (Fin n)) {y x : Fin n} (h : y < x) (h' : rk p x ≤ rk p y) :
    p x < p y := by
  by_contra hc
  have : p y ≠ p x := fun e => h.ne (p.injective e)
  have := rk_lt p h (lt_of_le_of_ne (not_lt.mp hc) this)
  omega

theorem chain_rk {n k : ℕ} (p : Equiv.Perm (Fin n)) (pos : Fin k → Fin n) (h : StrictMono pos)
    (h' : StrictMono (fun i => p (pos i))) (i : Fin k) : i.val ≤ rk p (pos i) := by
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero => simp
  | succ i ih =>
    have := ih (by omega)
    have hl : (⟨i, by omega⟩ : Fin k) < ⟨i+1, hi⟩ := by simp [Fin.lt_def]
    have := rk_lt p (h hl) (h' hl)
    simp only at *
    omega

theorem rk_chain {n : ℕ} (p : Equiv.Perm (Fin n)) (k : ℕ) : ∀ x : Fin n, rk p x = k →
    ∃ pos : Fin (k+1) → Fin n, StrictMono pos ∧ StrictMono (fun i => p (pos i)) ∧
      pos (Fin.last k) = x := by
  induction k with
  | zero =>
    intro x _
    exact ⟨fun _ => x, fun a b h => by have := a.2; have := b.2; rw [Fin.lt_def] at h; omega,
      fun a b h => by have := a.2; have := b.2; rw [Fin.lt_def] at h; omega, rfl⟩
  | succ k ih =>
    intro x hx
    obtain ⟨y, h1, h2, h3⟩ := rk_exists p (x := x) (by omega)
    obtain ⟨pos, a, b, c⟩ := ih y (by omega)
    refine ⟨Fin.snoc pos x, ?_, ?_, by simp⟩
    · rw [Fin.strictMono_iff_lt_succ]
      intro i
      induction i using Fin.lastCases with
      | last => simp [c, h1, Fin.succ_last]
      | cast i =>
        rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact (Fin.strictMono_iff_lt_succ.mp a) i
    · rw [Fin.strictMono_iff_lt_succ]
      intro i
      induction i using Fin.lastCases with
      | last => simp [c, h2, Fin.succ_last]
      | cast i =>
        rw [Fin.succ_castSucc]
        simp only [Fin.snoc_castSucc]
        exact (Fin.strictMono_iff_lt_succ.mp b) i

noncomputable def AvS (n d : ℕ) : Finset (Equiv.Perm (Fin n)) := by
  classical exact Finset.univ.filter (fun p => ∀ x, rk p x < d)

theorem mem_AvS {n d : ℕ} (p : Equiv.Perm (Fin n)) : p ∈ AvS n d ↔ ∀ x, rk p x < d := by
  simp [AvS]

theorem rk_reach {n : ℕ} (p : Equiv.Perm (Fin n)) (k : ℕ) (x : Fin n) (h : k ≤ rk p x) :
    ∃ y, rk p y = k := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    rcases Nat.eq_or_lt_of_le h with h | h
    · exact ⟨x, h.symm⟩
    · obtain ⟨y, h2, h3, h4⟩ := rk_exists p (x := x) (by omega)
      exact ih y h2 (by omega)

theorem inc_eq (n d : ℕ) : increasingAvoidance n d = (AvS n d).card := by
  classical
  unfold increasingAvoidance AvS
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h x
    by_contra hx
    obtain ⟨y, hy⟩ := rk_reach p d x (by omega)
    obtain ⟨pos, a, b, c⟩ := rk_chain p d y hy
    exact h ⟨OrderEmbedding.ofStrictMono pos a, b⟩
  · rintro h ⟨pos, hp⟩
    have := chain_rk p pos pos.strictMono hp (Fin.last d)
    have := h (pos (Fin.last d))
    simp at *
    omega

theorem color_inj {n : ℕ} {α : Type*} (p q : Equiv.Perm (Fin n)) (c : Fin n → α)
    (hp : ∀ x y, x < y → c x = c y → p y < p x) (hq : ∀ x y, x < y → c x = c y → q y < q x)
    (h : ∀ v, c (p.symm v) = c (q.symm v)) : p = q := by
  by_contra hne
  have hex : ∃ x, p x ≠ q x := by
    by_contra hc; push Not at hc; exact hne (Equiv.ext hc)
  set r : Equiv.Perm (Fin n) := p.trans q.symm with hr
  have hrc : ∀ x, c (r x) = c x := fun x => by
    have := h (p x); simp at this; simp [hr, ← this]
  have hqr : ∀ x, q (r x) = p x := fun x => by simp [hr]
  have hmono : ∀ x y, x < y → c x = c y → r x < r y := by
    intro x y hxy hc
    have h1 := hp x y hxy hc
    rw [← hqr x, ← hqr y] at h1
    rcases lt_trichotomy (r x) (r y) with h2 | h2 | h2
    · exact h2
    · exact absurd (r.injective h2) hxy.ne
    · have := hq _ _ h2 (by rw [hrc, hrc, hc])
      exact absurd h1 this.not_gt
  have hex2 : ∃ x, r x ≠ x := by
    obtain ⟨x, hx⟩ := hex
    exact ⟨x, fun e => hx (by rw [← hqr x, e])⟩
  obtain ⟨x, hx, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Fin n)) {x | r x ≠ x} hex2
  have hfix : ∀ y, y < x → r y = y := fun y hy => by
    by_contra hc; exact hmin y hc hy
  have h1 : x < r x := by
    rcases lt_trichotomy (r x) x with h2 | h2 | h2
    · exact absurd (r.injective (hfix _ h2)) hx
    · exact absurd h2 hx
    · exact h2
  have h2 : x < r.symm x := by
    rcases lt_trichotomy (r.symm x) x with h2 | h2 | h2
    · have := hfix _ h2; simp at this; rw [← this] at h2; exact absurd h2 (lt_irrefl _)
    · rw [Equiv.symm_apply_eq] at h2; exact absurd h2.symm hx
    · exact h2
  have := hmono x (r.symm x) h2 (by have := hrc (r.symm x); simp at this; exact this)
  simp at this
  exact absurd h1 this.not_gt

theorem weight_bound {n d : ℕ} (G : (Fin n → Fin d) → ℝ) (hG : ∀ w, 0 ≤ G w)
    (S : Finset (Equiv.Perm (Fin n) × (Fin n → Fin d)))
    (hS : ∀ s ∈ S, ∀ x y, x < y → s.2 x = s.2 y → s.1 y < s.1 x) :
    ∑ s ∈ S, G s.2 ≤ (d:ℝ)^n * ∑ w : Fin n → Fin d, G w := by
  classical
  have h1 : ∑ s ∈ S, G s.2 = ∑ t ∈ S.image (fun s => (s.2, fun v => s.2 (s.1.symm v))), G t.1 := by
    rw [Finset.sum_image]
    rintro ⟨p, c⟩ hs ⟨q, c'⟩ hs' he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, h2⟩ := he
    have := color_inj p q c (hS _ hs) (hS _ hs') (fun v => congrFun h2 v)
    rw [this]
  rw [h1]
  calc _ ≤ ∑ t : (Fin n → Fin d) × (Fin n → Fin d), G t.1 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => hG _)
    _ = _ := by
        rw [Fintype.sum_prod_type]
        simp [Finset.mul_sum]

def Run {n : ℕ} (p : Equiv.Perm (Fin n)) (Y : Fin n) (r : ℕ) : Prop :=
  r ≤ Y.val ∧ ∀ a b : Fin n, Y.val ≤ a.val + r → a < b → b ≤ Y → p b < p a

def rf (n Y r k : ℕ) : ℕ := if k < Y - r then k else if k < n - r then k + r else k - (n - r) + (Y - r)
def rg (n Y r k : ℕ) : ℕ := if k < Y - r then k else if k < Y then k - (Y - r) + (n - r) else k - r

def rot (n Y r : ℕ) (h : r ≤ Y) (hY : Y < n) : Equiv.Perm (Fin n) where
  toFun k := ⟨rf n Y r k, by have := k.2; unfold rf; split_ifs <;> omega⟩
  invFun k := ⟨rg n Y r k, by have := k.2; unfold rg; split_ifs <;> omega⟩
  left_inv k := by
    have := k.2
    apply Fin.ext
    simp only [rf, rg]
    split_ifs <;> omega
  right_inv k := by
    have := k.2
    apply Fin.ext
    simp only [rf, rg]
    split_ifs <;> omega

theorem rot_v {n Y r : ℕ} (h : r ≤ Y) (hY : Y < n) (k : Fin n) :
    (rot n Y r h hY k).val = rf n Y r k := rfl
theorem rot_s {n Y r : ℕ} (h : r ≤ Y) (hY : Y < n) (k : Fin n) :
    ((rot n Y r h hY).symm k).val = rg n Y r k := rfl

theorem snoc_mono {α : Type*} [Preorder α] {k : ℕ} (f : Fin (k+1) → α) (x : α) (hf : StrictMono f)
    (hx : f (Fin.last k) < x) : StrictMono (Fin.snoc f x : Fin (k+2) → α) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  induction i using Fin.lastCases with
  | last => simpa [Fin.succ_last] using hx
  | cast i =>
    rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
    exact (Fin.strictMono_iff_lt_succ.mp hf) i

theorem allowed_key {n e : ℕ} (p : Equiv.Perm (Fin n)) (hp : Allowed p (e+2) (e+2)) {u x z : Fin n}
    (h1 : u < x) (h2 : x < z) (h3 : p u < p x) (h4 : rk p u = e) : p u < p z ∧ p z < p x := by
  obtain ⟨pos, a, b, c⟩ := rk_chain p e u h4
  have hle : ∀ i, p (pos i) ≤ p u := fun i => by rw [← c]; exact b.monotone (Fin.le_last i)
  have m1 : StrictMono (Fin.snoc pos x : Fin (e+2) → Fin n) := snoc_mono _ _ a (by rw [c]; exact h1)
  have m2 : StrictMono (fun i => p ((Fin.snoc pos x : Fin (e+2) → Fin n) i)) := by
    have := snoc_mono _ (p x) b (by simp only [c]; exact h3)
    convert this using 1
    ext i
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simp
  have m3 : StrictMono (Fin.snoc (Fin.snoc pos x : Fin (e+2) → Fin n) z : Fin (e+3) → Fin n) :=
    snoc_mono _ _ m1 (by simpa using h2)
  have key := hp (OrderEmbedding.ofStrictMono _ m3) (by simpa using m2)
  simp only [OrderEmbedding.coe_ofStrictMono, Fin.snoc_last, Finset.card_filter] at key
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at key
  simp only [Fin.snoc_castSucc, Fin.snoc_last, lt_irrefl, if_false] at key
  have nx : p z ≠ p x := fun e => h2.ne' (p.injective e)
  have nu : p z ≠ p u := fun e => (h1.trans h2).ne' (p.injective e)
  have hz : p z < p x := by
    by_contra hc
    have hxz : p x < p z := lt_of_le_of_ne (not_lt.mp hc) nx.symm
    rw [Finset.sum_congr rfl (fun i _ => if_pos (((hle i).trans_lt h3).trans hxz)), if_pos hxz] at key
    simp at key
  refine ⟨?_, hz⟩
  by_contra hc
  rw [Fin.sum_univ_castSucc, if_neg (by rw [c]; exact hc), if_neg hz.not_gt] at key
  have : ∑ i : Fin e, (if p (pos i.castSucc) < p z then 1 else 0) ≤ ∑ i : Fin e, 1 :=
    Finset.sum_le_sum (fun i _ => by split_ifs <;> simp)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
  omega

noncomputable def TS {n : ℕ} (d i : ℕ) (p : Equiv.Perm (Fin n)) : Finset (Fin n) := by
  classical exact Finset.univ.filter (fun x => rk p x = i ∧ ∃ y : Fin n, y.val = x.val + 1 ∧ rk p y + 1 = d ∧ p y < p x)

theorem mem_TS {n d i : ℕ} (p : Equiv.Perm (Fin n)) (x : Fin n) : x ∈ TS d i p ↔
    (rk p x = i ∧ ∃ y : Fin n, y.val = x.val + 1 ∧ rk p y + 1 = d ∧ p y < p x) := by simp [TS]

noncomputable def cnt {n : ℕ} (A : Finset (Fin n)) (y : Fin n) : ℕ := (A.filter (fun x => x < y)).card

noncomputable def colr {n : ℕ} (d i : ℕ) (p : Equiv.Perm (Fin n)) (A : Finset (Fin n)) (y : Fin n) : ℕ :=
  if cnt A y % 2 = 0 then rk p y else if rk p y = i then d - 1 else if rk p y = d - 1 then i else rk p y

theorem touch_cut {n d i : ℕ} (p : Equiv.Perm (Fin n)) (hp : ∀ x, rk p x < d) (t : Fin n) (ht : t ∈ TS d i p)
    (x y : Fin n) (hx : x ≤ t) (hy : t < y) (rx : rk p x = i ∨ rk p x = d - 1)
    (ry : rk p y = i ∨ rk p y = d - 1) : p y < p x := by
  obtain ⟨h1, u, hu, h2, h3⟩ := (mem_TS p t).mp ht
  have a : p t ≤ p x := by
    rcases eq_or_lt_of_le hx with h | h
    · rw [h]
    · rcases rx with r | r
      · exact (rk_anti p h (by omega)).le
      · by_contra hc
        have := rk_lt p h (not_le.mp hc)
        have := hp t
        omega
  have b : p y < p t := by
    rcases ry with r | r
    · exact rk_anti p hy (by omega)
    · have : u ≤ y := by rw [Fin.le_def]; rw [Fin.lt_def] at hy; omega
      rcases eq_or_lt_of_le this with h | h
      · rw [← h]; exact h3
      · exact (rk_anti p h (by omega)).trans h3
  exact b.trans_le a

theorem colr_anti {n d i : ℕ} (hi : i + 1 < d) (p : Equiv.Perm (Fin n)) (hp : ∀ x, rk p x < d)
    (A : Finset (Fin n)) (hA : A ⊆ TS d i p) (x y : Fin n) (hxy : x < y)
    (h : colr d i p A x = colr d i p A y) : p y < p x := by
  by_cases hr : rk p x = rk p y
  · exact rk_anti p hxy hr.ge
  · have hne : cnt A x ≠ cnt A y := by
      intro he
      unfold colr at h
      rw [he] at h
      split_ifs at h <;> omega
    have hrr : (rk p x = i ∨ rk p x = d - 1) ∧ (rk p y = i ∨ rk p y = d - 1) := by
      unfold colr at h
      split_ifs at h <;> omega
    have : ∃ t ∈ A, x ≤ t ∧ t < y := by
      by_contra hc
      push Not at hc
      apply hne
      unfold cnt
      congr 1
      ext t
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨a, b⟩; exact ⟨a, b.trans hxy⟩
      · rintro ⟨a, b⟩
        refine ⟨a, ?_⟩
        by_contra h2
        exact absurd (hc t a (not_lt.mp h2)) (not_le.mpr b)
    obtain ⟨t, h1, h2, h3⟩ := this
    exact touch_cut p hp t (hA h1) x y h2 h3 hrr.1 hrr.2

theorem colr_mem {n d i : ℕ} (hi : i + 1 < d) (p : Equiv.Perm (Fin n))
    (A : Finset (Fin n)) (hA : A ⊆ TS d i p) (x : Fin n) : x ∈ A ↔ (x ∈ TS d i p ∧
      ∀ y : Fin n, y.val = x.val + 1 → colr d i p A x = colr d i p A y) := by
  classical
  have key : ∀ x ∈ TS d i p, ∀ y : Fin n, y.val = x.val + 1 →
      (x ∈ A ↔ colr d i p A x = colr d i p A y) := by
    intro x hx y hy
    obtain ⟨h1, u, hu, h2, h3⟩ := (mem_TS p x).mp hx
    have : u = y := Fin.ext (by omega)
    subst this
    have hc : cnt A u = cnt A x + if x ∈ A then 1 else 0 := by
      unfold cnt
      have : A.filter (fun z => z < u) = A.filter (fun z => z < x) ∪ (if x ∈ A then {x} else ∅) := by
        ext z
        have : z < u ↔ z < x ∨ z = x := by rw [Fin.lt_def, Fin.lt_def, Fin.ext_iff]; omega
        simp only [Finset.mem_filter, Finset.mem_union, this]
        split_ifs with h <;> simp <;> aesop
      rw [this, Finset.card_union_of_disjoint]
      · split_ifs <;> simp
      · split_ifs <;> simp
    unfold colr
    rw [hc]
    by_cases hxA : x ∈ A <;> simp only [hxA, if_true, if_false, true_iff, false_iff] <;> split_ifs <;> omega
  constructor
  · intro h
    exact ⟨hA h, fun y hy => (key x (hA h) y hy).mp h⟩
  · rintro ⟨h, h2⟩
    obtain ⟨h1, u, hu, _⟩ := (mem_TS p x).mp h
    exact (key x h u hu).mpr (h2 u hu)

theorem touch_bound {n d i : ℕ} (hi : i + 1 < d) :
    ∑ p ∈ AvS n d, (2:ℝ)^((TS d i p).card) ≤ (d:ℝ)^n * (d:ℝ)^n := by
  classical
  have hd : 0 < d := by omega
  have hlt : ∀ p ∈ AvS n d, ∀ A y, colr d i p A y < d := by
    intro p hp A y
    have := (mem_AvS p).mp hp y
    unfold colr; split_ifs <;> omega
  let F : (Σ _ : Equiv.Perm (Fin n), Finset (Fin n)) → Equiv.Perm (Fin n) × (Fin n → Fin d) :=
    fun s => (s.1, fun y => ⟨colr d i s.1 s.2 y % d, Nat.mod_lt _ hd⟩)
  let U := (AvS n d).sigma (fun p => (TS d i p).powerset)
  have hinj : Set.InjOn F U := by
    rintro ⟨p, A⟩ hA ⟨q, B⟩ hB he
    simp only [F, Prod.mk.injEq] at he
    obtain ⟨rfl, h2⟩ := he
    simp only [U, Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_powerset] at hA hB
    have hc : ∀ y, colr d i p A y = colr d i p B y := by
      intro y
      have := congrArg Fin.val (congrFun h2 y)
      simpa [Nat.mod_eq_of_lt (hlt p hA.1 _ _)] using this
    have : A = B := by
      ext x
      rw [colr_mem hi p A hA.2, colr_mem hi p B hB.2]
      simp only [hc]
    rw [this]
  have := weight_bound (n := n) (d := d) (fun _ => 1) (by simp) (U.image F) (by
    intro s hs x y hxy h
    obtain ⟨⟨p, A⟩, hA, rfl⟩ := Finset.mem_image.mp hs
    simp only [U, Finset.mem_sigma, Finset.mem_powerset] at hA
    have h := congrArg Fin.val h
    simp only [F, Nat.mod_eq_of_lt (hlt p hA.1 _ _)] at h
    exact colr_anti hi p ((mem_AvS p).mp hA.1) A hA.2 x y hxy h)
  rw [Finset.sum_const, Finset.card_image_of_injOn hinj] at this
  simp only [U, Finset.card_sigma, Finset.card_powerset] at this
  simpa using this

noncomputable def NS (n d r : ℕ) : Finset (Equiv.Perm (Fin n) × Fin n) := by
  classical exact Finset.univ.filter (fun s => s.1 ∈ AvS n d ∧ rk s.1 s.2 + 1 = d ∧ Run s.1 s.2 r)

theorem mem_NS {n d r : ℕ} (s : Equiv.Perm (Fin n) × Fin n) : s ∈ NS n d r ↔
    s.1 ∈ AvS n d ∧ rk s.1 s.2 + 1 = d ∧ Run s.1 s.2 r := by simp [NS]


theorem run_H0 {n r : ℕ} (t : Equiv.Perm (Fin n)) (Y : Fin n) (h : Run t Y r) (a : Fin n) (h1 : Y.val - r ≤ a.val) (h2 : a < Y) : t Y < t a :=
  h.2 a Y (by omega) h2 le_rfl

theorem run_H1 {n e : ℕ} (t : Equiv.Perm (Fin n)) (Y : Fin n) (ht : ∀ x, rk t x < e + 1) (hY : rk t Y = e) (x : Fin n) (hx : Y < x) : t x < t Y :=
  rk_anti t hx (by have := ht x; omega)

theorem F4 {n e r : ℕ} (t : Equiv.Perm (Fin n)) (Y : Fin n) (ht : ∀ x, rk t x < e + 1) (hY : rk t Y = e) (h : Run t Y r) (x : Fin n)
    (hx : ¬ (Y.val - r ≤ x.val ∧ x.val < Y.val)) :
    rk t x ≤ rk ((rot n Y r h.1 Y.2).trans t) ((rot n Y r h.1 Y.2).symm x) := by
  apply rk_transfer t _ (fun x => ¬ (Y.val - r ≤ x.val ∧ x.val < Y.val)) _ _ _ x hx
  · intro y x hx hyx hv hy
    have h0 := run_H0 t Y h y hy.1 hy.2
    rcases lt_trichotomy x Y with h2 | h2 | h2
    · rw [Fin.lt_def] at h2 hyx; omega
    · rw [h2] at hv; exact absurd h0 hv.not_gt
    · exact absurd (h0.trans hv) (run_H1 t Y ht hY x h2).not_gt
  · intro y x hy hx hyx hv
    refine ⟨?_, by simpa using hv⟩
    rw [Fin.lt_def] at *
    rw [rot_s, rot_s]
    have := x.2
    have := h.1
    unfold rg
    split_ifs <;> omega

theorem F1 {n r : ℕ} (t : Equiv.Perm (Fin n)) (Y : Fin n) (h : Run t Y r) (x : Fin n) (hx : x.val < n - r) :
    rk ((rot n Y r h.1 Y.2).trans t) x ≤ rk t (rot n Y r h.1 Y.2 x) := by
  apply rk_transfer _ t (fun x => x.val < n - r) _ _ _ x hx
  · intro y x hx hyx _
    rw [Fin.lt_def] at hyx
    have hx' : x.val < n - r := hx
    show y.val < n - r
    omega
  · intro y x hy hx hyx hv
    refine ⟨?_, by simpa using hv⟩
    rw [Fin.lt_def] at *
    rw [rot_v, rot_v]
    unfold rf
    split_ifs <;> omega

theorem rot_Y {n r : ℕ} (t : Equiv.Perm (Fin n)) (Y : Fin n) (h : Run t Y r) (u : Fin n) (hu : u.val = Y.val - r) : rot n Y r h.1 Y.2 u = Y := by
  apply Fin.ext
  have := h.1
  have := Y.2
  rw [rot_v]; unfold rf; split_ifs <;> omega

theorem F2a {n e r : ℕ} (t : Equiv.Perm (Fin n)) (Y : Fin n) (ht : ∀ x, rk t x < e + 1) (hY : rk t Y = e) (h : Run t Y r) (u : Fin n) (hu : u.val = Y.val - r) :
    e ≤ rk ((rot n Y r h.1 Y.2).trans t) u := by
  have := F4 t Y ht hY h Y (by omega)
  have h2 : (rot n Y r h.1 Y.2).symm Y = u := by rw [Equiv.symm_apply_eq, rot_Y t Y h u hu]
  rw [h2] at this; omega

theorem rot_tail {n r : ℕ} (t : Equiv.Perm (Fin n)) (Y : Fin n) (h : Run t Y r) (k : Fin n) (hk : n - r ≤ k.val) :
    (rot n Y r h.1 Y.2 k).val = k.val - (n - r) + (Y.val - r) := by
  have := h.1
  have := Y.2
  rw [rot_v]; unfold rf; split_ifs <;> omega

theorem F2b {n r : ℕ} (t : Equiv.Perm (Fin n)) (Y : Fin n) (h : Run t Y r) (k u : Fin n) (hk : n - r ≤ k.val) (hu : u.val = Y.val - r) :
    ((rot n Y r h.1 Y.2).trans t) u < ((rot n Y r h.1 Y.2).trans t) k := by
  have h1 := rot_tail t Y h k hk
  have := h.1
  have := Y.2
  have := k.2
  simp only [Equiv.trans_apply]
  rw [rot_Y t Y h u hu]
  exact run_H0 t Y h _ (by omega) (by rw [Fin.lt_def]; omega)

theorem F2 {n e r : ℕ} (t : Equiv.Perm (Fin n)) (Y : Fin n) (ht : ∀ x, rk t x < e + 1) (hY : rk t Y = e) (h : Run t Y r) (k : Fin n) (hk : n - r ≤ k.val) :
    e + 1 ≤ rk ((rot n Y r h.1 Y.2).trans t) k := by
  have := h.1
  have := Y.2
  have a := F2a t Y ht hY h ⟨Y.val - r, by omega⟩ rfl
  have b := F2b t Y h k ⟨Y.val - r, by omega⟩ hk rfl
  have := rk_lt _ (by rw [Fin.lt_def]; simp only; omega) b
  omega

theorem F3 {n e r : ℕ} (t : Equiv.Perm (Fin n)) (Y : Fin n) (ht : ∀ x, rk t x < e + 1) (hY : rk t Y = e) (h : Run t Y r) :
    Allowed ((rot n Y r h.1 Y.2).trans t) (e+2) (e+2) := by
  intro pos hm
  set q := (rot n Y r h.1 Y.2).trans t with hq
  have hYr := h.1
  have hYn := Y.2
  have hch := chain_rk q (fun i : Fin (e+2) => pos i.castSucc)
    (fun a b hab => pos.strictMono (by simpa using hab)) hm
  have htail : ∀ x z : Fin n, n - r ≤ x.val → x < z → q z < q x := by
    intro x z hx hxz
    rw [Fin.lt_def] at hxz
    have h1 := rot_tail t Y h x hx
    have h2 := rot_tail t Y h z (by omega)
    have := z.2
    exact h.2 _ _ (by omega) (by rw [Fin.lt_def]; omega) (by rw [Fin.le_def]; omega)
  have hfr : ∀ x : Fin n, e + 1 ≤ rk q x → n - r ≤ x.val := by
    intro x hx
    by_contra hc
    have a1 : rk q x ≤ _ := F1 t Y h x (by omega)
    have := ht (rot n Y r h.1 Y.2 x)
    omega
  have hx1 := hfr _ (by simpa using hch (Fin.last (e+1)))
  have hxz : pos (Fin.last (e+1)).castSucc < pos (Fin.last (e+2)) := pos.strictMono (by simp [Fin.lt_def])
  have hmx : (Fin.last e).castSucc < Fin.last (e+1) := by simp [Fin.lt_def]
  have hmx' := hm hmx
  have hmxp : pos (Fin.last e).castSucc.castSucc < pos (Fin.last (e+1)).castSucc :=
    pos.strictMono (by simp [Fin.lt_def])
  have hrm := hch (Fin.last e).castSucc
  simp only [Fin.val_castSucc, Fin.val_last] at hrm
  set x := pos (Fin.last (e+1)).castSucc with hx
  set z := pos (Fin.last (e+2)) with hz
  set m := pos (Fin.last e).castSucc.castSucc with hmdef
  have h1 : q z < q x := htail x z hx1 hxz
  have h2 : q m < q z := by
    by_contra hc
    have hc2 : q z < q m := lt_of_le_of_ne (not_lt.mp hc) (fun e => (hmxp.trans hxz).ne' (q.injective e))
    have hmf : m.val < n - r := by
      by_contra hc3
      exact absurd (htail m x (by omega) hmxp) (not_lt.mpr hmx'.le)
    have r1 : rk q m ≤ _ := F1 t Y h m hmf
    have r2 := ht (rot n Y r h.1 Y.2 m)
    have bx := rot_tail t Y h x hx1
    rw [Fin.lt_def] at hxz
    have bz := rot_tail t Y h z (by omega)
    have := z.2
    have hYz : t Y < q z := run_H0 t Y h _ (by omega) (by rw [Fin.lt_def]; omega)
    rcases lt_trichotomy (rot n Y r h.1 Y.2 m) Y with h3 | h3 | h3
    · have : (rot n Y r h.1 Y.2 m).val < Y.val - r := by
        rw [Fin.lt_def, rot_v] at h3
        rw [rot_v]
        unfold rf at *
        split_ifs at * <;> omega
      have h4 := rk_lt t (y := rot n Y r h.1 Y.2 m) (x := rot n Y r h.1 Y.2 x) (by rw [Fin.lt_def]; omega) hmx'
      have := ht (rot n Y r h.1 Y.2 x)
      omega
    · have : q m = t Y := by rw [hq, Equiv.trans_apply, h3]
      rw [this] at hc2
      exact absurd hc2 hYz.not_gt
    · exact absurd (hYz.trans hc2) (run_H1 t Y ht hY _ h3).not_gt
  rw [Finset.card_filter, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, if_neg (lt_irrefl _), if_neg h1.not_gt]
  rw [Finset.sum_congr rfl (fun i _ => if_pos (lt_of_le_of_lt (hm.monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i))) h2))]
  simp

theorem F5r {n e : ℕ} (t1 t2 : Equiv.Perm (Fin n)) (Y1 Y2 : Fin n) (r1 r2 : ℕ)
    (ht1 : ∀ x, rk t1 x < e + 1) (hY1 : rk t1 Y1 = e) (h1 : Run t1 Y1 r1)
    (ht2 : ∀ x, rk t2 x < e + 1) (h2 : Run t2 Y2 r2) (hr1 : 1 ≤ r1)
    (heq : (rot n Y1 r1 h1.1 Y1.2).trans t1 = (rot n Y2 r2 h2.1 Y2.2).trans t2) : r2 ≥ r1 := by
  by_contra hc
  have := h1.1
  have := Y1.2
  have a := F2 t1 Y1 ht1 hY1 h1 ⟨n - r1, by omega⟩ le_rfl
  rw [heq] at a
  have b := F1 t2 Y2 h2 ⟨n - r1, by omega⟩ (by simp only; omega)
  have := ht2 (rot n Y2 r2 h2.1 Y2.2 ⟨n - r1, by omega⟩)
  omega

theorem F5Y {n e r : ℕ} (t1 t2 : Equiv.Perm (Fin n)) (Y1 Y2 : Fin n)
    (ht1 : ∀ x, rk t1 x < e + 1) (hY1 : rk t1 Y1 = e) (h1 : Run t1 Y1 r)
    (ht2 : ∀ x, rk t2 x < e + 1) (h2 : Run t2 Y2 r) (hr1 : 1 ≤ r)
    (heq : (rot n Y1 r h1.1 Y1.2).trans t1 = (rot n Y2 r h2.1 Y2.2).trans t2) : Y2 ≤ Y1 := by
  by_contra hc
  rw [not_le, Fin.lt_def] at hc
  have := h1.1
  have := h2.1
  have := Y1.2
  have := Y2.2
  let v : Fin n := ⟨Y1.val - r, by omega⟩
  let k : Fin n := ⟨n - r, by omega⟩
  have a := F2a t1 Y1 ht1 hY1 h1 v rfl
  have b := F2b t1 Y1 h1 k v le_rfl rfl
  rw [heq] at a b
  have c := F1 t2 Y2 h2 v (by simp only [v]; omega)
  have d1 := rot_tail t2 Y2 h2 k le_rfl
  have d2 : (rot n Y2 r h2.1 Y2.2 v).val = Y1.val - r := by
    rw [rot_v]; unfold rf; simp only [v]; split_ifs <;> omega
  have f := rk_lt t2 (y := rot n Y2 r h2.1 Y2.2 v) (x := rot n Y2 r h2.1 Y2.2 k)
    (by rw [Fin.lt_def, d1, d2]; simp only [k]; omega) b
  have := ht2 (rot n Y2 r h2.1 Y2.2 k)
  omega

theorem backward {n e : ℕ} (p : Equiv.Perm (Fin n)) (hp : Allowed p (e+2) (e+2)) (hn : ¬ ∀ x, rk p x < e + 1) :
    ∃ (t : Equiv.Perm (Fin n)) (Y : Fin n) (r : ℕ) (h : Run t Y r), 1 ≤ r ∧ (∀ x, rk t x < e + 1) ∧
      rk t Y = e ∧ (rot n Y r h.1 Y.2).trans t = p := by
  classical
  have hex : ∃ x, e + 1 ≤ rk p x := by push Not at hn; exact hn
  obtain ⟨q, hq, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Fin n)) {x | e + 1 ≤ rk p x} hex
  simp only [Set.mem_setOf_eq] at hq hmin
  have hfr : ∀ x, x < q → rk p x ≤ e := fun x hx => by
    by_contra hc; exact hmin x (by omega) hx
  obtain ⟨u0, a1, a2, a3⟩ := rk_exists p (x := q) (by omega)
  have a4 := hfr u0 a1
  let U := Finset.univ.filter (fun u : Fin n => u < q ∧ rk p u = e ∧ p u < p q)
  obtain ⟨u, hu, humax⟩ := Finset.exists_max_image U (fun u => p u) ⟨u0, by simp [U, a1, a2]; omega⟩
  simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hu humax
  obtain ⟨u1, u2, u3⟩ := hu
  have T1 : ∀ z, q ≤ z → p u < p z ∧ p z ≤ p q := by
    intro z hz
    rcases eq_or_lt_of_le hz with h | h
    · rw [← h]; exact ⟨u3, le_rfl⟩
    · have := allowed_key p hp u1 h u3 u2
      exact ⟨this.1, this.2.le⟩
  have T2 : ∀ x z, q ≤ x → x < z → p z < p x := fun x z hx hxz =>
    (allowed_key p hp (u1.trans_le hx) hxz (T1 x hx).1 u2).2
  have qn := q.2
  have u1' := u1
  rw [Fin.lt_def] at u1'
  obtain ⟨r, hr⟩ : ∃ r, r = n - q.val := ⟨_, rfl⟩
  let Y : Fin n := ⟨u.val + r, by omega⟩
  have hYv : Y.val = u.val + r := rfl
  have hrY : r ≤ Y.val := by omega
  let R := rot n Y r hrY Y.2
  have blk : ∀ x : Fin n, Y.val - r ≤ x.val → x.val < Y.val → (R.symm x).val = x.val - (Y.val - r) + (n - r) := by
    intro x h1 h2
    rw [rot_s]; unfold rg; split_ifs <;> omega
  have fr1 : ∀ x : Fin n, x.val < Y.val - r → R.symm x = x := by
    intro x h1
    apply Fin.ext
    rw [rot_s]; unfold rg; split_ifs <;> omega
  have fr2 : ∀ x : Fin n, Y.val ≤ x.val → (R.symm x).val = x.val - r := by
    intro x h1
    rw [rot_s]; unfold rg; split_ifs <;> omega
  let t : Equiv.Perm (Fin n) := R.symm.trans p
  have hrun : Run t Y r := by
    refine ⟨hrY, fun a b h1 h2 h3 => ?_⟩
    rw [Fin.lt_def] at h2
    rw [Fin.le_def] at h3
    have ba := blk a (by omega) (by omega)
    have haq : q ≤ R.symm a := by rw [Fin.le_def]; omega
    rcases Nat.lt_or_ge b.val Y.val with h | h
    · have bb := blk b (by omega) h
      exact T2 _ _ haq (by rw [Fin.lt_def]; omega)
    · have : R.symm b = u := by apply Fin.ext; rw [fr2 b h]; omega
      show p (R.symm b) < p (R.symm a)
      rw [this]
      exact (T1 _ haq).1
  let c : Fin n → ℕ := fun x => if Y.val - r ≤ x.val ∧ x.val < Y.val then e else rk p (R.symm x)
  have hcle : ∀ x, c x ≤ e := by
    intro x
    simp only [c]
    split_ifs with h
    · exact le_rfl
    · apply hfr
      rw [Fin.lt_def]
      have := x.2
      rcases Nat.lt_or_ge x.val (Y.val - r) with h2 | h2
      · rw [fr1 x h2]; omega
      · rw [fr2 x (by omega)]; omega
  have hcol : ∀ y x, y < x → t y < t x → c y < c x := by
    intro y x hyx hv
    have hv' : p (R.symm y) < p (R.symm x) := hv
    rw [Fin.lt_def] at hyx
    have hxn := x.2
    by_cases hx : Y.val - r ≤ x.val ∧ x.val < Y.val
    · have bx := blk x hx.1 hx.2
      have hxq : q ≤ R.symm x := by rw [Fin.le_def]; omega
      by_cases hy : Y.val - r ≤ y.val ∧ y.val < Y.val
      · have b_y := blk y hy.1 hy.2
        exact absurd (T2 (R.symm y) (R.symm x) (by rw [Fin.le_def]; omega) (by rw [Fin.lt_def]; omega)) hv'.not_gt
      · have hy2 : y.val < Y.val - r := by omega
        have hh := hcle y
        simp only [c, if_pos hx, if_neg hy] at hh ⊢
        rcases Nat.lt_or_ge (rk p (R.symm y)) e with h | h
        · exact h
        · exfalso
          rw [fr1 y hy2] at h hv' hh
          have hyu : y < u := by rw [Fin.lt_def]; omega
          have h3 := humax y ⟨hyu.trans u1, by omega, hv'.trans_le (T1 _ hxq).2⟩
          exact absurd (rk_anti p hyu (by omega)) (not_lt.mpr h3)
    · by_cases hy : Y.val - r ≤ y.val ∧ y.val < Y.val
      · exfalso
        have b_y := blk y hy.1 hy.2
        have b1 := fr2 x (by omega)
        have h4 := (T1 (R.symm y) (by rw [Fin.le_def]; omega)).1.trans hv'
        have h5 : u ≤ R.symm x := by rw [Fin.le_def]; omega
        rcases eq_or_lt_of_le h5 with h | h
        · rw [← h] at h4; exact absurd h4 (lt_irrefl _)
        · have := rk_lt p h h4
          have := hfr (R.symm x) (by rw [Fin.lt_def]; omega)
          omega
      · simp only [c, if_neg hx, if_neg hy]
        apply rk_lt p _ hv'
        rw [Fin.lt_def, rot_s, rot_s]; unfold rg; split_ifs <;> omega
  have hle := rk_le_color t c hcol
  have hpe : (rot n Y r hrun.1 Y.2).trans t = p := by
    ext x; simp [t, R]
  have hav : ∀ x, rk t x < e + 1 := fun x => by have := hle x; have := hcle x; omega
  refine ⟨t, Y, r, hrun, by omega, hav, ?_, hpe⟩
  have h1 := F1 t Y hrun u (by omega)
  rw [hpe, rot_Y t Y hrun u (by omega)] at h1
  have := hav Y
  omega

theorem lemA (n e : ℕ) : avoidanceCount n (e+2) (e+2) =
    (AvS n (e+1)).card + ∑ r ∈ Finset.Icc 1 n, (NS n (e+1) r).card := by
  classical
  let G : (Σ _ : ℕ, Equiv.Perm (Fin n) × Fin n) → Equiv.Perm (Fin n) := fun s =>
    if h : s.1 ≤ s.2.2.val then (rot n s.2.2 s.1 h s.2.2.2).trans s.2.1 else s.2.1
  let W := (Finset.Icc 1 n).sigma (fun r => NS n (e+1) r)
  have hW : ∀ s ∈ W, 1 ≤ s.1 ∧ (∀ x, rk s.2.1 x < e + 1) ∧ rk s.2.1 s.2.2 = e ∧ Run s.2.1 s.2.2 s.1 := by
    rintro ⟨r, t, Y⟩ hs
    simp only [W, Finset.mem_sigma, Finset.mem_Icc, mem_NS, mem_AvS] at hs
    exact ⟨hs.1.1, hs.2.1, Nat.add_right_cancel hs.2.2.1, hs.2.2.2⟩
  have hinj : Set.InjOn G W := by
    rintro ⟨r1, t1, Y1⟩ h1 ⟨r2, t2, Y2⟩ h2 heq
    obtain ⟨a1, a2, a3, a4⟩ := hW _ h1
    obtain ⟨b1, b2, b3, b4⟩ := hW _ h2
    simp only at a1 a2 a3 a4 b1 b2 b3 b4
    simp only [G, dif_pos a4.1, dif_pos b4.1] at heq
    have e1 := F5r t1 t2 Y1 Y2 r1 r2 a2 a3 a4 b2 b4 a1 heq
    have e2 := F5r t2 t1 Y2 Y1 r2 r1 b2 b3 b4 a2 a4 b1 heq.symm
    obtain rfl : r1 = r2 := le_antisymm e1 e2
    have e3 := F5Y t1 t2 Y1 Y2 a2 a3 a4 b2 b4 a1 heq
    have e4 := F5Y t2 t1 Y2 Y1 b2 b3 b4 a2 a4 b1 heq.symm
    obtain rfl : Y1 = Y2 := le_antisymm e4 e3
    have : t1 = t2 := by
      ext x
      have := congrArg (fun f => f ((rot n Y1 r1 a4.1 Y1.2).symm x)) heq
      simpa using congrArg Fin.val this
    rw [this]
  rw [← Finset.card_sigma, ← Finset.card_image_of_injOn hinj, ← Finset.card_union_of_disjoint]
  · unfold avoidanceCount
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image, mem_AvS]
    constructor
    · intro hp
      by_cases h : ∀ x, rk p x < e + 1
      · exact Or.inl h
      · obtain ⟨t, Y, r, h1, h2, h3, h4, h5⟩ := backward p hp h
        refine Or.inr ⟨⟨r, t, Y⟩, ?_, ?_⟩
        · simp only [W, Finset.mem_sigma, Finset.mem_Icc, mem_NS, mem_AvS]
          have := h1.1
          have := Y.2
          exact ⟨⟨h2, by omega⟩, h3, by omega, h1⟩
        · simp only [G, dif_pos h1.1]; exact h5
    · rintro (h | ⟨s, hs, rfl⟩)
      · intro pos hm
        have := chain_rk p (fun i : Fin (e+2) => pos i.castSucc)
          (fun a b hab => pos.strictMono (by simpa using hab)) hm (Fin.last (e+1))
        have := h (pos (Fin.last (e+1)).castSucc)
        simp at *
        omega
      · obtain ⟨a1, a2, a3, a4⟩ := hW _ hs
        simp only [G, dif_pos a4.1]
        exact F3 _ _ a2 a3 a4
  · rw [Finset.disjoint_left]
    intro p hp hp2
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp2
    obtain ⟨a1, a2, a3, a4⟩ := hW _ hs
    rw [mem_AvS] at hp
    simp only [G, dif_pos a4.1] at hp
    have := a4.1
    have := s.2.2.2
    have := F2 _ _ a2 a3 a4 ⟨n - s.1, by omega⟩ le_rfl
    have := hp ⟨n - s.1, by omega⟩
    omega

def ins {n : ℕ} (t : Equiv.Perm (Fin n)) (a b : Fin (n+1)) : Equiv.Perm (Fin (n+1)) :=
  (finSuccEquiv' a).trans ((Equiv.optionCongr t).trans (finSuccEquiv' b).symm)

theorem ins_same {n : ℕ} (t : Equiv.Perm (Fin n)) (a b : Fin (n+1)) : ins t a b a = b := by
  simp [ins]
theorem ins_above {n : ℕ} (t : Equiv.Perm (Fin n)) (a b : Fin (n+1)) (k : Fin n) :
    ins t a b (a.succAbove k) = b.succAbove (t k) := by
  simp [ins]

theorem E1 {n e r s : ℕ} (t : Equiv.Perm (Fin n)) (Y : Fin n) (he : 1 ≤ e) (ht : ∀ x, rk t x < e + 1)
    (hY : rk t Y = e) (h : Run t Y r) (hs : s ≤ r) :
    ∃ a b : Fin (n+1), a.val = Y.val - s ∧ (∀ x, rk (ins t a b) x < e + 1) ∧
      rk (ins t a b) Y.succ = e ∧ Run (ins t a b) Y.succ s ∧ ins t a b a < ins t a b Y.succ := by
  classical
  have hrY := h.1
  obtain ⟨y0, g1, g2, g3⟩ := rk_exists t (x := Y) (by omega)
  have g4 : y0.val < Y.val - r := by
    by_contra hc
    exact absurd (h.2 y0 Y (by omega) g1 le_rfl) g2.not_gt
  let U := Finset.univ.filter (fun u : Fin n => u.val < Y.val - r ∧ rk t u + 1 = e)
  obtain ⟨x0, hx0, hmin⟩ := Finset.exists_min_image U (fun u => t u) ⟨y0, by simp [U, g4]; omega⟩
  simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hx0 hmin
  obtain ⟨x1, x2⟩ := hx0
  have x3 : t x0 < t Y := (hmin y0 ⟨g4, by omega⟩).trans_lt g2
  let a0 : Fin n := ⟨Y.val - s, by have := Y.2; omega⟩
  let a : Fin (n+1) := a0.castSucc
  let b : Fin (n+1) := (t x0).castSucc
  have av : a.val = Y.val - s := rfl
  have la : ∀ k : Fin n, a.succAbove k < a ↔ k < a0 := fun k => by
    rw [Fin.succAbove_lt_iff_castSucc_lt]; exact Fin.castSucc_lt_castSucc_iff
  have ga : ∀ k : Fin n, a < a.succAbove k ↔ a0 ≤ k := fun k => by
    rw [Fin.lt_succAbove_iff_le_castSucc]; exact Fin.castSucc_le_castSucc_iff
  have lb : ∀ k : Fin n, b.succAbove k < b ↔ k < t x0 := fun k => by
    rw [Fin.succAbove_lt_iff_castSucc_lt]; exact Fin.castSucc_lt_castSucc_iff
  have gb : ∀ k : Fin n, b < b.succAbove k ↔ t x0 ≤ k := fun k => by
    rw [Fin.lt_succAbove_iff_le_castSucc]; exact Fin.castSucc_le_castSucc_iff
  have a0Y : a0 ≤ Y := by rw [Fin.le_def]; simp [a0]
  have hYs : a.succAbove Y = Y.succ := Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr a0Y)
  let c : Fin (n+1) → ℕ := Fin.insertNth (α := fun _ => ℕ) a (e-1) (rk t)
  have ca : c a = e - 1 := by simp [c]
  have cb : ∀ k, c (a.succAbove k) = rk t k := fun k => by simp [c]
  have hcol : ∀ y x, y < x → ins t a b y < ins t a b x → c y < c x := by
    intro y x hyx hv
    rcases Fin.eq_self_or_eq_succAbove a y with rfl | ⟨k, rfl⟩
    · rcases Fin.eq_self_or_eq_succAbove a x with h1 | ⟨l, rfl⟩
      · rw [h1] at hyx; exact absurd hyx (lt_irrefl _)
      · rw [ga] at hyx
        rw [ins_same, ins_above, gb] at hv
        rw [ca, cb]
        have hxl : x0 < l := by rw [Fin.lt_def]; rw [Fin.le_def] at hyx; simp only [a0] at hyx; omega
        have := rk_lt t hxl (lt_of_le_of_ne hv (fun e => hxl.ne (t.injective e)))
        omega
    · rcases Fin.eq_self_or_eq_succAbove a x with rfl | ⟨l, rfl⟩
      · rw [la] at hyx
        rw [ins_same, ins_above, lb] at hv
        rw [ca, cb]
        by_contra hc
        have hkY : k < Y := hyx.trans_le a0Y
        rcases Nat.lt_or_ge k.val (Y.val - r) with h1 | h1
        · have h2 := rk_lt t hkY (hv.trans x3)
          have h3 := hmin k ⟨h1, by omega⟩
          exact absurd h3 (not_le.mpr hv)
        · exact absurd (h.2 k Y (by omega) hkY le_rfl) (hv.trans x3).not_gt
      · rw [ins_above, ins_above] at hv
        rw [cb, cb]
        exact rk_lt t ((Fin.strictMono_succAbove a).lt_iff_lt.mp hyx) ((Fin.strictMono_succAbove b).lt_iff_lt.mp hv)
  have hle := rk_le_color _ c hcol
  have hav : ∀ x, rk (ins t a b) x < e + 1 := by
    intro x
    have h1 := hle x
    rcases Fin.eq_self_or_eq_succAbove a x with rfl | ⟨l, rfl⟩
    · rw [ca] at h1; omega
    · rw [cb] at h1; have := ht l; omega
  refine ⟨a, b, av, hav, ?_, ⟨by simp; omega, ?_⟩, ?_⟩
  · have h1 := rk_transfer t (ins t a b) (fun _ => True) a.succAbove (fun _ _ _ _ _ => trivial)
      (fun y x _ _ h1 h2 => by
        rw [ins_above, ins_above]
        exact ⟨Fin.strictMono_succAbove a h1, Fin.strictMono_succAbove b h2⟩) Y trivial
    rw [hYs] at h1
    have := hav Y.succ
    omega
  · intro y x hy hyx hx
    have hs1 : (Y.succ).val = Y.val + 1 := by simp
    have hay : a < y := by rw [Fin.lt_def, av]; omega
    rcases Fin.eq_self_or_eq_succAbove a y with h1 | ⟨k, rfl⟩
    · rw [h1] at hay; exact absurd hay (lt_irrefl _)
    · rcases Fin.eq_self_or_eq_succAbove a x with h1 | ⟨l, rfl⟩
      · rw [h1] at hyx; exact absurd (hay.trans hyx) (lt_irrefl _)
      · rw [ins_above, ins_above]
        apply Fin.strictMono_succAbove b
        rw [← hYs, (Fin.strictMono_succAbove a).le_iff_le] at hx
        rw [ga, Fin.le_def] at hay
        simp only [a0] at hay
        exact h.2 k l (by omega) ((Fin.strictMono_succAbove a).lt_iff_lt.mp hyx) hx
  · rw [← hYs, ins_same, ins_above, gb]; exact x3.le

theorem lemE (n e R : ℕ) (he : 1 ≤ e) (S : Finset ℕ) (hS : ∀ r ∈ S, 2 * R ≤ r) :
    ∑ r ∈ S, (NS n (e+1) r).card ≤ 2 * (NS (n+1) (e+1) R).card := by
  classical
  let W := S.sigma (fun r => NS n (e+1) r)
  have hW : ∀ s ∈ W, 2 * R ≤ s.1 ∧ (∀ x, rk s.2.1 x < e + 1) ∧ rk s.2.1 s.2.2 = e ∧ Run s.2.1 s.2.2 s.1 := by
    rintro ⟨r, t, Y⟩ hs
    simp only [W, Finset.mem_sigma, mem_NS, mem_AvS] at hs
    exact ⟨hS _ hs.1, hs.2.1, Nat.add_right_cancel hs.2.2.1, hs.2.2.2⟩
  have hex : ∀ s : (Σ _ : ℕ, Equiv.Perm (Fin n) × Fin n), ∃ q : Equiv.Perm (Fin (n+1)), s ∈ W →
      ∃ a b : Fin (n+1), a.val = s.2.2.val - s.1/2 ∧ q = ins s.2.1 a b ∧ (∀ x, rk q x < e + 1) ∧
      rk q s.2.2.succ = e ∧ Run q s.2.2.succ (s.1/2) ∧ q a < q s.2.2.succ := by
    intro s
    by_cases hs : s ∈ W
    · obtain ⟨h1, h2, h3, h4⟩ := hW s hs
      obtain ⟨a, b, h5, h6⟩ := E1 s.2.1 s.2.2 he h2 h3 h4 (s := s.1/2) (by omega)
      exact ⟨ins s.2.1 a b, fun _ => ⟨a, b, h5, rfl, h6⟩⟩
    · exact ⟨1, fun h => absurd h hs⟩
  choose q hq using hex
  rw [← Finset.card_sigma, mul_comm, ← Finset.card_range 2, ← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun s => ((q s, s.2.2.succ), s.1 % 2))
  · intro s hs
    obtain ⟨a, b, h1, h2, h3, h4, h5, h6⟩ := hq s hs
    have := (hW s hs).1
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, mem_NS, mem_AvS, Finset.mem_range]
    refine ⟨⟨h3, by omega, ⟨by have := h5.1; omega, fun a b g1 g2 g3 => h5.2 a b (by omega) g2 g3⟩⟩, by omega⟩
  · rintro ⟨r1, t1, Y1⟩ h1 ⟨r2, t2, Y2⟩ h2 heq
    simp only [Prod.mk.injEq, Fin.succ_inj] at heq
    obtain ⟨⟨hqq, rfl⟩, hpar⟩ := heq
    obtain ⟨a, b, a1, a2, a3, a4, a5, a6⟩ := hq _ h1
    obtain ⟨a', b', b1, b2, b3, b4, b5, b6⟩ := hq _ h2
    rw [← hqq] at b2 b3 b4 b5 b6
    simp only at a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6
    have k1 := a5.1
    have k2 := b5.1
    have hs1 : (Y1.succ).val = Y1.val + 1 := by simp
    have w1 := (hW _ h1).2.2.2.1
    have w2 := (hW _ h2).2.2.2.1
    simp only at w1 w2
    have hs : r1 / 2 = r2 / 2 := by
      rcases lt_trichotomy (r1/2) (r2/2) with h | h | h
      · exact absurd (b5.2 a Y1.succ (by omega) (by rw [Fin.lt_def]; omega) le_rfl) a6.not_gt
      · exact h
      · exact absurd (a5.2 a' Y1.succ (by omega) (by rw [Fin.lt_def]; omega) le_rfl) b6.not_gt
    obtain rfl : r1 = r2 := by omega
    obtain rfl : a = a' := Fin.ext (by omega)
    have hb : b = b' := by
      have := congrArg (fun f => f a) (a2.symm.trans b2)
      simpa [ins_same] using this
    subst hb
    have : t1 = t2 := by
      apply Equiv.ext
      intro k
      have := congrArg (fun f => f (a.succAbove k)) (a2.symm.trans b2)
      simp only [ins_above] at this
      exact Fin.succAbove_right_injective this
    rw [this]

theorem lemG (n e : ℕ) : (NS (n+1) (e+1) 1).card ≤ (n+1) * (AvS n (e+1)).card := by
  classical
  have key : ∀ s : Equiv.Perm (Fin (n+1)) × Fin (n+1), ∃ c : Fin (n+1) × Equiv.Perm (Fin n),
      s ∈ NS (n+1) (e+1) 1 → ∃ h : Run s.1 s.2 1, c.2 ∈ AvS n (e+1) ∧
      ((rot (n+1) s.2 1 h.1 s.2.2).trans s.1) (Fin.last n) = c.1 ∧
      ∀ k : Fin n, ((rot (n+1) s.2 1 h.1 s.2.2).trans s.1) k.castSucc = c.1.succAbove (c.2 k) := by
    rintro ⟨t, Y⟩
    by_cases hs : (t, Y) ∈ NS (n+1) (e+1) 1
    swap
    · exact ⟨(0, 1), fun h => absurd h hs⟩
    · rw [mem_NS, mem_AvS] at hs
      obtain ⟨h1, h2, h3⟩ := hs
      simp only at h1 h2 h3
      set p := (rot (n+1) Y 1 h3.1 Y.2).trans t with hp
      have h4 : ∀ k : Fin n, ∃ z, (p (Fin.last n)).succAbove z = p k.castSucc := fun k =>
        Fin.exists_succAbove_eq (fun e => (Fin.castSucc_lt_last k).ne (p.injective e))
      choose g hg using h4
      have ginj : Function.Injective g := by
        intro a b hab
        have := hg a
        rw [hab, hg b] at this
        exact (Fin.castSucc_injective n (p.injective this)).symm
      let σ : Equiv.Perm (Fin n) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp ginj)
      have hσ : ∀ k, σ k = g k := fun k => rfl
      refine ⟨(p (Fin.last n), σ), fun _ => ⟨h3, ?_, rfl, fun k => by rw [hσ, hg]⟩⟩
      rw [mem_AvS]
      intro x
      have a1 := rk_transfer σ p (fun _ => True) Fin.castSucc (fun _ _ _ _ _ => trivial)
        (fun y x _ _ h1 h2 => by
          rw [← hg, ← hg]
          exact ⟨Fin.castSucc_lt_castSucc_iff.mpr h1, Fin.strictMono_succAbove _ h2⟩) x trivial
      have a2 : rk p x.castSucc ≤ _ := F1 t Y h3 x.castSucc (by simp)
      show rk σ x < e + 1
      have := h1 (rot (n+1) Y 1 h3.1 Y.2 x.castSucc)
      omega
  choose c hc using key
  have : (n+1) * (AvS n (e+1)).card = ((Finset.univ : Finset (Fin (n+1))) ×ˢ (AvS n (e+1))).card := by
    rw [Finset.card_product]; simp
  rw [this]
  apply Finset.card_le_card_of_injOn c
  · intro s hs
    obtain ⟨h, h1, _⟩ := hc s hs
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe]
    exact ⟨Finset.mem_univ _, h1⟩
  · rintro ⟨t1, Y1⟩ h1 ⟨t2, Y2⟩ h2 heq
    obtain ⟨a1, a2, a3, a4⟩ := hc _ h1
    obtain ⟨b1, b2, b3, b4⟩ := hc _ h2
    rw [← heq] at b3 b4
    rw [Finset.mem_coe, mem_NS, mem_AvS] at h1 h2
    obtain ⟨g1, g2, g3⟩ := h1
    obtain ⟨i1, i2, i3⟩ := h2
    simp only at g1 g2 i1 i2
    have he : (rot (n+1) Y1 1 a1.1 Y1.2).trans t1 = (rot (n+1) Y2 1 b1.1 Y2.2).trans t2 := by
      apply Equiv.ext
      intro x
      induction x using Fin.lastCases with
      | last => exact a3.trans b3.symm
      | cast k => exact (a4 k).trans (b4 k).symm
    have e3 := F5Y t1 t2 Y1 Y2 g1 (by omega) a1 i1 b1 le_rfl he
    have e4 := F5Y t2 t1 Y2 Y1 i1 (by omega) b1 g1 a1 le_rfl he.symm
    obtain rfl : Y1 = Y2 := le_antisymm e4 e3
    have : t1 = t2 := by
      ext x
      have := congrArg (fun f => f ((rot (n+1) Y1 1 a1.1 Y1.2).symm x)) he
      simpa using congrArg Fin.val this
    rw [this]

def LL {d : ℕ} (T : Fin d) : ∀ n, (Fin n → Fin d) → ℕ
  | 0, _ => 0
  | n+1, w => if w 0 = T then LL T n (Fin.tail w) + 1 else 0
def FF {d : ℕ} (T : Fin d) (r : ℕ) : ∀ n, (Fin n → Fin d) → ℕ
  | 0, _ => 0
  | n+1, w => FF T r n (Fin.tail w) + if r + 1 ≤ LL T (n+1) w then 1 else 0

noncomputable def ph (d r l : ℕ) : ℝ := ∑ m ∈ Finset.range (min l r), (1/(d:ℝ))^(r - m)

theorem ph_nonneg (d r l : ℕ) : 0 ≤ ph d r l := Finset.sum_nonneg (fun _ _ => by positivity)

theorem ph_step (d r l : ℕ) (hd : 2 ≤ d) :
    (if r + 1 ≤ l + 1 then (1:ℝ) else 0) + ph d r (l+1) = d * ((1/(d:ℝ))^(r+1) + ph d r l) := by
  have h0 : (d:ℝ) ≠ 0 := by positivity
  have key : ∀ k ≤ r, (d:ℝ) * ((1/(d:ℝ))^(r+1) + ∑ m ∈ Finset.range k, (1/(d:ℝ))^(r - m)) =
      ∑ m ∈ Finset.range k, (1/(d:ℝ))^(r - m) + (1/(d:ℝ))^(r - k) := by
    intro k hk
    induction k with
    | zero => simp [pow_succ]; field_simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← add_assoc, mul_add, ih (by omega)]
      have : r - k = (r - (k+1)) + 1 := by omega
      rw [this, pow_succ]; field_simp
  unfold ph
  rcases Nat.lt_or_ge l r with h | h
  · rw [if_neg (by omega), min_eq_left (by omega), min_eq_left (by omega), key l h.le, Finset.sum_range_succ]; ring
  · rw [if_pos (by omega), min_eq_right (by omega), min_eq_right (by omega), key r le_rfl]; simp; ring

theorem ph_le (d r l : ℕ) (hd : 2 ≤ d) : ph d r l ≤ 1 := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have h3 := ph_nonneg d r l
  have h4 : (0:ℝ) < (1/(d:ℝ))^(r+1) := by positivity
  by_contra hc
  push Not at hc
  have h6 : ∀ k, ph d r k ≤ ph d r r := fun k => by
    unfold ph
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => by positivity)
  have h7 := ph_step d r r hd
  have h8 := h6 (r+1)
  have h9 := h6 l
  rw [if_pos le_rfl] at h7
  nlinarith

theorem sum_cons {α : Type*} [Fintype α] (n : ℕ) (f : (Fin (n+1) → α) → ℝ) :
    ∑ w, f w = ∑ v : Fin n → α, ∑ a : α, f (Fin.cons a v) := by
  rw [← (Fin.consEquiv (fun _ => α)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

theorem mgf {d : ℕ} (hd : 2 ≤ d) (T : Fin d) (r : ℕ) (s : ℝ) (hs : |s| ≤ 1/2) (n : ℕ) :
    ∑ w : Fin n → Fin d, Real.exp (s * (FF T r n w - n * (1/(d:ℝ))^(r+1) + ph d r (LL T n w))) ≤
      (d:ℝ)^n * Real.exp (4 * n * s^2) := by
  induction n with
  | zero => simp [FF, LL, ph]
  | succ n ih =>
    rw [sum_cons]
    set P := (1/(d:ℝ))^(r+1) with hP
    have hP0 : 0 < P := by positivity
    have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
    have hP1 : P ≤ 1 := pow_le_one₀ (by positivity) (by rw [div_le_one (by positivity)]; linarith)
    have hstep : ∀ v : Fin n → Fin d, ∑ a : Fin d, Real.exp (s * (FF T r (n+1) (Fin.cons a v) - ((n+1:ℕ):ℝ) * P
        + ph d r (LL T (n+1) (Fin.cons a v)))) ≤
        Real.exp (s * (FF T r n v - n * P + ph d r (LL T n v))) * (d * Real.exp (4 * s^2)) := by
      intro v
      set l := LL T n v with hl
      let xi : Fin d → ℝ := fun a => (if r + 1 ≤ LL T (n+1) (Fin.cons a v : Fin (n+1) → Fin d) then (1:ℝ) else 0) - P
        + ph d r (LL T (n+1) (Fin.cons a v : Fin (n+1) → Fin d)) - ph d r l
      have hxi : ∀ a, xi a = if a = T then (if r + 1 ≤ l + 1 then (1:ℝ) else 0) + ph d r (l+1) - P - ph d r l
          else - P - ph d r l := by
        intro a
        simp only [xi, LL, Fin.cons_zero, Fin.tail_cons]
        by_cases ha : a = T
        · simp [ha, ← hl]; ring
        · simp [ha, ph]
      have hsum : ∑ a, xi a = 0 := by
        have : ∀ a, xi a = (if a = T then (if r + 1 ≤ l + 1 then (1:ℝ) else 0) + ph d r (l+1) else 0) + (- P - ph d r l) := by
          intro a; rw [hxi]; split_ifs <;> ring
        rw [Finset.sum_congr rfl (fun a _ => this a), Finset.sum_add_distrib, Finset.sum_ite_eq' , if_pos (Finset.mem_univ _),
          ph_step d r l hd]
        simp; ring
      have hb : ∀ a, |xi a| ≤ 2 := by
        intro a
        have h1 := ph_nonneg d r l
        have h2 := ph_le d r l hd
        have h3 := ph_nonneg d r (l+1)
        have h4 := ph_le d r (l+1) hd
        rw [hxi, abs_le]
        split_ifs <;> constructor <;> linarith
      have he : ∀ a, Real.exp (s * xi a) ≤ 1 + s * xi a + 4 * s^2 := by
        intro a
        have h1 : |s * xi a| ≤ 1 := by
          rw [abs_mul]; nlinarith [hb a, abs_nonneg s, abs_nonneg (xi a)]
        have h2 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le h1)).2
        have h3 : (xi a)^2 ≤ 4 := by rw [← sq_abs]; nlinarith [hb a, abs_nonneg (xi a)]
        nlinarith [sq_nonneg s]
      calc _ = ∑ a : Fin d, Real.exp (s * (FF T r n v - n * P + ph d r l)) * Real.exp (s * xi a) := by
            apply Finset.sum_congr rfl
            intro a _
            rw [← Real.exp_add]
            congr 1
            simp only [xi, FF, Fin.tail_cons]
            push_cast
            ring
        _ = Real.exp (s * (FF T r n v - n * P + ph d r l)) * ∑ a : Fin d, Real.exp (s * xi a) := by
            rw [Finset.mul_sum]
        _ ≤ _ := by
            apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
            calc _ ≤ ∑ a : Fin d, (1 + s * xi a + 4 * s^2) := Finset.sum_le_sum (fun a _ => he a)
              _ = d * (4 * s^2 + 1) := by
                rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum]; simp; ring
              _ ≤ _ := by
                apply mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)
    calc _ ≤ ∑ v : Fin n → Fin d, Real.exp (s * (FF T r n v - n * P + ph d r (LL T n v))) * (d * Real.exp (4 * s^2)) :=
          Finset.sum_le_sum (fun v _ => hstep v)
      _ ≤ ((d:ℝ)^n * Real.exp (4 * n * s^2)) * (d * Real.exp (4 * s^2)) := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right ih (by positivity)
      _ = _ := by
          have : 4 * ((n+1:ℕ):ℝ) * s^2 = 4 * n * s^2 + 4 * s^2 := by push_cast; ring
          rw [this, Real.exp_add]; ring

theorem LL_iff {d : ℕ} (T : Fin d) (n r : ℕ) (w : Fin n → Fin d) :
    r ≤ LL T n w ↔ (r ≤ n ∧ ∀ k : Fin n, k.val < r → w k = T) := by
  induction n generalizing r with
  | zero => simp [LL]
  | succ n ih =>
    unfold LL
    rcases r with _ | r
    · simp
    split_ifs with h
    · rw [Nat.succ_le_succ_iff, ih, Nat.succ_le_succ_iff, Fin.forall_fin_succ]
      simp [h, Fin.tail]
    · simp only [Nat.le_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false, false_iff, not_and, not_forall]
      intro _
      exact ⟨0, by simp, h⟩

theorem FF_eq {d : ℕ} (T : Fin d) (n r : ℕ) (w : Fin n → Fin d) :
    FF T r n w = (Finset.univ.filter (fun j : Fin n => j.val + r < n ∧
      ∀ k : Fin n, j ≤ k → k.val ≤ j.val + r → w k = T)).card := by
  induction n with
  | zero => simp [FF]
  | succ n ih =>
    rw [Finset.card_filter, Fin.sum_univ_succ, FF, ih, Finset.card_filter, add_comm]
    congr 1
    · congr 1
      rw [LL_iff]
      simp [Nat.lt_succ_iff]
    · apply Finset.sum_congr rfl
      intro j _
      congr 1
      rw [Fin.forall_fin_succ]
      apply propext
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by rw [Fin.val_succ]; omega, fun h => absurd h (by rw [Fin.le_def]; simp),
          fun k a b => h2 k (Fin.succ_le_succ_iff.mp a) (by rw [Fin.val_succ, Fin.val_succ] at b; omega)⟩
      · rintro ⟨h1, _, h2⟩
        exact ⟨by rw [Fin.val_succ] at h1; omega, fun k a b => h2 k (Fin.succ_le_succ_iff.mpr a)
          (by rw [Fin.val_succ, Fin.val_succ]; omega)⟩

noncomputable def wd {n : ℕ} (e : ℕ) (p : Equiv.Perm (Fin n)) (x : Fin n) : Fin (e+1) :=
  ⟨rk p x % (e+1), Nat.mod_lt _ (by omega)⟩

theorem wd_last {n e : ℕ} (p : Equiv.Perm (Fin n)) (hp : ∀ x, rk p x < e + 1) (x : Fin n) :
    wd e p x = Fin.last e ↔ rk p x = e := by
  rw [Fin.ext_iff]
  simp only [wd, Nat.mod_eq_of_lt (hp x), Fin.val_last]

theorem NS_card (n e r : ℕ) : (NS n (e+1) r).card = ∑ p ∈ AvS n (e+1),
    Nat.card {Y : Fin n // rk p Y = e ∧ Run p Y r} := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := AvS n (e+1))
    (fun s hs => ((mem_NS s).mp hs).1)]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine Eq.trans ?_ (Finset.card_image_of_injective (Finset.univ.filter (fun Y => rk p Y = e ∧ Run p Y r))
    (Prod.mk_right_injective p))
  apply congrArg Finset.card
  ext ⟨q, Y⟩
  simp only [Finset.mem_filter, mem_NS, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨_, h2, h3⟩, rfl⟩
    exact ⟨Y, ⟨by omega, h3⟩, rfl, rfl⟩
  · rintro ⟨Y', ⟨h1, h2⟩, rfl, rfl⟩
    exact ⟨⟨hp, by omega, h2⟩, rfl⟩

theorem link_lower (n e r : ℕ) : ∑ p ∈ AvS n (e+1), FF (Fin.last e) r n (wd e p) ≤ (NS n (e+1) r).card := by
  classical
  rw [NS_card]
  apply Finset.sum_le_sum
  intro p hp
  rw [mem_AvS] at hp
  rw [FF_eq, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  apply Nat.card_le_card_of_injective (fun j => ⟨⟨j.1.val + r, j.2.1⟩, by
    have h := j.2.2
    have h' : ∀ k : Fin n, j.1.val ≤ k.val → k.val ≤ j.1.val + r → rk p k = e := fun k a b =>
      (wd_last p hp k).mp (h k a b)
    refine ⟨h' _ (by simp) le_rfl, by simp, fun a b h1 h2 h3 => ?_⟩
    rw [Fin.le_def] at h3
    have h2' := h2
    rw [Fin.lt_def] at h2'
    simp only at h1 h3
    apply rk_anti p h2
    rw [h' a (by omega) (by omega), h' b (by omega) (by omega)]⟩)
  intro a b hab
  simp only [Subtype.mk.injEq, Fin.mk.injEq] at hab
  exact Subtype.ext (Fin.ext (by omega))

theorem link_upper (n e r : ℕ) : (NS n (e+1) r).card ≤ ∑ p ∈ AvS n (e+1), FF (Fin.last e) r n (wd e p) +
    r * ∑ i ∈ Finset.range e, ∑ p ∈ AvS n (e+1), (TS (e+1) i p).card := by
  classical
  rw [NS_card, Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  rw [mem_AvS] at hp
  rw [FF_eq, Nat.card_eq_fintype_card, Fintype.card_subtype]
  set A := Finset.univ.filter (fun j : Fin n => j.val + r < n ∧
      ∀ k : Fin n, j ≤ k → k.val ≤ j.val + r → wd e p k = Fin.last e) with hA
  have hsub : Finset.univ.filter (fun Y : Fin n => rk p Y = e ∧ Run p Y r) ⊆
      A.biUnion (fun j => Finset.univ.filter (fun Y : Fin n => Y.val = j.val + r)) ∪
      (Finset.range e).biUnion (fun i => (TS (e+1) i p).biUnion (fun a => (Finset.Icc 1 r).biUnion
        (fun k => Finset.univ.filter (fun Y : Fin n => Y.val = a.val + k)))) := by
    intro Y hY
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hY
    obtain ⟨h1, h2, h3⟩ := hY
    have hYn := Y.2
    by_cases hpure : ∀ k : Fin n, Y.val ≤ k.val + r → k ≤ Y → rk p k = e
    · apply Finset.mem_union_left
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, hA]
      refine ⟨⟨Y.val - r, by omega⟩, ⟨by simp only; omega, fun k a b => ?_⟩, by simp only; omega⟩
      rw [Fin.le_def] at a
      simp only at a b
      exact (wd_last p hp k).mpr (hpure k (by omega) (by rw [Fin.le_def]; omega))
    · apply Finset.mem_union_right
      push Not at hpure
      let V := Finset.univ.filter (fun k : Fin n => Y.val ≤ k.val + r ∧ k ≤ Y ∧ rk p k ≠ e)
      obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image V id (by
        obtain ⟨k, hk⟩ := hpure; exact ⟨k, by simp [V]; exact hk⟩)
      simp only [V, Finset.mem_filter, Finset.mem_univ, true_and, id] at ha hmax
      obtain ⟨a1, a2, a3⟩ := ha
      have a4 : a < Y := lt_of_le_of_ne a2 (fun h => a3 (h ▸ h1))
      rw [Fin.lt_def] at a4
      have a5 := hp a
      let u : Fin n := ⟨a.val + 1, by omega⟩
      have hau : a < u := by rw [Fin.lt_def]; simp [u]
      have huY : u ≤ Y := by rw [Fin.le_def]; simp only [u]; omega
      have hu : rk p u = e := by
        by_contra hc
        exact absurd (hmax u ⟨by simp only [u]; omega, huY, hc⟩) (not_le.mpr hau)
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range, mem_TS, Finset.mem_Icc]
      exact ⟨rk p a, by omega, a, ⟨rfl, u, rfl, by omega, h3 a u a1 hau huY⟩, Y.val - a.val, by omega, by omega⟩
  have hone : ∀ m : ℕ, (Finset.univ.filter (fun Y : Fin n => Y.val = m)).card ≤ 1 := by
    intro m
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact Fin.ext (by omega)
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  apply Nat.add_le_add
  · refine Finset.card_biUnion_le.trans ?_
    calc _ ≤ ∑ _j ∈ A, 1 := Finset.sum_le_sum (fun j _ => hone _)
      _ = _ := by simp
  · refine Finset.card_biUnion_le.trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    refine Finset.card_biUnion_le.trans ?_
    calc _ ≤ ∑ _a ∈ TS (e+1) i p, r := Finset.sum_le_sum (fun a _ => by
            refine Finset.card_biUnion_le.trans ?_
            calc _ ≤ ∑ _k ∈ Finset.Icc 1 r, 1 := Finset.sum_le_sum (fun k _ => hone _)
              _ = r := by simp)
      _ = _ := by simp [mul_comm]

theorem factM (d q : ℕ) (hq : 1 ≤ q) : d^(d*q) * (q.factorial)^d ≤ (d*q).factorial * q^d * d^d := by
  induction q, hq using Nat.le_induction with
  | base => simp; exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
  | succ q hq ih =>
    have h := Nat.factorial_mul_pow_le_factorial (m := d*q) (n := d)
    have h2 : (d*q)^d ≤ (d*q+1)^d := Nat.pow_le_pow_left (by omega) _
    calc d^(d*(q+1)) * ((q+1).factorial)^d = (d^(d*q) * (q.factorial)^d) * (d^d * (q+1)^d) := by
          rw [Nat.factorial_succ, Nat.mul_succ, pow_add, mul_pow]; ring
      _ ≤ ((d*q).factorial * q^d * d^d) * (d^d * (q+1)^d) := Nat.mul_le_mul_right _ ih
      _ = ((d*q).factorial * (d*q)^d) * ((q+1)^d * d^d) := by rw [mul_pow]; ring
      _ ≤ (d*(q+1)).factorial * ((q+1)^d * d^d) := by
          apply Nat.mul_le_mul_right
          rw [Nat.mul_succ]
          exact (Nat.mul_le_mul_left _ h2).trans h
      _ = _ := by ring

theorem min_match {N : ℕ} {K : Type*} (c1 c2 : Fin N → K) (h : ∃ t : Equiv.Perm (Fin N), ∀ x, c2 (t x) = c1 x) :
    ∃ t : Equiv.Perm (Fin N), (∀ x, c2 (t x) = c1 x) ∧ ∀ x y, x < y → c1 x = c1 y → t y < t x := by
  classical
  obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image (Finset.univ.filter (fun t : Equiv.Perm (Fin N) => ∀ x, c2 (t x) = c1 x))
    (fun t => ∑ x, x.val * (t x).val) (by obtain ⟨t, ht⟩ := h; exact ⟨t, by simp [ht]⟩)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht hmin
  refine ⟨t, ht, fun x y hxy hc => ?_⟩
  by_contra hcon
  have hlt : t x < t y := lt_of_le_of_ne (not_lt.mp hcon) (fun e => hxy.ne (t.injective e))
  have h1 := hmin ((Equiv.swap x y).trans t) (fun z => by
    simp only [Equiv.trans_apply, ht]
    rcases eq_or_ne z x with rfl | h1
    · rw [Equiv.swap_apply_left, hc]
    · rcases eq_or_ne z y with rfl | h2
      · rw [Equiv.swap_apply_right, hc]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2])
  have hy : y ∈ Finset.univ.erase x := by simp [hxy.ne']
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), ← Finset.add_sum_erase _ _ hy,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ x), ← Finset.add_sum_erase _ _ hy] at h1
  have h2 : ∑ z ∈ (Finset.univ.erase x).erase y, z.val * (((Equiv.swap x y).trans t) z).val =
      ∑ z ∈ (Finset.univ.erase x).erase y, z.val * (t z).val := by
    apply Finset.sum_congr rfl
    intro z hz
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hz
    rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hz.2 hz.1]
  rw [h2] at h1
  simp only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at h1
  rw [Fin.lt_def] at hxy hlt
  nlinarith

theorem count_words (d q B : ℕ) (s : Fin d → ℕ) (hs : ∀ i, s i < d) :
    ∃ W : Finset (Fin (d*B*q) → Fin d × Fin B),
      (∀ c ∈ W, (∃ α : Fin (d*B*q) ≃ (Fin d × Fin B) × Fin q, ∀ x, c x = (α x).1) ∧
        ∀ x y, x < y → (c x).2.val + s (c x).1 ≤ (c y).2.val + s (c y).1) ∧
      ((d*q).factorial)^(B-d) ≤ W.card * (q.factorial)^(d*(B-d)) := by
  classical
  let g : (Fin d × Fin B) × Fin q → Fin (B+d) := fun a => ⟨a.1.2.val + s a.1.1, by
    have := a.1.2.2; have := hs a.1.1; omega⟩
  have hcard : Fintype.card ((Fin d × Fin B) × Fin q) = d*B*q := by simp
  let e0 : Fin (d*B*q) ≃ (Fin d × Fin B) × Fin q := (Fintype.equivFinOfCardEq hcard).symm
  let ee := (Tuple.sort (g ∘ e0)).trans e0
  have hmono : Monotone (g ∘ ee) := Tuple.monotone_sort (g ∘ e0)
  let G := Finset.univ.filter (fun π : Equiv.Perm ((Fin d × Fin B) × Fin q) => g ∘ π = g)
  let F : Equiv.Perm ((Fin d × Fin B) × Fin q) → (Fin (d*B*q) → Fin d × Fin B) := fun π x => (π (ee x)).1
  refine ⟨G.image F, ?_, ?_⟩
  · intro c hc
    obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.mp hc
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    refine ⟨⟨ee.trans π, fun x => rfl⟩, fun x y hxy => ?_⟩
    have h1 := hmono hxy.le
    have h2 := congrFun hπ (ee x)
    have h3 := congrFun hπ (ee y)
    simp only [Function.comp_apply] at h1 h2 h3
    rw [← h2, ← h3, Fin.le_def] at h1
    exact h1
  · have hQ : 0 < q.factorial := Nat.factorial_pos q
    have h1 : G.card ≤ (q.factorial)^(d*B) * (G.image F).card := by
      apply Finset.card_le_mul_card_image
      intro c hc
      obtain ⟨π0, hπ0, rfl⟩ := Finset.mem_image.mp hc
      have h2 : Fintype.card {h : Equiv.Perm ((Fin d × Fin B) × Fin q) // Prod.fst ∘ h = Prod.fst} = (q.factorial)^(d*B) := by
        rw [DomMulAct.stabilizer_card]
        have : ∀ k : Fin d × Fin B, Fintype.card {a : (Fin d × Fin B) × Fin q // a.1 = k} = q := by
          intro k
          exact (Fintype.card_congr ⟨fun a => a.1.2, fun i => ⟨(k, i), rfl⟩,
            fun a => by obtain ⟨⟨a1, a2⟩, rfl⟩ := a; rfl, fun i => rfl⟩).trans (Fintype.card_fin q)
        rw [Finset.prod_congr rfl (fun k _ => by rw [this k])]
        simp
      rw [← h2, ← Fintype.card_coe]
      apply Fintype.card_le_of_injective (fun π => (⟨π0.symm.trans π.1, by
        have h3 := (Finset.mem_filter.mp π.2).2
        funext z
        have h4 := congrFun h3 (ee.symm (π0.symm z))
        simpa [F] using h4⟩ : {h : Equiv.Perm ((Fin d × Fin B) × Fin q) // Prod.fst ∘ h = Prod.fst}))
      intro a b hab
      simp only [Subtype.mk.injEq] at hab
      apply Subtype.ext
      apply Equiv.ext
      intro z
      have := congrArg (fun f => f (π0 z)) hab
      simpa using this
    have h2 : G.card = ∏ β : Fin (B+d), (Fintype.card {a // g a = β}).factorial := by
      rw [← DomMulAct.stabilizer_card, Fintype.card_subtype]
    let k : ℕ → ℕ := fun β => Fintype.card {a : Fin d × Fin B // a.2.val + s a.1 = β}
    have h3 : ∀ β : Fin (B+d), Fintype.card {a // g a = β} = k β.val * q := by
      intro β
      have h33 : Fintype.card {a // g a = β} =
          Fintype.card ({a : Fin d × Fin B // a.2.val + s a.1 = β.val} × Fin q) :=
        Fintype.card_congr ⟨fun a => (⟨a.1.1, by have := congrArg Fin.val a.2; exact this⟩, a.1.2),
          fun a => ⟨(a.1.1, a.2), Fin.ext a.1.2⟩, fun a => rfl, fun a => rfl⟩
      rw [h33, Fintype.card_prod, Fintype.card_fin]
    have h4 : ∑ β ∈ Finset.range (B+d), k β = d*B := by
      have h5 : ∀ β : Fin (B+d), Fintype.card {a : Fin d × Fin B // (⟨a.2.val + s a.1, by
          have := a.2.2; have := hs a.1; omega⟩ : Fin (B+d)) = β} = k β.val := fun β =>
        Fintype.card_congr (Equiv.subtypeEquivRight (fun a => by rw [Fin.ext_iff]))
      rw [Finset.sum_range]
      rw [← Finset.sum_congr rfl (fun β _ => h5 β)]
      rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv _)]
      simp
    have h5 : ∀ β, d ≤ β → β < B → k β = d := by
      intro β h6 h7
      conv_rhs => rw [← Fintype.card_fin d]
      refine Fintype.card_congr ⟨fun a => a.1.1, fun i => ⟨(i, ⟨β - s i, by omega⟩), by have := hs i; simp only; omega⟩,
        fun a => ?_, fun i => rfl⟩
      obtain ⟨⟨i, b⟩, h⟩ := a
      simp only at h
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · apply Fin.ext; simp only; omega
    have h6 : ∀ m, (q.factorial)^m ≤ (m*q).factorial := by
      intro m
      have := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.prod_factorial_dvd_factorial_sum (Finset.range m) (fun _ => q))
      simpa using this
    have h7 : ∏ β ∈ Finset.range (B+d), ((if d ≤ β ∧ β < B then (d*q).factorial else 1) * (q.factorial)^(k β)) ≤
        ∏ β ∈ Finset.range (B+d), ((k β * q).factorial * (if d ≤ β ∧ β < B then (q.factorial)^d else 1)) := by
      apply Finset.prod_le_prod'
      intro β _
      split_ifs with h
      · rw [h5 β h.1 h.2]
      · simpa using h6 (k β)
    have hF : ∀ m : ℕ, ∏ β ∈ Finset.range (B+d), (if d ≤ β ∧ β < B then m else 1) = m^(B-d) := by
      intro m
      rw [← Finset.prod_filter, Finset.prod_const]
      congr 1
      rw [← Nat.card_Ico]
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hF, hF, Finset.prod_pow_eq_pow_sum, h4] at h7
    have h8 : ∏ β ∈ Finset.range (B+d), (k β * q).factorial = G.card := by
      rw [h2, Finset.prod_range]
      exact Finset.prod_congr rfl (fun β _ => by rw [h3 β])
    rw [h8, ← pow_mul] at h7
    have h9 := h7.trans (Nat.mul_le_mul_right _ h1)
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hQ (d*B))
    calc _ ≤ _ := h9
      _ = _ := by ring

theorem words_unique {d q B N : ℕ} (s : Fin d → ℕ) (c c' : Fin N → Fin d × Fin B)
    (α α' : Fin N ≃ (Fin d × Fin B) × Fin q) (h1 : ∀ x, c x = (α x).1) (h1' : ∀ x, c' x = (α' x).1)
    (h2 : ∀ x y, x < y → (c x).2.val + s (c x).1 ≤ (c y).2.val + s (c y).1)
    (h2' : ∀ x y, x < y → (c' x).2.val + s (c' x).1 ≤ (c' y).2.val + s (c' y).1)
    (hl : ∀ x, (c x).1 = (c' x).1) (x : Fin N) : ¬ (c x).2 < (c' x).2 := by
  classical
  intro hlt
  have hcd : ∀ (c : Fin N → Fin d × Fin B) (α : Fin N ≃ (Fin d × Fin B) × Fin q) (_ : ∀ x, c x = (α x).1)
      (i : Fin d) (b : Fin B), (Finset.univ.filter (fun y => (c y).1 = i ∧ (c y).2 ≤ b)).card =
      (Finset.univ.filter (fun z : (Fin d × Fin B) × Fin q => z.1.1 = i ∧ z.1.2 ≤ b)).card := by
    intro c α h i b
    apply Finset.card_bij (fun y _ => α y)
    · intro y hy; simpa [h] using hy
    · intro a _ b _ h; exact α.injective h
    · intro z hz; exact ⟨α.symm z, by simpa [h] using hz, by simp⟩
  have e1 := hcd c α h1 (c x).1 (c x).2
  have e2 := hcd c' α' h1' (c x).1 (c x).2
  have hsub : Finset.univ.filter (fun y => (c' y).1 = (c x).1 ∧ (c' y).2 ≤ (c x).2) ⊂
      Finset.univ.filter (fun y => (c y).1 = (c x).1 ∧ (c y).2 ≤ (c x).2) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨x, by simp, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_le]; intro _; exact hlt⟩
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      obtain ⟨g1, g2⟩ := hy
      have g3 : (c y).1 = (c x).1 := by rw [hl, g1]
      refine ⟨g3, ?_⟩
      rw [Fin.le_def] at g2 ⊢
      rw [Fin.lt_def] at hlt
      have g4 : (c' x).1 = (c x).1 := (hl x).symm
      rcases lt_trichotomy y x with h | h | h
      · have := h2 y x h; rw [g3] at this; omega
      · rw [h]
      · have := h2' x y h; rw [g1, g4] at this; omega
  have := Finset.card_lt_card hsub
  omega

theorem label_rank {d q B N : ℕ} (hq : 1 ≤ q) (c1 c2 : Fin N → Fin d × Fin B)
    (α1 : Fin N ≃ (Fin d × Fin B) × Fin q) (h1 : ∀ x, c1 x = (α1 x).1)
    (m1 : ∀ x y, x < y → (c1 x).2.val + (c1 x).1.val ≤ (c1 y).2.val + (c1 y).1.val)
    (m2 : ∀ x y, x < y → (c2 x).2.val + (d - 1 - (c2 x).1.val) ≤ (c2 y).2.val + (d - 1 - (c2 y).1.val))
    (t : Equiv.Perm (Fin N)) (ht : ∀ x, c2 (Fin.rev (t x)) = c1 x)
    (hd : ∀ x y, x < y → c1 x = c1 y → t y < t x) (x : Fin N) : rk t x = (c1 x).1.val := by
  apply le_antisymm
  · apply rk_le_color t (fun x => (c1 x).1.val)
    intro y x hyx hv
    have a1 := m1 y x hyx
    have a2 := m2 _ _ (Fin.rev_lt_rev.mpr hv)
    rw [ht, ht] at a2
    have b1 := (c1 x).1.2
    have b2 := (c1 y).1.2
    rcases Nat.lt_or_ge (c1 y).1.val (c1 x).1.val with h | h
    · exact h
    · exfalso
      have : c1 y = c1 x := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      exact absurd (hd y x hyx this) hv.not_gt
  · have : ∀ i : ℕ, ∀ x, (c1 x).1.val = i → i ≤ rk t x := by
      intro i
      induction i with
      | zero => intro x _; exact Nat.zero_le _
      | succ i ih =>
        intro x hx
        have b1 := (c1 x).1.2
        let y := α1.symm ((⟨i, by omega⟩, (c1 x).2), ⟨0, hq⟩)
        have hy : c1 y = (⟨i, by omega⟩, (c1 x).2) := by rw [h1]; simp [y]
        have hy1 : (c1 y).1.val = i := by rw [hy]
        have hy2 : (c1 y).2 = (c1 x).2 := by rw [hy]
        have h3 := ih y hy1
        have hlt : y < x := by
          rcases lt_trichotomy y x with h | h | h
          · exact h
          · rw [h] at hy1; omega
          · have := m1 x y h; rw [hy2] at this; omega
        have hv : t y < t x := by
          rcases lt_trichotomy (t y) (t x) with h | h | h
          · exact h
          · have := t.injective h; rw [this] at hy1; omega
          · have := m2 _ _ (Fin.rev_lt_rev.mpr h)
            rw [ht, ht, hy2] at this; omega
        have := rk_lt t hlt hv
        omega
    exact this _ x rfl

theorem lowerN (d q B : ℕ) (hd : 1 ≤ d) (hq : 1 ≤ q) :
    ((d*q).factorial)^(2*(B-d)) ≤ (AvS (d*B*q) d).card * (q.factorial)^(2*(d*(B-d))) := by
  classical
  obtain ⟨W1, a1, a2⟩ := count_words d q B (fun i => i.val) (fun i => i.2)
  obtain ⟨W2, b1, b2⟩ := count_words d q B (fun i => d - 1 - i.val) (fun i => by omega)
  have hex : ∀ w : (Fin (d*B*q) → Fin d × Fin B) × (Fin (d*B*q) → Fin d × Fin B), ∃ t : Equiv.Perm (Fin (d*B*q)),
      w ∈ W1 ×ˢ W2 → (∀ x, w.2 (Fin.rev (t x)) = w.1 x) ∧ ∀ x y, x < y → w.1 x = w.1 y → t y < t x := by
    intro w
    by_cases hw : w ∈ W1 ×ˢ W2
    · rw [Finset.mem_product] at hw
      obtain ⟨⟨α1, g1⟩, _⟩ := a1 _ hw.1
      obtain ⟨⟨α2, g2⟩, _⟩ := b1 _ hw.2
      obtain ⟨t, ht⟩ := min_match w.1 (fun v => w.2 (Fin.rev v))
        ⟨(α1.trans α2.symm).trans Fin.revPerm, fun x => by simp [g1, g2]⟩
      exact ⟨t, fun _ => ht⟩
    · exact ⟨1, fun h => absurd h hw⟩
  choose t ht using hex
  have hrk : ∀ w ∈ W1 ×ˢ W2, ∀ x, rk (t w) x = (w.1 x).1.val := by
    intro w hw
    have h := ht w hw
    rw [Finset.mem_product] at hw
    obtain ⟨⟨α1, g1⟩, g2⟩ := a1 _ hw.1
    exact label_rank hq w.1 w.2 α1 g1 g2 (b1 _ hw.2).2 (t w) h.1 h.2
  have hc : W1.card * W2.card ≤ (AvS (d*B*q) d).card := by
    rw [← Finset.card_product]
    apply Finset.card_le_card_of_injOn t
    · intro w hw
      rw [Finset.mem_coe, mem_AvS]
      intro x
      rw [hrk w hw x]
      exact (w.1 x).1.2
    · intro w hw w' hw' he
      have r1 := hrk w hw
      have r2 := hrk w' hw'
      have q1 := (ht w hw).1
      have q2 := (ht w' hw').1
      rw [← he] at r2 q2
      have hl : ∀ x, (w.1 x).1 = (w'.1 x).1 := fun x => Fin.ext (by rw [← r1, ← r2])
      rw [Finset.mem_coe, Finset.mem_product] at hw hw'
      obtain ⟨⟨α, g1⟩, g2⟩ := a1 _ hw.1
      obtain ⟨⟨α', g1'⟩, g2'⟩ := a1 _ hw'.1
      have e1 : w.1 = w'.1 := by
        funext x
        apply Prod.ext (hl x)
        exact le_antisymm
          (not_lt.mp (words_unique (fun i => i.val) w'.1 w.1 α' α g1' g1 g2' g2 (fun x => (hl x).symm) x))
          (not_lt.mp (words_unique (fun i => i.val) w.1 w'.1 α α' g1 g1' g2 g2' hl x))
      apply Prod.ext e1
      funext v
      have h1 := q1 ((t w).symm (Fin.rev v))
      have h2 := q2 ((t w).symm (Fin.rev v))
      simp only [Equiv.apply_symm_apply, Fin.rev_rev] at h1 h2
      rw [h1, h2, e1]
  calc ((d*q).factorial)^(2*(B-d)) = ((d*q).factorial)^(B-d) * ((d*q).factorial)^(B-d) := by rw [two_mul, pow_add]
    _ ≤ (W1.card * (q.factorial)^(d*(B-d))) * (W2.card * (q.factorial)^(d*(B-d))) := Nat.mul_le_mul a2 b2
    _ = (W1.card * W2.card) * (q.factorial)^(2*(d*(B-d))) := by rw [two_mul (d*(B-d)), pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ hc

theorem AvS_mono (n d : ℕ) (hd : 1 ≤ d) : (AvS n d).card ≤ (AvS (n+1) d).card := by
  classical
  apply Finset.card_le_card_of_injOn (fun t => ins t (Fin.last n) 0)
  · intro t ht
    rw [Finset.mem_coe, mem_AvS] at ht ⊢
    intro x
    let c : Fin (n+1) → ℕ := Fin.snoc (α := fun _ => ℕ) (rk t) 0
    have hv : ∀ k : Fin n, ins t (Fin.last n) 0 k.castSucc = (t k).succ := fun k => by
      have := ins_above t (Fin.last n) 0 k
      simpa using this
    have h := rk_le_color (ins t (Fin.last n) 0) c (by
      intro y x hyx hv'
      induction x using Fin.lastCases with
      | last => rw [ins_same] at hv'; exact absurd hv' (Fin.not_lt_zero _)
      | cast x =>
        induction y using Fin.lastCases with
        | last => exact absurd hyx (not_lt.mpr (Fin.le_last _))
        | cast y =>
          rw [hv, hv] at hv'
          simp only [c, Fin.snoc_castSucc]
          exact rk_lt t (Fin.castSucc_lt_castSucc_iff.mp hyx) (Fin.succ_lt_succ_iff.mp hv')) x
    refine h.trans_lt ?_
    induction x using Fin.lastCases with
    | last => simp only [c, Fin.snoc_last]; omega
    | cast x => simp only [c, Fin.snoc_castSucc]; exact ht x
  · intro t1 _ t2 _ h
    apply Equiv.ext
    intro k
    have := congrArg (fun f => f ((Fin.last n).succAbove k)) h
    simp only [ins_above] at this
    exact Fin.succAbove_right_injective this

theorem geo_sum (d : ℕ) (hd : 2 ≤ d) (m : ℕ) (hm : 1 ≤ m) :
    ∑ r ∈ Finset.Ico 1 m, (1/(d:ℝ))^(r+1) = 1/((d:ℝ)*((d:ℝ)-1)) - (1/(d:ℝ))^m/((d:ℝ)-1) := by
  have h0 : (2:ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (d:ℝ) ≠ 0 := by positivity
  have h2 : (d:ℝ) - 1 ≠ 0 := by linarith
  induction m, hm using Nat.le_induction with
  | base => simp; field_simp; simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ih, pow_succ]; field_simp; ring

theorem final_abs (d : ℕ) (hd : 2 ≤ d) (f a : ℕ → ℝ) (N : ℕ → ℕ → ℝ) (hf : ∀ n, 0 < f n)
    (hN0 : ∀ n r, 0 ≤ N n r) (ha : ∀ n, a n = f n + ∑ r ∈ Finset.Icc 1 n, N n r)
    (hE : ∀ n R, ∑ r ∈ (Finset.Icc 1 n).filter (fun r => 2 * R ≤ r), N n r ≤ 2 * N (n+1) R)
    (hG : ∀ n, N (n+1) 1 ≤ ((n:ℝ)+1) * f n)
    (hP : ∀ r, Filter.Tendsto (fun n : ℕ => N n r / (n * f n)) Filter.atTop (nhds ((1/(d:ℝ))^(r+1)))) :
    Filter.Tendsto (fun n : ℕ => a n / ((n * f n)/((d:ℝ)*((d:ℝ)-1)))) Filter.atTop (nhds 1) := by
  have h0 : (2:ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (d:ℝ) ≠ 0 := by positivity
  have h2 : (0:ℝ) < (d:ℝ) - 1 := by linarith
  set L := 1/((d:ℝ)*((d:ℝ)-1)) with hL
  suffices h : Filter.Tendsto (fun n : ℕ => a n / (n * f n)) Filter.atTop (nhds L) by
    have h3 := h.mul_const ((d:ℝ)*((d:ℝ)-1))
    have h4 : L * ((d:ℝ)*((d:ℝ)-1)) = 1 := by rw [hL]; field_simp
    rw [h4] at h3
    refine h3.congr (fun n => ?_)
    rw [div_div_eq_mul_div]; ring
  have hq0 : (0:ℝ) < 1/(d:ℝ) := by positivity
  have hq1 : 1/(d:ℝ) < 1 := by rw [div_lt_one (by positivity)]; linarith
  set C := 2 * (d:ℝ)^2 with hC
  have hC0 : 0 < C := by positivity
  have hratio : ∀ᶠ n : ℕ in Filter.atTop, f (n+1) ≤ C * f n := by
    have h3 := ((hP 1).comp (Filter.tendsto_add_atTop_nat 1)).eventually
      (lt_mem_nhds (show (1/(d:ℝ))^(1+1) / 2 < (1/(d:ℝ))^(1+1) by apply half_lt_self; positivity))
    filter_upwards [h3] with n hn
    simp only [Function.comp_apply] at hn
    have hp : (0:ℝ) < ((n+1:ℕ):ℝ) * f (n+1) := mul_pos (by positivity) (hf _)
    rw [lt_div_iff₀ hp] at hn
    have h4 := hn.le.trans (hG n)
    push_cast at h4
    have h5 : (1/(d:ℝ))^(1+1)/2 * f (n+1) ≤ f n := by
      have : (0:ℝ) < (n:ℝ)+1 := by positivity
      nlinarith
    have h6 : (1/(d:ℝ))^(1+1)/2 * C = 1 := by rw [hC, one_div, inv_pow]; field_simp
    calc f (n+1) = ((1/(d:ℝ))^(1+1)/2 * f (n+1)) * C := by rw [mul_right_comm, h6, one_mul]
      _ ≤ f n * C := mul_le_mul_of_nonneg_right h5 hC0.le
      _ = _ := mul_comm _ _
  rw [Metric.tendsto_atTop']
  intro ε hε
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1
  have hb : (0:ℝ) < ε / (8 * (8 * C + 2)) := by positivity
  obtain ⟨R, hR1, hR2⟩ := ((hpow.eventually (gt_mem_nhds hb)).and (Filter.eventually_ge_atTop 1)).exists
  have hpR : (8 * C + 2) * (1/(d:ℝ))^R < ε / 8 := by
    rw [lt_div_iff₀ (by positivity)] at hR1; linarith
  have hS := tendsto_finsetSum (Finset.Ico 1 (2*R)) (fun r _ => hP r)
  rw [geo_sum d hd (2*R) (by omega)] at hS
  have hSe := hS.eventually (Metric.ball_mem_nhds _ (show (0:ℝ) < ε/4 by positivity))
  have hinv : ∀ᶠ n : ℕ in Filter.atTop, 1/(n:ℝ) < ε/4 :=
    tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds (by positivity))
  have hRn := ((hP R).comp (Filter.tendsto_add_atTop_nat 1)).eventually
      (gt_mem_nhds (show (1/(d:ℝ))^(R+1) < 2 * (1/(d:ℝ))^(R+1) by
        have : (0:ℝ) < (1/(d:ℝ))^(R+1) := by positivity
        linarith))
  have hall := (hSe.and (hinv.and (hRn.and (hratio.and (Filter.eventually_ge_atTop (2*R+1))))))
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hall
  refine ⟨M, fun n hn => ?_⟩
  obtain ⟨g1, g2, g3, g4, g5⟩ := hM n hn.le
  simp only [Function.comp_apply] at g3
  have hn0 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hnf : (0:ℝ) < n * f n := mul_pos (by linarith) (hf n)
  have hsplit : ∑ r ∈ Finset.Icc 1 n, N n r = ∑ r ∈ Finset.Ico 1 (2*R), N n r +
      ∑ r ∈ (Finset.Icc 1 n).filter (fun r => 2 * R ≤ r), N n r := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun r => 2 * R ≤ r), add_comm]
    congr 1
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]; omega
  set Tl := ∑ r ∈ (Finset.Icc 1 n).filter (fun r => 2 * R ≤ r), N n r with hTl
  have hTl0 : 0 ≤ Tl := Finset.sum_nonneg (fun _ _ => hN0 _ _)
  have hTlb : Tl / (n * f n) ≤ 8 * C * (1/(d:ℝ))^R := by
    rw [div_le_iff₀ hnf]
    have hp : (0:ℝ) < ((n+1:ℕ):ℝ) * f (n+1) := mul_pos (by positivity) (hf _)
    rw [div_lt_iff₀ hp] at g3
    have k1 := hE n R
    have k2 : (1/(d:ℝ))^(R+1) ≤ (1/(d:ℝ))^R := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
    have k3 : ((n+1:ℕ):ℝ) * f (n+1) ≤ (2 * n) * (C * f n) := by
      push_cast
      exact mul_le_mul (by linarith) g4 (hf _).le (by linarith)
    have k4 : (0:ℝ) < (1/(d:ℝ))^R := by positivity
    calc Tl ≤ 2 * N (n+1) R := k1
      _ ≤ 2 * (2 * (1/(d:ℝ))^(R+1) * (((n+1:ℕ):ℝ) * f (n+1))) := by linarith
      _ ≤ 2 * (2 * (1/(d:ℝ))^R * ((2 * n) * (C * f n))) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul (by linarith) k3 hp.le (by linarith)
      _ = _ := by ring
  have hTl1 : 0 ≤ Tl / (n * f n) := div_nonneg hTl0 hnf.le
  have hy : a n / (n * f n) = 1/(n:ℝ) + ∑ r ∈ Finset.Ico 1 (2*R), N n r / (n * f n) + Tl / (n * f n) := by
    rw [ha, hsplit, ← Finset.sum_div]
    have := (hf n).ne'
    field_simp
    ring
  rw [Real.dist_eq, abs_lt] at g1
  have k5 : (1/(d:ℝ))^(2*R)/((d:ℝ)-1) ≤ (1/(d:ℝ))^R := by
    rw [div_le_iff₀ h2]
    have k6 : (1/(d:ℝ))^(2*R) ≤ (1/(d:ℝ))^R := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
    have k4 : (0:ℝ) < (1/(d:ℝ))^R := by positivity
    nlinarith
  have k7 : 0 ≤ (1/(d:ℝ))^(2*R)/((d:ℝ)-1) := by positivity
  have k8 : (0:ℝ) < 1/(n:ℝ) := by positivity
  have k4 : (0:ℝ) < (1/(d:ℝ))^R := by positivity
  have k9 : 0 < C * (1/(d:ℝ))^R := by positivity
  rw [Real.dist_eq, hy, abs_lt]
  constructor <;> linarith

theorem Hlim (d : ℕ) (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, (d:ℝ)^n * (d:ℝ)^n ≤ ((AvS n d).card : ℝ) * Real.exp (ε * n) := by
  have hd0 : (0:ℝ) < d := by positivity
  have hmono : Monotone (fun n => (AvS n d).card) := monotone_nat_of_le_succ (fun n => AvS_mono n d (by omega))
  have hq : ∃ q : ℕ, 1 ≤ q ∧ 2 * Real.log (d*q) ≤ ε/2 * q := by
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop (1/(d:ℝ)) 0 1 (by positivity)
    have h2 : Filter.Tendsto (fun q : ℕ => (d:ℝ) * q) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hd0 tendsto_natCast_atTop_atTop
    have h3 := (h1.comp h2).eventually (gt_mem_nhds (show (0:ℝ) < ε/4 by positivity))
    obtain ⟨q, h4, h5⟩ := (h3.and (Filter.eventually_ge_atTop 1)).exists
    refine ⟨q, h5, ?_⟩
    have hq0 : (0:ℝ) < q := by exact_mod_cast h5
    simp only [Function.comp_apply, pow_one, add_zero] at h4
    have h6 : 1/(d:ℝ) * (d*q) = q := by field_simp
    rw [h6, div_lt_iff₀ hq0] at h4
    linarith
  obtain ⟨q, hq1, hq2⟩ := hq
  have hC := (Real.tendsto_exp_atTop.comp (Filter.Tendsto.const_mul_atTop (show (0:ℝ) < ε/2 by positivity)
    (tendsto_natCast_atTop_atTop (R := ℝ)))).eventually (Filter.eventually_ge_atTop ((d:ℝ)^(2*(d*q*(d+1)))))
  filter_upwards [hC] with n hn
  simp only [Function.comp_apply] at hn
  set B := n / (d*q) with hB
  set F := B - d with hF
  have hdq : 0 < d*q := by positivity
  have hBn : d*B*q ≤ n := by
    have := Nat.div_mul_le_self n (d*q)
    calc d*B*q = B*(d*q) := by ring
      _ ≤ n := this
  have hn2 : n < (B+1)*(d*q) := by
    have := Nat.lt_div_mul_add (a := n) hdq
    rw [← hB] at this
    linarith
  have hkey : d^(d*q*(2*F)) ≤ (AvS (d*B*q) d).card * ((d*q)^d)^(2*F) := by
    have h1 := Nat.pow_le_pow_left (factM d q hq1) (2*F)
    have h2 := lowerN d q B (by omega) hq1
    rw [← hF] at h2
    have hK : 0 < (q.factorial)^(2*(d*F)) := pow_pos (Nat.factorial_pos _) _
    apply Nat.le_of_mul_le_mul_right _ hK
    calc d^(d*q*(2*F)) * (q.factorial)^(2*(d*F)) = (d^(d*q) * (q.factorial)^d)^(2*F) := by
          rw [mul_pow, ← pow_mul, ← pow_mul]; congr 2; ring
      _ ≤ _ := h1
      _ = (d*q).factorial^(2*F) * ((d*q)^d)^(2*F) := by rw [mul_assoc, mul_pow, mul_pow d q]; ring
      _ ≤ ((AvS (d*B*q) d).card * (q.factorial)^(2*(d*F))) * ((d*q)^d)^(2*F) := Nat.mul_le_mul_right _ h2
      _ = _ := by ring
  have hkey2 : (d:ℝ)^(d*q*(2*F)) ≤ ((AvS n d).card:ℝ) * (((d:ℝ)*q)^d)^(2*F) := by
    have := hkey.trans (Nat.mul_le_mul_right _ (hmono hBn))
    exact_mod_cast this
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq1
  have hdqR : (0:ℝ) < (d:ℝ)*q := by positivity
  have hexp : (((d:ℝ)*q)^d)^(2*F) ≤ Real.exp (ε/2*n) := by
    rw [← pow_mul, ← Real.exp_log (pow_pos hdqR _), Real.log_pow]
    apply Real.exp_le_exp.mpr
    have h3 : (d:ℝ)*F*q ≤ n := by
      have : d*F*q ≤ n := le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))) hBn
      exact_mod_cast this
    push_cast
    calc (d:ℝ)*(2*F) * Real.log (d*q) = (d*F) * (2 * Real.log (d*q)) := by ring
      _ ≤ (d*F) * (ε/2*q) := mul_le_mul_of_nonneg_left hq2 (by positivity)
      _ = ε/2 * (d*F*q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  have hdd : (1:ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  calc (d:ℝ)^n * (d:ℝ)^n = (d:ℝ)^(2*n) := by rw [two_mul, pow_add]
    _ ≤ (d:ℝ)^(d*q*(2*F) + 2*(d*q*(d+1))) := by
        apply pow_le_pow_right₀ hdd
        have : B ≤ F + d := by omega
        have h4 : (B+1)*(d*q) ≤ (F+d+1)*(d*q) := Nat.mul_le_mul_right _ (by omega)
        nlinarith
    _ = (d:ℝ)^(d*q*(2*F)) * (d:ℝ)^(2*(d*q*(d+1))) := pow_add _ _ _
    _ ≤ (((AvS n d).card:ℝ) * Real.exp (ε/2*n)) * Real.exp (ε/2*n) := by
        apply mul_le_mul (hkey2.trans (mul_le_mul_of_nonneg_left hexp (by positivity))) hn (by positivity) (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

theorem jen {ι : Type*} (S : Finset ι) (G : ι → ℝ) (c : ℝ)
    (h : ∑ p ∈ S, Real.exp (G p) ≤ S.card * Real.exp c) : ∑ p ∈ S, G p ≤ c * S.card := by
  have h1 : ∑ p ∈ S, (1 + (G p - c)) ≤ S.card := by
    calc _ ≤ ∑ p ∈ S, Real.exp (G p) * Real.exp (-c) := Finset.sum_le_sum (fun p _ => by
            rw [← Real.exp_add]
            have := Real.add_one_le_exp (G p + -c)
            linarith)
      _ = (∑ p ∈ S, Real.exp (G p)) * Real.exp (-c) := by rw [Finset.sum_mul]
      _ ≤ (S.card * Real.exp c) * Real.exp (-c) := mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
      _ = S.card := by rw [mul_assoc, ← Real.exp_add]; simp
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at h1
  simp at h1
  linarith

theorem touch_lim (d i : ℕ) (hi : i + 1 < d) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ((∑ p ∈ AvS n d, (TS d i p).card : ℕ) : ℝ) ≤ ε * n * (AvS n d).card := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [Hlim d (by omega) (ε * Real.log 2) (by positivity)] with n hn
  have h1 := jen (AvS n d) (fun p => (TS d i p).card * Real.log 2) (ε * Real.log 2 * n) (by
    refine le_trans (le_of_eq ?_) ((touch_bound (n := n) hi).trans hn)
    apply Finset.sum_congr rfl
    intro p _
    rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast])
  rw [← Finset.sum_mul] at h1
  push_cast
  apply le_of_mul_le_mul_right _ hl
  linarith

theorem FF_sum (n e r : ℕ) (he : 1 ≤ e) (s : ℝ) (hs : |s| ≤ 1/2) :
    ∑ p ∈ AvS n (e+1), Real.exp (s * FF (Fin.last e) r n (wd e p)) ≤
      (((e+1:ℕ):ℝ)^n * ((e+1:ℕ):ℝ)^n) * Real.exp (s * n * (1/((e+1:ℕ):ℝ))^(r+1) + |s| + 4 * n * s^2) := by
  classical
  have h1 := weight_bound (n := n) (d := e+1) (fun w => Real.exp (s * FF (Fin.last e) r n w)) (fun _ => (Real.exp_pos _).le)
    ((AvS n (e+1)).image (fun p => (p, wd e p))) (by
      intro z hz x y hxy h
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
      rw [mem_AvS] at hp
      have h := congrArg Fin.val h
      simp only [wd, Nat.mod_eq_of_lt (hp _)] at h
      exact rk_anti p hxy h.ge)
  rw [Finset.sum_image (by intro a _ b _ h; exact (Prod.mk.inj h).1)] at h1
  refine h1.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h2 := mgf (d := e+1) (by omega) (Fin.last e) r s hs n
  set P := (1/((e+1:ℕ):ℝ))^(r+1) with hP
  calc ∑ w : Fin n → Fin (e+1), Real.exp (s * FF (Fin.last e) r n w)
      ≤ ∑ w : Fin n → Fin (e+1), Real.exp (s * (FF (Fin.last e) r n w - n * P + ph (e+1) r (LL (Fin.last e) n w))) *
        Real.exp (s * n * P + |s|) := by
        apply Finset.sum_le_sum
        intro w _
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have a1 := ph_nonneg (e+1) r (LL (Fin.last e) n w)
        have a2 := ph_le (e+1) r (LL (Fin.last e) n w) (by omega)
        have a3 : -(s * ph (e+1) r (LL (Fin.last e) n w)) ≤ |s| := by
          refine (neg_le_abs _).trans ?_
          rw [abs_mul, abs_of_nonneg a1]
          exact mul_le_of_le_one_right (abs_nonneg _) a2
        linarith
    _ ≤ (((e+1:ℕ):ℝ)^n * Real.exp (4 * n * s^2)) * Real.exp (s * n * P + |s|) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

theorem FF_lim (e r : ℕ) (he : 1 ≤ e) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, |((∑ p ∈ AvS n (e+1), FF (Fin.last e) r n (wd e p) : ℕ) : ℝ) -
      (1/((e+1:ℕ):ℝ))^(r+1) * n * (AvS n (e+1)).card| ≤ ε * n * (AvS n (e+1)).card := by
  set P := (1/((e+1:ℕ):ℝ))^(r+1) with hP
  let σ := min (1/2) (ε/16)
  have hσ : 0 < σ := lt_min (by norm_num) (by positivity)
  have hσ1 : σ ≤ 1/2 := min_le_left _ _
  have hσ2 : σ ≤ ε/16 := min_le_right _ _
  filter_upwards [Hlim (e+1) (by omega) (σ*ε/4) (by positivity), Filter.eventually_ge_atTop (Nat.ceil (4/ε))] with n hn hn2
  have hn3 : 4 ≤ ε * n := by
    have := Nat.ceil_le.mp hn2
    rw [div_le_iff₀ hε] at this; linarith
  set f := ((AvS n (e+1)).card : ℝ) with hf
  have hf0 : 0 ≤ f := by positivity
  have hmain : ∀ s : ℝ, |s| = σ → s * ((∑ p ∈ AvS n (e+1), FF (Fin.last e) r n (wd e p) : ℕ) : ℝ) ≤
      (s * n * P + σ * (ε * n)) * f := by
    intro s hs
    have h1 := jen (AvS n (e+1)) (fun p => s * FF (Fin.last e) r n (wd e p))
      (σ*ε/4*n + (s * n * P + |s| + 4 * n * s^2)) (by
        refine (FF_sum n e r he s (by rw [hs]; exact hσ1)).trans ?_
        rw [Real.exp_add (σ*ε/4*n), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le)
    rw [← Finset.mul_sum] at h1
    push_cast
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hf0)
    have h2 : s^2 = σ^2 := by rw [← sq_abs, hs]
    rw [h2, hs]
    have hn0 : (0:ℝ) ≤ n := by positivity
    have h3 : 4 * n * σ^2 ≤ σ * (ε*n)/4 := by
      have : σ * σ ≤ σ * (ε/16) := mul_le_mul_of_nonneg_left hσ2 hσ.le
      nlinarith
    have h4 : σ ≤ σ * (ε*n)/4 := by nlinarith
    have h5 : 0 ≤ σ * (ε * n) := by positivity
    linarith
  have h1 := hmain σ (abs_of_pos hσ)
  have h2 := hmain (-σ) (by rw [abs_neg, abs_of_pos hσ])
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ hσ; linarith
  · apply le_of_mul_le_mul_left _ hσ; linarith

theorem AvS_pos (n d : ℕ) (hd : 1 ≤ d) : 0 < (AvS n d).card := by
  induction n with
  | zero =>
    apply Finset.card_pos.mpr
    exact ⟨1, by rw [mem_AvS]; intro x; exact x.elim0⟩
  | succ n ih => exact ih.trans_le (AvS_mono n d hd)

theorem NS_lim (e r : ℕ) (he : 1 ≤ e) : Filter.Tendsto (fun n : ℕ => ((NS n (e+1) r).card : ℝ) / (n * (AvS n (e+1)).card))
    Filter.atTop (nhds ((1/((e+1:ℕ):ℝ))^(r+1))) := by
  rw [Metric.tendsto_atTop']
  intro ε hε
  have hT : ∀ᶠ n : ℕ in Filter.atTop, ∀ i ∈ Finset.range e, ((∑ p ∈ AvS n (e+1), (TS (e+1) i p).card : ℕ) : ℝ) ≤
      (ε/(4*((r:ℝ)+1)*(e+1))) * n * (AvS n (e+1)).card := by
    rw [Filter.eventually_all_finset]
    intro i hi
    exact touch_lim (e+1) i (by have := Finset.mem_range.mp hi; omega) _ (by positivity)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hT.and ((FF_lim e r he (ε/4) (by positivity)).and
    (Filter.eventually_ge_atTop 1)))
  refine ⟨M, fun n hn => ?_⟩
  obtain ⟨g1, g2, g4⟩ := hM n hn.le
  set f := ((AvS n (e+1)).card : ℝ) with hf
  have hf0 : 0 < f := Nat.cast_pos.mpr (AvS_pos n (e+1) (by omega))
  have hn0 : (0:ℝ) < n := by exact_mod_cast g4
  have hnf : 0 < n * f := by positivity
  have l1 : ((∑ p ∈ AvS n (e+1), FF (Fin.last e) r n (wd e p) : ℕ) : ℝ) ≤ (NS n (e+1) r).card := by
    exact_mod_cast link_lower n e r
  have l2 : ((NS n (e+1) r).card : ℝ) ≤ ((∑ p ∈ AvS n (e+1), FF (Fin.last e) r n (wd e p) : ℕ) : ℝ) +
      r * ∑ i ∈ Finset.range e, ((∑ p ∈ AvS n (e+1), (TS (e+1) i p).card : ℕ) : ℝ) := by
    exact_mod_cast link_upper n e r
  have l3 : (r:ℝ) * ∑ i ∈ Finset.range e, ((∑ p ∈ AvS n (e+1), (TS (e+1) i p).card : ℕ) : ℝ) ≤ ε/4 * (n * f) := by
    calc _ ≤ (r:ℝ) * ∑ i ∈ Finset.range e, (ε/(4*((r:ℝ)+1)*(e+1))) * n * f :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum g1) (by positivity)
      _ = (r/((r:ℝ)+1)) * (e/((e:ℝ)+1)) * (ε/4 * (n * f)) := by simp; field_simp
      _ ≤ 1 * 1 * (ε/4 * (n*f)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul _ _ (by positivity) (by norm_num)
          · rw [div_le_one (by positivity)]; linarith
          · rw [div_le_one (by positivity)]; linarith
      _ = _ := by ring
  rw [abs_le] at g2
  have hεn : 0 < ε * (n * f) := by positivity
  rw [Real.dist_eq, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hnf]; nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hnf]; nlinarith

end Prove2MeSecondLargestTerminalAvoidance.Proof_all_pattern_lengths

open Prove2MeSecondLargestTerminalAvoidance.Proof_all_pattern_lengths

theorem Prove2MeSecondLargestTerminalAvoidance.all_pattern_lengths (d : ℕ) (hd : 2 ≤ d) :
    Filter.Tendsto (fun n : ℕ => (avoidanceCount n (d+1) (d+1) : ℝ) /
      (((n : ℝ)*increasingAvoidance n d)/((d : ℝ)*((d : ℝ)-1))))
      Filter.atTop (nhds 1) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have he : 1 ≤ e := by omega
  simp only [inc_eq]
  apply final_abs (e+1) hd (fun n => ((AvS n (e+1)).card : ℝ)) (fun n => (avoidanceCount n (e+1+1) (e+1+1) : ℝ))
    (fun n r => ((NS n (e+1) r).card : ℝ))
  · intro n; exact_mod_cast AvS_pos n (e+1) (by omega)
  · intro n r; positivity
  · intro n; exact_mod_cast lemA n e
  · intro n R
    exact_mod_cast lemE n e R he ((Finset.Icc 1 n).filter (fun r => 2 * R ≤ r)) (fun r hr => (Finset.mem_filter.mp hr).2)
  · intro n; exact_mod_cast lemG n e
  · intro r; exact NS_lim e r he
