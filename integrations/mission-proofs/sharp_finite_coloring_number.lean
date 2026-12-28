-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeErdosHajnalFiniteColoringNumber.Proof_sharp_finite_coloring_number.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeErdosHajnalFiniteColoringNumber

open Prove2MeErdosHajnalFiniteColoringNumber

namespace Prove2MeErdosHajnalFiniteColoringNumber.Proof_sharp_finite_coloring_number

open Cardinal in
theorem admits_of_key {V : Type} (G : SimpleGraph V) {W : Type*} [LinearOrder W] [WellFoundedLT W]
    (key : V → W) (hinj : Function.Injective key) (N : ℕ)
    (h : ∀ v, ∃ φ : V → ℕ, (∀ u, key u < key v → G.Adj u v → φ u < N) ∧
      ∀ u u', key u < key v → G.Adj u v → key u' < key v → G.Adj u' v → φ u = φ u' → u = u') :
    AdmitsOrder G ((N + 1 : ℕ) : Cardinal.{0}) := by
  refine ⟨fun a b => key a < key b, ?_, ?_⟩
  · have e : (fun a b => key a < key b) = (InvImage (· < ·) key) := rfl
    rw [e]
    exact (RelEmbedding.isWellOrder (r := InvImage (· < ·) key) (s := ((· < ·) : W → W → Prop))
      ⟨⟨key, hinj⟩, Iff.rfl⟩)
  · intro v
    obtain ⟨φ, h1, h2⟩ := h v
    have : Cardinal.mk {u : V // key u < key v ∧ G.Adj u v} ≤ Cardinal.mk (Fin N) := by
      refine Cardinal.mk_le_of_injective (f := fun u => ⟨φ u.1, h1 u.1 u.2.1 u.2.2⟩) ?_
      intro a b hab
      apply Subtype.ext
      exact h2 _ _ a.2.1 a.2.2 b.2.1 b.2.2 (by simpa using hab)
    rw [Cardinal.mk_fin] at this
    refine lt_of_le_of_lt this ?_
    exact_mod_cast Nat.lt_succ_self N

theorem le_card_of {V : Type} (P : V → Prop) (N : ℕ) (ψ : ℕ → V) (h1 : ∀ s < N, P (ψ s))
    (h2 : ∀ s < N, ∀ s' < N, ψ s = ψ s' → s = s') : (N : Cardinal.{0}) ≤ Cardinal.mk {u // P u} := by
  rw [← Cardinal.mk_fin]
  refine Cardinal.mk_le_of_injective (f := fun s : Fin N => (⟨ψ s.1, h1 _ s.2⟩ : {u // P u})) ?_
  intro a b hab
  exact Fin.ext (h2 _ a.2 _ b.2 (congrArg Subtype.val hab))

/-- `v` is a natural-later neighbour of `u`. -/
def LatN (d : ℕ) (u v : ℕ × ℕ) : Prop :=
  u.2 < 2 * (d * d) ∧ v.2 < 2 * (d * d) ∧
    ((u.1 = v.1 ∧ u.2 < v.2 ∧ v.2 < u.2 + d) ∨ (u.1 = v.1 ∧ u.1 % 3 = 2 ∧ v.2 = u.2 + d * d) ∨
      (v.1 = u.1 + 1 ∧ ∃ r, u.2 = d * d + v.2 * d + r ∧ r + v.2 + 1 < d))

def HL (d : ℕ) (u : ℕ × ℕ) (c : ℕ) : Prop :=
  u.2 < 2 * (d * d) ∧ ((c + 1 < d ∧ 2 * (d * d) ≤ u.2 + c + 1) ∨
    (c + 1 = d ∧ u.1 % 3 ≠ 2 ∧ ¬ ∃ j r, u.2 = d * d + j * d + r ∧ r + j + 1 < d))

theorem uniq_dm {d j r j' r' : ℕ} (h : j * d + r = j' * d + r') (hr : r < d) (hr' : r' < d) :
    j = j' ∧ r = r' := by
  have h1 : j = j' := by
    have a : (j * d + r) / d = j := by
      rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr]; rfl
    have b : (j' * d + r') / d = j' := by
      rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr']; rfl
    rw [← a, h, b]
  subst h1
  omega

theorem dsrc_lt {d j r : ℕ} (h : r + j + 1 < d) : j * d + r < d * d := by nlinarith

abbrev W0 := ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ

def mkd (t M : ℕ) (m : ℕ) : Prop := M ≤ m ∧ m % 3 = t

open Classical in
noncomputable def kc (d t M : ℕ) (u : ℕ × ℕ) : W0 :=
  let s := if u.1 < M then 0 else (u.1 - M) / 3 + 1
  if mkd t M u.1 then toLex (s, toLex (1, toLex (0, toLex (0, u.2))))
  else toLex (s, toLex (0, toLex (M + 3 * s - u.1, toLex (2 * (d * d) - u.2, u.2))))

theorem kc_inj (d t M : ℕ) (hM : M % 3 = t) : Function.Injective (kc d t M) := by
  rintro ⟨m, p⟩ ⟨m', p'⟩ h
  simp only [kc, mkd] at h
  split_ifs at h <;>
    simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h ⊢ <;> omega

theorem kc_pos (d t M m p : ℕ) (h : mkd t M m) : kc d t M (m, p) =
    toLex (if m < M then 0 else (m - M) / 3 + 1, toLex (1, toLex (0, toLex (0, p)))) := by
  simp only [kc, if_pos h]

theorem kc_neg (d t M m p : ℕ) (h : ¬ mkd t M m) : kc d t M (m, p) =
    toLex (if m < M then 0 else (m - M) / 3 + 1, toLex (0, toLex (M + 3 *
      (if m < M then 0 else (m - M) / 3 + 1) - m, toLex (2 * (d * d) - p, p)))) := by
  simp only [kc, if_neg h]

theorem kc_un (d t M : ℕ) (hM : M % 3 = t) (u v : ℕ × ℕ) (hd : 1 ≤ d) (hv : ¬ mkd t M v.1)
    (h : kc d t M u < kc d t M v) : ¬ LatN d u v := by
  obtain ⟨m, p⟩ := u
  obtain ⟨m', p'⟩ := v
  rintro ⟨a1, a2, a3⟩
  have hdd : d ≤ d * d := by nlinarith
  simp only at a1 a2 a3 hv
  have a4 : (m = m' ∧ p < p') ∨ m' = m + 1 := by
    rcases a3 with a | a | a
    · left; omega
    · left; omega
    · right; omega
  clear a3
  rw [kc_neg _ _ _ _ _ hv] at h
  by_cases hu : mkd t M m
  · rw [kc_pos _ _ _ _ _ hu] at h
    simp only [Prod.Lex.toLex_lt_toLex] at h
    simp only [mkd] at hu hv
    generalize d * d = D at *
    obtain ⟨a, rfl⟩ : ∃ a, M = 3 * a + t := ⟨M / 3, by omega⟩
    have ht : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    obtain ⟨b, r, hr, rfl⟩ : ∃ b r, r < 3 ∧ m = 3 * b + r := ⟨m / 3, m % 3, by omega, by omega⟩
    have hr' : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases le_total a b with hab | hab <;> obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab <;>
    rcases a4 with ⟨rfl, a4⟩ | rfl <;> rcases ht with rfl | rfl | rfl <;>
      rcases hr' with rfl | rfl | rfl <;> split_ifs at h <;>
      first
      | omega
      | (simp only [Nat.lt_irrefl, Nat.not_lt_zero, false_or, and_false, false_and, or_false, one_ne_zero] at h
         omega)
  · rw [kc_neg _ _ _ _ _ hu] at h
    simp only [Prod.Lex.toLex_lt_toLex] at h
    simp only [mkd] at hu hv
    generalize d * d = D at *
    obtain ⟨a, rfl⟩ : ∃ a, M = 3 * a + t := ⟨M / 3, by omega⟩
    have ht : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    obtain ⟨b, r, hr, rfl⟩ : ∃ b r, r < 3 ∧ m = 3 * b + r := ⟨m / 3, m % 3, by omega, by omega⟩
    have hr' : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases le_total a b with hab | hab <;> obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab <;>
    rcases a4 with ⟨rfl, a4⟩ | rfl <;> rcases ht with rfl | rfl | rfl <;>
      rcases hr' with rfl | rfl | rfl <;> split_ifs at h <;>
      first
      | omega
      | (simp only [Nat.lt_irrefl, Nat.not_lt_zero, false_or, and_false, false_and, or_false, one_ne_zero] at h
         omega)

theorem kc_mk (d t M : ℕ) (u v : ℕ × ℕ) (hu : mkd t M u.1)
    (huv : u.1 = v.1) (h : kc d t M u < kc d t M v) : u.2 < v.2 := by
  obtain ⟨m, p⟩ := u
  obtain ⟨m', p'⟩ := v
  simp only at huv hu
  subst huv
  rw [kc_pos _ _ _ _ _ hu, kc_pos _ _ _ _ _ hu] at h
  simpa [Prod.Lex.toLex_lt_toLex] using h

def GA {I Λ : Type} (d : ℕ) (x y : I → ℕ → Λ) : (I × ℕ × ℕ) ⊕ Λ → (I × ℕ × ℕ) ⊕ Λ → Prop
  | Sum.inl a, Sum.inl b => a.1 = b.1 ∧ (LatN d a.2 b.2 ∨ LatN d b.2 a.2)
  | Sum.inl a, Sum.inr l => ∃ c, HL d a.2 c ∧
      l = if a.2.1 % 3 = 0 then x a.1 (Nat.pair a.2.1 (Nat.pair a.2.2 c))
        else y a.1 (Nat.pair a.2.1 (Nat.pair a.2.2 c))
  | Sum.inr l, Sum.inl a => ∃ c, HL d a.2 c ∧
      l = if a.2.1 % 3 = 0 then x a.1 (Nat.pair a.2.1 (Nat.pair a.2.2 c))
        else y a.1 (Nat.pair a.2.1 (Nat.pair a.2.2 c))
  | Sum.inr _, Sum.inr _ => False

theorem lat_irr (d : ℕ) (hd : 1 ≤ d) (u) : ¬ LatN d u u := by
  rintro ⟨a, b, c⟩
  have : 1 ≤ d * d := by nlinarith
  rcases c with c | c | c
  · omega
  · omega
  · omega

def GG {I Λ : Type} (d : ℕ) (hd : 1 ≤ d) (x y : I → ℕ → Λ) : SimpleGraph ((I × ℕ × ℕ) ⊕ Λ) where
  Adj := GA d x y
  symm := ⟨by
    rintro (a | a) (b | b) h
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (a | a) h
    · rcases h.2 with h | h <;> exact lat_irr d hd _ h
    · exact h⟩

def Fam (I Λ : Type) (x y : I → ℕ → Λ) : Prop :=
  (∀ i, Function.Injective (x i)) ∧ (∀ i, Function.Injective (y i)) ∧ (∀ i n m, x i n ≠ y i m) ∧
  (¬ ∃ f : I → Λ, (∀ i, (∃ n, f i = x i n) ∨ ∃ n, f i = y i n) ∧ ∀ l, {i | f i = l}.Finite) ∧
  (∀ J : Set I, Cardinal.mk J < vertexCardinal → ∃ ρ : I → Ordinal.{0}, Function.Injective ρ ∧
    ∀ i ∈ J, {n | ∃ j ∈ J, ρ j < ρ i ∧ ((∃ m, x i n = x j m) ∨ ∃ m, x i n = y j m)}.Finite ∨
      {n | ∃ j ∈ J, ρ j < ρ i ∧ ((∃ m, y i n = x j m) ∨ ∃ m, y i n = y j m)}.Finite)


def phiOut (d : ℕ) (v u : ℕ × ℕ) : ℕ := if u.1 = v.1 ∧ u.2 < v.2 + d then u.2 - v.2 - 1 else d - 1

def phiIn (d : ℕ) (v u : ℕ × ℕ) : ℕ :=
  if u.1 = v.1 then (if v.2 < u.2 + d then v.2 - u.2 - 1 else 2 * d - 2) else u.2 - d * d - v.2 * d + v.2

theorem dd {d : ℕ} (hd : 1 ≤ d) : d ≤ d * d := by nlinarith

theorem out_lt {d : ℕ} (hd : 1 ≤ d) {v u : ℕ × ℕ} (h : LatN d v u) : phiOut d v u < d := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold phiOut
  split_ifs <;> omega

theorem out_inj {d : ℕ} (hd : 1 ≤ d) {v u u' : ℕ × ℕ} (h : LatN d v u) (h' : LatN d v u')
    (he : phiOut d v u = phiOut d v u') : u = u' := by
  obtain ⟨m, p⟩ := v
  obtain ⟨m1, p1⟩ := u
  obtain ⟨m2, p2⟩ := u'
  obtain ⟨a1, a2, a3⟩ := h
  obtain ⟨b1, b2, b3⟩ := h'
  have hL := dd hd
  simp only [phiOut] at *
  rcases a3 with a3 | a3 | ⟨a3, r, a4, a5⟩ <;> rcases b3 with b3 | b3 | ⟨b3, r', b4, b5⟩
  · split_ifs at he <;> (ext <;> simp only <;> omega)
  · split_ifs at he <;> (ext <;> simp only <;> omega)
  · split_ifs at he <;> (ext <;> simp only <;> omega)
  · split_ifs at he <;> (ext <;> simp only <;> omega)
  · ext <;> simp only <;> omega
  · omega
  · split_ifs at he <;> (ext <;> simp only <;> omega)
  · omega
  · have := uniq_dm (d := d) (j := p1) (r := r) (j' := p2) (r' := r') (by omega) (by omega) (by omega)
    ext <;> simp only <;> omega

theorem hl_lt {d : ℕ} {v : ℕ × ℕ} {c : ℕ} (h : HL d v c) : c < d := by
  obtain ⟨h1, h2 | h2⟩ := h <;> omega

theorem out_leaf {d : ℕ} (hd : 1 ≤ d) {v u : ℕ × ℕ} {c : ℕ} (h : LatN d v u) (h' : HL d v c) :
    phiOut d v u ≠ c := by
  obtain ⟨m, p⟩ := v
  obtain ⟨m1, p1⟩ := u
  obtain ⟨a1, a2, a3⟩ := h
  obtain ⟨b1, b2⟩ := h'
  have hL := dd hd
  simp only [phiOut] at *
  rcases a3 with a3 | a3 | ⟨a3, r, a4, a5⟩
  · rw [if_pos (by omega)]; omega
  · rw [if_neg (by omega)]; omega
  · rw [if_neg (by omega)]
    rcases b2 with b2 | b2
    · omega
    · exact absurd ⟨p1, r, a4, a5⟩ b2.2.2

theorem in_lt {d : ℕ} (hd : 1 ≤ d) {v u : ℕ × ℕ} (h : LatN d u v) :
    phiIn d v u + 1 < d ∨ (phiIn d v u = 2 * d - 2 ∧ v.1 % 3 = 2) := by
  obtain ⟨m, p⟩ := v
  obtain ⟨m1, p1⟩ := u
  obtain ⟨a1, a2, a3⟩ := h
  have hL := dd hd
  simp only [phiIn] at *
  rcases a3 with a3 | a3 | ⟨a3, r, a4, a5⟩
  · rw [if_pos (by omega), if_pos (by omega)]; omega
  · rw [if_pos (by omega), if_neg (by omega)]; omega
  · rw [if_neg (by omega)]; omega

theorem in_inj {d : ℕ} (hd : 1 ≤ d) {v u u' : ℕ × ℕ} (h : LatN d u v) (h' : LatN d u' v)
    (he : phiIn d v u = phiIn d v u') : u = u' := by
  obtain ⟨m, p⟩ := v
  obtain ⟨m1, p1⟩ := u
  obtain ⟨m2, p2⟩ := u'
  obtain ⟨a1, a2, a3⟩ := h
  obtain ⟨b1, b2, b3⟩ := h'
  have hL := dd hd
  simp only [phiIn] at *
  rcases a3 with a3 | a3 | ⟨a3, r, a4, a5⟩ <;> rcases b3 with b3 | b3 | ⟨b3, r', b4, b5⟩ <;>
    (ext <;> simp only <;> split_ifs at he <;> omega)

/-- many neighbours in the same or preceding layer -/
theorem psi_exists {d : ℕ} (hd : 1 ≤ d) (m p : ℕ) (hm : 3 ≤ m) (hp : p < 2 * (d * d)) :
    ∃ ψ : ℕ → (ℕ × ℕ) ⊕ ℕ, (∀ s < 2 * d - 1, (∀ u, ψ s = Sum.inl u →
      (LatN d u (m, p) ∨ LatN d (m, p) u) ∧ (u.1 / 3 = m / 3 ∨ u.1 / 3 + 1 = m / 3)) ∧
      ∀ c, ψ s = Sum.inr c → HL d (m, p) c) ∧
      ∀ s < 2 * d - 1, ∀ s' < 2 * d - 1, ψ s = ψ s' → s = s' := by
  have hL := dd hd
  obtain ⟨o, ho1, ho2, ho3⟩ : ∃ o : (ℕ × ℕ) ⊕ ℕ, (∀ u, o = Sum.inl u →
      (LatN d u (m, p) ∨ LatN d (m, p) u) ∧ (u.1 / 3 = m / 3 ∨ u.1 / 3 + 1 = m / 3)) ∧
      (∀ c, o = Sum.inr c → HL d (m, p) c ∧ c + 1 = d) ∧
      ∀ u, o = Sum.inl u → u.1 = m + 1 ∨ (u.1 = m ∧ (u.2 + d ≤ p ∨ p + d ≤ u.2)) := by
    by_cases h2 : m % 3 = 2
    · by_cases h3 : p < d * d
      · refine ⟨Sum.inl (m, p + d * d), ?_, by simp, ?_⟩
        · rintro u ⟨rfl⟩
          exact ⟨Or.inr ⟨hp, by simp only; omega, Or.inr (Or.inl ⟨rfl, h2, rfl⟩)⟩, Or.inl rfl⟩
        · rintro u ⟨rfl⟩
          right; exact ⟨rfl, Or.inr (by simp only; omega)⟩
      · refine ⟨Sum.inl (m, p - d * d), ?_, by simp, ?_⟩
        · rintro u ⟨rfl⟩
          exact ⟨Or.inl ⟨by simp only; omega, hp, Or.inr (Or.inl ⟨rfl, h2, by simp only; omega⟩)⟩, Or.inl rfl⟩
        · rintro u ⟨rfl⟩
          right; exact ⟨rfl, Or.inl (by simp only; omega)⟩
    · by_cases h3 : ∃ j r, p = d * d + j * d + r ∧ r + j + 1 < d
      · obtain ⟨j, r, h3, h4⟩ := h3
        refine ⟨Sum.inl (m + 1, j), ?_, by simp, ?_⟩
        · rintro u ⟨rfl⟩
          exact ⟨Or.inr ⟨hp, by simp only; omega, Or.inr (Or.inr ⟨rfl, r, h3, h4⟩)⟩,
            Or.inl (by simp only; omega)⟩
        · rintro u ⟨rfl⟩; left; rfl
      · refine ⟨Sum.inr (d - 1), by simp, ?_, by simp⟩
        rintro c ⟨rfl⟩
        exact ⟨⟨hp, Or.inr ⟨by omega, h2, h3⟩⟩, by omega⟩
  refine ⟨fun s => if s + 1 < d then (if s < p then Sum.inl (m, p - 1 - s) else
      Sum.inl (m - 1, d * d + p * d + (s - p))) else if s + 2 < 2 * d then
      (if p + (s + 1 - d) + 1 < 2 * (d * d) then Sum.inl (m, p + (s + 1 - d) + 1)
        else Sum.inr (s + 1 - d)) else o, ?_, ?_⟩
  · intro s hs
    constructor
    · intro u hu
      dsimp only at hu
      split_ifs at hu with h1 h2 h3 h4
      · obtain rfl := Sum.inl.inj hu
        exact ⟨Or.inl ⟨by simp only; omega, hp, Or.inl ⟨rfl, by simp only; omega, by simp only; omega⟩⟩,
          Or.inl rfl⟩
      · obtain rfl := Sum.inl.inj hu
        have := dsrc_lt (d := d) (j := p) (r := s - p) (by omega)
        exact ⟨Or.inl ⟨by simp only; omega, hp, Or.inr (Or.inr ⟨by simp only; omega, s - p, rfl,
          by simp only; omega⟩)⟩, by simp only; omega⟩
      · obtain rfl := Sum.inl.inj hu
        exact ⟨Or.inr ⟨hp, by simp only; omega, Or.inl ⟨rfl, by simp only; omega, by simp only; omega⟩⟩,
          Or.inl rfl⟩
      · exact ho1 u hu
    · intro c hc
      dsimp only at hc
      split_ifs at hc with h1 h2 h3 h4
      · obtain rfl := Sum.inr.inj hc
        exact ⟨hp, Or.inl ⟨by omega, by simp only; omega⟩⟩
      · exact (ho2 c hc).1
  · intro s hs s' hs' he
    dsimp only at he
    rcases o with ⟨a, b⟩ | c
    · have h5 := ho3 _ rfl
      simp only at h5
      split_ifs at he <;> simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at he <;> omega
    · have h5 := (ho2 _ rfl).2
      split_ifs at he <;> simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at he <;> omega

theorem psi_block {d : ℕ} (hd : 1 ≤ d) (p : ℕ) (hp : p < 2 * (d * d)) :
    ∃ ψ : ℕ → ℕ, (∀ s < d, ψ s < 2 * (d * d) ∧ (LatN d (2, ψ s) (2, p) ∨ LatN d (2, p) (2, ψ s))) ∧
      ∀ s < d, ∀ s' < d, ψ s = ψ s' → s = s' := by
  have hL := dd hd
  by_cases h : p < d * d
  · refine ⟨fun s => if s + 1 < d then p + s + 1 else p + d * d, fun s hs => ?_, fun s hs s' hs' he => ?_⟩
    · dsimp only
      split_ifs with h1
      · exact ⟨by omega, Or.inr ⟨hp, by simp only; omega, Or.inl ⟨rfl, by simp only; omega, by simp only; omega⟩⟩⟩
      · exact ⟨by omega, Or.inr ⟨hp, by simp only; omega, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩⟩
    · dsimp only at he
      split_ifs at he <;> omega
  · refine ⟨fun s => if s + 1 < d then p - 1 - s else p - d * d, fun s hs => ?_, fun s hs s' hs' he => ?_⟩
    · dsimp only
      split_ifs with h1
      · exact ⟨by omega, Or.inl ⟨by simp only; omega, hp, Or.inl ⟨rfl, by simp only; omega, by simp only; omega⟩⟩⟩
      · exact ⟨by omega, Or.inl ⟨by simp only; omega, hp, Or.inr (Or.inl ⟨rfl, rfl, by simp only; omega⟩)⟩⟩
    · dsimp only at he
      split_ifs at he <;> omega

theorem exists_last {V : Type} (r : V → V → Prop) (hr : IsWellOrder V r) (A : Set V) (hA : A.Finite)
    (hne : A.Nonempty) : ∃ z ∈ A, ∀ u ∈ A, u ≠ z → r u z := by
  induction A, hA using Set.Finite.induction_on with
  | empty => exact absurd hne (by simp)
  | @insert a B haB hB ih =>
    by_cases hBn : B.Nonempty
    · obtain ⟨z, hz, h⟩ := ih hBn
      rcases trichotomous_of r a z with h1 | h1 | h1
      · refine ⟨z, Or.inr hz, ?_⟩
        rintro u (rfl | hu) hne
        · exact h1
        · exact h u hu hne
      · exact absurd (h1 ▸ hz) haB
      · refine ⟨a, Or.inl rfl, ?_⟩
        rintro u (rfl | hu) hne
        · exact absurd rfl hne
        · by_cases huz : u = z
          · rw [huz]; exact h1
          · exact trans_of r (h u hu huz) h1
    · rw [Set.not_nonempty_iff_eq_empty] at hBn
      subst hBn
      refine ⟨a, Or.inl rfl, ?_⟩
      rintro u (rfl | hu) hne
      · exact absurd rfl hne
      · exact absurd hu (by simp)

def lab {I Λ : Type} (x y : I → ℕ → Λ) (i : I) (m p c : ℕ) : Λ :=
  if m % 3 = 0 then x i (Nat.pair m (Nat.pair p c)) else y i (Nat.pair m (Nat.pair p c))

theorem lab_inj {I Λ : Type} {x y : I → ℕ → Λ} (hF : Fam I Λ x y) (i : I) {m p c m' p' c' : ℕ}
    (h : lab x y i m p c = lab x y i m' p' c') : m = m' ∧ p = p' ∧ c = c' := by
  unfold lab at h
  have key : ∀ {a b : ℕ}, a = b → True := fun _ => trivial
  have fin : Nat.pair m (Nat.pair p c) = Nat.pair m' (Nat.pair p' c') → m = m' ∧ p = p' ∧ c = c' := by
    intro h
    rw [Nat.pair_eq_pair, Nat.pair_eq_pair] at h
    exact h
  split_ifs at h
  · exact fin (hF.1 i h)
  · exact absurd h (hF.2.2.1 i _ _)
  · exact absurd h.symm (hF.2.2.1 i _ _)
  · exact fin (hF.2.1 i h)

theorem global_upper {I Λ : Type} {x y : I → ℕ → Λ} (hF : Fam I Λ x y) {d : ℕ} (hd : 1 ≤ d) :
    AdmitsOrder (GG d hd x y) ((2 * d - 1 + 1 : ℕ) : Cardinal.{0}) := by
  classical
  let w : Λ → Ordinal.{0} := fun i => Ordinal.typein (α := Λ) WellOrderingRel i
  have hw : Function.Injective w := Ordinal.typein_injective _
  let w' : I → Ordinal.{0} := fun i => Ordinal.typein (α := I) WellOrderingRel i
  have hw' : Function.Injective w' := Ordinal.typein_injective _
  let key : (I × ℕ × ℕ) ⊕ Λ → ℕ ×ₗ Ordinal.{0} ×ₗ ℕ ×ₗ ℕ := fun v => match v with
    | Sum.inl (i, m, p) => toLex (1, toLex (w' i, toLex (m, p)))
    | Sum.inr l => toLex (0, toLex (w l, toLex (0, 0)))
  refine admits_of_key _ key ?_ (2 * d - 1) ?_
  · rintro (⟨i, m, p⟩ | l) (⟨i', m', p'⟩ | l') h
    · simp only [key, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
      obtain ⟨-, h1, h2, h3⟩ := h
      rw [hw' h1, h2, h3]
    · simp [key] at h
    · simp [key] at h
    · simp only [key, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
      rw [hw h.2.1]
  · rintro (⟨i, m, p⟩ | l)
    · let φ : (I × ℕ × ℕ) ⊕ Λ → ℕ := fun u => match u with
        | Sum.inl (_, u) => phiIn d (m, p) u
        | Sum.inr l => if h : ∃ c, HL d (m, p) c ∧ l = lab x y i m p c then d - 1 + h.choose else 0
      have hlat : ∀ i' u, key (Sum.inl (i', u)) < key (Sum.inl (i, m, p)) →
          (GG d hd x y).Adj (Sum.inl (i', u)) (Sum.inl (i, m, p)) → i' = i ∧ LatN d u (m, p) := by
        rintro i' ⟨m', p'⟩ h1 ⟨h2, h3⟩
        simp only at h2 h3
        subst h2
        refine ⟨rfl, h3.resolve_right fun h4 => ?_⟩
        simp only [key, Prod.Lex.toLex_lt_toLex, lt_irrefl, true_and, false_or] at h1
        obtain ⟨-, -, h5⟩ := h4
        simp only at h5
        omega
      have hleaf : ∀ l, (GG d hd x y).Adj (Sum.inr l) (Sum.inl (i, m, p)) →
          ∃ c, HL d (m, p) c ∧ l = lab x y i m p c ∧ φ (Sum.inr l) = d - 1 + c := by
        rintro l ⟨c, h1, h2⟩
        have h : ∃ c, HL d (m, p) c ∧ l = lab x y i m p c := ⟨c, h1, h2⟩
        exact ⟨h.choose, h.choose_spec.1, h.choose_spec.2, by simp only [φ, dif_pos h]⟩
      have hmix : ∀ u c, LatN d u (m, p) → HL d (m, p) c → phiIn d (m, p) u ≠ d - 1 + c := by
        intro u c h1 h2 h3
        have h4 := hl_lt h2
        rcases in_lt hd h1 with h5 | ⟨h5, h6⟩
        · omega
        · obtain ⟨-, h7 | h7⟩ := h2
          · omega
          · exact h7.2.1 h6
      refine ⟨φ, ?_, ?_⟩
      · rintro (⟨i', u⟩ | l) h1 h2
        · have h3 := in_lt hd (hlat i' u h1 h2).2
          show phiIn d (m, p) u < _
          omega
        · obtain ⟨c, h3, -, h4⟩ := hleaf l h2
          rw [h4]
          have := hl_lt h3
          omega
      · rintro (⟨i1, u⟩ | l) (⟨i2, u'⟩ | l') h1 h2 h3 h4 h5
        · obtain ⟨rfl, h6⟩ := hlat _ _ h1 h2
          obtain ⟨rfl, h7⟩ := hlat _ _ h3 h4
          rw [in_inj hd h6 h7 h5]
        · obtain ⟨rfl, h6⟩ := hlat _ _ h1 h2
          obtain ⟨c, h7, -, h8⟩ := hleaf _ h4
          rw [h8] at h5
          exact absurd h5 (hmix _ _ h6 h7)
        · obtain ⟨rfl, h6⟩ := hlat _ _ h3 h4
          obtain ⟨c, h7, -, h8⟩ := hleaf _ h2
          rw [h8] at h5
          exact absurd h5.symm (hmix _ _ h6 h7)
        · obtain ⟨c, -, h7, h8⟩ := hleaf _ h2
          obtain ⟨c', -, h7', h8'⟩ := hleaf _ h4
          rw [h8, h8'] at h5
          have : c = c' := by omega
          rw [h7, h7', this]
    · refine ⟨fun _ => 0, fun _ _ _ => (show 0 < 2 * d - 1 by omega), ?_⟩
      have : ∀ u, key u < key (Sum.inr l) → (GG d hd x y).Adj u (Sum.inr l) → False := by
        rintro (⟨i, m, p⟩ | l') h1 h2
        · simp [key, Prod.Lex.toLex_lt_toLex] at h1
        · exact h2
      intro u _ h1 h2
      exact (this u h1 h2).elim

theorem global_lower {I Λ : Type} {x y : I → ℕ → Λ} (hF : Fam I Λ x y) {d : ℕ} (hd : 1 ≤ d)
    (n : ℕ) (hn : n < 2 * d) : ¬ AdmitsOrder (GG d hd x y) (n : Cardinal.{0}) := by
  classical
  rintro ⟨r, hr, h⟩
  have hL := dd hd
  have hlate : ∀ i, ∃ m p c, HL d (m, p) c ∧ r (Sum.inl (i, m, p)) (Sum.inr (lab x y i m p c)) := by
    intro i
    by_contra hcon
    push Not at hcon
    have hearly : ∀ m p c, HL d (m, p) c → r (Sum.inr (lab x y i m p c)) (Sum.inl (i, m, p)) := by
      intro m p c h1
      rcases trichotomous_of r (Sum.inl (i, m, p)) (Sum.inr (lab x y i m p c)) with h2 | h2 | h2
      · exact absurd h2 (hcon m p c h1)
      · cases h2
      · exact h2
    let Vn : ℕ → Set ((I × ℕ × ℕ) ⊕ Λ) := fun n =>
      (fun q : ℕ × ℕ => Sum.inl (i, q)) '' {q | q.1 / 3 = n ∧ q.2 < 2 * (d * d)}
    have hVf : ∀ n, (Vn n).Finite := by
      intro n
      refine Set.Finite.image _ (((Set.finite_lt_nat (3 * n + 3)).prod
        (Set.finite_lt_nat (2 * (d * d)))).subset ?_)
      rintro ⟨a, b⟩ ⟨h1, h2⟩
      simp only at h1 h2
      exact ⟨by simp only [Set.mem_setOf_eq]; omega, h2⟩
    have hz : ∀ n, ∃ z : ℕ × ℕ, (z.1 / 3 = n ∧ z.2 < 2 * (d * d)) ∧ ∀ u : ℕ × ℕ, u.1 / 3 = n →
        u.2 < 2 * (d * d) → u ≠ z → r (Sum.inl (i, u)) (Sum.inl (i, z)) := by
      intro n
      obtain ⟨_, ⟨z, hz, rfl⟩, h1⟩ := exists_last r hr (Vn n) (hVf n)
        ⟨_, (3 * n, 0), ⟨by simp only; omega, by simp only; omega⟩, rfl⟩
      refine ⟨z, hz, fun u h2 h3 h4 => h1 _ ⟨u, ⟨h2, h3⟩, rfl⟩ fun h5 => h4 ?_⟩
      simpa using h5
    choose z hz1 hz2 using hz
    have hdesc : ∀ n, r (Sum.inl (i, z (n + 1))) (Sum.inl (i, z n)) := by
      intro N
      rcases trichotomous_of r (Sum.inl (i, z (N + 1))) (Sum.inl (i, z N)) with h2 | h2 | h2
      · exact h2
      · have h3 : z (N + 1) = z N := by simpa using h2
        have h4 := (hz1 (N + 1)).1
        have h5 := (hz1 N).1
        rw [h3] at h4
        omega
      · exfalso
        obtain ⟨ψ, h3, h4⟩ := psi_exists hd (z (N + 1)).1 (z (N + 1)).2
          (by have := (hz1 (N + 1)).1; omega) (hz1 (N + 1)).2
        let g : (ℕ × ℕ) ⊕ ℕ → (I × ℕ × ℕ) ⊕ Λ := fun a => match a with
          | Sum.inl u => Sum.inl (i, u)
          | Sum.inr c => Sum.inr (lab x y i (z (N + 1)).1 (z (N + 1)).2 c)
        have hg : Function.Injective g := by
          rintro (u | c) (u' | c') h5
          · simp only [g, Sum.inl.injEq, Prod.mk.injEq, true_and] at h5; rw [h5]
          · cases h5
          · cases h5
          · rw [(lab_inj hF i (Sum.inr.inj h5)).2.2]
        have h6 := le_card_of (fun u => r u (Sum.inl (i, z (N + 1))) ∧
          (GG d hd x y).Adj u (Sum.inl (i, z (N + 1)))) (2 * d - 1) (fun s => g (ψ s)) (by
            intro s hs
            have h7 := h3 s hs
            rcases hψ : ψ s with u | c
            · obtain ⟨h8, h9⟩ := h7.1 u hψ
              have hu2 : u.2 < 2 * (d * d) := by
                rcases h8 with h8 | h8
                · exact h8.1
                · exact h8.2.1
              refine ⟨?_, rfl, h8⟩
              show r (Sum.inl (i, u)) _
              have h10 := (hz1 (N + 1)).1
              rcases h9 with h9 | h9
              · refine hz2 (N + 1) u (h9.trans h10) hu2 ?_
                rintro rfl
                rcases h8 with h8 | h8 <;> exact lat_irr d hd _ h8
              · by_cases h11 : u = z N
                · rw [h11]; exact h2
                · exact trans_of r (hz2 N u (by omega) hu2 h11) h2
            · have h8 := h7.2 c hψ
              exact ⟨hearly _ _ _ h8, c, h8, rfl⟩)
          (fun s hs s' hs' h5 => h4 s hs s' hs' (hg h5))
        have h7 := lt_of_le_of_lt h6 (h _)
        have h8 : 2 * d - 1 < n := by exact_mod_cast h7
        omega
    obtain ⟨_, ⟨N, rfl⟩, h1⟩ := hr.wf.has_min (Set.range fun n => (Sum.inl (i, z n) : (I × ℕ × ℕ) ⊕ Λ))
      ⟨_, 0, rfl⟩
    exact h1 _ ⟨N + 1, rfl⟩ (hdesc N)
  choose m p c h1 h2 using hlate
  refine hF.2.2.2.1 ⟨fun i => lab x y i (m i) (p i) (c i), fun i => ?_, fun l => ?_⟩
  · by_cases h3 : m i % 3 = 0
    · exact Or.inl ⟨_, if_pos h3⟩
    · exact Or.inr ⟨_, if_neg h3⟩
  · have h3 := (h (Sum.inr l)).trans (Cardinal.nat_lt_aleph0 n)
    rw [Cardinal.lt_aleph0_iff_finite] at h3
    refine Set.finite_coe_iff.1 (Finite.of_injective (β := {u // r u (Sum.inr l) ∧
      (GG d hd x y).Adj u (Sum.inr l)}) (fun i => ⟨Sum.inl (i.1, m i.1, p i.1), ?_, ?_⟩) ?_)
    · have := h2 i.1
      rwa [show lab x y i.1 (m i.1) (p i.1) (c i.1) = l from i.2] at this
    · exact ⟨c i.1, h1 i.1, i.2.symm⟩
    · intro i j hij
      have := Sum.inl.inj (congrArg Subtype.val hij)
      exact Subtype.ext (congrArg Prod.fst this)


theorem local_bound {I Λ : Type} {x y : I → ℕ → Λ} (hF : Fam I Λ x y) {d : ℕ} (hd : 1 ≤ d)
    (S : Set ((I × ℕ × ℕ) ⊕ Λ)) (hS : Cardinal.mk S < vertexCardinal) :
    AdmitsOrder ((GG d hd x y).induce S) ((d + 1 : ℕ) : Cardinal.{0}) := by
  classical
  let J : Set I := {i | ∃ u, Sum.inl (i, u) ∈ S}
  have hJ : Cardinal.mk J < vertexCardinal := by
    refine lt_of_le_of_lt ?_ hS
    refine Cardinal.mk_le_of_injective (f := fun i : J => (⟨Sum.inl (i.1, i.2.choose), i.2.choose_spec⟩ : S)) ?_
    intro i j hij
    have := Sum.inl.inj (congrArg Subtype.val hij)
    exact Subtype.ext (congrArg Prod.fst this)
  obtain ⟨ρ, hρ, hρ2⟩ := hF.2.2.2.2 J hJ
  let sm : I → Λ → Prop := fun j l => (∃ m, l = x j m) ∨ ∃ m, l = y j m
  have hlabm : ∀ i m p c, sm i (lab x y i m p c) := by
    intro i m p c
    by_cases h : m % 3 = 0
    · exact Or.inl ⟨_, if_pos h⟩
    · exact Or.inr ⟨_, if_neg h⟩
  have hside : ∀ i, ∃ t M, i ∈ J → ((t = 0 ∨ t = 1) ∧ M % 3 = t ∧ ∀ m p c, M ≤ m → m % 3 = t →
      ¬ ∃ j ∈ J, ρ j < ρ i ∧ sm j (lab x y i m p c)) := by
    intro i
    by_cases hi : i ∈ J
    · rcases hρ2 i hi with h | h
      · obtain ⟨b, hb⟩ := h.bddAbove
        refine ⟨0, 3 * (b + 1), fun _ => ⟨Or.inl rfl, by omega, fun m p c hm hm3 hc => ?_⟩⟩
        unfold lab at hc
        rw [if_pos hm3] at hc
        have h1 := hb hc
        have h2 := Nat.left_le_pair m (Nat.pair p c)
        omega
      · obtain ⟨b, hb⟩ := h.bddAbove
        refine ⟨1, 3 * (b + 1) + 1, fun _ => ⟨Or.inr rfl, by omega, fun m p c hm hm3 hc => ?_⟩⟩
        unfold lab at hc
        rw [if_neg (by omega)] at hc
        have h1 := hb hc
        have h2 := Nat.left_le_pair m (Nat.pair p c)
        omega
    · exact ⟨0, 0, fun h => absurd h hi⟩
  choose t M htM using hside
  have hfst : ∀ l, ∃ i, (∃ j ∈ J, sm j l) → (i ∈ J ∧ sm i l ∧ ∀ j ∈ J, sm j l → ρ i ≤ ρ j) := by
    intro l
    by_cases h : ∃ j ∈ J, sm j l
    · obtain ⟨j, hj, hl⟩ := h
      obtain ⟨_, ⟨i, hi, rfl⟩, h1⟩ := WellFounded.has_min Ordinal.lt_wf (ρ '' {j | j ∈ J ∧ sm j l})
        ⟨_, j, ⟨hj, hl⟩, rfl⟩
      exact ⟨i, fun _ => ⟨hi.1, hi.2, fun j hj hl => not_lt.1 (h1 _ ⟨j, ⟨hj, hl⟩, rfl⟩)⟩⟩
    · by_cases hI : Nonempty I
      · exact ⟨hI.some, fun h' => absurd h' h⟩
      · by_contra hc
        have : IsEmpty ((I × ℕ × ℕ) ⊕ Λ) → False := fun _ => hc (by
          exact (IsEmpty.false (α := (I × ℕ × ℕ) ⊕ Λ) (Sum.inr l)).elim)
        exact hF.2.2.2.1 ⟨fun i => (hI ⟨i⟩).elim, fun i => (hI ⟨i⟩).elim, fun l =>
          Set.finite_empty.subset (fun i _ => (hI ⟨i⟩).elim)⟩
  choose fs hfs using hfst
  let w : Λ → Ordinal.{0} := fun i => Ordinal.typein (α := Λ) WellOrderingRel i
  have hw : Function.Injective w := Ordinal.typein_injective _
  let del : Λ → Prop := fun l => (∃ j ∈ J, sm j l) ∧
    ∃ m p c, mkd (t (fs l)) (M (fs l)) m ∧ l = lab x y (fs l) m p c
  let key : (I × ℕ × ℕ) ⊕ Λ → Ordinal.{0} ×ₗ ℕ ×ₗ W0 ×ₗ Ordinal.{0} := fun v => match v with
    | Sum.inl (i, u) => toLex (ρ i, toLex (1, toLex (kc d (t i) (M i) u, 0)))
    | Sum.inr l => toLex (if ∃ j ∈ J, sm j l then ρ (fs l) else 0,
        toLex (if del l then 2 else 0, toLex (kc d 0 0 (0, 0), w l)))
  have hkinj : ∀ a ∈ S, ∀ b ∈ S, key a = key b → a = b := by
    rintro (⟨i, u⟩ | l) ha (⟨i', u'⟩ | l') hb h
    · simp only [key, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
      obtain ⟨h1, -, h2, -⟩ := h
      obtain rfl := hρ h1
      rw [kc_inj d _ _ (htM i ⟨u, ha⟩).2.1 h2]
    · simp only [key, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
      have := h.2.1
      split_ifs at this
      all_goals omega
    · simp only [key, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
      have := h.2.1
      split_ifs at this
      all_goals omega
    · simp only [key, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
      rw [hw h.2.2.2]
  refine admits_of_key _ (fun v : S => key v.1) (fun a b h => Subtype.ext (hkinj _ a.2 _ b.2 h)) d ?_
  rintro ⟨⟨i, m, p⟩ | l, hv⟩
  · have hi : i ∈ J := ⟨_, hv⟩
    obtain ⟨ht01, hMt, hnew⟩ := htM i hi
    -- core neighbours
    have hcore : ∀ i' u, key (Sum.inl (i', u)) < key (Sum.inl (i, m, p)) →
        (GG d hd x y).Adj (Sum.inl (i', u)) (Sum.inl (i, m, p)) →
        i' = i ∧ kc d (t i) (M i) u < kc d (t i) (M i) (m, p) ∧ (LatN d u (m, p) ∨ LatN d (m, p) u) := by
      rintro i' u h1 ⟨h2, h3⟩
      simp only at h2 h3
      subst h2
      refine ⟨rfl, ?_, h3⟩
      simp only [key, Prod.Lex.toLex_lt_toLex, lt_irrefl, true_and, false_or, and_false, or_false] at h1
      exact h1
    by_cases hmk : mkd (t i) (M i) m
    · -- marked block
      have hnolab : ∀ l', key (Sum.inr l') < key (Sum.inl (i, m, p)) →
          ¬ (GG d hd x y).Adj (Sum.inr l') (Sum.inl (i, m, p)) := by
        rintro l' h1 ⟨c, h2, h3⟩
        have h3 : l' = lab x y i m p c := h3
        have hex : ∃ j ∈ J, sm j l' := ⟨i, hi, by rw [h3]; exact hlabm i m p c⟩
        obtain ⟨g1, g2, g3⟩ := hfs l' hex
        have hfi : fs l' = i := by
          have h4 := g3 i hi (by rw [h3]; exact hlabm i m p c)
          rcases h4.eq_or_lt with h4 | h4
          · exact hρ h4
          · exact absurd ⟨fs l', g1, h4, by rw [← h3]; exact g2⟩ (hnew m p c hmk.1 hmk.2)
        have hdel : del l' := ⟨hex, m, p, c, by rw [hfi]; exact hmk, by rw [hfi]; exact h3⟩
        simp only [key, if_pos hex, if_pos hdel, hfi, Prod.Lex.toLex_lt_toLex, lt_irrefl, true_and,
          false_or] at h1
        omega
      have hcore2 : ∀ i' u, key (Sum.inl (i', u)) < key (Sum.inl (i, m, p)) →
          (GG d hd x y).Adj (Sum.inl (i', u)) (Sum.inl (i, m, p)) →
          i' = i ∧ (LatN d u (m, p) ∧ phiIn d (m, p) u + 1 < d ∨ LatN d (m, p) u ∧ u.1 = m + 1) := by
        intro i' u h1 h2
        obtain ⟨h3, h4, h5⟩ := hcore i' u h1 h2
        refine ⟨h3, ?_⟩
        rcases h5 with h5 | h5
        · left
          refine ⟨h5, ?_⟩
          rcases in_lt hd h5 with h6 | ⟨-, h6⟩
          · exact h6
          · have := hmk.2
            simp only at h6
            omega
        · right
          refine ⟨h5, ?_⟩
          obtain ⟨h6, h7, h8⟩ := h5
          have h9 : u.1 = m → u.2 < p := fun h => kc_mk d (t i) (M i) u (m, p) (by rw [h]; exact hmk) h h4
          simp only at h8
          rcases h8 with h8 | h8 | h8
          · have := h9 h8.1.symm; omega
          · have := h9 h8.1.symm; omega
          · exact h8.1
      let φ : S → ℕ := fun u => match u.1 with
        | Sum.inl (_, u) => if u.1 = m + 1 then d - 1 else phiIn d (m, p) u
        | Sum.inr _ => 0
      have hin1 : ∀ u, LatN d u (m, p) → u.1 ≠ m + 1 := by
        rintro u ⟨-, -, h⟩
        simp only at h
        omega
      refine ⟨φ, ?_, ?_⟩
      · rintro ⟨⟨i', u⟩ | l, hu⟩ h1 h2
        · obtain ⟨-, h3 | h3⟩ := hcore2 i' u h1 h2
          · show (if u.1 = m + 1 then d - 1 else phiIn d (m, p) u) < d
            split_ifs <;> omega
          · show (if u.1 = m + 1 then d - 1 else phiIn d (m, p) u) < d
            rw [if_pos h3.2]; omega
        · exact absurd h2 (hnolab l h1)
      · rintro ⟨⟨i1, u⟩ | l, hu⟩ ⟨⟨i2, u'⟩ | l', hu'⟩ h1 h2 h3 h4 h5
        · obtain ⟨rfl, h6⟩ := hcore2 _ _ h1 h2
          obtain ⟨rfl, h7⟩ := hcore2 _ _ h3 h4
          have h5 : (if u.1 = m + 1 then d - 1 else phiIn d (m, p) u) =
            (if u'.1 = m + 1 then d - 1 else phiIn d (m, p) u') := h5
          have : u = u' := by
            rcases h6 with h6 | h6 <;> rcases h7 with h7 | h7
            · rw [if_neg (hin1 _ h6.1), if_neg (hin1 _ h7.1)] at h5
              exact in_inj hd h6.1 h7.1 h5
            · rw [if_neg (hin1 _ h6.1), if_pos h7.2] at h5
              omega
            · rw [if_pos h6.2, if_neg (hin1 _ h7.1)] at h5
              omega
            · refine out_inj hd h6.1 h7.1 ?_
              unfold phiOut
              rw [if_neg (by simp only; omega), if_neg (by simp only; omega)]
          subst this
          rfl
        · exact absurd h4 (hnolab _ h3)
        · exact absurd h2 (hnolab _ h1)
        · exact absurd h2 (hnolab _ h1)
    · -- unmarked block
      have hcore2 : ∀ i' u, key (Sum.inl (i', u)) < key (Sum.inl (i, m, p)) →
          (GG d hd x y).Adj (Sum.inl (i', u)) (Sum.inl (i, m, p)) → i' = i ∧ LatN d (m, p) u := by
        intro i' u h1 h2
        obtain ⟨h3, h4, h5⟩ := hcore i' u h1 h2
        exact ⟨h3, h5.resolve_left (kc_un d (t i) (M i) hMt u (m, p) hd hmk h4)⟩
      let φ : S → ℕ := fun u => match u.1 with
        | Sum.inl (_, u) => phiOut d (m, p) u
        | Sum.inr l => if h : ∃ c, HL d (m, p) c ∧ l = lab x y i m p c then h.choose else 0
      have hleaf : ∀ l, ∀ hl : Sum.inr l ∈ S, (GG d hd x y).Adj (Sum.inr l) (Sum.inl (i, m, p)) →
          ∃ c, HL d (m, p) c ∧ l = lab x y i m p c ∧ φ ⟨Sum.inr l, hl⟩ = c := by
        rintro l hl ⟨c, h1, h2⟩
        have h : ∃ c, HL d (m, p) c ∧ l = lab x y i m p c := ⟨c, h1, h2⟩
        exact ⟨h.choose, h.choose_spec.1, h.choose_spec.2, by simp only [φ, dif_pos h]⟩
      refine ⟨φ, ?_, ?_⟩
      · rintro ⟨⟨i', u⟩ | l, hu⟩ h1 h2
        · exact out_lt hd (hcore2 i' u h1 h2).2
        · obtain ⟨c, h3, -, h4⟩ := hleaf l hu h2
          rw [h4]
          exact hl_lt h3
      · rintro ⟨⟨i1, u⟩ | l, hu⟩ ⟨⟨i2, u'⟩ | l', hu'⟩ h1 h2 h3 h4 h5
        · obtain ⟨rfl, h6⟩ := hcore2 _ _ h1 h2
          obtain ⟨rfl, h7⟩ := hcore2 _ _ h3 h4
          have := out_inj hd h6 h7 h5
          subst this
          rfl
        · obtain ⟨rfl, h6⟩ := hcore2 _ _ h1 h2
          obtain ⟨c, h7, -, h8⟩ := hleaf _ hu' h4
          rw [h8] at h5
          exact absurd h5 (out_leaf hd h6 h7)
        · obtain ⟨rfl, h6⟩ := hcore2 _ _ h3 h4
          obtain ⟨c, h7, -, h8⟩ := hleaf _ hu h2
          rw [h8] at h5
          exact absurd h5.symm (out_leaf hd h6 h7)
        · obtain ⟨c, -, h7, h8⟩ := hleaf _ hu h2
          obtain ⟨c', -, h7', h8'⟩ := hleaf _ hu' h4
          rw [h8, h8'] at h5
          apply Subtype.ext
          show (Sum.inr l : (I × ℕ × ℕ) ⊕ Λ) = Sum.inr l'
          rw [h7, h7', h5]
  · -- label
    have hone : ∀ u ∈ S, key u < key (Sum.inr l) → (GG d hd x y).Adj u (Sum.inr l) →
        ∃ m p c, u = Sum.inl (fs l, m, p) ∧ l = lab x y (fs l) m p c := by
      rintro (⟨i, m, p⟩ | l') hu h1 h2
      · obtain ⟨c, h3, h4⟩ := h2
        have h4 : l = lab x y i m p c := h4
        have hi : i ∈ J := ⟨_, hu⟩
        have hsm : sm i l := by rw [h4]; exact hlabm i m p c
        have hex : ∃ j ∈ J, sm j l := ⟨i, hi, hsm⟩
        obtain ⟨g1, g2, g3⟩ := hfs l hex
        have h5 : fs l = i := by
          apply hρ
          refine le_antisymm (g3 i hi hsm) ?_
          simp only [key, if_pos hex, Prod.Lex.toLex_lt_toLex] at h1
          rcases h1 with h1 | h1
          · exact h1.le
          · exact h1.1.le
        exact ⟨m, p, c, by rw [h5], by rw [h5]; exact h4⟩
      · exact h2.elim
    refine ⟨fun _ => 0, fun _ _ _ => hd, ?_⟩
    rintro ⟨u, hu⟩ ⟨u', hu'⟩ h1 h2 h3 h4 -
    obtain ⟨m, p, c, h5, h6⟩ := hone u hu h1 h2
    obtain ⟨m', p', c', h5', h6'⟩ := hone u' hu' h3 h4
    obtain ⟨h7, h8, -⟩ := lab_inj hF _ (h6.symm.trans h6')
    apply Subtype.ext
    show u = u'
    rw [h5, h5', h7, h8]

theorem block_lower {I Λ : Type} {x y : I → ℕ → Λ} {d : ℕ} (hd : 1 ≤ d) (i : I)
    (S : Set ((I × ℕ × ℕ) ⊕ Λ)) (hSd : S = (fun p : ℕ => Sum.inl (i, 2, p)) '' {p | p < 2 * (d * d)})
    (q : Cardinal.{0}) (h : AdmitsOrder ((GG d hd x y).induce S) q) :
    ((d + 1 : ℕ) : Cardinal.{0}) ≤ q := by
  obtain ⟨r, hr, h⟩ := h
  have hL := dd hd
  have hfin : S.Finite := by rw [hSd]; exact (Set.finite_lt_nat _).image _
  have hm : ∀ p < 2 * (d * d), (Sum.inl (i, 2, p) : (I × ℕ × ℕ) ⊕ Λ) ∈ S := fun p hp => by
    rw [hSd]; exact ⟨p, hp, rfl⟩
  have := hfin.to_subtype
  obtain ⟨⟨z, hzS⟩, -, hz2⟩ := exists_last r hr Set.univ Set.finite_univ
    ⟨⟨_, hm 0 (by omega)⟩, trivial⟩
  have hzS' := hzS
  rw [hSd] at hzS'
  obtain ⟨p, hp, rfl⟩ := hzS'
  obtain ⟨ψ, h1, h2⟩ := psi_block hd p hp
  have h3 := le_card_of (fun u => r u ⟨Sum.inl (i, 2, p), hzS⟩ ∧
    ((GG d hd x y).induce S).Adj u ⟨Sum.inl (i, 2, p), hzS⟩) d
    (fun s => if hs : s < d then ⟨Sum.inl (i, 2, ψ s), hm _ (h1 s hs).1⟩ else ⟨Sum.inl (i, 2, p), hzS⟩)
    (by
      intro s hs
      simp only [dif_pos hs]
      refine ⟨hz2 _ trivial ?_, rfl, (h1 s hs).2⟩
      intro h4
      have h5 : ψ s = p := by simpa using h4
      have h6 := (h1 s hs).2
      rw [h5] at h6
      rcases h6 with h6 | h6 <;> exact lat_irr d hd _ h6)
    (by
      intro s hs s' hs' h4
      simp only [dif_pos hs, dif_pos hs'] at h4
      exact h2 s hs s' hs' (by simpa using h4))
  have h4 := lt_of_le_of_lt h3 (h _)
  by_contra hc
  push Not at hc
  obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.1 (hc.trans (Cardinal.nat_lt_aleph0 _))
  have h5 : n < d + 1 := by exact_mod_cast hc
  have h6 : d < n := by exact_mod_cast h4
  omega


/-- bounding below a limit ordinal -/
theorem bd {γ : Ordinal.{0}} (hγ : ∀ a < γ, a + 1 < γ) {ι : Type} (f : ι → Ordinal.{0})
    (h : Cardinal.mk ι < γ.cof) (hf : ∀ i, f i < γ) : ∃ b < γ, ∀ i, f i < b := by
  refine ⟨(⨆ i, f i) + 1, hγ _ (Ordinal.iSup_lt_of_lt_cof h hf), fun i => ?_⟩
  exact Order.lt_add_one_iff.2 (Ordinal.le_iSup f i)

theorem bdo {γ : Ordinal.{0}} (hγ : ∀ a < γ, a + 1 < γ) (θ : Ordinal.{0}) (h : θ.card < γ.cof)
    (f : Ordinal.{0} → Ordinal.{0}) (hf : ∀ i < θ, f i < γ) : ∃ b < γ, ∀ i < θ, f i < b := by
  obtain ⟨b, hb, h2⟩ := bd hγ (ι := θ.ToType) (fun i => f (Ordinal.ToType.mk.symm i).1)
    (by rwa [Cardinal.mk_toType]) (fun i => hf _ (Ordinal.ToType.mk.symm i).2)
  refine ⟨b, hb, fun i hi => ?_⟩
  simpa using h2 (Ordinal.ToType.mk ⟨i, hi⟩)

def Rg (κ : Ordinal.{0}) : Prop := Ordinal.omega0 < κ ∧ κ ≤ κ.cof.ord

theorem Rg.card_lt {κ a : Ordinal.{0}} (h : Rg κ) (ha : a < κ) : a.card < κ.cof :=
  Cardinal.lt_ord.1 (lt_of_lt_of_le ha h.2)

theorem Rg.aleph0 {κ : Ordinal.{0}} (h : Rg κ) : Cardinal.aleph0 < κ.cof := by
  have := h.card_lt h.1
  simpa using this

theorem Rg.succ {κ : Ordinal.{0}} (h : Rg κ) : ∀ a < κ, a + 1 < κ := by
  have e : κ = κ.cof.ord := le_antisymm h.2 (Ordinal.ord_cof_le κ)
  have := Cardinal.isSuccLimit_ord h.aleph0.le
  rw [← e] at this
  intro a ha
  exact this.add_one_lt ha

theorem rg_omega (o : Ordinal.{0}) : Rg (Ordinal.omega (o + 1)) := by
  constructor
  · rw [← Ordinal.omega_zero]
    exact Ordinal.omega_lt_omega.2 (by positivity)
  · have := (Cardinal.isRegular_aleph_add_one o).cof_eq
    rw [Cardinal.ord_aleph] at this
    rw [this, Cardinal.ord_aleph]

def Clb (κ : Ordinal.{0}) (A : Set Ordinal.{0}) : Prop :=
  (∀ a < κ, ∃ b ∈ A, a < b ∧ b < κ) ∧ ∀ a < κ, (∀ b < a, ∃ c ∈ A, b < c ∧ c < a) → a ∈ A

def Stn (κ : Ordinal.{0}) (S : Set Ordinal.{0}) : Prop :=
  ∀ A, Clb κ A → ∃ a ∈ S, 0 < a ∧ a < κ ∧ a ∈ A

theorem omega_sup {κ : Ordinal.{0}} (hs : ∀ a < κ, a + 1 < κ) (hc : Cardinal.aleph0 < κ.cof)
    (G : Ordinal.{0} → Ordinal.{0})
    (hG : ∀ a < κ, a < G a ∧ G a < κ) (a : Ordinal.{0}) (ha : a < κ) :
    ∃ s < κ, a < s ∧ ∀ b < s, ∃ c, b < c ∧ c < s ∧ G c < s := by
  let u : ℕ → Ordinal.{0} := fun n => Nat.rec a (fun _ x => G x) n
  have u1 : ∀ n, u (n + 1) = G (u n) := fun n => rfl
  have hu : ∀ n, u n < κ := by
    intro n
    induction n with
    | zero => exact ha
    | succ n ih => rw [u1]; exact (hG _ ih).2
  have hm : ∀ n, u n < u (n + 1) := fun n => by rw [u1]; exact (hG _ (hu n)).1
  have hle : ∀ n, u n ≤ ⨆ n, u n := fun n => Ordinal.le_iSup u n
  have hlt : ∀ n, u n < ⨆ n, u n := fun n => (hm n).trans_le (hle (n + 1))
  refine ⟨⨆ n, u n, Ordinal.iSup_lt_of_lt_cof (by simpa using hc) hu, hlt 0, ?_⟩
  intro b hb
  obtain ⟨n, hn⟩ := (Ordinal.lt_iSup_iff).1 hb
  exact ⟨u n, hn, hlt n, by rw [← u1]; exact hlt (n + 1)⟩

theorem clb_diag {κ : Ordinal.{0}} (h : Rg κ) (A : Ordinal.{0} → Set Ordinal.{0})
    (hA : ∀ v < κ, Clb κ (A v)) (F : Ordinal.{0} → Ordinal.{0}) (hF : ∀ b < κ, F b < κ) :
    Clb κ {a | (∀ b < a, F b < a) ∧ ∀ v < a, a ∈ A v} := by
  constructor
  · intro a ha
    have key : ∀ x, ∃ y, x < κ → (x < y ∧ y < κ ∧ (∀ b < x, F b < y) ∧
        ∀ v < x, ∃ c ∈ A v, x < c ∧ c < y) := by
      intro x
      by_cases hx : x < κ
      · obtain ⟨b1, h1, h1'⟩ := bdo h.succ x (h.card_lt hx) F (fun i hi => hF i (hi.trans hx))
        have : ∀ v, ∃ c, v < x → (c ∈ A v ∧ x < c ∧ c < κ) := by
          intro v
          by_cases hv : v < x
          · obtain ⟨c, hc⟩ := (hA v (hv.trans hx)).1 x hx
            exact ⟨c, fun _ => hc⟩
          · exact ⟨0, fun h => absurd h hv⟩
        choose c hc using this
        obtain ⟨b2, h2, h2'⟩ := bdo h.succ x (h.card_lt hx) c (fun i hi => (hc i hi).2.2)
        refine ⟨max (x + 1) (max b1 b2), fun _ => ⟨?_, ?_, ?_, ?_⟩⟩
        · exact lt_of_lt_of_le (Order.lt_add_one_iff.2 le_rfl) (le_max_left _ _)
        · exact max_lt (h.succ _ hx) (max_lt h1 h2)
        · intro b hb
          exact (h1' b hb).trans_le ((le_max_left _ _).trans (le_max_right _ _))
        · intro v hv
          exact ⟨c v, (hc v hv).1, (hc v hv).2.1,
            (h2' v hv).trans_le ((le_max_right _ _).trans (le_max_right _ _))⟩
      · exact ⟨0, fun h => absurd h hx⟩
    choose G hG using key
    obtain ⟨s, hs, has, h3⟩ := omega_sup h.succ h.aleph0 G
      (fun a ha => ⟨(hG a ha).1, (hG a ha).2.1⟩) a ha
    refine ⟨s, ⟨?_, ?_⟩, has, hs⟩
    · intro b hb
      obtain ⟨c, h4, h5, h6⟩ := h3 b hb
      exact ((hG c (h5.trans hs)).2.2.1 b h4).trans h6
    · intro v hv
      refine (hA v (hv.trans hs)).2 s hs ?_
      intro b hb
      obtain ⟨c, h4, h5, h6⟩ := h3 (max b v) (max_lt hb hv)
      obtain ⟨c', h7, h8, h9⟩ := (hG c (h5.trans hs)).2.2.2 v ((le_max_right _ _).trans_lt h4)
      exact ⟨c', h7, ((le_max_left _ _).trans_lt h4).trans h8, h9.trans h6⟩
  · intro a ha h1
    refine ⟨fun b hb => ?_, fun v hv => ?_⟩
    · obtain ⟨c, h2, h3, h4⟩ := h1 b hb
      exact (h2.1 b h3).trans h4
    · refine (hA v (hv.trans ha)).2 a ha ?_
      intro b hb
      obtain ⟨c, h2, h3, h4⟩ := h1 (max b v) (max_lt hb hv)
      exact ⟨c, h2.2 v ((le_max_right _ _).trans_lt h3), (le_max_left _ _).trans_lt h3, h4⟩

theorem clb_univ {κ : Ordinal.{0}} (h : Rg κ) : Clb κ Set.univ :=
  ⟨fun a ha => ⟨a + 1, trivial, Order.lt_add_one_iff.2 le_rfl, h.succ a ha⟩, fun _ _ _ => trivial⟩

theorem stn_inter {κ : Ordinal.{0}} (h : Rg κ) {S A : Set Ordinal.{0}} (hS : Stn κ S)
    (hA : Clb κ A) (F : Ordinal.{0} → Ordinal.{0}) (hF : ∀ b < κ, F b < κ) :
    Stn κ {a | a ∈ S ∧ a ∈ A ∧ (∀ b < a, F b < a) ∧ ∀ b < a, b + 1 < a} := by
  classical
  intro B hB
  have := clb_diag h (fun v => if v = 0 then A else B)
    (by intro v _; split_ifs <;> assumption) (fun b => max (F b) (b + 1))
    (fun b hb => max_lt (hF b hb) (h.succ b hb))
  obtain ⟨a, h1, h2, h3, h4, h5⟩ := hS _ this
  have h6 : ∀ b < a, b + 1 < a := fun b hb => (le_max_right _ _).trans_lt (h4 b hb)
  refine ⟨a, ⟨h1, by simpa using h5 0 h2, fun b hb => (le_max_left _ _).trans_lt (h4 b hb), h6⟩,
    h2, h3, ?_⟩
  have h7 := h5 (0 + 1) (h6 0 h2)
  simpa using h7

theorem fodor {κ : Ordinal.{0}} (h : Rg κ) {S : Set Ordinal.{0}} (hS : Stn κ S)
    (g : Ordinal.{0} → Ordinal.{0}) (hg : ∀ a ∈ S, 0 < a → a < κ → g a < a) :
    ∃ v < κ, Stn κ {a | a ∈ S ∧ g a = v} := by
  by_contra hcon
  push Not at hcon
  have : ∀ v, ∃ A, v < κ → (Clb κ A ∧ ∀ a ∈ S, 0 < a → a < κ → a ∈ A → g a ≠ v) := by
    intro v
    by_cases hv : v < κ
    · have := hcon v hv
      unfold Stn at this
      push Not at this
      obtain ⟨A, h1, h2⟩ := this
      exact ⟨A, fun _ => ⟨h1, fun a ha h0 hk hA he => h2 a ⟨ha, he⟩ h0 hk hA⟩⟩
    · exact ⟨∅, fun h => absurd h hv⟩
  choose A hA using this
  obtain ⟨a, h1, h2, h3, h4, h5⟩ := hS _ (clb_diag h A (fun v hv => (hA v hv).1) (fun _ => 0)
    (fun b hb => lt_of_le_of_lt (by simp) hb))
  have h6 := hg a h1 h2 h3
  exact (hA (g a) (h6.trans h3)).2 a h1 h2 h3 (h5 _ h6) rfl

theorem stn_unb {κ : Ordinal.{0}} (h : Rg κ) {S : Set Ordinal.{0}} (hS : Stn κ S) (a : Ordinal.{0})
    (ha : a < κ) : ∃ b ∈ S, a < b ∧ b < κ := by
  obtain ⟨b, h1, h2, h3, -⟩ := stn_inter h hS (clb_univ h) (fun _ => a) (fun _ _ => ha) _ (clb_univ h)
  exact ⟨b, h1.1, h1.2.2.1 0 h2, h3⟩

/-- normal sup function of a strictly increasing sequence -/
noncomputable def nsup (f : Ordinal.{0} → Ordinal.{0}) (i : Ordinal.{0}) : Ordinal.{0} :=
  sSup ((fun j => f j + 1) '' Set.Iio i)

theorem nsup_lt_iff (f : Ordinal.{0} → Ordinal.{0}) (i b : Ordinal.{0}) :
    b < nsup f i ↔ ∃ j < i, b ≤ f j := by
  unfold nsup
  rw [lt_csSup_iff' (Ordinal.bddAbove_of_small)]
  simp [Order.lt_add_one_iff]

theorem nsup_le {f : Ordinal.{0} → Ordinal.{0}} {κ : Ordinal.{0}}
    (hf : ∀ i j, i < j → j < κ → f i < f j) (i : Ordinal.{0}) (hi : i < κ) : nsup f i ≤ f i := by
  by_contra h
  push Not at h
  obtain ⟨j, h1, h2⟩ := (nsup_lt_iff _ _ _).1 h
  exact absurd (hf j i h1 hi) (not_lt.2 h2)

theorem lt_nsup (f : Ordinal.{0} → Ordinal.{0}) {i j : Ordinal.{0}} (h : i < j) : f i < nsup f j :=
  (nsup_lt_iff _ _ _).2 ⟨i, h, le_rfl⟩

theorem nsup_strict {f : Ordinal.{0} → Ordinal.{0}} {κ : Ordinal.{0}}
    (hf : ∀ i j, i < j → j < κ → f i < f j) (i j : Ordinal.{0}) (h : i < j) (hj : j < κ) :
    nsup f i < nsup f j :=
  (nsup_le hf i (h.trans hj)).trans_lt (lt_nsup f h)

/-- `e` is a normal cofinal map from `κ` to `γ`. -/
def Nrm (κ γ : Ordinal.{0}) (e : Ordinal.{0} → Ordinal.{0}) : Prop :=
  (∀ i < κ, e i < γ) ∧ (∀ i j, i < j → j < κ → e i < e j) ∧ (∀ b < γ, ∃ i < κ, b < e i) ∧
  ∀ i < κ, ∀ b < e i, ∃ j < i, b < e (j + 1)

theorem nrm_nsup {f : Ordinal.{0} → Ordinal.{0}} {κ γ : Ordinal.{0}} (hκ : ∀ a < κ, a + 1 < κ)
    (hf : ∀ i j, i < j → j < κ → f i < f j) (h1 : ∀ i < κ, f i < γ) (h2 : ∀ b < γ, ∃ i < κ, b ≤ f i) :
    Nrm κ γ (nsup f) := by
  refine ⟨fun i hi => (nsup_le hf i hi).trans_lt (h1 i hi), nsup_strict hf, ?_, ?_⟩
  · intro b hb
    obtain ⟨i, hi, h⟩ := h2 b hb
    exact ⟨i + 1, hκ i hi, h.trans_lt (lt_nsup f (Order.lt_add_one_iff.2 le_rfl))⟩
  · intro i hi b hb
    obtain ⟨j, hj, h⟩ := (nsup_lt_iff _ _ _).1 hb
    exact ⟨j, hj, h.trans_lt (lt_nsup f (Order.lt_add_one_iff.2 le_rfl))⟩

theorem exists_nrm {γ : Ordinal.{0}} (hγ : ∀ a < γ, a + 1 < γ) (h0 : 0 < γ) :
    ∃ e, Nrm γ.cof.ord γ e := by
  classical
  obtain ⟨f, hf⟩ := Ordinal.exists_isFundamentalSeq (rfl : γ.cof.ord = γ.cof.ord)
  have hc : Cardinal.aleph0 ≤ γ.cof :=
    Ordinal.aleph0_le_cof.2 ⟨not_isMin_iff.2 ⟨0, h0⟩, Order.isSuccPrelimit_iff_succ_lt.mpr hγ⟩
  have hl := Cardinal.isSuccLimit_ord hc
  refine ⟨nsup (fun i => if h : i < γ.cof.ord then (f ⟨i, h⟩).1 else 0),
    nrm_nsup (fun a ha => hl.add_one_lt ha) ?_ ?_ ?_⟩
  · intro i j hij hj
    simp only [dif_pos hj, dif_pos (hij.trans hj)]
    exact hf.strictMono (show (⟨i, _⟩ : Set.Iio _) < ⟨j, _⟩ from hij)
  · intro i hi
    simp only [dif_pos hi]
    exact (f ⟨i, hi⟩).2
  · intro b hb
    obtain ⟨_, ⟨i, rfl⟩, h3⟩ := hf.isCofinal_range ⟨b, hb⟩
    refine ⟨i.1, i.2, ?_⟩
    have : i.1 < γ.cof.ord := i.2
    simp only [dif_pos this]
    exact h3

/-- preimages of closed sets under normal maps, as clubs of the regular domain -/
theorem clb_preim {κ γ : Ordinal.{0}} (h : Rg κ) {e : Ordinal.{0} → Ordinal.{0}} (he : Nrm κ γ e)
    {A : Set Ordinal.{0}} (hA : Clb γ A) : Clb κ {i | e i ∈ A} := by
  have hlim : ∀ i < κ, (∀ b < i, ∃ c, (b < c ∧ c < i) ∧ ∃ x ∈ A, e b < x ∧ x < e i) → e i ∈ A := by
    intro i hi h1
    refine hA.2 _ (he.1 i hi) ?_
    intro b hb
    obtain ⟨j, hj, h2⟩ := he.2.2.2 i hi b hb
    obtain ⟨c, ⟨h3, h4⟩, -⟩ := h1 j hj
    obtain ⟨-, -, x, h5, h6, h7⟩ := h1 c h4
    refine ⟨x, h5, h2.trans_le (le_trans ?_ h6.le), h7⟩
    rcases (Order.add_one_le_iff.2 h3).eq_or_lt with h | h
    · rw [h]
    · exact (he.2.1 _ _ h (h4.trans hi)).le
  constructor
  · intro a ha
    have : ∀ x, ∃ y, x < κ → (x < y ∧ y < κ ∧ ∃ z ∈ A, e x < z ∧ z < e y) := by
      intro x
      by_cases hx : x < κ
      · obtain ⟨z, h1, h2, h3⟩ := hA.1 _ (he.1 x hx)
        obtain ⟨y, h4, h5⟩ := he.2.2.1 z h3
        refine ⟨y, fun _ => ⟨?_, h4, z, h1, h2, h5⟩⟩
        by_contra hc
        push Not at hc
        rcases hc.eq_or_lt with hc | hc
        · subst hc; exact lt_asymm h2 h5
        · exact lt_asymm (h2.trans h5) (he.2.1 _ _ hc hx)
      · exact ⟨0, fun h => absurd h hx⟩
    choose G hG using this
    obtain ⟨s, hs, has, h3⟩ := omega_sup h.succ h.aleph0 G
      (fun a ha => ⟨(hG a ha).1, (hG a ha).2.1⟩) a ha
    refine ⟨s, hlim s hs ?_, has, hs⟩
    intro b hb
    obtain ⟨c, h4, h5, h6⟩ := h3 b hb
    obtain ⟨z, h7, h8, h9⟩ := (hG c (h5.trans hs)).2.2
    exact ⟨c, ⟨h4, h5⟩, z, h7, (he.2.1 _ _ h4 (h5.trans hs)).trans h8, h9.trans (he.2.1 _ _ h6 hs)⟩
  · intro i hi h1
    refine hlim i hi ?_
    intro b hb
    obtain ⟨c, h2, h3, h4⟩ := h1 b hb
    exact ⟨c, ⟨h3, h4⟩, e c, h2, he.2.1 _ _ h3 (h4.trans hi), he.2.1 _ _ h4 hi⟩


/-- cofinal strictly increasing sequence inside an unbounded set -/
theorem sel {α κ : Ordinal.{0}} (hα : ∀ a < α, a + 1 < α) (h0 : 0 < α) (hκ : α.cof.ord = κ)
    (X : Set Ordinal.{0}) (hX : ∀ b < α, ∃ c ∈ X, b < c ∧ c < α) :
    ∃ a : Ordinal.{0} → Ordinal.{0}, (∀ i < κ, a i ∈ X ∧ a i < α) ∧
      (∀ i j, i < j → j < κ → a i < a j) ∧ ∀ b < α, ∃ i < κ, b < a i := by
  classical
  obtain ⟨e, he⟩ := exists_nrm hα h0
  rw [hκ] at he
  have step : ∀ (i : Ordinal.{0}) (g : (j : Ordinal.{0}) → j < i → Ordinal.{0}),
      ∃ c, i < κ → (∀ j hj, g j hj < α) → c ∈ X ∧ c < α ∧ e i < c ∧ ∀ j hj, g j hj < c := by
    intro i g
    by_cases hi : i < κ ∧ ∀ j hj, g j hj < α
    · obtain ⟨b, hb, h1⟩ := bdo hα i (Cardinal.lt_ord.1 (by rw [hκ]; exact hi.1))
        (fun j => if h : j < i then g j h else 0) (fun j hj => by simp only [dif_pos hj]; exact hi.2 j hj)
      obtain ⟨c, h2, h3, h4⟩ := hX (max b (e i)) (max_lt hb (he.1 i hi.1))
      refine ⟨c, fun _ _ => ⟨h2, h4, (le_max_right _ _).trans_lt h3, fun j hj => ?_⟩⟩
      have := h1 j hj
      simp only [dif_pos hj] at this
      exact this.trans ((le_max_left _ _).trans_lt h3)
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩
  choose F hF using step
  let a : Ordinal.{0} → Ordinal.{0} := WellFounded.fix (r := (· < ·)) Ordinal.lt_wf F
  have ha : ∀ i, a i = F i (fun j _ => a j) := fun i => WellFounded.fix_eq _ _ _
  have main : ∀ i, i < κ → a i ∈ X ∧ a i < α ∧ e i < a i ∧ ∀ j < i, a j < a i := by
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro hi
      have := hF i (fun j _ => a j) hi (fun j hj => (ih j hj (hj.trans hi)).2.1)
      rw [← ha] at this
      exact this
  refine ⟨a, fun i hi => ⟨(main i hi).1, (main i hi).2.1⟩, fun i j hij hj => (main j hj).2.2.2 i hij, ?_⟩
  intro b hb
  obtain ⟨i, hi, h⟩ := he.2.2.1 b hb
  exact ⟨i, hi, h.trans (main i hi).2.2.1⟩

/-- pigeonhole: countably many colours on a limit of uncountable cofinality -/
theorem pig {α : Ordinal.{0}} (hα : ∀ a < α, a + 1 < α) (hc : Cardinal.aleph0 < α.cof)
    (g : Ordinal.{0} → ℕ) : ∃ N, ∀ b < α, ∃ c ∈ {c | g c = N}, b < c ∧ c < α := by
  by_contra h
  push Not at h
  choose b hb h2 using h
  obtain ⟨s, hs, h3⟩ := bd hα b (by simpa using hc) hb
  exact absurd (h2 (g s) s rfl (h3 _)) (not_le.2 hs)

noncomputable def prj (E : Set Ordinal.{0}) (β : Ordinal.{0}) : Ordinal.{0} := sSup (E ∩ Set.Iic β)

theorem prj_le (E : Set Ordinal.{0}) (β) : prj E β ≤ β := csSup_le' (fun _ h => h.2)

theorem le_prj {E : Set Ordinal.{0}} {β x : Ordinal.{0}} (h : x ∈ E) (hx : x ≤ β) : x ≤ prj E β :=
  le_csSup ⟨β, fun _ h => h.2⟩ ⟨h, hx⟩

theorem prj_mem {κ : Ordinal.{0}} {E : Set Ordinal.{0}} (hE : Clb κ E) {β} (h : β < κ) :
    prj E β ∈ E := by
  by_contra hc
  refine hc (hE.2 _ ((prj_le E β).trans_lt h) ?_)
  intro b hb
  obtain ⟨c, h1, h2⟩ := (lt_csSup_iff' (⟨β, fun _ h => h.2⟩ : BddAbove (E ∩ Set.Iic β))).1 hb
  refine ⟨c, h1.1, h2, lt_of_le_of_ne (le_prj h1.1 h1.2) ?_⟩
  rintro rfl
  exact hc h1.1

theorem prj_mono {E E' : Set Ordinal.{0}} (h : E ⊆ E') (β) : prj E β ≤ prj E' β :=
  csSup_le' (fun _ hx => le_prj (h hx.1) hx.2)

theorem clb_iInter {κ θ : Ordinal.{0}} (h : Rg κ) (hθ : θ < κ) (A : Ordinal.{0} → Set Ordinal.{0})
    (hA : ∀ v < θ, Clb κ (A v)) : Clb κ {a | ∀ v < θ, a ∈ A v} := by
  classical
  have h1 := clb_diag h (fun v => if v < θ then A v else Set.univ)
    (by intro v _; split_ifs with h2; exacts [hA v h2, clb_univ h]) (fun _ => θ) (fun _ _ => hθ)
  constructor
  · intro a ha
    obtain ⟨b, h2, h3, h4⟩ := h1.1 a ha
    refine ⟨b, fun v hv => ?_, h3, h4⟩
    have := h2.2 v (hv.trans (h2.1 a h3))
    simpa [hv] using this
  · intro a ha h2 v hv
    refine (hA v hv).2 a ha (fun b hb => ?_)
    obtain ⟨c, h3, h4⟩ := h2 b hb
    exact ⟨c, h3 v hv, h4⟩

theorem cof_lim {δ κ : Ordinal.{0}} (h : δ.cof.ord = κ) (hκ : Rg κ) :
    (∀ a < δ, a + 1 < δ) ∧ 0 < δ := by
  have h1 : Cardinal.aleph0 ≤ δ.cof := by
    have := hκ.1
    rw [← h] at this
    simpa using (Cardinal.lt_ord.1 this).le
  have := Ordinal.aleph0_le_cof.1 h1
  exact ⟨fun a ha => this.add_one_lt ha, this.bot_lt⟩

theorem rg_ord {κ : Ordinal.{0}} (h : Rg κ) : κ.cof.ord = κ := le_antisymm (Ordinal.ord_cof_le κ) h.2

theorem rg_pos {κ : Ordinal.{0}} (h : Rg κ) : 0 < κ := lt_of_le_of_lt (by simp) h.1

/-- club guessing -/
theorem guess {κ ν ρ : Ordinal.{0}} (hκ : Rg κ) (hν : Rg ν) (hρ : Rg ρ) (h1 : κ < ν) (h2 : ν < ρ) :
    ∃ C : Ordinal.{0} → Set Ordinal.{0}, ∀ E, Clb ρ E → ∃ δ < ρ, δ.cof.ord = κ ∧
      (∀ b < δ, ∃ c ∈ C δ, b < c ∧ c < δ) ∧ ∀ c ∈ C δ, c ∈ E ∧ c < δ := by
  classical
  -- ladders
  have hl : ∀ δ : Ordinal.{0}, ∃ e : Ordinal.{0} → Ordinal.{0}, δ.cof.ord = κ → Nrm κ δ e := by
    intro δ
    by_cases h : δ.cof.ord = κ
    · obtain ⟨e, he⟩ := exists_nrm (cof_lim h hκ).1 (cof_lim h hκ).2
      exact ⟨e, fun _ => h ▸ he⟩
    · exact ⟨id, fun h' => absurd h' h⟩
  choose e he using hl
  by_contra hcon
  push Not at hcon
  let CC : Set Ordinal.{0} → Ordinal.{0} → Set Ordinal.{0} := fun E δ => {c | ∃ i < κ, c = prj E (e δ i)}
  have hst : ∀ E, ∃ E', Clb ρ E → (Clb ρ E' ∧ ∀ δ < ρ, δ.cof.ord = κ →
      (∀ b < δ, ∃ c ∈ CC E δ, b < c ∧ c < δ) → ∃ c ∈ CC E δ, c ∈ E' → δ ≤ c) := by
    intro E
    obtain ⟨E', h3, h4⟩ := hcon (CC E)
    exact ⟨E', fun _ => ⟨h3, h4⟩⟩
  choose st hst using hst
  let Es : Ordinal.{0} → Set Ordinal.{0} := WellFounded.fix (r := (· < ·)) Ordinal.lt_wf
    (fun ξ g => {a | ∀ η, ∀ h : η < ξ, a ∈ g η h ∧ a ∈ st (g η h)})
  have hEs : ∀ ξ, Es ξ = {a | ∀ η < ξ, a ∈ Es η ∧ a ∈ st (Es η)} := fun ξ => WellFounded.fix_eq _ _ _
  have hcl : ∀ ξ, ξ < ρ → Clb ρ (Es ξ) := by
    intro ξ
    induction ξ using WellFoundedLT.induction with
    | ind ξ ih =>
      intro hξ
      have a1 := clb_iInter hρ hξ Es (fun v hv => ih v hv (hv.trans hξ))
      have a2 := clb_iInter hρ hξ (fun v => st (Es v)) (fun v hv => (hst _ (ih v hv (hv.trans hξ))).1)
      have a3 := clb_iInter hρ (θ := 2) (lt_of_lt_of_le (Ordinal.nat_lt_omega0 2) hρ.1.le)
        (fun v => if v = 0 then {a | ∀ v < ξ, a ∈ Es v} else {a | ∀ v < ξ, a ∈ st (Es v)})
        (by intro v _; split_ifs <;> assumption)
      have : Es ξ = {a | ∀ v < (2 : Ordinal.{0}), a ∈ (if v = 0 then {a | ∀ v < ξ, a ∈ Es v}
          else {a | ∀ v < ξ, a ∈ st (Es v)} : Set Ordinal.{0})} := by
        rw [hEs]
        ext a
        constructor
        · intro h v _
          split_ifs
          · exact fun v hv => (h v hv).1
          · exact fun v hv => (h v hv).2
        · intro h η hη
          have b1 := h 0 (by norm_num)
          have b2 := h 1 (by norm_num)
          simp only [if_true, one_ne_zero, if_false] at b1 b2
          exact ⟨b1 η hη, b2 η hη⟩
      rw [this]
      exact a3
  have hanti : ∀ ξ η, ξ ≤ η → Es η ⊆ Es ξ := by
    intro ξ η h x hx
    rcases h.eq_or_lt with h | h
    · rwa [h]
    · rw [hEs] at hx
      exact (hx ξ h).1
  -- the point δ : limit of Es ν of cofinality κ
  obtain ⟨u, hu⟩ := sel hρ.succ (rg_pos hρ) (rg_ord hρ) (Es ν) (hcl ν h2).1
  have hun := nrm_nsup hρ.succ hu.2.1 (γ := ρ) (fun i hi => (hu.1 i hi).2)
    (fun b hb => by obtain ⟨i, hi, h⟩ := hu.2.2 b hb; exact ⟨i, hi, h.le⟩)
  set δ := nsup u κ with hδ
  have hκρ := h1.trans h2
  have hδρ : δ < ρ := hun.1 κ hκρ
  have hδl : ∀ b < δ, ∃ c ∈ Es ν, b < c ∧ c < δ := by
    intro b hb
    obtain ⟨j, hj, h⟩ := (nsup_lt_iff _ _ _).1 hb
    have hj1 := hκ.succ j hj
    exact ⟨u (j + 1), (hu.1 _ (hj1.trans hκρ)).1,
      h.trans_lt (hu.2.1 _ _ (Order.lt_add_one_iff.2 le_rfl) (hj1.trans hκρ)), lt_nsup u hj1⟩
  have hδs : ∀ a < δ, a + 1 < δ := fun a ha => by
    obtain ⟨c, -, h3, h4⟩ := hδl a ha
    exact (Order.add_one_le_iff.2 h3).trans_lt h4
  have hδc : δ.cof.ord = κ := by
    apply le_antisymm
    · have : δ.cof ≤ κ.card := by
        by_contra hc
        push Not at hc
        obtain ⟨b, hb, h3⟩ := bdo hδs κ hc u (fun i hi => lt_nsup u hi)
        obtain ⟨j, hj, h⟩ := (nsup_lt_iff _ _ _).1 hb
        exact absurd (h3 j hj) (not_lt.2 h)
      exact (Cardinal.ord_le_ord.2 this).trans (Cardinal.ord_card_le κ)
    · by_contra hc
      push Not at hc
      have h0 : 0 < δ := lt_of_le_of_lt (by simp) (lt_nsup u (rg_pos hκ))
      obtain ⟨w, hw⟩ := exists_nrm hδs h0
      have : ∀ i, ∃ j, i < δ.cof.ord → (j < κ ∧ w i ≤ u j) := by
        intro i
        by_cases hi : i < δ.cof.ord
        · obtain ⟨j, hj⟩ := (nsup_lt_iff _ _ _).1 (hw.1 i hi)
          exact ⟨j, fun _ => hj⟩
        · exact ⟨0, fun h => absurd h hi⟩
      choose j hj using this
      obtain ⟨b, hb, h3⟩ := bdo hκ.succ _ (hκ.card_lt hc) j (fun i hi => (hj i hi).1)
      obtain ⟨i, hi, h4⟩ := hw.2.2.1 (u b) (lt_nsup u hb)
      exact absurd ((h4.trans_le (hj i hi).2).trans (hu.2.1 _ _ (h3 i hi) (hb.trans hκρ)))
        (lt_irrefl _)
  have hen := he δ hδc
  -- stabilisation
  have hstab : ∀ i, ∃ ξ, i < κ → (ξ < ν ∧ ∀ η, ξ ≤ η → η < ν → prj (Es η) (e δ i) = prj (Es ξ) (e δ i)) := by
    intro i
    obtain ⟨m, ⟨ξ, hξ, rfl⟩, h3⟩ := WellFounded.has_min Ordinal.lt_wf
      ((fun ξ => prj (Es ξ) (e δ i)) '' Set.Iio ν) ⟨_, ⟨0, rg_pos hν, rfl⟩⟩
    refine ⟨ξ, fun _ => ⟨hξ, fun η h4 h5 => le_antisymm (prj_mono (hanti _ _ h4) _) ?_⟩⟩
    exact not_lt.1 (h3 _ ⟨η, h5, rfl⟩)
  choose ξ hξ using hstab
  obtain ⟨x, hx, h3⟩ := bdo hν.succ κ (hν.card_lt h1) ξ (fun i hi => (hξ i hi).1)
  have hx1 := hν.succ x hx
  obtain ⟨c, ⟨i, hi, rfl⟩, h5⟩ := (hst _ (hcl x (hx.trans h2))).2 δ hδρ hδc (by
    intro b hb
    obtain ⟨c, h4, h5, h6⟩ := hδl b hb
    obtain ⟨i, hi, h7⟩ := hen.2.2.1 c h6
    exact ⟨_, ⟨i, hi, rfl⟩, h5.trans_le (le_prj (hanti _ _ hx.le h4) h7.le),
      (prj_le _ _).trans_lt (hen.1 i hi)⟩)
  have h6 : prj (Es x) (e δ i) = prj (Es (x + 1)) (e δ i) := by
    rw [(hξ i hi).2 x (h3 i hi).le hx,
      (hξ i hi).2 (x + 1) ((h3 i hi).le.trans (Order.lt_add_one_iff.2 le_rfl).le) hx1]
  have h7 : prj (Es (x + 1)) (e δ i) ∈ Es (x + 1) :=
    prj_mem (hcl _ (hx1.trans h2)) ((hen.1 i hi).trans hδρ)
  rw [← h6, hEs] at h7
  exact absurd (h5 (h7 x (Order.lt_add_one_iff.2 le_rfl)).2)
    (not_le.2 ((prj_le _ _).trans_lt (hen.1 i hi)))


theorem nrm_cof {κ γ : Ordinal.{0}} {e : Ordinal.{0} → Ordinal.{0}} (h : Rg κ) (he : Nrm κ γ e) :
    γ.cof.ord = κ := by
  have hs : ∀ a < γ, a + 1 < γ := fun a ha => by
    obtain ⟨i, hi, h1⟩ := he.2.2.1 a ha
    exact (Order.add_one_le_iff.2 h1).trans_lt (he.1 i hi)
  apply le_antisymm
  · have : γ.cof ≤ κ.card := by
      by_contra hc
      push Not at hc
      obtain ⟨b, hb, h3⟩ := bdo hs κ hc e he.1
      obtain ⟨j, hj, h⟩ := he.2.2.1 b hb
      exact lt_asymm (h3 j hj) h
    exact (Cardinal.ord_le_ord.2 this).trans (Cardinal.ord_card_le κ)
  · by_contra hc
    push Not at hc
    have h0 : 0 < γ := lt_of_le_of_lt (by simp) (he.1 0 (rg_pos h))
    obtain ⟨w, hw⟩ := exists_nrm hs h0
    have : ∀ i, ∃ j, i < γ.cof.ord → (j < κ ∧ w i < e j) := by
      intro i
      by_cases hi : i < γ.cof.ord
      · obtain ⟨j, hj⟩ := he.2.2.1 _ (hw.1 i hi)
        exact ⟨j, fun _ => hj⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose j hj using this
    obtain ⟨b, hb, h3⟩ := bdo h.succ _ (h.card_lt hc) j (fun i hi => (hj i hi).1)
    obtain ⟨i, hi, h4⟩ := hw.2.2.1 (e b) (he.1 b hb)
    exact lt_irrefl _ ((h4.trans (hj i hi).2).trans (he.2.1 _ _ (h3 i hi) hb))

theorem lt_succ' (a : Ordinal.{0}) : a < a + 1 := Order.lt_add_one_iff.2 le_rfl

theorem om_lt {a b : Ordinal.{0}} (h : a < b) : Ordinal.omega a < Ordinal.omega b :=
  Ordinal.omega_lt_omega.2 h

/-- the finite index `ℵ_n` -/
noncomputable def om (n : ℕ) : Ordinal.{0} := Ordinal.omega (n : Ordinal.{0})

theorem rg_om (n : ℕ) : Rg (om (n + 1)) := by
  have := rg_omega (n : Ordinal.{0})
  unfold om
  push_cast
  exact this

theorem om_mono {n m : ℕ} (h : n < m) : om n < om m := om_lt (by exact_mod_cast h)
theorem om_mono' {n m : ℕ} (h : n ≤ m) : om n ≤ om m := by
  rcases h.eq_or_lt with h | h
  · rw [h]
  · exact (om_mono h).le

noncomputable def mu : Ordinal.{0} := Ordinal.omega Ordinal.omega0
noncomputable def tau : Ordinal.{0} := Ordinal.omega (Ordinal.omega0 + 1)

theorem rg_tau : Rg tau := rg_omega _
theorem om_lt_mu (n : ℕ) : om n < mu := om_lt (Ordinal.nat_lt_omega0 n)
theorem mu_lt_tau : mu < tau := om_lt (lt_succ' _)

theorem lt_mu {a : Ordinal.{0}} (h : a < mu) : ∃ n : ℕ, a < om n := by
  by_contra hc
  push Not at hc
  have h1 : a.card < Cardinal.aleph Ordinal.omega0 := by
    rw [← Cardinal.lt_ord, Cardinal.ord_aleph]; exact h
  have h2 : ∀ n : ℕ, Cardinal.aleph (n : Ordinal.{0}) ≤ a.card := by
    intro n
    have := Ordinal.card_le_card (hc n)
    rwa [om, Ordinal.card_omega] at this
  rw [Cardinal.aleph_limit Ordinal.isSuccLimit_omega0] at h1
  refine absurd h1 (not_lt.2 (ciSup_le' ?_))
  rintro ⟨i, hi⟩
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hi
  exact h2 n

theorem card_of_lt_tau {β : Ordinal.{0}} (h : β < tau) : β.card ≤ mu.card := by
  have : β.card < Cardinal.aleph (Ordinal.omega0 + 1) := by
    rw [← Cardinal.lt_ord, Cardinal.ord_aleph]; exact h
  rw [mu, Ordinal.card_omega]
  rw [← Order.succ_eq_add_one, Cardinal.aleph_succ] at this
  exact Order.lt_succ_iff.1 this

/-- injection of an ordinal in another of at least the same cardinality -/
theorem inj_of_card {β θ : Ordinal.{0}} (h : β.card ≤ θ.card) :
    ∃ j : Ordinal.{0} → Ordinal.{0}, (∀ a < β, j a < θ) ∧ ∀ a < β, ∀ b < β, j a = j b → a = b := by
  classical
  rw [← Cardinal.mk_toType, ← Cardinal.mk_toType] at h
  obtain ⟨f⟩ := h
  refine ⟨fun a => if h : a < β then (Ordinal.ToType.mk.symm (f (Ordinal.ToType.mk ⟨a, h⟩))).1 else 0,
    fun a ha => ?_, fun a ha b hb hab => ?_⟩
  · simp only [dif_pos ha]
    exact (Ordinal.ToType.mk.symm (f (Ordinal.ToType.mk ⟨a, ha⟩))).2
  · simp only [dif_pos ha, dif_pos hb] at hab
    have := f.injective (Ordinal.ToType.mk.symm.injective (Subtype.ext hab))
    exact congrArg Subtype.val (Ordinal.ToType.mk.injective this)

/-- bounding a family over the part of an injection landing below a small ordinal -/
theorem bd_inj {γ β θ : Ordinal.{0}} (hγ : Rg γ) (hθ : θ < γ) (j : Ordinal.{0} → Ordinal.{0})
    (hj : ∀ a < β, ∀ b < β, j a = j b → a = b) (f : Ordinal.{0} → Ordinal.{0}) (hf : ∀ a < β, f a < γ) :
    ∃ b < γ, ∀ a < β, j a < θ → f a < b := by
  classical
  have : ∀ i, ∃ a, (∃ a, a < β ∧ j a = i) → (a < β ∧ j a = i) := by
    intro i
    by_cases h : ∃ a, a < β ∧ j a = i
    · obtain ⟨a, ha⟩ := h; exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose k hk using this
  obtain ⟨b, hb, h2⟩ := bdo hγ.succ θ (hγ.card_lt hθ) (fun i => if k i < β then f (k i) else 0)
    (fun i hi => by split_ifs with h; exacts [hf _ h, rg_pos hγ])
  refine ⟨b, hb, fun a ha h => ?_⟩
  have h3 := hk (j a) ⟨a, ha, rfl⟩
  have h4 := h2 (j a) h
  simp only [if_pos h3.1] at h4
  rwa [hj _ h3.1 _ ha h3.2] at h4

/-- the increasing sequence -/
theorem exists_f : ∃ f : Ordinal.{0} → ℕ → Ordinal.{0}, (∀ β < tau, ∀ n, f β n < om (n + 1)) ∧
    (∀ α β, α < β → β < tau → ∃ n0, ∀ n ≥ n0, f α n < f β n) ∧
    (∀ β < tau, β.cof.ord = om 3 → ∃ c, Clb β c ∧ ∃ n0, ∀ n ≥ n0, ∀ α ∈ c, α < β → f α n < f β n) := by
  classical
  have hc : ∀ β : Ordinal.{0}, ∃ e, β.cof.ord = om 3 → Nrm (om 3) β e := by
    intro β
    by_cases h : β.cof.ord = om 3
    · obtain ⟨e, he⟩ := exists_nrm (cof_lim h (rg_om 2)).1 (cof_lim h (rg_om 2)).2
      exact ⟨e, fun _ => h ▸ he⟩
    · exact ⟨id, fun h' => absurd h' h⟩
  choose e he using hc
  have step : ∀ (β : Ordinal.{0}) (g : (α : Ordinal.{0}) → α < β → ℕ → Ordinal.{0}),
      ∃ F : ℕ → Ordinal.{0}, β < tau → (∀ α hα n, g α hα n < om (n + 1)) →
        (∀ n, F n < om (n + 1)) ∧ (∀ α hα, ∃ n0, ∀ n ≥ n0, g α hα n < F n) ∧
        (β.cof.ord = om 3 → ∀ n ≥ 3, ∀ i < om 3, ∀ hα : e β i < β, g _ hα n < F n) := by
    intro β g
    by_cases hβ : β < tau ∧ ∀ α hα n, g α hα n < om (n + 1)
    · obtain ⟨hβ, hg⟩ := hβ
      obtain ⟨j, hj1, hj2⟩ := inj_of_card (card_of_lt_tau hβ)
      have : ∀ n, ∃ b < om (n + 1), (∀ α, ∀ hα : α < β, j α < om n → g α hα n < b) ∧
          (3 ≤ n → ∀ i < om 3, ∀ hα : e β i < β, g _ hα n < b) := by
        intro n
        let G : Ordinal.{0} → Ordinal.{0} := fun α => if h : α < β then g α h n else 0
        have hG : ∀ α, G α < om (n + 1) := by
          intro α
          dsimp only [G]
          split_ifs with h
          exacts [hg _ _ _, rg_pos (rg_om n)]
        obtain ⟨b1, h1, h2⟩ := bd_inj (rg_om n) (om_mono (Nat.lt_succ_self n)) j hj2 G
          (fun a _ => hG a)
        by_cases hn : 3 ≤ n
        · obtain ⟨b2, h3, h4⟩ := bdo (rg_om n).succ (om 3)
            ((rg_om n).card_lt (om_mono (Nat.lt_succ_of_le hn))) (fun i => G (e β i)) (fun i _ => hG _)
          refine ⟨max b1 b2, max_lt h1 h3, fun α hα h => ?_, fun _ i hi hα => ?_⟩
          · have := h2 α hα h
            simp only [G, dif_pos hα] at this
            exact this.trans_le (le_max_left _ _)
          · have := h4 i hi
            simp only [G, dif_pos hα] at this
            exact this.trans_le (le_max_right _ _)
        · refine ⟨b1, h1, fun α hα h => ?_, fun h => absurd h hn⟩
          have := h2 α hα h
          simpa only [G, dif_pos hα] using this
      choose F hF1 hF2 hF3 using this
      refine ⟨F, fun _ _ => ⟨hF1, fun α hα => ?_, fun _ n hn => hF3 n hn⟩⟩
      obtain ⟨n0, hn0⟩ := lt_mu (hj1 α hα)
      exact ⟨n0, fun n hn => hF2 n α hα (hn0.trans_le (om_mono' hn))⟩
    · exact ⟨fun _ => 0, fun h1 h2 => absurd ⟨h1, h2⟩ hβ⟩
  choose F hF using step
  let f : Ordinal.{0} → ℕ → Ordinal.{0} := WellFounded.fix (r := (· < ·)) Ordinal.lt_wf F
  have hf : ∀ i, f i = F i (fun j _ => f j) := fun i => WellFounded.fix_eq _ _ _
  have main : ∀ β, β < tau → (∀ n, f β n < om (n + 1)) := by
    intro β
    induction β using WellFoundedLT.induction with
    | ind β ih =>
      intro hβ
      have := (hF β (fun j _ => f j) hβ (fun α hα n => ih α hα (hα.trans hβ) n)).1
      rwa [← hf] at this
  have main2 := fun β hβ => hF β (fun j _ => f j) hβ (fun α hα n => main α (hα.trans hβ) n)
  simp only [← hf] at main2
  refine ⟨f, main, fun α β h1 h2 => (main2 β h2).2.1 α h1, fun β hβ hc => ?_⟩
  refine ⟨{x | ∃ i < om 3, x = e β i}, ?_, 3, ?_⟩
  · have hn := he β hc
    constructor
    · intro a ha
      obtain ⟨i, hi, h⟩ := hn.2.2.1 a ha
      exact ⟨_, ⟨i, hi, rfl⟩, h, hn.1 i hi⟩
    · intro a ha h
      -- least i with a ≤ e i
      obtain ⟨i0, hi0, h0⟩ := hn.2.2.1 a ha
      obtain ⟨i, ⟨hi, h1⟩, h2⟩ := WellFounded.has_min Ordinal.lt_wf {i | i < om 3 ∧ a ≤ e β i}
        ⟨i0, hi0, h0.le⟩
      refine ⟨i, hi, le_antisymm h1 (not_lt.1 fun h3 => ?_)⟩
      obtain ⟨j, hj, h4⟩ := hn.2.2.2 i hi a h3
      have h5 : a ≤ e β (j + 1) := h4.le
      have h6 : j + 1 = i := by
        by_contra h6
        exact h2 (j + 1) ⟨(rg_om 2).succ j (hj.trans hi), h5⟩
          (lt_of_le_of_ne (Order.add_one_le_iff.2 hj) h6)
      have h7 : e β j < a := not_le.1 fun h7 => h2 j ⟨hj.trans hi, h7⟩ hj
      obtain ⟨_, ⟨l, hl, rfl⟩, h8, h9⟩ := h _ h7
      have h10 : j < l := not_le.1 fun h10 => by
        rcases h10.eq_or_lt with h10 | h10
        · subst h10; exact lt_irrefl _ h8
        · exact lt_asymm h8 (hn.2.1 _ _ h10 (hj.trans hi))
      exact h2 l ⟨hl, (Order.add_one_le_iff.2 h10).eq_or_lt.elim
        (fun h => by rw [← h]; exact h5) (fun h => h5.trans (hn.2.1 _ _ h hl).le)⟩
        (not_le.1 fun h11 => by
          rcases h11.eq_or_lt with h12 | h12
          · subst h12; exact absurd h1 (not_le.2 h9)
          · exact absurd (h1.trans (hn.2.1 _ _ h12 hl).le) (not_le.2 h9))
  · rintro n hn _ ⟨i, hi, rfl⟩ hα
    exact (main2 β hβ).2.2 hc n hn i hi hα

def Good (f : Ordinal.{0} → ℕ → Ordinal.{0}) (α : Ordinal.{0}) (a : Ordinal.{0} → Ordinal.{0})
    (n0 : ℕ) : Prop :=
  (∀ i < om 1, a i < α) ∧ (∀ i j, i < j → j < om 1 → a i < a j) ∧ (∀ b < α, ∃ i < om 1, b < a i) ∧
    ∀ n ≥ n0, ∀ i j, i < j → j < om 1 → f (a i) n < f (a j) n

theorem good_stn {f : Ordinal.{0} → ℕ → Ordinal.{0}}
    (f2 : ∀ α β, α < β → β < tau → ∃ n0, ∀ n ≥ n0, f α n < f β n)
    (f3 : ∀ β < tau, β.cof.ord = om 3 →
      ∃ c, Clb β c ∧ ∃ n0, ∀ n ≥ n0, ∀ α ∈ c, α < β → f α n < f β n) :
    Stn tau {α | α.cof.ord = om 1 ∧ ∃ a n0, Good f α a n0} := by
  classical
  intro A hA
  obtain ⟨C, hC⟩ := guess (rg_om 0) (rg_om 1) (rg_om 2) (om_mono (by norm_num)) (om_mono (by norm_num))
  have h3t : om 3 < tau := (om_lt_mu 3).trans mu_lt_tau
  -- domination requirement
  let Dom : (Ordinal.{0} → Ordinal.{0}) → Ordinal.{0} → Ordinal.{0} → Ordinal.{0} → Prop :=
    fun x i δ σ => ∃ n0, ∀ n ≥ n0, ∀ j ∈ C δ, j ≤ i → f (nsup x j) n < f σ n
  have step : ∀ (i : Ordinal.{0}) (x : Ordinal.{0} → Ordinal.{0}), ∃ s, i < om 3 → (∀ j < i, x j < tau) →
      s ∈ A ∧ s < tau ∧ (∀ j < i, x j < s) ∧
      ∀ δ < om 3, (∃ σ < tau, Dom x i δ σ) → Dom x i δ s := by
    intro i x
    by_cases hi : i < om 3 ∧ ∀ j < i, x j < tau
    · obtain ⟨hi, hx⟩ := hi
      obtain ⟨b1, h1, h2⟩ := bdo rg_tau.succ i (rg_tau.card_lt (hi.trans h3t)) x hx
      have : ∀ δ, ∃ σ, σ < tau ∧ ((∃ σ < tau, Dom x i δ σ) → Dom x i δ σ) := by
        intro δ
        by_cases h : ∃ σ < tau, Dom x i δ σ
        · obtain ⟨σ, h3, h4⟩ := h; exact ⟨σ, h3, fun _ => h4⟩
        · exact ⟨0, rg_pos rg_tau, fun h' => absurd h' h⟩
      choose σ hσ1 hσ2 using this
      obtain ⟨b2, h3, h4⟩ := bdo rg_tau.succ (om 3) (rg_tau.card_lt h3t) σ (fun i _ => hσ1 i)
      obtain ⟨s, h5, h6, h7⟩ := hA.1 (max b1 b2) (max_lt h1 h3)
      refine ⟨s, fun _ _ => ⟨h5, h7, fun j hj => (h2 j hj).trans ((le_max_left _ _).trans_lt h6),
        fun δ hδ h => ?_⟩⟩
      obtain ⟨n0, hn0⟩ := hσ2 δ h
      obtain ⟨n1, hn1⟩ := f2 (σ δ) s ((h4 δ hδ).trans ((le_max_right _ _).trans_lt h6)) h7
      exact ⟨max n0 n1, fun n hn j hj hji => (hn0 n ((le_max_left _ _).trans hn) j hj hji).trans
        (hn1 n ((le_max_right _ _).trans hn))⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩
  choose F hF using step
  let ξ : Ordinal.{0} → Ordinal.{0} := WellFounded.fix (r := (· < ·)) Ordinal.lt_wf
    (fun i g => F i (fun j => if h : j < i then g j h else 0))
  have hξ : ∀ i, ξ i = F i (fun j => if j < i then ξ j else 0) := by
    intro i
    have := WellFounded.fix_eq (r := (· < ·)) Ordinal.lt_wf
      (fun (i : Ordinal.{0}) (g : (j : Ordinal.{0}) → j < i → Ordinal.{0}) =>
        F i (fun j => if h : j < i then g j h else 0)) i
    exact this
  have hns : ∀ i j, j ≤ i → nsup (fun j => if j < i then ξ j else 0) j = nsup ξ j := by
    intro i j hj
    unfold nsup
    congr 1
    apply Set.image_congr
    intro l hl
    simp only [if_pos (lt_of_lt_of_le hl hj)]
  have main : ∀ i, i < om 3 → ξ i ∈ A ∧ ξ i < tau ∧ (∀ j < i, ξ j < ξ i) ∧
      ∀ δ < om 3, (∃ σ < tau, Dom ξ i δ σ) → Dom ξ i δ (ξ i) := by
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro hi
      have := hF i (fun j => if j < i then ξ j else 0) hi
        (fun j hj => by simp only [if_pos hj]; exact (ih j hj (hj.trans hi)).2.1)
      rw [← hξ] at this
      obtain ⟨h1, h2, h3, h4⟩ := this
      have hD : ∀ δ σ, Dom (fun j => if j < i then ξ j else 0) i δ σ ↔ Dom ξ i δ σ := by
        intro δ σ
        constructor
        · rintro ⟨n0, h⟩
          exact ⟨n0, fun n hn j hj hji => by rw [← hns i j hji]; exact h n hn j hj hji⟩
        · rintro ⟨n0, h⟩
          exact ⟨n0, fun n hn j hj hji => by rw [hns i j hji]; exact h n hn j hj hji⟩
      refine ⟨h1, h2, fun j hj => by simpa only [if_pos hj] using h3 j hj, ?_⟩
      intro δ hδ h
      simp only [hD] at h4
      exact h4 δ hδ h
  have hmon : ∀ i j, i < j → j < om 3 → ξ i < ξ j := fun i j hij hj => (main j hj).2.2.1 i hij
  set γ := nsup ξ (om 3) with hγ
  have hN : Nrm (om 3) γ (nsup ξ) := nrm_nsup (rg_om 2).succ hmon (fun i hi => lt_nsup ξ hi)
    (fun b hb => (nsup_lt_iff _ _ _).1 hb)
  have hγt : γ < tau := by
    obtain ⟨b, h1, h2⟩ := bdo rg_tau.succ (om 3) (rg_tau.card_lt h3t) ξ (fun i hi => (main i hi).2.1)
    refine lt_of_le_of_lt (not_lt.1 fun h => ?_) h1
    obtain ⟨j, hj, h3⟩ := (nsup_lt_iff _ _ _).1 h
    exact absurd (h2 j hj) (not_lt.2 h3)
  have hγc : γ.cof.ord = om 3 := nrm_cof (rg_om 2) hN
  obtain ⟨c, hc, m0, hm0⟩ := f3 γ hγt hγc
  obtain ⟨δ, hδ, hδc, hδ1, hδ2⟩ := hC _ (clb_preim (rg_om 2) hN hc)
  have hδl := cof_lim hδc (rg_om 0)
  have hdom : ∀ i ∈ C δ, Dom ξ i δ (ξ i) := by
    intro i hi
    refine (main i ((hδ2 i hi).2.trans hδ)).2.2.2 δ hδ ⟨γ, hγt, m0, fun n hn j hj _ => ?_⟩
    exact hm0 n hn _ (hδ2 j hj).1 (hN.1 j ((hδ2 j hj).2.trans hδ))
  obtain ⟨b, hb1, hb2, hb3⟩ := sel hδl.1 hδl.2 hδc (C δ) hδ1
  have hR1 := rg_om 0
  -- pigeonhole
  have hNl : ∀ l, ∃ N : ℕ, l < om 1 → ∀ n ≥ N, (∀ j ∈ C δ, j ≤ b l → f (nsup ξ j) n < f (ξ (b l)) n) ∧
      f (ξ (b l)) n < f (nsup ξ (b (l + 1))) n := by
    intro l
    by_cases hl : l < om 1
    · obtain ⟨n0, h0⟩ := hdom (b l) (hb1 l hl).1
      have h5 := hR1.succ l hl
      have h6 := (hb1 (l + 1) h5).2.trans hδ
      obtain ⟨n1, h1⟩ := f2 (ξ (b l)) (nsup ξ (b (l + 1))) (lt_nsup ξ (hb2 _ _ (lt_succ' l) h5))
        ((hN.1 _ h6).trans hγt)
      exact ⟨max n0 n1, fun _ n hn => ⟨h0 n ((le_max_left _ _).trans hn),
        h1 n ((le_max_right _ _).trans hn)⟩⟩
    · exact ⟨0, fun h => absurd h hl⟩
  choose N hNN using hNl
  obtain ⟨N0, hN0⟩ := pig hR1.succ hR1.aleph0 N
  obtain ⟨q, hq1, hq2, hq3⟩ := sel hR1.succ (rg_pos hR1) (rg_ord hR1) _ hN0
  have hδt := hN.1 δ hδ
  have hbq : ∀ i < om 1, b (q i + 1) < δ := fun i hi => (hb1 _ (hR1.succ _ (hq1 i hi).2)).2
  have hself : ∀ i < om 1, i ≤ q i := by
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro hi
      by_contra hc
      push Not at hc
      exact absurd (hq2 _ _ hc hi) (not_lt.2 (ih _ hc (hc.trans hi)))
  have hG : Good f (nsup ξ δ) (fun i => nsup ξ (b (q i + 1))) N0 := by
    refine ⟨fun i hi => hN.2.1 _ _ (hbq i hi) hδ, ?_, ?_, ?_⟩
    · intro i j hij hj
      have h5 := hR1.succ _ (hq1 j hj).2
      exact hN.2.1 _ _ (hb2 _ _ ((Order.add_one_le_iff.2 (hq2 _ _ hij hj)).trans_lt (lt_succ' _)) h5)
        ((hbq j hj).trans hδ)
    · intro x hx
      obtain ⟨j, hj, h1⟩ := (nsup_lt_iff _ _ _).1 hx
      obtain ⟨i, hi, h2⟩ := hb3 j hj
      obtain ⟨i', hi', h3⟩ := hq3 i hi
      refine ⟨i', hi', h1.trans_lt (lt_nsup ξ (h2.trans (hb2 _ _ (h3.trans (lt_succ' _))
        (hR1.succ _ (hq1 i' hi').2))))⟩
    · intro n hn i j hij hj
      have h5 := hNN (q j) (hq1 j hj).2 n (by rw [(hq1 j hj).1]; exact hn)
      have h6 := hR1.succ _ (hq1 i (hij.trans hj)).2
      refine (h5.1 (b (q i + 1)) (hb1 _ h6).1 ?_).trans h5.2
      rcases (Order.add_one_le_iff.2 (hq2 _ _ hij hj)).eq_or_lt with h | h
      · rw [h]
      · exact (hb2 _ _ h (hq1 j hj).2).le
  have hnδ : Nrm (om 1) (nsup ξ δ) (fun i => nsup (fun i => nsup ξ (b (q i + 1))) i) := by
    refine nrm_nsup hR1.succ hG.2.1 hG.1 (fun x hx => ?_)
    obtain ⟨i, hi, h⟩ := hG.2.2.1 x hx
    exact ⟨i, hi, h.le⟩
  refine ⟨nsup ξ δ, ⟨nrm_cof hR1 hnδ, _, _, hG⟩, lt_of_le_of_lt (by simp) (lt_nsup ξ hδl.2),
    hδt.trans hγt, ?_⟩
  refine hA.2 _ (hδt.trans hγt) (fun x hx => ?_)
  obtain ⟨j, hj, h1⟩ := (nsup_lt_iff _ _ _).1 hx
  have h2 := hδl.1 j hj
  exact ⟨ξ (j + 1), (main _ (h2.trans hδ)).1, h1.trans_lt (hmon _ _ (lt_succ' _) (h2.trans hδ)),
    lt_nsup ξ h2⟩


structure HP (f : Ordinal.{0} → ℕ → Ordinal.{0}) (α : Ordinal.{0}) (h : ℕ → Ordinal.{0}) : Prop where
  le : ∀ n, h n ≤ mu
  h1 : ∀ ζ < α, ∃ n0, ∀ n ≥ n0, f ζ n < h n
  h2 : ∃ n0, ∀ n ≥ n0, h n ≤ f α n
  h3 : ∀ N : ℕ → Ordinal.{0}, ∃ ζ < α, ∃ n0, ∀ n ≥ n0, ∀ k, N k < h n → N k ≤ f ζ n
  h4 : ∀ F : ℕ → Ordinal.{0}, ∃ ζ1 < α, ∀ ζ, ζ1 < ζ → ζ < α →
    ∃ n0, ∀ n ≥ n0, (f ζ n < F n ↔ f ζ1 n < F n)

theorem exists_h {f : Ordinal.{0} → ℕ → Ordinal.{0}} (f1 : ∀ β < tau, ∀ n, f β n < om (n + 1))
    (f2 : ∀ α β, α < β → β < tau → ∃ n0, ∀ n ≥ n0, f α n < f β n)
    {α : Ordinal.{0}} (hα : α < tau) {a : Ordinal.{0} → Ordinal.{0}} {n0 : ℕ} (hG : Good f α a n0) :
    ∃ h, HP f α h := by
  obtain ⟨g1, g2, g3, g4⟩ := hG
  have hR := rg_om 0
  let h : ℕ → Ordinal.{0} := fun n => sSup ((fun i => f (a i) n) '' Set.Iio (om 1))
  have hlt : ∀ n b, b < h n ↔ ∃ i < om 1, b < f (a i) n := by
    intro n b
    dsimp only [h]
    rw [lt_csSup_iff' (Ordinal.bddAbove_of_small)]
    simp
  have hle : ∀ n i, i < om 1 → f (a i) n ≤ h n := fun n i hi =>
    le_csSup (Ordinal.bddAbove_of_small) ⟨i, hi, rfl⟩
  have hlt' : ∀ n ≥ n0, ∀ i, i < om 1 → f (a i) n < h n := fun n hn i hi =>
    (hlt n _).2 ⟨i + 1, hR.succ i hi, g4 n hn _ _ (lt_succ' i) (hR.succ i hi)⟩
  refine ⟨h, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro n
    refine not_lt.1 fun hc => ?_
    obtain ⟨i, hi, h1⟩ := (hlt n _).1 hc
    exact lt_asymm h1 ((f1 _ ((g1 i hi).trans hα) n).trans (om_lt_mu _))
  · intro ζ hζ
    obtain ⟨i, hi, h1⟩ := g3 ζ hζ
    obtain ⟨n1, h2⟩ := f2 _ _ h1 ((g1 i hi).trans hα)
    exact ⟨max n0 n1, fun n hn => (h2 n ((le_max_right _ _).trans hn)).trans
      (hlt' n ((le_max_left _ _).trans hn) i hi)⟩
  · have : ∀ i, ∃ N : ℕ, i < om 1 → ∀ n ≥ N, f (a i) n < f α n := by
      intro i
      by_cases hi : i < om 1
      · obtain ⟨N, hN⟩ := f2 _ _ (g1 i hi) hα
        exact ⟨N, fun _ => hN⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose N hN using this
    obtain ⟨N0, hN0⟩ := pig hR.succ hR.aleph0 N
    refine ⟨max n0 N0, fun n hn => not_lt.1 fun hc => ?_⟩
    obtain ⟨i, hi, h1⟩ := (hlt n _).1 hc
    obtain ⟨j, hj, h2, h3⟩ := hN0 i hi
    have h4 := g4 n ((le_max_left _ _).trans hn) i j h2 h3
    have h5 := hN j h3 n (by rw [show N j = N0 from hj]; exact (le_max_right _ _).trans hn)
    exact lt_asymm h1 (h4.trans h5)
  · intro N
    have : ∀ p : ℕ × ℕ, ∃ i, i < om 1 ∧ (N p.1 < h p.2 → N p.1 < f (a i) p.2) := by
      intro p
      by_cases hp : N p.1 < h p.2
      · obtain ⟨i, hi, h1⟩ := (hlt _ _).1 hp
        exact ⟨i, hi, fun _ => h1⟩
      · exact ⟨0, rg_pos hR, fun h => absurd h hp⟩
    choose i hi1 hi2 using this
    obtain ⟨b, hb, h1⟩ := bd hR.succ i (by simpa using hR.aleph0) hi1
    exact ⟨a b, g1 b hb, n0, fun n hn k hk => ((hi2 (k, n) hk).trans (g4 n hn _ _ (h1 _) hb)).le⟩
  · intro F
    have : ∀ n : ℕ, ∃ i, i < om 1 ∧ ((∃ i < om 1, F n ≤ f (a i) n) → F n ≤ f (a i) n) := by
      intro n
      by_cases hp : ∃ i < om 1, F n ≤ f (a i) n
      · obtain ⟨i, hi, h1⟩ := hp
        exact ⟨i, hi, fun _ => h1⟩
      · exact ⟨0, rg_pos hR, fun h => absurd h hp⟩
    choose i hi1 hi2 using this
    obtain ⟨b, hb, h1⟩ := bd hR.succ i (by simpa using hR.aleph0) hi1
    refine ⟨a b, g1 b hb, fun ζ h3 h4 => ?_⟩
    obtain ⟨j, hj, h5⟩ := g3 ζ h4
    obtain ⟨n1, k1⟩ := f2 _ _ h3 (h4.trans hα)
    obtain ⟨n2, k2⟩ := f2 _ _ h5 ((g1 j hj).trans hα)
    refine ⟨max n0 (max n1 n2), fun n hn => ?_⟩
    have l1 := k1 n (((le_max_left _ _).trans (le_max_right _ _)).trans hn)
    have l2 := k2 n (((le_max_right _ _).trans (le_max_right _ _)).trans hn)
    refine ⟨fun h => l1.trans h, fun h => not_le.1 fun hc => ?_⟩
    have := hi2 n ⟨j, hj, hc.trans l2.le⟩
    exact absurd h (not_lt.2 (this.trans (g4 n ((le_max_left _ _).trans hn) _ _ (h1 n) hb).le))

/-- `N` covers countable subsets of `θ`, with index set `ν`. -/
def Cov (θ ν : Ordinal.{0}) (N : Ordinal.{0} → ℕ → Ordinal.{0}) : Prop :=
  ∀ X : ℕ → Ordinal.{0}, (∀ k, X k < θ) → ∃ l < ν, ∀ k, ∃ k', X k = N l k'

theorem cov_trans {θ θ' ν : Ordinal.{0}} (h : θ.card ≤ θ'.card) (hN : ∃ N, Cov θ' ν N) :
    ∃ N, Cov θ ν N := by
  classical
  obtain ⟨N, hN⟩ := hN
  obtain ⟨j, hj1, hj2⟩ := inj_of_card h
  have : ∀ i, ∃ a, (∃ a, a < θ ∧ j a = i) → (a < θ ∧ j a = i) := by
    intro i
    by_cases h : ∃ a, a < θ ∧ j a = i
    · obtain ⟨a, ha⟩ := h; exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose g hg using this
  refine ⟨fun l k => g (N l k), fun X hX => ?_⟩
  obtain ⟨l, hl, h1⟩ := hN (fun k => j (X k)) (fun k => hj1 _ (hX k))
  refine ⟨l, hl, fun k => ?_⟩
  obtain ⟨k', h2⟩ := h1 k
  refine ⟨k', ?_⟩
  dsimp only at h2 ⊢
  rw [← h2]
  have := hg _ ⟨X k, hX k, rfl⟩
  exact (hj2 _ this.1 _ (hX k) this.2).symm

theorem card_le_om {n : ℕ} {b : Ordinal.{0}} (h : b < om (n + 1)) : b.card ≤ (om n).card := by
  have : b.card < Cardinal.aleph ((n : Ordinal.{0}) + 1) := by
    rw [← Cardinal.lt_ord, Cardinal.ord_aleph]
    unfold om at h
    push_cast at h
    exact h
  rw [om, Ordinal.card_omega]
  rw [← Order.succ_eq_add_one, Cardinal.aleph_succ] at this
  exact Order.lt_succ_iff.1 this

theorem cov_exists (j : ℕ) : ∃ N, Cov (om (j + 1)) (om (j + 1)) N := by
  induction j with
  | zero =>
    have : ∀ b : Ordinal.{0}, ∃ g : ℕ → Ordinal.{0}, b < om 1 → ∀ x < b, ∃ k, x = g k := by
      intro b
      by_cases hb : b < om 1
      · have h1 := card_le_om (n := 0) hb
        obtain ⟨j, hj1, hj2⟩ := inj_of_card h1
        have : ∀ k : ℕ, ∃ x, (∃ x, x < b ∧ j x = k) → (x < b ∧ j x = k) := by
          intro i
          by_cases h : ∃ a, a < b ∧ j a = i
          · obtain ⟨a, ha⟩ := h; exact ⟨a, fun _ => ha⟩
          · exact ⟨0, fun h' => absurd h' h⟩
        choose g hg using this
        refine ⟨g, fun _ x hx => ?_⟩
        have h2 := hj1 x hx
        have h3 : om 0 = Ordinal.omega0 := by unfold om; simp
        rw [h3] at h2
        obtain ⟨k, hk⟩ := Ordinal.lt_omega0.1 h2
        have h4 := hg k ⟨x, hx, hk⟩
        exact ⟨k, hj2 _ hx _ h4.1 (hk.trans h4.2.symm)⟩
      · exact ⟨fun _ => 0, fun h => absurd h hb⟩
    choose g hg using this
    refine ⟨g, fun X hX => ?_⟩
    have hR := rg_om 0
    obtain ⟨b, hb, h1⟩ := bd hR.succ X (by simpa using hR.aleph0) hX
    exact ⟨b, hb, fun k => hg b hb _ (h1 k)⟩
  | succ j ih =>
    have : ∀ b, ∃ N, b < om (j + 2) → Cov b (om (j + 1)) N := by
      intro b
      by_cases hb : b < om (j + 2)
      · obtain ⟨N, hN⟩ := cov_trans (card_le_om hb) ih
        exact ⟨N, fun _ => hN⟩
      · exact ⟨fun _ _ => 0, fun h => absurd h hb⟩
    choose N hN using this
    have hR := rg_om (j + 1)
    have hp : (om (j + 1)) ≠ 0 := (rg_pos (rg_om j)).ne'
    refine ⟨fun i => N (i / om (j + 1)) (i % om (j + 1)), fun X hX => ?_⟩
    obtain ⟨b, hb, h1⟩ := bd hR.succ X (by simpa using hR.aleph0) hX
    obtain ⟨l, hl, h2⟩ := hN b hb X h1
    refine ⟨om (j + 1) * b + l, ?_, ?_⟩
    · have hc : ∀ x : Ordinal.{0}, x < om (j + 2) ↔ x.card < Cardinal.aleph ((j + 2 : ℕ) : Ordinal.{0}) := by
        intro x
        rw [← Cardinal.lt_ord, Cardinal.ord_aleph]; rfl
      have h0 := Cardinal.aleph0_le_aleph ((j + 2 : ℕ) : Ordinal.{0})
      rw [hc, Ordinal.card_add, Ordinal.card_mul]
      exact Cardinal.add_lt_of_lt h0 (Cardinal.mul_lt_of_lt h0 ((hc _).1 (om_mono (Nat.lt_succ_self _)))
        ((hc _).1 hb)) ((hc _).1 (hl.trans (om_mono (Nat.lt_succ_self _))))
    · have e1 : (om (j + 1) * b + l) / om (j + 1) = b := by
        rw [Ordinal.mul_add_div _ hp, Ordinal.div_eq_zero_of_lt hl, add_zero]
      have e2 : (om (j + 1) * b + l) % om (j + 1) = l := by
        rw [Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt hl]
      simp only [e1, e2]
      exact h2

theorem bad_ns {f : Ordinal.{0} → ℕ → Ordinal.{0}}
    (f2 : ∀ α β, α < β → β < tau → ∃ n0, ∀ n ≥ n0, f α n < f β n)
    {S : Set Ordinal.{0}} {h : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hS : ∀ α ∈ S, α.cof.ord = om 1 ∧ HP f α (h α)) (m : ℕ) {γ : Ordinal.{0}} (hγ : γ ≤ tau)
    {e : Ordinal.{0} → Ordinal.{0}} (he : Nrm (om (m + 2)) γ e) :
    ¬ Stn (om (m + 2)) {i | e i ∈ S ∧ {n | ∃ j < i, e j ∈ S ∧ h (e j) n = h (e i) n}.Infinite} := by
  classical
  intro hst
  have hR := rg_om (m + 1)
  have hR1 := rg_om 0
  obtain ⟨hN0, hN⟩ : ∃ N : Ordinal.{0} → Ordinal.{0} → ℕ → Ordinal.{0},
      ∀ θ < om (m + 2), Cov θ (om (m + 1)) (N θ) := by
    have : ∀ θ, ∃ N, θ < om (m + 2) → Cov θ (om (m + 1)) N := by
      intro b
      by_cases hb : b < om (m + 2)
      · obtain ⟨N, hN⟩ := cov_trans (card_le_om hb) (cov_exists m)
        exact ⟨N, fun _ => hN⟩
      · exact ⟨fun _ _ => 0, fun h => absurd h hb⟩
    choose N hN using this
    exact ⟨N, hN⟩
  -- restrict to limit points above ω_{m+1}
  have hst0 := stn_inter hR hst (clb_univ hR) (fun _ => om (m + 1))
    (fun _ _ => om_mono (Nat.lt_succ_self _))
  set B := {a | a ∈ {i | e i ∈ S ∧ {n | ∃ j < i, e j ∈ S ∧ h (e j) n = h (e i) n}.Infinite} ∧
    a ∈ Set.univ ∧ (∀ b < a, om (m + 1) < a) ∧ ∀ b < a, b + 1 < a} with hB
  let NN : Ordinal.{0} → Ordinal.{0} → ℕ → Ordinal.{0} :=
    fun θ l k => h (e (hN0 θ l (Nat.unpair k).1)) (Nat.unpair k).2
  have hcofinal : ∀ i ∈ B, i < om (m + 2) → ∀ b < e i, ∃ j < i, b < e j := by
    intro i hi hik b hb
    obtain ⟨j, hj, h1⟩ := he.2.2.2 i hik b hb
    exact ⟨j + 1, hi.2.2.2 j hj, h1⟩
  -- first pressing data
  have p1 : ∀ i, ∃ θ l, i ∈ B → 0 < i → i < om (m + 2) → (θ < i ∧ l < i ∧
      ∀ n, (∃ j < i, e j ∈ S ∧ h (e j) n = h (e i) n) → ∃ k, h (e i) n = NN θ l k) := by
    intro i
    by_cases hi : i ∈ B ∧ 0 < i ∧ i < om (m + 2)
    · obtain ⟨hi, hi0, hik⟩ := hi
      have hcl := cof_lim (hS _ hi.1.1).1 hR1
      have hcc : Cardinal.aleph0 < (e i).cof := by
        rw [← Cardinal.ord_lt_ord, (hS _ hi.1.1).1, Cardinal.ord_aleph0]
        exact hR1.1
      have : ∀ n : ℕ, ∃ j, j < i ∧ ((∃ j < i, e j ∈ S ∧ h (e j) n = h (e i) n) →
          h (e j) n = h (e i) n) := by
        intro n
        by_cases hn : ∃ j < i, e j ∈ S ∧ h (e j) n = h (e i) n
        · obtain ⟨j, hj, -, h1⟩ := hn
          exact ⟨j, hj, fun _ => h1⟩
        · exact ⟨0, hi0, fun h => absurd h hn⟩
      choose X hX1 hX2 using this
      obtain ⟨b, hb, h1⟩ := bd hcl.1 (fun n => e (X n)) (by simpa using hcc)
        (fun n => he.2.1 _ _ (hX1 n) hik)
      obtain ⟨θ, hθ, h2⟩ := hcofinal i hi hik b hb
      have h3 : ∀ k, X k < θ := fun k => not_le.1 fun hc => by
        have h4 := (h1 k).trans h2
        rcases hc.eq_or_lt with hc | hc
        · rw [hc] at h4; exact lt_irrefl _ h4
        · exact lt_asymm h4 (he.2.1 _ _ hc ((hX1 k).trans hik))
      obtain ⟨l, hl, h4⟩ := hN θ (hθ.trans hik) X h3
      refine ⟨θ, l, fun _ _ _ => ⟨hθ, hl.trans (hi.2.2.1 0 hi0), fun n hn => ?_⟩⟩
      obtain ⟨k, hk⟩ := h4 n
      refine ⟨Nat.pair k n, ?_⟩
      simp only [NN, Nat.unpair_pair]
      rw [← hk]
      exact (hX2 n hn).symm
    · exact ⟨0, 0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hi⟩
  choose θ l hθl using p1
  obtain ⟨θ0, -, st1⟩ := fodor hR hst0 θ (fun a h1 h2 h3 => (hθl a h1 h2 h3).1)
  obtain ⟨l0, -, st2⟩ := fodor hR st1 l (fun a h1 h2 h3 => (hθl a h1.1 h2 h3).2.1)
  set B2 := {a | a ∈ {a | a ∈ B ∧ θ a = θ0} ∧ l a = l0} with hB2
  let N := NN θ0 l0
  let F : Ordinal.{0} → ℕ → Ordinal.{0} := fun j n => sInf {v | (∃ k, v = N k) ∧ f (e j) n < v}
  have p2 : ∀ i, ∃ j, i ∈ B2 → 0 < i → i < om (m + 2) → (j < i ∧ ∃ n0, ∀ n ≥ n0,
      (∃ j < i, e j ∈ S ∧ h (e j) n = h (e i) n) → h (e i) n = F j n) := by
    intro i
    by_cases hi : i ∈ B2 ∧ 0 < i ∧ i < om (m + 2)
    · obtain ⟨hi, hi0, hik⟩ := hi
      have hi1 := hθl i hi.1.1 hi0 hik
      rw [hi.1.2, hi.2] at hi1
      have hH := (hS _ hi.1.1.1.1).2
      obtain ⟨ζ, hζ, n0, h1⟩ := hH.h3 N
      obtain ⟨j, hj, h2⟩ := hcofinal i hi.1.1 hik ζ hζ
      have h3 := he.2.1 _ _ hj hik
      obtain ⟨n1, h4⟩ := f2 _ _ h2 ((he.1 j (hj.trans hik)).trans_le hγ)
      obtain ⟨n2, h5⟩ := hH.h1 _ h3
      refine ⟨j, fun _ _ _ => ⟨hj, max n0 (max n1 n2), fun n hn hZ => ?_⟩⟩
      obtain ⟨k, hk⟩ := hi1.2.2 n hZ
      have l1 := h1 n ((le_max_left _ _).trans hn)
      have l2 := h4 n (((le_max_left _ _).trans (le_max_right _ _)).trans hn)
      have l3 := h5 n (((le_max_right _ _).trans (le_max_right _ _)).trans hn)
      have hmem : h (e i) n ∈ {v | (∃ k, v = N k) ∧ f (e j) n < v} := ⟨⟨k, hk⟩, l3⟩
      refine le_antisymm (not_lt.1 fun hc => ?_) (csInf_le' hmem)
      obtain ⟨⟨k', hk'⟩, h6⟩ := csInf_mem (⟨_, hmem⟩ : Set.Nonempty _)
      have h7 : N k' < h (e i) n := by rw [← hk']; exact hc
      have h8 := (l1 k' h7).trans l2.le
      rw [← hk'] at h8
      exact absurd h6 (not_lt.2 h8)
    · exact ⟨0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hi⟩
  choose j2 hj2 using p2
  obtain ⟨j0, -, st3⟩ := fodor hR st2 j2 (fun a h1 h2 h3 => (hj2 a h1 h2 h3).1)
  set B3 := {a | a ∈ B2 ∧ j2 a = j0} with hB3
  have p3 : ∀ i, ∃ j, i ∈ B3 → 0 < i → i < om (m + 2) → (j < i ∧ ∀ ζ, e j < ζ → ζ < e i →
      ∃ n0, ∀ n ≥ n0, (f ζ n < F j0 n ↔ f (e j) n < F j0 n)) := by
    intro i
    by_cases hi : i ∈ B3 ∧ 0 < i ∧ i < om (m + 2)
    · obtain ⟨hi, hi0, hik⟩ := hi
      have hH := (hS _ hi.1.1.1.1.1).2
      obtain ⟨ζ1, hζ1, h1⟩ := hH.h4 (F j0)
      obtain ⟨j, hj, h2⟩ := hcofinal i hi.1.1.1 hik ζ1 hζ1
      refine ⟨j, fun _ _ _ => ⟨hj, fun ζ h3 h4 => ?_⟩⟩
      obtain ⟨n0, k0⟩ := h1 ζ (h2.trans h3) h4
      obtain ⟨n1, k1⟩ := h1 (e j) h2 (he.2.1 _ _ hj hik)
      exact ⟨max n0 n1, fun n hn => (k0 n ((le_max_left _ _).trans hn)).trans
        (k1 n ((le_max_right _ _).trans hn)).symm⟩
    · exact ⟨0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hi⟩
  choose j3 hj3 using p3
  obtain ⟨j1, -, st4⟩ := fodor hR st3 j3 (fun a h1 h2 h3 => (hj3 a h1 h2 h3).1)
  obtain ⟨i, hi, hi0, hik⟩ := stn_unb hR st4 0 (rg_pos hR)
  obtain ⟨i', hi', hii, hik'⟩ := stn_unb hR st4 i hik
  have hi0' := hi0.trans hii
  have hH := (hS _ hi.1.1.1.1.1.1).2
  have q1 := hj2 i hi.1.1 hi0 hik
  rw [hi.1.2] at q1
  obtain ⟨-, n0, q1⟩ := q1
  have q2 := hj3 i hi.1 hi0 hik
  rw [hi.2] at q2
  have q3 := hj3 i' hi'.1 hi0' hik'
  rw [hi'.2] at q3
  have hs1 : i + 1 < i' := hi'.1.1.1.1.2.2.2 i hii
  have hs2 := hs1.trans hik'
  obtain ⟨n1, r1⟩ := hH.h1 (e j1) (he.2.1 _ _ q2.1 hik)
  obtain ⟨n2, r2⟩ := q3.2 (e (i + 1)) (he.2.1 _ _ (q2.1.trans (lt_succ' i)) hs2) (he.2.1 _ _ hs1 hik')
  obtain ⟨n3, r3⟩ := hH.h2
  obtain ⟨n4, r4⟩ := f2 (e i) (e (i + 1)) (he.2.1 _ _ (lt_succ' i) hs2) ((he.1 _ hs2).trans_le hγ)
  obtain ⟨n, hnZ, hn⟩ := hi.1.1.1.1.1.2.exists_gt (n0 + n1 + n2 + n3 + n4)
  have s0 := q1 n (by omega) hnZ
  have s1 := r1 n (by omega)
  have s2 := r2 n (by omega)
  have s3 := r3 n (by omega)
  have s4 := r4 n (by omega)
  rw [s0] at s1 s3
  exact absurd (s2.2 s1) (not_lt.2 (s3.trans s4.le))


theorem clb_image {κ γ : Ordinal.{0}} (hs : ∀ a < κ, a + 1 < κ) {e : Ordinal.{0} → Ordinal.{0}}
    (hn : Nrm κ γ e) {A : Set Ordinal.{0}} (hA : Clb κ A) :
    Clb γ {x | ∃ i < κ, i ∈ A ∧ x = e i} ∧
    ∀ a < γ, (∀ b < a, ∃ c ∈ {x | ∃ i < κ, i ∈ A ∧ x = e i}, b < c ∧ c < a) →
      ∃ i < κ, i ∈ A ∧ a = e i ∧ ∀ b < i, b + 1 < i := by
  have key : ∀ a < γ, (∀ b < a, ∃ c ∈ {x | ∃ i < κ, i ∈ A ∧ x = e i}, b < c ∧ c < a) →
      ∃ i < κ, i ∈ A ∧ a = e i ∧ ∀ b < i, b + 1 < i := by
    intro a ha h
    obtain ⟨i0, hi0, h0⟩ := hn.2.2.1 a ha
    obtain ⟨i, ⟨hi, h1⟩, h2⟩ := WellFounded.has_min Ordinal.lt_wf {i | i < κ ∧ a ≤ e i}
      ⟨i0, hi0, h0.le⟩
    have hlt : ∀ l < κ, e l < e i → l < i := fun l hl h => not_le.1 fun hc => by
      rcases hc.eq_or_lt with hc | hc
      · rw [hc] at h; exact lt_irrefl _ h
      · exact lt_asymm h (hn.2.1 _ _ hc hl)
    have h3 : a = e i := by
      refine le_antisymm h1 (not_lt.1 fun h3 => ?_)
      obtain ⟨j, hj, h4⟩ := hn.2.2.2 i hi a h3
      have h7 : e j < a := not_le.1 fun h7 => h2 j ⟨hj.trans hi, h7⟩ hj
      obtain ⟨_, ⟨l, hl, -, rfl⟩, h8, h9⟩ := h _ h7
      have h10 : j < l := not_le.1 fun h10 => by
        rcases h10.eq_or_lt with h10 | h10
        · subst h10; exact lt_irrefl _ h8
        · exact lt_asymm h8 (hn.2.1 _ _ h10 (hj.trans hi))
      have h11 : e (j + 1) ≤ e l := by
        rcases (Order.add_one_le_iff.2 h10).eq_or_lt with h | h
        · rw [h]
        · exact (hn.2.1 _ _ h hl).le
      exact lt_asymm h9 (h4.trans_le h11)
    have h4 : ∀ b < i, ∃ c ∈ A, b < c ∧ c < i := by
      intro b hb
      obtain ⟨_, ⟨l, hl, hlA, rfl⟩, h8, h9⟩ := h (e b) (by rw [h3]; exact hn.2.1 _ _ hb hi)
      refine ⟨l, hlA, not_le.1 fun h10 => ?_, hlt l hl (h3 ▸ h9)⟩
      rcases h10.eq_or_lt with h10 | h10
      · subst h10; exact lt_irrefl _ h8
      · exact lt_asymm h8 (hn.2.1 _ _ h10 (hb.trans hi))
    refine ⟨i, hi, hA.2 i hi h4, h3, fun b hb => ?_⟩
    obtain ⟨c, -, h5, h6⟩ := h4 b hb
    exact (Order.add_one_le_iff.2 h5).trans_lt h6
  refine ⟨⟨?_, ?_⟩, key⟩
  · intro a ha
    obtain ⟨i, hi, h⟩ := hn.2.2.1 a ha
    obtain ⟨j, hj, h1, h2⟩ := hA.1 i hi
    exact ⟨e j, ⟨j, h2, hj, rfl⟩, h.trans (hn.2.1 _ _ h1 h2), hn.1 j h2⟩
  · intro a ha h
    obtain ⟨i, h1, h2, h3, -⟩ := key a ha h
    exact ⟨i, h1, h2, h3⟩

theorem cof_cases {γ : Ordinal.{0}} (hγ : γ < tau) (hl : Cardinal.aleph0 ≤ γ.cof) :
    ∃ n : ℕ, γ.cof.ord = om n := by
  have h1 : γ.cof ≤ Cardinal.aleph Ordinal.omega0 := by
    have := card_of_lt_tau hγ
    rw [mu, Ordinal.card_omega] at this
    exact (Ordinal.cof_le_card γ).trans this
  obtain ⟨o, ho⟩ := Cardinal.mem_range_aleph_iff.2 hl
  rw [← ho] at h1
  have h2 := Cardinal.aleph_le_aleph.1 h1
  rcases h2.eq_or_lt with h2 | h2
  · exfalso
    subst h2
    have h3 : (Ordinal.omega Ordinal.omega0).cof = (Ordinal.omega Ordinal.omega0).card := by
      rw [Ordinal.card_omega, ← Cardinal.ord_aleph, ho, Ordinal.cof_ord_cof]
    rw [Ordinal.cof_omega Ordinal.isSuccLimit_omega0, Ordinal.card_omega, Ordinal.cof_omega0,
      ← Cardinal.aleph_zero] at h3
    have := Cardinal.aleph_lt_aleph.2 Ordinal.omega0_pos
    rw [h3] at this
    exact lt_irrefl _ this
  · obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 h2
    exact ⟨n, by rw [← ho, Cardinal.ord_aleph]; rfl⟩

theorem freeP {f : Ordinal.{0} → ℕ → Ordinal.{0}}
    (f2 : ∀ α β, α < β → β < tau → ∃ n0, ∀ n ≥ n0, f α n < f β n)
    {S : Set Ordinal.{0}} {h : Ordinal.{0} → ℕ → Ordinal.{0}}
    (hS : ∀ α ∈ S, α.cof.ord = om 1 ∧ HP f α (h α)) (γ : Ordinal.{0}) : γ < tau →
    ∃ D : Ordinal.{0} → Set Ordinal.{0}, ∃ ν : Ordinal.{0} → ℕ,
      (∀ α ∈ S, α ≤ γ → Clb α (D α)) ∧ ∀ α ∈ S, ∀ β ∈ S, α < β → β ≤ γ →
        ∀ x ∈ D α, x ∈ D β → 0 < x → x < α → ∀ n, ν α ≤ n → ν β ≤ n → h α n ≠ h β n := by
  classical
  induction γ using WellFoundedLT.induction with
  | ind γ ih =>
  intro hγ
  have hR1 := rg_om 0
  by_cases hlim : (∀ a < γ, a + 1 < γ) ∧ 0 < γ
  swap
  · have hnS : γ ∉ S := fun hc => hlim (cof_lim (hS γ hc).1 hR1)
    by_cases h0 : 0 < γ
    · have : ∃ a < γ, γ ≤ a + 1 := by
        by_contra hc
        push Not at hc
        exact hlim ⟨hc, h0⟩
      obtain ⟨a, ha, ha'⟩ := this
      obtain ⟨D, ν, h1, h2⟩ := ih a ha (ha.trans hγ)
      have hle : ∀ α ∈ S, α ≤ γ → α ≤ a := fun α hα h => Order.lt_add_one_iff.1
        ((lt_of_le_of_ne h (fun e => hnS (e ▸ hα))).trans_le ha')
      exact ⟨D, ν, fun α hα h => h1 α hα (hle α hα h),
        fun α hα β hβ hab h => h2 α hα β hβ hab (hle β hβ h)⟩
    · have h0' : γ = 0 := le_antisymm (not_lt.1 h0) (by simp)
      have hle : ∀ α ∈ S, ¬ α ≤ γ := fun α hα h => hnS (by
        have : α = γ := le_antisymm h (by rw [h0']; simp)
        exact this ▸ hα)
      exact ⟨fun _ => ∅, fun _ => 0, fun α hα h => absurd h (hle α hα),
        fun α hα β hβ hab h => absurd h (hle β hβ)⟩
  obtain ⟨hs, h0⟩ := hlim
  have hcf : Cardinal.aleph0 ≤ γ.cof :=
    Ordinal.aleph0_le_cof.2 ⟨not_isMin_iff.2 ⟨0, h0⟩, Order.isSuccPrelimit_iff_succ_lt.mpr hs⟩
  obtain ⟨e, he⟩ := exists_nrm hs h0
  -- a good club
  have hE : ∃ E, Clb γ E ∧ ∀ α ∈ S, α ≤ γ → (∀ b < α, ∃ c ∈ E, b < c ∧ c < α) →
      ∃ N : ℕ, ∀ n ≥ N, ∀ β ∈ S, β < α → (∀ b < β, ∃ c ∈ E, b < c ∧ c < β) → h β n ≠ h α n := by
    obtain ⟨m, hm⟩ := cof_cases hγ hcf
    rw [hm] at he
    have hκs : ∀ a < om m, a + 1 < om m := by
      have := Cardinal.isSuccLimit_ord hcf
      rw [hm] at this
      exact fun a ha => this.add_one_lt ha
    have hcu : Clb (om m) Set.univ :=
      ⟨fun a ha => ⟨a + 1, trivial, lt_succ' _, hκs a ha⟩, fun _ _ _ => trivial⟩
    by_cases hm2 : m < 2
    · -- no limit points in S below γ
      obtain ⟨k1, k2⟩ := clb_image hκs he hcu
      refine ⟨_, k1, fun α hα hαγ _ => ⟨0, fun n _ β hβ hβα hacc => ?_⟩⟩
      exfalso
      obtain ⟨i, hi, -, h3, h4⟩ := k2 β (hβα.trans_le hαγ) hacc
      have hi1 : i < om 1 := hi.trans_le (om_mono' (by omega))
      have hcl := cof_lim (hS β hβ).1 hR1
      have hcc : i.card < β.cof := by
        rw [← Cardinal.lt_ord, (hS β hβ).1]; exact hi1
      obtain ⟨b, hb, h5⟩ := bdo hcl.1 i hcc e (fun j hj => by rw [h3]; exact he.2.1 _ _ hj hi)
      rw [h3] at hb
      obtain ⟨j, hj, h6⟩ := he.2.2.2 i hi b hb
      exact lt_asymm h6 (h5 _ (h4 j hj))
    · obtain ⟨m, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
      have hns := bad_ns f2 hS m hγ.le he
      unfold Stn at hns
      push Not at hns
      obtain ⟨A, hA, h1⟩ := hns
      obtain ⟨k1, k2⟩ := clb_image hκs he hA
      refine ⟨_, k1, fun α hα hαγ hacc => ?_⟩
      have hne : α ≠ γ := by
        rintro rfl
        rw [(hS α hα).1] at hm
        exact absurd hm (om_mono (by omega)).ne
      obtain ⟨i, hi, hiA, h3, h4⟩ := k2 α (lt_of_le_of_ne hαγ hne) hacc
      have hi0 : 0 < i := by
        by_contra hc
        have hi0 : i = 0 := le_antisymm (not_lt.1 hc) (by simp)
        obtain ⟨c, ⟨l, hl, -, rfl⟩, -, h6⟩ := hacc 0 (cof_lim (hS α hα).1 hR1).2
        rw [h3] at h6
        rcases (show i ≤ l by rw [hi0]; simp).eq_or_lt with h | h
        · rw [h] at h6; exact lt_irrefl _ h6
        · exact lt_asymm h6 (he.2.1 _ _ h hl)
      have h5 : {n | ∃ j < i, e j ∈ S ∧ h (e j) n = h (e i) n}.Finite := by
        by_contra hc
        exact h1 i ⟨h3 ▸ hα, hc⟩ hi0 hi hiA
      obtain ⟨N, hN⟩ := h5.bddAbove
      refine ⟨N + 1, fun n hn β hβ hβα hacc' heq => ?_⟩
      obtain ⟨j, hj, -, h6, -⟩ := k2 β (hβα.trans_le hαγ) hacc'
      have hji : j < i := not_le.1 fun hc => by
        rw [h3, h6] at hβα
        rcases hc.eq_or_lt with hc | hc
        · rw [hc] at hβα; exact lt_irrefl _ hβα
        · exact lt_asymm hβα (he.2.1 _ _ hc hj)
      have := hN (show n ∈ {n | ∃ j < i, e j ∈ S ∧ h (e j) n = h (e i) n} from
        ⟨j, hji, h6 ▸ hβ, by rw [← h6, ← h3]; exact heq⟩)
      omega
  obtain ⟨E, hE1, hE2⟩ := hE
  have hIH : ∀ q, ∃ D : Ordinal.{0} → Set Ordinal.{0}, ∃ ν : Ordinal.{0} → ℕ, q < γ →
      (∀ α ∈ S, α ≤ q → Clb α (D α)) ∧ ∀ α ∈ S, ∀ β ∈ S, α < β → β ≤ q →
        ∀ x ∈ D α, x ∈ D β → 0 < x → x < α → ∀ n, ν α ≤ n → ν β ≤ n → h α n ≠ h β n := by
    intro q
    by_cases hq : q < γ
    · obtain ⟨D, ν, h1⟩ := ih q hq (hq.trans hγ)
      exact ⟨D, ν, fun _ => h1⟩
    · exact ⟨fun _ => ∅, fun _ => 0, fun h => absurd h hq⟩
  choose DD νν hDD using hIH
  let acc : Ordinal.{0} → Prop := fun α => ∀ b < α, ∃ c ∈ E, b < c ∧ c < α
  have hp : ∀ α, ∃ p, ¬ acc α → (p < α ∧ ∀ c ∈ E, p < c → α ≤ c) := by
    intro α
    by_cases h : acc α
    · exact ⟨0, fun h' => absurd h h'⟩
    · dsimp only [acc] at h
      push Not at h
      obtain ⟨p, hp⟩ := h
      exact ⟨p, fun _ => hp⟩
  choose p hp using hp
  have hq : ∀ α, ∃ q, α < γ → (q ∈ E ∧ α ≤ q ∧ q < γ ∧ ∀ c ∈ E, α ≤ c → q ≤ c) := by
    intro α
    by_cases h : α < γ
    · obtain ⟨c, h1, h2, h3⟩ := hE1.1 α h
      obtain ⟨q, ⟨hq1, hq2⟩, hq3⟩ := WellFounded.has_min Ordinal.lt_wf {c | c ∈ E ∧ α ≤ c} ⟨c, h1, h2.le⟩
      exact ⟨q, fun _ => ⟨hq1, hq2, (not_lt.1 (hq3 c ⟨h1, h2.le⟩)).trans_lt h3,
        fun c hc hc' => not_lt.1 (hq3 c ⟨hc, hc'⟩)⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose q hq using hq
  have hν : ∀ α, ∃ N : ℕ, α ∈ S → α ≤ γ → acc α →
      ∀ n ≥ N, ∀ β ∈ S, β < α → acc β → h β n ≠ h α n := by
    intro α
    by_cases h : α ∈ S ∧ α ≤ γ ∧ acc α
    · obtain ⟨N, hN⟩ := hE2 α h.1 h.2.1 h.2.2
      exact ⟨N, fun _ _ _ => hN⟩
    · exact ⟨0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
  choose Nν hNν using hν
  have hnacc : ∀ α, α ≤ γ → ¬ acc α → α < γ := fun α h1 h2 =>
    lt_of_le_of_ne h1 (fun e => h2 (by rw [e]; exact hE1.1))
  refine ⟨fun α => if acc α then E else {x | x = 0 ∨ (x ∈ DD (q α) α ∧ p α < x)},
    fun α => if acc α then Nν α else νν (q α) α, ?_, ?_⟩
  · intro α hα hαγ
    by_cases ha : acc α
    · simp only [if_pos ha]
      exact ⟨ha, fun a h1 h2 => hE1.2 a (h1.trans_le hαγ) h2⟩
    · simp only [if_neg ha]
      have hq1 := hq α (hnacc α hαγ ha)
      have hc := (hDD (q α) hq1.2.2.1).1 α hα hq1.2.1
      constructor
      · intro a h1
        obtain ⟨c, h2, h3, h4⟩ := hc.1 (max a (p α)) (max_lt h1 (hp α ha).1)
        exact ⟨c, Or.inr ⟨h2, (le_max_right _ _).trans_lt h3⟩, (le_max_left _ _).trans_lt h3, h4⟩
      · intro a h1 h2
        by_cases ha0 : a = 0
        · exact Or.inl ha0
        · right
          have h3 : ∀ b < a, ∃ c ∈ DD (q α) α, p α < c ∧ b < c ∧ c < a := by
            intro b hb
            obtain ⟨c, h3, h4, h5⟩ := h2 b hb
            rcases h3 with h3 | h3
            · rw [h3] at h4; exact absurd h4 (by simp)
            · exact ⟨c, h3.1, h3.2, h4, h5⟩
          refine ⟨hc.2 a h1 (fun b hb => ?_), ?_⟩
          · obtain ⟨c, h4, -, h5⟩ := h3 b hb; exact ⟨c, h4, h5⟩
          · obtain ⟨c, h4, h5, -, h6⟩ := h3 0 (lt_of_le_of_ne (by simp) (Ne.symm ha0))
            exact h5.trans h6
  · intro α hα β hβ hab hβγ x hx1 hx2 hx0 hxα n hn1 hn2
    have hαγ := hab.le.trans hβγ
    by_cases ha : acc α <;> by_cases hb : acc β <;>
      simp only [ha, hb, if_true, if_false] at hx1 hx2 hn1 hn2
    · exact hNν β hβ hβγ hb n hn2 α hα hab ha
    · rcases hx2 with hx2 | hx2
      · exact absurd hx2 hx0.ne'
      · exact absurd ((hp β hb).2 x hx1 hx2.2) (not_le.2 (hxα.trans hab))
    · rcases hx1 with hx1 | hx1
      · exact absurd hx1 hx0.ne'
      · exact absurd ((hp α ha).2 x hx2 hx1.2) (not_le.2 hxα)
    · rcases hx1 with hx1 | hx1
      · exact absurd hx1 hx0.ne'
      rcases hx2 with hx2 | hx2
      · exact absurd hx2 hx0.ne'
      have hqa := hq α (hnacc α hαγ ha)
      have hqb := hq β (hnacc β hβγ hb)
      by_cases hc : β ≤ q α
      · have : q α = q β := le_antisymm (hqa.2.2.2 _ hqb.1 (hab.le.trans hqb.2.1)) (hqb.2.2.2 _ hqa.1 hc)
        rw [this] at hx1 hn1
        exact (hDD (q β) hqb.2.2.1).2 α hα β hβ hab hqb.2.1 x hx1.1 hx2.1 hx0 hxα n hn1 hn2
      · push Not at hc
        have h5 : q α ≤ p β := not_lt.1 fun h => absurd ((hp β hb).2 _ hqa.1 h) (not_le.2 hc)
        exact absurd (hxα.trans_le (hqa.2.1.trans h5)) (not_lt.2 hx2.2.le)


theorem order_lem {I Λ : Type} (J : Set I) (s : I → Set Λ) (hs : ∀ i, (s i).Countable)
    (z : I → ℕ → Λ) (R : I → Set Λ)
    (hR : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (R i) (R j))
    (hz : ∀ i ∈ J, {n | z i n ∉ R i}.Finite)
    (hf : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → {n | z i n ∈ s j}.Finite) :
    ∃ ρ : I → Ordinal.{0}, Function.Injective ρ ∧
      ∀ i ∈ J, {n | ∃ j ∈ J, ρ j < ρ i ∧ z i n ∈ s j}.Finite := by
  classical
  let w : I → Ordinal.{0} := fun i => Ordinal.typein (α := I) WellOrderingRel i
  have hw : Function.Injective w := Ordinal.typein_injective _
  let E : I → I → Prop := fun i j => i ∈ J ∧ j ∈ J ∧ (s i ∩ R j).Nonempty
  have hE : ∀ i, {j | E i j}.Countable := by
    intro i
    have : ∀ j : {j | E i j}, ∃ l : s i, l.1 ∈ R j.1 := by
      rintro ⟨j, h1, h2, l, h3, h4⟩
      exact ⟨⟨l, h3⟩, h4⟩
    choose g hg using this
    have hgi : Function.Injective g := by
      intro a b hab
      by_contra hne
      have h1 := hg a
      have h2 := hg b
      rw [hab] at h1
      exact Set.disjoint_left.1 (hR a.1 a.2.2.1 b.1 b.2.2.1 (fun h => hne (Subtype.ext h))) h1 h2
    have := (hs i).to_subtype
    exact Set.countable_coe_iff.1 hgi.countable
  let P : I → I → Prop := Relation.ReflTransGen E
  have hP : ∀ i, {j | P i j}.Countable := by
    intro i
    let L : ℕ → Set I := fun n => Nat.rec {i} (fun _ A => ⋃ a ∈ A, {j | E a j}) n
    have hL : ∀ n, (L n).Countable := by
      intro n
      induction n with
      | zero => exact Set.countable_singleton i
      | succ n ih => exact ih.biUnion (fun a _ => hE a)
    refine (Set.countable_iUnion hL).mono ?_
    intro j hj
    induction hj with
    | refl => exact Set.mem_iUnion.2 ⟨0, rfl⟩
    | tail _ h2 ih =>
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 ih
      exact Set.mem_iUnion.2 ⟨n + 1, Set.mem_biUnion hn h2⟩
  have hb : ∀ j, ∃ i, P i j ∧ ∀ i', P i' j → w i ≤ w i' := by
    intro j
    obtain ⟨_, ⟨i, hi, rfl⟩, h⟩ := WellFounded.has_min Ordinal.lt_wf (w '' {i | P i j})
      ⟨_, j, Relation.ReflTransGen.refl, rfl⟩
    exact ⟨i, hi, fun i' hi' => not_lt.1 (h _ ⟨i', hi', rfl⟩)⟩
  choose b hb1 hb2 using hb
  have hc : ∀ i, ∃ c : I → ℕ, Set.InjOn c {j | P i j} := fun i =>
    (Set.countable_iff_exists_injOn).1 (hP i)
  choose c hc using hc
  let ρ : I → Ordinal.{0} := fun j => Ordinal.omega0 * w (b j) + (c (b j) j : ℕ)
  have h0 : Ordinal.omega0 ≠ 0 := Ordinal.omega0_ne_zero
  have e1 : ∀ j, ρ j / Ordinal.omega0 = w (b j) := fun j => by
    dsimp only [ρ]
    rw [Ordinal.mul_add_div _ h0, Ordinal.div_eq_zero_of_lt (Ordinal.nat_lt_omega0 _), add_zero]
  have e2 : ∀ j, ρ j % Ordinal.omega0 = (c (b j) j : ℕ) := fun j => by
    dsimp only [ρ]
    rw [Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt (Ordinal.nat_lt_omega0 _)]
  refine ⟨ρ, ?_, ?_⟩
  · intro i j hij
    have h1 : b i = b j := hw (by rw [← e1, ← e1, hij])
    have h2 : c (b i) i = c (b j) j := by
      have := e2 i
      rw [hij, e2 j] at this
      exact_mod_cast this.symm
    rw [h1] at h2
    exact hc (b j) (show P (b j) i from h1 ▸ hb1 i) (hb1 j) h2
  · intro i hi
    have hfin : {j | j ∈ J ∧ b j = b i ∧ c (b i) j < c (b i) i}.Finite := by
      refine Set.Finite.of_finite_image (f := c (b i)) ((Set.finite_lt_nat (c (b i) i)).subset ?_) ?_
      · rintro _ ⟨j, hj, rfl⟩; exact hj.2.2
      · intro j hj j' hj' h
        exact hc (b i) (show P (b i) j from hj.2.1 ▸ hb1 j) (show P (b i) j' from hj'.2.1 ▸ hb1 j') h
    refine ((hz i hi).union (hfin.biUnion (t := fun j => {n | z i n ∈ s j ∧ j ≠ i}) ?_)).subset ?_
    · intro j hj
      by_cases hij : i = j
      · subst hij; simp
      · exact (hf i hi j hj.1 hij).subset (fun n hn => hn.1)
    · rintro n ⟨j, hj, hlt, hn⟩
      by_cases hR' : z i n ∈ R i
      · right
        have hedge : E j i := ⟨hj, hi, z i n, hn, hR'⟩
        have h1 : w (b i) ≤ w (b j) := hb2 i _ ((hb1 j).tail hedge)
        have h2 : w (b j) ≤ w (b i) := by
          rw [← e1, ← e1]
          exact (Ordinal.le_div h0).2 ((Ordinal.mul_div_le _ _).trans hlt.le)
        have h3 : b j = b i := hw (le_antisymm h2 h1)
        refine Set.mem_biUnion (show j ∈ {j | j ∈ J ∧ b j = b i ∧ c (b i) j < c (b i) i} from
          ⟨hj, h3, ?_⟩) ⟨hn, ?_⟩
        · dsimp only [ρ] at hlt
          rw [h3] at hlt
          have := (add_lt_add_iff_left _).1 hlt
          exact_mod_cast this
        · rintro rfl; exact lt_irrefl _ hlt
      · left; exact hR'


theorem exists_lad (δ : Ordinal.{0}) (h : δ < om 1) (hl : (∀ a < δ, a + 1 < δ) ∧ 0 < δ) :
    ∃ l : ℕ → Ordinal.{0}, StrictMono l ∧ (∀ n, l n < δ) ∧ ∀ b < δ, ∃ n, b < l n := by
  obtain ⟨e, he⟩ := exists_nrm hl.1 hl.2
  have hcf : Cardinal.aleph0 ≤ δ.cof :=
    Ordinal.aleph0_le_cof.2 ⟨not_isMin_iff.2 ⟨0, hl.2⟩, Order.isSuccPrelimit_iff_succ_lt.mpr hl.1⟩
  have h0 : om 0 = Ordinal.omega0 := by unfold om; simp
  have hc : δ.cof = Cardinal.aleph0 := by
    refine le_antisymm ((Ordinal.cof_le_card δ).trans ?_) hcf
    have := card_le_om (n := 0) h
    rwa [h0, Ordinal.card_omega0] at this
  rw [hc, Cardinal.ord_aleph0] at he
  refine ⟨fun n => e n, fun a b hab => he.2.1 _ _ (by exact_mod_cast hab) (Ordinal.nat_lt_omega0 _),
    fun n => he.1 _ (Ordinal.nat_lt_omega0 _), fun b hb => ?_⟩
  obtain ⟨i, hi, h1⟩ := he.2.2.1 b hb
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hi
  exact ⟨n, h1⟩

theorem stn_univ {κ : Ordinal.{0}} (h : Rg κ) : Stn κ Set.univ := fun A hA => by
  obtain ⟨b, h1, h2, h3⟩ := hA.1 0 (rg_pos h)
  exact ⟨b, trivial, h2, h3, h1⟩

theorem fin_bd {κ : Ordinal.{0}} (h : Rg κ) {I : Type} {A : Set I} (hA : A.Finite)
    (g : I → Ordinal.{0}) (hg : ∀ i, g i < κ) : ∃ b < κ, ∀ i ∈ A, g i < b := by
  obtain ⟨b, hb, h1⟩ := bd h.succ (ι := A) (fun i => g i) (by
    have := hA.to_subtype
    exact (Cardinal.mk_lt_aleph0).trans h.aleph0) (fun i => hg i)
  exact ⟨b, hb, fun i hi => h1 ⟨i, hi⟩⟩

theorem tau_card : tau.card = vertexCardinal := by
  rw [tau, Ordinal.card_omega]; rfl

theorem tau_cof : tau.cof = vertexCardinal := by
  rw [← tau_card, ← rg_ord rg_tau, Cardinal.card_ord, rg_ord rg_tau]

theorem exists_fam : ∃ (I Λ : Type) (x y : I → ℕ → Λ), Fam I Λ x y ∧
    Cardinal.mk I = vertexCardinal ∧ Cardinal.mk Λ ≤ vertexCardinal := by
  classical
  obtain ⟨f, f1, f2, f3⟩ := exists_f
  have hst := good_stn f2 f3
  set S0 := {α | α.cof.ord = om 1 ∧ ∃ a n0, Good f α a n0} with hS0
  have hR := rg_tau
  have hR1 := rg_om 0
  have h1t : om 1 < tau := (om_lt_mu 1).trans mu_lt_tau
  have : ∀ α, ∃ h, α ∈ S0 → α < tau → HP f α h := by
    intro α
    by_cases h : α ∈ S0 ∧ α < tau
    · obtain ⟨⟨-, a, n0, hG⟩, h2⟩ := h
      obtain ⟨h, hh⟩ := exists_h f1 f2 h2 hG
      exact ⟨h, fun _ _ => hh⟩
    · exact ⟨fun _ => 0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose h hh using this
  let S : Set Ordinal.{0} := {α | α ∈ S0 ∧ α < tau}
  have hS : ∀ α ∈ S, α.cof.ord = om 1 ∧ HP f α (h α) := fun α hα => ⟨hα.1.1, hh α hα.1 hα.2⟩
  have hSt : Stn tau S := by
    intro A hA
    obtain ⟨a, h1, h2, h3, h4⟩ := hst A hA
    exact ⟨a, ⟨h1, h3⟩, h2, h3, h4⟩
  have hc : ∀ α, ∃ e, α ∈ S → Nrm (om 1) α e := by
    intro α
    by_cases hα : α ∈ S
    · have h1 := cof_lim (hS α hα).1 hR1
      obtain ⟨e, he⟩ := exists_nrm h1.1 h1.2
      exact ⟨e, fun _ => (hS α hα).1 ▸ he⟩
    · exact ⟨id, fun h => absurd h hα⟩
  choose c hc using hc
  let Lm : Set Ordinal.{0} := {δ | δ < om 1 ∧ (∀ a < δ, a + 1 < δ) ∧ 0 < δ}
  have hl : ∀ δ, ∃ l : ℕ → Ordinal.{0}, δ ∈ Lm →
      StrictMono l ∧ (∀ n, l n < δ) ∧ ∀ b < δ, ∃ n, b < l n := by
    intro δ
    by_cases hδ : δ ∈ Lm
    · obtain ⟨l, hl⟩ := exists_lad δ hδ.1 hδ.2
      exact ⟨l, fun _ => hl⟩
    · exact ⟨fun _ => 0, fun h => absurd h hδ⟩
  choose lad hlad using hl
  have hLst : Stn (om 1) Lm := by
    intro A hA
    obtain ⟨a, h1, h2, h3, h4⟩ := stn_inter hR1 (stn_univ hR1) (clb_univ hR1) (fun _ => 0)
      (fun _ _ => rg_pos hR1) A hA
    exact ⟨a, ⟨h3, h1.2.2.2, h2⟩, h2, h3, h4⟩
  -- types
  let T := tau.ToType
  let t : Ordinal.{0} → T := fun a => Ordinal.ToType.mk (if h : a < tau then ⟨a, h⟩ else ⟨0, rg_pos hR⟩)
  have ht : ∀ a b, a < tau → b < tau → t a = t b → a = b := by
    intro a b ha hb hab
    have := Ordinal.ToType.mk.injective hab
    simp only [dif_pos ha, dif_pos hb] at this
    exact congrArg Subtype.val this
  let oT : T → Ordinal.{0} := fun a => (Ordinal.ToType.mk.symm a).1
  have hoT : ∀ a, oT a < tau := fun a => (Ordinal.ToType.mk.symm a).2
  have hoTi : Function.Injective oT := fun a b hab =>
    Ordinal.ToType.mk.symm.injective (Subtype.ext hab)
  have hot : ∀ a, a < tau → oT (t a) = a := by
    intro a ha
    simp only [oT, t, OrderIso.symm_apply_apply, dif_pos ha]
  let I := {p : T × T // oT p.1 ∈ S ∧ oT p.2 ∈ Lm}
  let A : I → Ordinal.{0} := fun i => oT i.1.1
  let B : I → Ordinal.{0} := fun i => oT i.1.2
  have hAS : ∀ i, A i ∈ S := fun i => i.2.1
  have hBL : ∀ i, B i ∈ Lm := fun i => i.2.2
  have hAB : ∀ i j, A i = A j → B i = B j → i = j := fun i j h1 h2 =>
    Subtype.ext (Prod.ext (hoTi h1) (hoTi h2))
  have hmkI : ∀ α ∈ S, ∀ δ ∈ Lm, ∃ i : I, A i = α ∧ B i = δ := by
    intro α hα δ hδ
    have h1 := hot α hα.2
    have h2 := hot δ (hδ.1.trans h1t)
    exact ⟨⟨(t α, t δ), by rw [h1]; exact hα, by rw [h2]; exact hδ⟩, h1, h2⟩
  let Λ := (T × ℕ × T) ⊕ (T × T)
  let x : I → ℕ → Λ := fun i n => Sum.inl (t (c (A i) (B i)), n, t (h (A i) n))
  let y : I → ℕ → Λ := fun i n => Sum.inr (t (A i), t (lad (B i) n))
  have hcA : ∀ i, c (A i) (B i) < A i := fun i => (hc _ (hAS i)).1 _ (hBL i).1
  have hcp : ∀ i, 0 < c (A i) (B i) := fun i =>
    lt_of_le_of_lt (by simp) ((hc _ (hAS i)).2.1 0 _ (hBL i).2.2 (hBL i).1)
  have hht : ∀ i n, h (A i) n < tau := fun i n => ((hS _ (hAS i)).2.le n).trans_lt mu_lt_tau
  have hladt : ∀ i n, lad (B i) n < tau := fun i n =>
    ((hlad _ (hBL i)).2.1 n).trans ((hBL i).1.trans h1t)
  have hxx : ∀ i j n m, x i n = x j m → n = m ∧ c (A i) (B i) = c (A j) (B j) ∧ h (A i) n = h (A j) n := by
    intro i j n m hij
    have h1 := Sum.inl.inj hij
    simp only [Prod.mk.injEq] at h1
    obtain ⟨h1, rfl, h2⟩ := h1
    exact ⟨rfl, ht _ _ ((hcA i).trans (hAS i).2) ((hcA j).trans (hAS j).2) h1,
      ht _ _ (hht i n) (hht j n) h2⟩
  have hyy : ∀ i j n m, y i n = y j m → A i = A j ∧ lad (B i) n = lad (B j) m := by
    intro i j n m hij
    have h1 := Sum.inr.inj hij
    simp only [Prod.mk.injEq] at h1
    exact ⟨ht _ _ (hAS i).2 (hAS j).2 h1.1, ht _ _ (hladt i n) (hladt j m) h1.2⟩
  have hxi : ∀ i, Function.Injective (x i) := fun i n m hnm => (hxx i i n m hnm).1
  have hyi : ∀ i, Function.Injective (y i) := fun i n m hnm =>
    (hlad _ (hBL i)).1.injective (hyy i i n m hnm).2
  have hxy : ∀ i j n m, x i n ≠ y j m := fun i j n m h => by cases h
  refine ⟨I, Λ, x, y, ⟨hxi, hyi, fun i n m => hxy i i n m, ?_, ?_⟩, ?_, ?_⟩
  · -- no finite-to-one choice
    rintro ⟨F, hF1, hF2⟩
    have step1 : ∀ α, ∃ δ, α ∈ S → (δ ∈ Lm ∧ ∀ i : I, A i = α → B i = δ → ∃ n, F i = x i n) := by
      intro α
      by_cases hα : α ∈ S
      swap
      · exact ⟨0, fun h => absurd h hα⟩
      by_contra hcon
      push Not at hcon
      have : ∀ δ, ∃ n i, δ ∈ Lm → (A i = α ∧ B i = δ ∧ F i = y i n) := by
        intro δ
        by_cases hδ : δ ∈ Lm
        · obtain ⟨i, h1, h2, h3⟩ := (hcon δ).2 hδ
          rcases hF1 i with ⟨n, hn⟩ | ⟨n, hn⟩
          · exact absurd hn (h3 n)
          · exact ⟨n, i, fun _ => ⟨h1, h2, hn⟩⟩
        · obtain ⟨i, -⟩ := hmkI α hα _ (hLst Set.univ (clb_univ hR1)).choose_spec.1
          exact ⟨0, i, fun h => absurd h hδ⟩
      choose n i hni using this
      obtain ⟨v, -, h2⟩ := fodor hR1 hLst (fun δ => lad δ (n δ)) (fun δ hδ _ _ => (hlad δ hδ).2.1 _)
      obtain ⟨b, hb, h3⟩ := fin_bd hR1 (hF2 (Sum.inr (t α, t v))) B (fun i => (hBL i).1)
      obtain ⟨δ, ⟨h4, h5⟩, h6, -⟩ := stn_unb hR1 h2 b hb
      obtain ⟨h7, h8, h9⟩ := hni δ h4
      have h10 := h3 (i δ) (by
        show F (i δ) = _
        rw [h9]
        simp only [y, h7, h8]
        rw [h5])
      rw [h8] at h10
      exact lt_asymm h6 h10
    choose δ hδ using step1
    obtain ⟨ζ, -, h2⟩ := fodor hR hSt (fun α => c α (δ α))
      (fun α hα _ _ => (hc α hα).1 _ (hδ α hα).1.1)
    have hbb : ∀ p : ℕ × (mu + 1).ToType, ∃ b < tau, ∀ i, F i = Sum.inl (t ζ, p.1,
        t (Ordinal.ToType.mk.symm p.2).1) → A i < b := fun p =>
      fin_bd hR (hF2 _) A (fun i => (hAS i).2)
    choose b hb1 hb2 using hbb
    obtain ⟨b0, hb0, h3⟩ := bd hR.succ b (by
      rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_toType]
      exact Cardinal.mul_lt_of_lt hR.aleph0.le (by simpa using hR.aleph0)
        (hR.card_lt (hR.succ _ mu_lt_tau))) hb1
    obtain ⟨α, ⟨h4, h5⟩, h6, -⟩ := stn_unb hR h2 b0 hb0
    obtain ⟨i, h7, h8⟩ := hmkI α h4 _ (hδ α h4).1
    obtain ⟨n, h9⟩ := (hδ α h4).2 i h7 h8
    have h10 : h α n < mu + 1 := Order.lt_add_one_iff.2 ((hS α h4).2.le n)
    have h11 := hb2 (n, Ordinal.ToType.mk ⟨h α n, h10⟩) i (by
      rw [h9]
      simp only [x, h7, h8, OrderIso.symm_apply_apply]
      rw [h5])
    rw [h7] at h11
    exact lt_asymm h6 (h11.trans (h3 _))
  · -- small families
    intro J hJ
    obtain ⟨γ, hγ, hJγ⟩ := bd hR.succ (ι := J) (fun i => A i) (by rw [tau_cof]; exact hJ)
      (fun i => (hAS i).2)
    obtain ⟨D, ν, hD1, hD2⟩ := freeP f2 hS γ hγ
    have hJle : ∀ i ∈ J, A i ≤ γ := fun i hi => (hJγ ⟨i, hi⟩).le
    let M : Ordinal.{0} → Set Ordinal.{0} := fun α => {δ | c α δ ∈ D α}
    have hM : ∀ i ∈ J, Clb (om 1) (M (A i)) := fun i hi =>
      clb_preim hR1 (hc _ (hAS i)) (hD1 _ (hAS i) (hJle i hi))
    have hp : ∀ i, ∃ p, i ∈ J → B i ∉ M (A i) → (p < B i ∧ ∀ c ∈ M (A i), p < c → B i ≤ c) := by
      intro i
      by_cases hi : i ∈ J ∧ B i ∉ M (A i)
      · by_contra hcon
        push Not at hcon
        refine hi.2 ((hM i hi.1).2 _ (hBL i).1 (fun b hb => ?_))
        exact (hcon b).2.2 hb
      · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩
    choose p hp using hp
    have hq : ∀ i, ∃ q, i ∈ J → (q ∈ M (A i) ∧ B i ≤ q ∧ q < om 1 ∧ ∀ c ∈ M (A i), B i ≤ c → q ≤ c) := by
      intro i
      by_cases hi : i ∈ J
      · obtain ⟨c, h1, h2, h3⟩ := (hM i hi).1 _ (hBL i).1
        obtain ⟨q, ⟨hq1, hq2⟩, hq3⟩ := WellFounded.has_min Ordinal.lt_wf
          {c | c ∈ M (A i) ∧ B i ≤ c} ⟨c, h1, h2.le⟩
        exact ⟨q, fun _ => ⟨hq1, hq2, (not_lt.1 (hq3 c ⟨h1, h2.le⟩)).trans_lt h3,
          fun c hc hc' => not_lt.1 (hq3 c ⟨hc, hc'⟩)⟩⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose q hq using hq
    -- codes of countable ordinals
    have hcd : ∀ b : Ordinal.{0}, ∃ g : Ordinal.{0} → ℕ, b < om 1 → ∀ u < b, ∀ v < b, g u = g v → u = v := by
      intro b
      by_cases hb : b < om 1
      · obtain ⟨j, hj1, hj2⟩ := inj_of_card (card_le_om (n := 0) hb)
        have h0 : om 0 = Ordinal.omega0 := by unfold om; simp
        have : ∀ u, ∃ k : ℕ, u < b → j u = k := by
          intro u
          by_cases hu : u < b
          · have := hj1 u hu
            rw [h0] at this
            obtain ⟨k, hk⟩ := Ordinal.lt_omega0.1 this
            exact ⟨k, fun _ => hk⟩
          · exact ⟨0, fun h => absurd h hu⟩
        choose g hg using this
        exact ⟨g, fun _ u hu v hv huv => hj2 u hu v hv (by rw [hg u hu, hg v hv, huv])⟩
      · exact ⟨fun _ => 0, fun h => absurd h hb⟩
    choose cd hcd using hcd
    let code : I → ℕ := fun i => cd (q i + 1) (B i)
    have hcode : ∀ i ∈ J, ∀ j ∈ J, A i = A j → q i = q j → code i = code j → i = j := by
      intro i hi j hj h1 h2 h3
      refine hAB i j h1 ?_
      dsimp only [code] at h3
      rw [← h2] at h3
      exact hcd _ (hR1.succ _ (hq i hi).2.2.1) _ (Order.lt_add_one_iff.2 (hq i hi).2.1) _
        (Order.lt_add_one_iff.2 (h2 ▸ (hq j hj).2.1)) h3
    let z : I → ℕ → Λ := fun i => if B i ∈ M (A i) then x i else y i
    let R : I → Set Λ := fun i => if B i ∈ M (A i) then {l | ∃ n ≥ ν (A i), l = x i n}
      else {l | ∃ n, l = y i n ∧ p i < lad (B i) n ∧ ∀ j ∈ J, A j = A i → B j ∉ M (A j) → q j = q i →
        code j < code i → ∀ m, l ≠ y j m}
    let s : I → Set Λ := fun i => Set.range (x i) ∪ Set.range (y i)
    have hladfin : ∀ δ ∈ Lm, ∀ b < δ, {n | lad δ n ≤ b}.Finite := by
      intro δ hδ b hb
      obtain ⟨n0, hn0⟩ := (hlad δ hδ).2.2 b hb
      refine (Set.finite_lt_nat n0).subset (fun n hn => ?_)
      exact (hlad δ hδ).1.lt_iff_lt.1 (lt_of_le_of_lt hn hn0)
    have hyfin : ∀ i j, i ≠ j → {n | ∃ m, y i n = y j m}.Finite := by
      intro i j hij
      by_cases h1 : A i = A j
      · rcases lt_trichotomy (B i) (B j) with h2 | h2 | h2
        · -- finitely many m
          have h3 := hladfin _ (hBL j) _ h2
          have h4 : {l | ∃ m ∈ {n | lad (B j) n ≤ B i}, y j m = l}.Finite := h3.image (y j)
          refine Set.Finite.of_finite_image (f := y i) (h4.subset ?_) (hyi i).injOn
          rintro _ ⟨n, ⟨m, hm⟩, rfl⟩
          refine ⟨m, ?_, hm.symm⟩
          show lad (B j) m ≤ B i
          rw [← (hyy i j n m hm).2]
          exact ((hlad _ (hBL i)).2.1 n).le
        · exact absurd (hAB i j h1 h2) hij
        · refine (hladfin _ (hBL i) _ h2).subset ?_
          rintro n ⟨m, hm⟩
          show lad (B i) n ≤ B j
          rw [(hyy i j n m hm).2]
          exact ((hlad _ (hBL j)).2.1 m).le
      · convert Set.finite_empty
        ext n
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨m, hm⟩
        exact h1 (hyy i j n m hm).1
    have hhlt : ∀ i j, A i < A j → ∃ n0, ∀ n ≥ n0, h (A i) n ≠ h (A j) n := by
      intro i j hij
      obtain ⟨n0, k0⟩ := (hS _ (hAS i)).2.h2
      obtain ⟨n1, k1⟩ := (hS _ (hAS j)).2.h1 _ hij
      exact ⟨max n0 n1, fun n hn => ((k0 n ((le_max_left _ _).trans hn)).trans_lt
        (k1 n ((le_max_right _ _).trans hn))).ne⟩
    have hxfin : ∀ i j, i ≠ j → {n | ∃ m, x i n = x j m}.Finite := by
      intro i j hij
      rcases lt_trichotomy (A i) (A j) with h2 | h2 | h2
      · obtain ⟨n0, k⟩ := hhlt i j h2
        refine (Set.finite_lt_nat n0).subset ?_
        rintro n ⟨m, hm⟩
        exact not_le.1 fun hc => k n hc (hxx i j n m hm).2.2
      · convert Set.finite_empty
        ext n
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨m, hm⟩
        have h3 := (hxx i j n m hm).2.1
        rw [← h2] at h3
        have hn := (hc _ (hAS i)).2.1
        rcases lt_trichotomy (B i) (B j) with h4 | h4 | h4
        · exact absurd h3 (hn _ _ h4 (hBL j).1).ne
        · exact hij (hAB i j h2 h4)
        · exact absurd h3 (hn _ _ h4 (hBL i).1).ne'
      · obtain ⟨n0, k⟩ := hhlt j i h2
        refine (Set.finite_lt_nat n0).subset ?_
        rintro n ⟨m, hm⟩
        exact not_le.1 fun hc => k n hc (hxx i j n m hm).2.2.symm
    -- disjointness, asymmetric version
    have hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → (A i < A j ∨ A i = A j ∧ B i < B j) → Disjoint (R i) (R j) := by
      intro i hi j hj hij hlt
      rw [Set.disjoint_left]
      intro l hl1 hl2
      by_cases hMi : B i ∈ M (A i) <;> by_cases hMj : B j ∈ M (A j) <;>
        simp only [R, hMi, hMj, if_true, if_false] at hl1 hl2
      · obtain ⟨n, hn, rfl⟩ := hl1
        obtain ⟨m, hm, h1⟩ := hl2
        obtain ⟨rfl, h2, h3⟩ := hxx _ _ _ _ h1
        rcases hlt with hlt | ⟨h4, h5⟩
        · refine hD2 _ (hAS i) _ (hAS j) hlt (hJle j hj) (c (A i) (B i)) hMi ?_ (hcp i) (hcA i) n hn hm h3
          rw [h2]; exact hMj
        · rw [← h4] at h2
          exact absurd h2 ((hc _ (hAS i)).2.1 _ _ h5 (hBL j).1).ne
      · obtain ⟨n, hn, rfl⟩ := hl1
        obtain ⟨m, hm, -⟩ := hl2
        exact hxy _ _ _ _ hm
      · obtain ⟨n, rfl, -⟩ := hl1
        obtain ⟨m, hm, h1⟩ := hl2
        exact hxy _ _ _ _ h1.symm
      · obtain ⟨n, rfl, h1, h2⟩ := hl1
        obtain ⟨m, hm, h3, h4⟩ := hl2
        obtain ⟨h5, h6⟩ := hyy _ _ _ _ hm
        rcases hlt with hlt | ⟨-, h7⟩
        · exact absurd h5 hlt.ne
        have hqi := hq i hi
        have hqj := hq j hj
        rw [h5] at hqi
        by_cases h8 : B j ≤ q i
        · have h9 : q i = q j := le_antisymm (hqi.2.2.2 _ hqj.1 (h7.le.trans hqj.2.1))
            (hqj.2.2.2 _ hqi.1 h8)
          rcases lt_trichotomy (code i) (code j) with h10 | h10 | h10
          · exact h4 i hi h5 hMi h9 h10 n rfl
          · exact hij (hcode i hi j hj h5 h9 h10)
          · exact h2 j hj h5.symm hMj h9.symm h10 m hm
        · push Not at h8
          have h9 : q i ≤ p j := not_lt.1 fun h => absurd ((hp j hj hMj).2 _ hqi.1 h) (not_le.2 h8)
          have h10 : lad (B i) n < B i := (hlad _ (hBL i)).2.1 n
          rw [h6] at h10
          exact absurd (h10.trans_le (hqi.2.1.trans h9)) (not_lt.2 h3.le)
    obtain ⟨ρ, hρ, hρ2⟩ := order_lem J s
      (fun i => (Set.countable_range _).union (Set.countable_range _)) z R (by
        intro i hi j hj hij
        rcases lt_trichotomy (A i) (A j) with h2 | h2 | h2
        · exact hdisj i hi j hj hij (Or.inl h2)
        · rcases lt_trichotomy (B i) (B j) with h4 | h4 | h4
          · exact hdisj i hi j hj hij (Or.inr ⟨h2, h4⟩)
          · exact absurd (hAB i j h2 h4) hij
          · exact (hdisj j hj i hi hij.symm (Or.inr ⟨h2.symm, h4⟩)).symm
        · exact (hdisj j hj i hi hij.symm (Or.inl h2)).symm) (by
        intro i hi
        by_cases hMi : B i ∈ M (A i)
        · simp only [z, R, if_pos hMi]
          refine (Set.finite_lt_nat (ν (A i))).subset (fun n hn => ?_)
          exact not_le.1 fun hc => hn ⟨n, hc, rfl⟩
        · simp only [z, R, if_neg hMi]
          have hfin : {j | j ∈ J ∧ A j = A i ∧ q j = q i ∧ code j < code i}.Finite := by
            refine Set.Finite.of_finite_image (f := code)
              ((Set.finite_lt_nat (code i)).subset ?_) ?_
            · rintro _ ⟨j, hj, rfl⟩; exact hj.2.2.2
            · intro j hj j' hj' h
              exact hcode j hj.1 j' hj'.1 (hj.2.1.trans hj'.2.1.symm) (hj.2.2.1.trans hj'.2.2.1.symm) h
          refine ((hladfin _ (hBL i) _ (hp i hi hMi).1).union (hfin.biUnion
            (t := fun j => {n | ∃ m, y i n = y j m}) (fun j hj => hyfin i j ?_))).subset ?_
          · rintro rfl; exact lt_irrefl _ hj.2.2.2
          · intro n hn
            by_contra hc
            simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_iUnion, not_or, not_exists] at hc
            refine hn ⟨n, rfl, not_le.1 hc.1, fun j hj h1 _ h2 h3 m hm => ?_⟩
            exact hc.2 j ⟨hj, h1, h2, h3⟩ m hm) (by
        intro i hi j hj hij
        by_cases hMi : B i ∈ M (A i)
        · simp only [z, s, if_pos hMi]
          refine (hxfin i j hij).subset ?_
          rintro n (⟨m, hm⟩ | ⟨m, hm⟩)
          · exact ⟨m, hm.symm⟩
          · exact absurd hm.symm (hxy _ _ _ _)
        · simp only [z, s, if_neg hMi]
          refine (hyfin i j hij).subset ?_
          rintro n (⟨m, hm⟩ | ⟨m, hm⟩)
          · exact absurd hm (hxy _ _ _ _)
          · exact ⟨m, hm.symm⟩)
    refine ⟨ρ, hρ, fun i hi => ?_⟩
    have h1 := hρ2 i hi
    by_cases hMi : B i ∈ M (A i)
    · left
      simp only [z, if_pos hMi] at h1
      refine h1.subset ?_
      rintro n ⟨j, hj, h2, h3 | h3⟩
      · exact ⟨j, hj, h2, Or.inl (h3.imp fun _ h => h.symm)⟩
      · exact ⟨j, hj, h2, Or.inr (h3.imp fun _ h => h.symm)⟩
    · right
      simp only [z, if_neg hMi] at h1
      refine h1.subset ?_
      rintro n ⟨j, hj, h2, h3 | h3⟩
      · exact ⟨j, hj, h2, Or.inl (h3.imp fun _ h => h.symm)⟩
      · exact ⟨j, hj, h2, Or.inr (h3.imp fun _ h => h.symm)⟩
  · -- card I
    have hT : Cardinal.mk T = vertexCardinal := by rw [Cardinal.mk_toType, tau_card]
    have h0 : Cardinal.aleph0 ≤ vertexCardinal := Cardinal.aleph0_le_aleph _
    apply le_antisymm
    · refine (Cardinal.mk_subtype_le _).trans ?_
      rw [← Cardinal.mul_def, hT, Cardinal.mul_eq_self h0]
    · by_contra hc
      push Not at hc
      rw [← tau_cof] at hc
      obtain ⟨b, hb, h1⟩ := bd hR.succ A hc (fun i => (hAS i).2)
      obtain ⟨α, h2, h3, -⟩ := stn_unb hR hSt b hb
      obtain ⟨δ, hδ, -⟩ := hLst Set.univ (clb_univ hR1)
      obtain ⟨i, rfl, -⟩ := hmkI α h2 δ hδ
      exact lt_asymm h3 (h1 i)
  · have hT : Cardinal.mk T = vertexCardinal := by rw [Cardinal.mk_toType, tau_card]
    have h0 : Cardinal.aleph0 ≤ vertexCardinal := Cardinal.aleph0_le_aleph _
    have h1 : Cardinal.mk Λ = (Cardinal.mk T * (Cardinal.aleph0 * Cardinal.mk T)) +
        Cardinal.mk T * Cardinal.mk T := by simp [Λ]
    rw [h1, hT, Cardinal.aleph0_mul_eq h0, Cardinal.mul_eq_self h0, Cardinal.add_eq_self h0]

end Prove2MeErdosHajnalFiniteColoringNumber.Proof_sharp_finite_coloring_number

open Prove2MeErdosHajnalFiniteColoringNumber.Proof_sharp_finite_coloring_number

theorem Prove2MeErdosHajnalFiniteColoringNumber.sharp_finite_coloring_number :
    ∀ k : ℕ, 2 ≤ k →
      ∃ V : Type, ∃ G : SimpleGraph V,
        Cardinal.mk V = vertexCardinal ∧
        HasColoringNumber G (2 * k - 2) ∧
        (∀ S : Set V, Cardinal.mk S < vertexCardinal → AdmitsOrder (G.induce S) (k : Cardinal.{0})) ∧
        ∃ S : Set V, S.Finite ∧ HasColoringNumber (G.induce S) k := by
  intro k hk
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
  have hd : 1 ≤ d := by omega
  obtain ⟨I, Λ, x, y, hF, hI, hΛ⟩ := exists_fam
  have h0 : Cardinal.aleph0 ≤ vertexCardinal := Cardinal.aleph0_le_aleph _
  have hne : Nonempty I := by
    rw [← Cardinal.mk_ne_zero_iff, hI]
    exact (Cardinal.aleph0_pos.trans_le h0).ne'
  obtain ⟨i⟩ := hne
  refine ⟨(I × ℕ × ℕ) ⊕ Λ, GG d hd x y, ?_, ⟨?_, ?_⟩, local_bound hF hd, ?_⟩
  · have h1 : Cardinal.mk ((I × ℕ × ℕ) ⊕ Λ) = Cardinal.mk I * Cardinal.aleph0 + Cardinal.mk Λ := by simp
    rw [h1, hI, Cardinal.mul_aleph0_eq h0]
    exact Cardinal.add_eq_left h0 hΛ
  · have := global_upper hF hd
    rwa [show 2 * d - 1 + 1 = 2 * (d + 1) - 2 by omega] at this
  · intro q hq
    by_contra hc
    push Not at hc
    obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.1 (hc.trans (Cardinal.nat_lt_aleph0 _))
    have : n < 2 * (d + 1) - 2 := by exact_mod_cast hc
    exact global_lower hF hd n (by omega) hq
  · have hfin : ((fun p : ℕ => (Sum.inl (i, 2, p) : (I × ℕ × ℕ) ⊕ Λ)) ''
        {p | p < 2 * (d * d)}).Finite := (Set.finite_lt_nat _).image _
    refine ⟨_, hfin, local_bound hF hd _ ?_, fun q hq => block_lower hd i _ rfl q hq⟩
    have := hfin.to_subtype
    exact Cardinal.mk_lt_aleph0.trans_le h0
