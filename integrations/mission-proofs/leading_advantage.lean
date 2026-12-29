-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeEkhadZeilbergerMostUnfairBet.Proof_leading_advantage.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeEkhadZeilbergerMostUnfairBet

open Prove2MeEkhadZeilbergerMostUnfairBet

open scoped BigOperators

namespace Prove2MeEkhadZeilbergerMostUnfairBet.Proof_leading_advantage

noncomputable def wgt {q m : ℕ} {R : Type*} [CommRing R] (A B : Fin (m+1) → Fin q) (s t : R) (e : Fin (m+1) → Fin q) : R := by
  classical exact 1 + (if e = A then s else 0) + (if e = B then t else 0)

noncomputable def ths {q m : ℕ} {R : Type*} [CommRing R] (A : Fin (m+1) → Fin q) (ζ : R) (v : Fin m → Fin q) : R := by
  classical exact ∑ j ∈ Finset.range m, if (∀ (i : Fin (m+1)) (l : Fin m), l.val = i.val + j → v l = A i) then ζ^(j+1) else 0

def shft {q m : ℕ} (v : Fin m → Fin q) (y : Fin q) : Fin m → Fin q :=
  fun i => (Fin.snoc v y : Fin (m+1) → Fin q) i.succ

theorem ths_step {q m : ℕ} {R : Type*} [CommRing R] (A : Fin (m+1) → Fin q) (ζ : R) (v : Fin m → Fin q) :
    ζ * ∑ y, ths A ζ (shft v y) = ths A ζ v - (if v = (fun i => A i.castSucc) then ζ else 0) + ζ^(m+1) := by
  classical
  have key : ∀ j ∈ Finset.range m, (∑ y : Fin q, if (∀ (i : Fin (m+1)) (l : Fin m), l.val = i.val + j → shft v y l = A i) then ζ^(j+1) else 0)
      = if (∀ (i : Fin (m+1)) (l : Fin m), l.val = i.val + (j+1) → v l = A i) then ζ^(j+1) else 0 := by
    intro j hj
    rw [Finset.mem_range] at hj
    have h1 : ∀ y : Fin q, (∀ (i : Fin (m+1)) (l : Fin m), l.val = i.val + j → shft v y l = A i) ↔
        (y = A ⟨m-1-j, by omega⟩ ∧ (∀ (i : Fin (m+1)) (l : Fin m), l.val = i.val + (j+1) → v l = A i)) := by
      intro y
      constructor
      · intro h
        constructor
        · have := h ⟨m-1-j, by omega⟩ ⟨m-1, by omega⟩ (by simp; omega)
          rw [← this]
          have e : (⟨m-1, by omega⟩ : Fin m).succ = Fin.last m := by ext; simp; omega
          simp [shft, e]
        · intro i l hl
          have hl2 := l.2
          have := h i ⟨l.val-1, by omega⟩ (by simp; omega)
          rw [← this]
          have e : (⟨l.val-1, by omega⟩ : Fin m).succ = l.castSucc := by ext; simp; omega
          simp [shft, e]
      · rintro ⟨h1, h2⟩ i l hl
        have hl2 := l.2
        by_cases hlm : l.val = m-1
        · have e : l.succ = Fin.last m := by ext; simp; omega
          have e2 : i = ⟨m-1-j, by omega⟩ := by ext; simp; omega
          simp [shft, e, h1, e2]
        · have e : l.succ = (⟨l.val+1, by omega⟩ : Fin m).castSucc := by ext; simp
          have := h2 i ⟨l.val+1, by omega⟩ (by simp; omega)
          unfold shft
          rw [e, Fin.snoc_castSucc]
          exact this
    simp_rw [h1]
    by_cases h : (∀ (i : Fin (m+1)) (l : Fin m), l.val = i.val + (j+1) → v l = A i)
    · rw [if_pos h, Finset.sum_eq_single (A ⟨m-1-j, by omega⟩)]
      · rw [if_pos ⟨rfl, h⟩]
      · intro y _ hy
        rw [if_neg (fun hh => hy hh.1)]
      · intro hh; exact absurd (Finset.mem_univ _) hh
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro y _
      rw [if_neg (fun hh => h hh.2)]
  have h0 : (∀ (i : Fin (m+1)) (l : Fin m), l.val = i.val + 0 → v l = A i) ↔ v = (fun i => A i.castSucc) := by
    constructor
    · intro h; funext i; exact h i.castSucc i (by simp)
    · rintro rfl i l hl
      have : l.castSucc = i := by ext; simpa using hl
      exact congrArg A this
  have hm : (∀ (i : Fin (m+1)) (l : Fin m), l.val = i.val + m → v l = A i) := by
    intro i l hl; have := l.2; omega
  unfold ths
  rw [Finset.sum_comm, Finset.sum_congr rfl key]
  have t1 := Finset.sum_range_succ (fun j => if (∀ (i : Fin (m+1)) (l : Fin m), l.val = i.val + j → v l = A i) then ζ^(j+1) else 0) m
  have t2 := Finset.sum_range_succ' (fun j => if (∀ (i : Fin (m+1)) (l : Fin m), l.val = i.val + j → v l = A i) then ζ^(j+1) else 0) m
  simp only [if_pos hm] at t1
  simp only [h0, zero_add, pow_one] at t2
  rw [t1] at t2
  rw [Finset.mul_sum]
  have t3 : ∀ j ∈ Finset.range m, ζ * (if (∀ (i : Fin (m+1)) (l : Fin m), l.val = i.val + (j+1) → v l = A i) then ζ^(j+1) else 0) = if (∀ (i : Fin (m+1)) (l : Fin m), l.val = i.val + (j+1) → v l = A i) then ζ^(j+1+1) else 0 := by
    intro j _
    split_ifs <;> ring
  rw [Finset.sum_congr rfl t3]
  linear_combination -t2

/-- the affine ansatz is a solution -/
theorem ansatz {q m : ℕ} {R : Type*} [CommRing R] (A B : Fin (m+1) → Fin q) (z ι s t H p r : R) (hι : (q:R) * ι = 1)
    (hp : p = s * (H + p * ths A (z*ι) (Fin.tail A) + r * ths B (z*ι) (Fin.tail A)))
    (hr : r = t * (H + p * ths A (z*ι) (Fin.tail B) + r * ths B (z*ι) (Fin.tail B)))
    (v : Fin m → Fin q) :
    H + p * ths A (z*ι) v + r * ths B (z*ι) v = ((1-z)*H - (z*ι)^(m+1)*(p+r)) +
      z * (ι * ∑ y, wgt A B s t (Fin.snoc v y) * (H + p * ths A (z*ι) (shft v y) + r * ths B (z*ι) (shft v y))) := by
  classical
  have hA := ths_step A (z*ι) v
  have hB := ths_step B (z*ι) v
  have one : ∀ (C : Fin (m+1) → Fin q) (g : (Fin m → Fin q) → R) (c : R), ∑ y, (if (Fin.snoc v y : Fin (m+1) → Fin q) = C then c else 0) * g (shft v y) = if v = (fun i => C i.castSucc) then c * g (Fin.tail C) else 0 := by
    intro C g c
    have e : ∀ y, (Fin.snoc v y : Fin (m+1) → Fin q) = C ↔ (y = C (Fin.last m) ∧ v = (fun i => C i.castSucc)) := by
      intro y
      constructor
      · rintro rfl
        constructor
        · simp
        · funext i; simp
      · rintro ⟨rfl, rfl⟩
        exact Fin.snoc_init_self C
    by_cases hv : v = (fun i => C i.castSucc)
    · rw [if_pos hv, Finset.sum_eq_single (C (Fin.last m))]
      · rw [if_pos ((e _).2 ⟨rfl, hv⟩)]
        congr 2
        have := (e (C (Fin.last m))).2 ⟨rfl, hv⟩
        unfold shft
        rw [this]; rfl
      · intro y _ hy
        rw [if_neg]; · simp
        rw [e]; tauto
      · simp
    · rw [if_neg hv]
      apply Finset.sum_eq_zero
      intro y _
      rw [if_neg]; · simp
      rw [e]; tauto
  have e1 := one A (fun v => H + p * ths A (z*ι) v + r * ths B (z*ι) v) s
  have e2 := one B (fun v => H + p * ths A (z*ι) v + r * ths B (z*ι) v) t
  beta_reduce at e1 e2
  rw [← hp] at e1
  rw [← hr] at e2
  simp only [wgt, add_mul, Finset.sum_add_distrib, one_mul] at e1 e2 ⊢
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum] at e1 e2 ⊢
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have f1 : (if v = (fun i => A i.castSucc) then p else 0) = p * (if v = (fun i => A i.castSucc) then 1 else 0) := by split_ifs <;> simp
  have f1' : (if v = (fun i => A i.castSucc) then z*ι else 0) = z*ι * (if v = (fun i => A i.castSucc) then 1 else 0) := by split_ifs <;> simp
  have f2 : (if v = (fun i => B i.castSucc) then r else 0) = r * (if v = (fun i => B i.castSucc) then 1 else 0) := by split_ifs <;> simp
  have f2' : (if v = (fun i => B i.castSucc) then z*ι else 0) = z*ι * (if v = (fun i => B i.castSucc) then 1 else 0) := by split_ifs <;> simp
  rw [f1] at e1
  rw [f2] at e2
  rw [f1'] at hA
  rw [f2'] at hB
  linear_combination -p * hA - r * hB - z*ι*e1 - z*ι*e2 - z * H * hι


theorem lastm_aux {q m r : ℕ} (A : Fin (m+1) → Fin q) (T : Fin (m+r) → Fin q) (y : Fin q) :
    count A (Fin.snoc T y : Fin (m+r+1) → Fin q) = count A T + (by classical exact if (Fin.snoc (fun i : Fin m => T ⟨r+i.val, by omega⟩) y : Fin (m+1) → Fin q) = A then 1 else 0) := by
  classical
  unfold count
  rw [show m+r+1+1-(m+1) = r+1 by omega, show m+r+1-(m+1) = r by omega]
  rw [Finset.range_add_one, Finset.filter_insert]
  have h1 : (Finset.range r).filter (OccursAt A (Fin.snoc T y : Fin (m+r+1) → Fin q)) = (Finset.range r).filter (OccursAt A T) := by
    apply Finset.filter_congr
    intro t ht
    rw [Finset.mem_range] at ht
    unfold OccursAt
    constructor
    · intro h i
      obtain ⟨j, hj, hj2⟩ := h i
      have := i.2
      refine ⟨⟨j.val, by omega⟩, hj, ?_⟩
      have e : j = (⟨j.val, by omega⟩ : Fin (m+r)).castSucc := by ext; simp
      rw [e, Fin.snoc_castSucc] at hj2
      exact hj2
    · intro h i
      obtain ⟨j, hj, hj2⟩ := h i
      exact ⟨j.castSucc, by simpa using hj, by rw [Fin.snoc_castSucc]; exact hj2⟩
  have h2 : OccursAt A (Fin.snoc T y : Fin (m+r+1) → Fin q) r ↔ (Fin.snoc (fun i : Fin m => T ⟨r+i.val, by omega⟩) y : Fin (m+1) → Fin q) = A := by
    unfold OccursAt
    constructor
    · intro h
      funext i
      obtain ⟨j, hj, hj2⟩ := h i
      rw [← hj2]
      rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
      · have e : j = (⟨r+i.val, by omega⟩ : Fin (m+r)).castSucc := by ext; simpa using hj
        rw [e, Fin.snoc_castSucc, Fin.snoc_castSucc]
      · have e : j = Fin.last (m+r) := by ext; simp at hj ⊢; omega
        rw [e, Fin.snoc_last, Fin.snoc_last]
    · rintro rfl i
      refine ⟨⟨r+i.val, by omega⟩, rfl, ?_⟩
      rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
      · have e : (⟨r+i.castSucc.val, by omega⟩ : Fin (m+r+1)) = (⟨r+i.val, by omega⟩ : Fin (m+r)).castSucc := by ext; simp
        rw [e, Fin.snoc_castSucc, Fin.snoc_castSucc]
      · have e : (⟨r+(Fin.last m).val, by omega⟩ : Fin (m+r+1)) = Fin.last (m+r) := by ext; simp; omega
        rw [e, Fin.snoc_last, Fin.snoc_last]
  rw [h1]
  by_cases h : OccursAt A (Fin.snoc T y : Fin (m+r+1) → Fin q) r
  · rw [if_pos h, if_pos (h2.1 h), Finset.card_insert_of_notMem (by simp)]
  · rw [if_neg h, if_neg (fun hh => h (h2.2 hh))]; rfl

noncomputable def Kop {q m : ℕ} {R : Type*} [CommRing R] (A B : Fin (m+1) → Fin q) (s t : R) (G : (Fin m → Fin q) → R) : (Fin m → Fin q) → R :=
  fun v => ∑ y, wgt A B s t (Fin.snoc v y) * G (shft v y)

theorem word_sum {q m : ℕ} {R : Type*} [CommRing R] (A B : Fin (m+1) → Fin q) (hAB : A ≠ B) (s t : R) (r : ℕ) :
    ∀ G : (Fin m → Fin q) → R, ∑ T : Fin (m+r) → Fin q, (1+s)^(count A T) * (1+t)^(count B T) * G (fun i : Fin m => T ⟨r+i.val, by omega⟩) = ∑ v, ((Kop A B s t)^[r] G) v := by
  classical
  induction r with
  | zero =>
    intro G
    apply Finset.sum_congr rfl
    intro T _
    have h : ∀ C : Fin (m+1) → Fin q, count C (T : Fin (m+0) → Fin q) = 0 := by
      intro C; unfold count; simp
    rw [h, h]
    simp
  | succ r ih =>
    intro G
    rw [Function.iterate_succ_apply]
    rw [← ih (Kop A B s t G)]
    have hre := Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (m+r+1) => Fin q)) (fun T : Fin (m+r+1) → Fin q => (1+s)^(count A T) * (1+t)^(count B T) * G (fun i : Fin m => T ⟨(r+1)+i.val, by omega⟩))
    refine hre.symm.trans ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro T _
    rw [Kop, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    have e0 : (Fin.snocEquiv (fun _ : Fin (m+r+1) => Fin q)) (y, T) = (Fin.snoc T y : Fin (m+r+1) → Fin q) := rfl
    rw [e0]
    have eA := lastm_aux A T y
    have eB := lastm_aux B T y
    have eG : (fun i : Fin m => (Fin.snoc T y : Fin (m+r+1) → Fin q) ⟨(r+1)+i.val, by omega⟩) = shft (fun i : Fin m => T ⟨r+i.val, by omega⟩) y := by
      funext i
      unfold shft
      rcases Fin.eq_castSucc_or_eq_last i.succ with ⟨l, hl⟩ | hl
      · rw [hl, Fin.snoc_castSucc]
        have e : (⟨(r+1)+i.val, by omega⟩ : Fin (m+r+1)) = (⟨r+l.val, by omega⟩ : Fin (m+r)).castSucc := by
          ext; have := congrArg Fin.val hl; simp at this ⊢; omega
        rw [e, Fin.snoc_castSucc]
      · rw [hl, Fin.snoc_last]
        have e : (⟨(r+1)+i.val, by omega⟩ : Fin (m+r+1)) = Fin.last (m+r) := by
          ext; have := congrArg Fin.val hl; simp at this ⊢; omega
        rw [e, Fin.snoc_last]
    have key : (1+s)^(count A (Fin.snoc T y : Fin (m+r+1) → Fin q)) * (1+t)^(count B (Fin.snoc T y : Fin (m+r+1) → Fin q)) = (1+s)^(count A T) * (1+t)^(count B T) * wgt A B s t (Fin.snoc (fun i : Fin m => T ⟨r+i.val, by omega⟩) y) := by
      rw [eA, eB, pow_add, pow_add]
      unfold wgt
      by_cases h1 : (Fin.snoc (fun i : Fin m => T ⟨r+i.val, by omega⟩) y : Fin (m+1) → Fin q) = A
      · have h2 : ¬ (Fin.snoc (fun i : Fin m => T ⟨r+i.val, by omega⟩) y : Fin (m+1) → Fin q) = B := by rw [h1]; exact hAB
        simp only [if_pos h1, if_neg h2]; ring
      · by_cases h2 : (Fin.snoc (fun i : Fin m => T ⟨r+i.val, by omega⟩) y : Fin (m+1) → Fin q) = B
        · simp only [if_neg h1, if_pos h2]; ring
        · simp only [if_neg h1, if_neg h2]; ring
    calc _ = ((1+s)^(count A (Fin.snoc T y : Fin (m+r+1) → Fin q)) * (1+t)^(count B (Fin.snoc T y : Fin (m+r+1) → Fin q))) * G (fun i : Fin m => (Fin.snoc T y : Fin (m+r+1) → Fin q) ⟨(r+1)+i.val, by omega⟩) := rfl
      _ = _ := by rw [key, eG]; ring

theorem avg_eq {q : ℕ} (hq : 0 < q) (x : Fin q → ℂ) (M : ℝ) (hx : ∀ y, ‖x y‖ ≤ M) (hS : ‖∑ y, x y‖ = q * M) (y : Fin q) :
    (q:ℂ) * x y = ∑ y, x y := by
  set S := ∑ y, x y with hSd
  have h1 : ∀ y ∈ Finset.univ, (x y * (starRingEnd ℂ) S).re ≤ M * ‖S‖ := by
    intro y _
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj]
    gcongr; exact hx y
  have h2 : ∑ y, (x y * (starRingEnd ℂ) S).re = ∑ y : Fin q, M * ‖S‖ := by
    rw [← Complex.re_sum, ← Finset.sum_mul, ← hSd, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Complex.ofReal_re]
    rw [hS]; ring
  have h3 := (Finset.sum_eq_sum_iff_of_le h1).1 h2 y (Finset.mem_univ _)
  have h4 : ‖(q:ℂ) * x y - S‖^2 ≤ 0 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.norm_natCast]
    have : ((q:ℂ) * x y * (starRingEnd ℂ) S).re = q * (x y * (starRingEnd ℂ) S).re := by
      rw [mul_assoc, ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
    rw [this, h3, hS]
    have h5 := hx y
    have h6 : ‖x y‖^2 ≤ M^2 := by gcongr
    have h7 : (0:ℝ) ≤ (q:ℝ)^2 := by positivity
    nlinarith
  have h5 : ‖(q:ℂ) * x y - S‖ = 0 := by
    have := norm_nonneg ((q:ℂ) * x y - S)
    nlinarith
  exact sub_eq_zero.1 (norm_eq_zero.1 h5)

theorem max_principle {q m : ℕ} (hq : 0 < q) (A B : Fin (m+1) → Fin q) (hAB : A ≠ B) (u : ℂ) (hu : ‖u‖ = 1) (z : ℂ) (hz : ‖z‖ ≤ 1)
    (h : (Fin m → Fin q) → ℂ) (hne : ∃ v, h v ≠ 0)
    (heq : ∀ v, h v = z * ((1/(q:ℂ)) * ∑ y, wgt A B (u-1) (u⁻¹-1) (Fin.snoc v y) * h (shft v y))) :
    ‖z‖ = 1 ∧ ∀ c : Fin q, (fun _ => c) ≠ A → (fun _ => c) ≠ B → z = 1 := by
  classical
  haveI : NeZero q := ⟨hq.ne'⟩
  obtain ⟨v0, hv0⟩ := Finite.exists_max (fun v => ‖h v‖)
  set M := ‖h v0‖ with hM
  have hMpos : 0 < M := by
    obtain ⟨v, hv⟩ := hne
    exact (norm_pos_iff.2 hv).trans_le (hv0 v)
  have hw : ∀ e, ‖wgt A B (u-1) (u⁻¹-1) e‖ = 1 := by
    intro e
    unfold wgt
    by_cases h1 : e = A
    · have h2 : e ≠ B := by rw [h1]; exact hAB
      simp only [if_pos h1, if_neg h2]; simpa using hu
    · by_cases h2 : e = B
      · simp only [if_neg h1, if_pos h2]; simp [hu]
      · simp only [if_neg h1, if_neg h2]; simp
  have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have step : ∀ v, ‖h v‖ = M → ‖z‖ = 1 ∧ ∀ y, ‖h (shft v y)‖ = M ∧ h v = z * (wgt A B (u-1) (u⁻¹-1) (Fin.snoc v y) * h (shft v y)) := by
    intro v hv
    have hx : ∀ y, ‖wgt A B (u-1) (u⁻¹-1) (Fin.snoc v y) * h (shft v y)‖ ≤ M := by
      intro y; rw [norm_mul, hw, one_mul]; exact hv0 _
    have hS : ‖∑ y, wgt A B (u-1) (u⁻¹-1) (Fin.snoc v y) * h (shft v y)‖ ≤ q * M := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun y _ => hx y)).trans ?_)
      simp
    have e1 := congrArg norm (heq v)
    rw [hv, norm_mul, norm_mul, norm_div, norm_one, Complex.norm_natCast] at e1
    set N := ‖∑ y, wgt A B (u-1) (u⁻¹-1) (Fin.snoc v y) * h (shft v y)‖ with hN
    have hN0 : 0 ≤ N := norm_nonneg _
    have e2 : q * M = ‖z‖ * N := by rw [e1]; field_simp
    have hz0 := norm_nonneg z
    have hNq : N = q * M := by
      apply le_antisymm hS
      rw [e2]; nlinarith
    have hz1 : ‖z‖ = 1 := by
      rw [hNq] at e2
      have : 0 < q * M := by positivity
      nlinarith
    refine ⟨hz1, fun y => ?_⟩
    have a := avg_eq hq _ M hx hNq y
    have e3 : h v = z * (wgt A B (u-1) (u⁻¹-1) (Fin.snoc v y) * h (shft v y)) := by
      rw [heq v, ← a]; field_simp
    refine ⟨?_, e3⟩
    have := congrArg norm e3
    rw [norm_mul, norm_mul, hw, hz1, hv] at this
    simpa using this.symm
  refine ⟨(step v0 rfl).1, fun c hA hB => ?_⟩
  have it : ∀ n, ‖h ((fun v => shft v c)^[n] v0)‖ = M := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact ((step _ ih).2 c).1
  have it2 : ∀ n, ∀ i : Fin m, m ≤ i.val + n → ((fun v => shft v c)^[n] v0) i = c := by
    intro n
    induction n with
    | zero => intro i hi; have := i.2; omega
    | succ n ih =>
      intro i hi
      rw [Function.iterate_succ_apply']
      show (Fin.snoc _ c : Fin (m+1) → Fin q) i.succ = c
      rcases Fin.eq_castSucc_or_eq_last i.succ with ⟨l, hl⟩ | hl
      · rw [hl, Fin.snoc_castSucc]
        apply ih
        have := congrArg Fin.val hl; simp at this; omega
      · rw [hl, Fin.snoc_last]
  have e : ((fun v => shft v c)^[m] v0) = fun _ => c := by
    funext i; exact it2 m i (by omega)
  have h1 := it m
  rw [e] at h1
  have h2 := ((step _ h1).2 c).2
  have e2 : (Fin.snoc (fun _ : Fin m => c) c : Fin (m+1) → Fin q) = fun _ => c := by
    funext i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨l, rfl⟩ | rfl <;> simp
  have e3 : shft (fun _ : Fin m => c) c = fun _ => c := by
    funext i; unfold shft; rw [e2]
  rw [e2, e3] at h2
  have e4 : wgt A B (u-1) (u⁻¹-1) (fun _ => c) = 1 := by
    unfold wgt; rw [if_neg hA, if_neg hB]; simp
  rw [e4, one_mul] at h2
  have h3 : h (fun _ => c) ≠ 0 := by rw [← norm_pos_iff, h1]; exact hMpos
  have : (z - 1) * h (fun _ => c) = 0 := by linear_combination -h2
  rcases mul_eq_zero.1 this with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h h3

def ov {q m : ℕ} (U V : Fin (m+1) → Fin q) (d : ℕ) : Prop := ∀ i j : Fin (m+1), j.val = i.val + d → U j = V i

noncomputable def ovp {q m : ℕ} {R : Type*} [CommRing R] (U V : Fin (m+1) → Fin q) (ζ : R) : R := by
  classical exact ∑ d ∈ Finset.Ico 1 (m+1), if ov U V d then ζ^d else 0

theorem ovp_nonneg {q m : ℕ} (U V : Fin (m+1) → Fin q) (ρ : ℝ) (h : 0 < ρ) : 0 ≤ ovp U V ρ := by
  classical
  unfold ovp
  apply Finset.sum_nonneg
  intro d _
  split_ifs <;> positivity

theorem ovp_add_le {q m : ℕ} (U V : Fin (m+1) → Fin q) (ρ : ℝ) (h : 0 < ρ) (F : Finset ℕ) (hF : F ⊆ Finset.Ico 1 (m+1)) (hn : ∀ d ∈ F, ¬ ov U V d) :
    ovp U V ρ + ∑ d ∈ F, ρ^d ≤ ∑ d ∈ Finset.Ico 1 (m+1), ρ^d := by
  classical
  unfold ovp
  rw [← Finset.sum_filter, ← Finset.sum_union]
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.union_subset (Finset.filter_subset _ _) hF
    · intros; positivity
  · rw [Finset.disjoint_left]
    intro d hd hd2
    exact hn d hd2 (Finset.mem_filter.1 hd).2

theorem le_ovp {q m : ℕ} (U V : Fin (m+1) → Fin q) (ρ : ℝ) (h : 0 < ρ) (d : ℕ) (hd : 1 ≤ d) (hd2 : d ≤ m) (hn : ov U V d) :
    ρ^d ≤ ovp U V ρ := by
  classical
  unfold ovp
  have := Finset.single_le_sum (f := fun d => if ov U V d then ρ^d else 0) (s := Finset.Ico 1 (m+1)) (fun d _ => by split_ifs <;> positivity) (Finset.mem_Ico.2 ⟨hd, by omega⟩ : d ∈ _)
  simpa only [if_pos hn] using this

theorem ovp_full {q m : ℕ} (U V : Fin (m+1) → Fin q) (ρ : ℝ) (hn : ∀ d, 1 ≤ d → ov U V d) :
    ovp U V ρ = ∑ d ∈ Finset.Ico 1 (m+1), ρ^d := by
  classical
  unfold ovp
  apply Finset.sum_congr rfl
  intro d hd
  rw [if_pos (hn d (Finset.mem_Ico.1 hd).1)]

theorem ovp_zero {q m : ℕ} (U V : Fin (m+1) → Fin q) (ρ : ℝ) (hn : ∀ d, 1 ≤ d → d ≤ m → ¬ ov U V d) :
    ovp U V ρ = 0 := by
  classical
  unfold ovp
  apply Finset.sum_eq_zero
  intro d hd
  have := Finset.mem_Ico.1 hd
  rw [if_neg (hn d this.1 (by omega))]

theorem ov_one_const {q m : ℕ} (U : Fin (m+1) → Fin q) (h : ov U U 1) : ∀ i, U i = U 0 := by
  have : ∀ n (hn : n < m+1), U ⟨n, hn⟩ = U 0 := by
    intro n
    induction n with
    | zero => intro hn; rfl
    | succ n ih => intro hn; rw [h ⟨n, by omega⟩ ⟨n+1, hn⟩ rfl]; exact ih _
  intro i; exact this i.1 i.2

theorem geoM (m : ℕ) (ρ : ℝ) : (∑ d ∈ Finset.Ico 1 (m+1), ρ^d) * (1-ρ) = ρ * (1 - ρ^m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_Ico_succ_top (by omega), add_mul, ih]; ring

theorem alt_eq {q m : ℕ} (hm : 1 ≤ m) (A B : Fin (m+1) → Fin q) (hA : ¬ ∀ i, A i = A 0) (h1 : ov A B 1) (h2 : ov B A 1) (ρ : ℝ) :
    ovp A A ρ = ovp B B ρ := by
  classical
  have key : ∀ n (hn : n < m+1), A ⟨n, hn⟩ = (if n % 2 = 0 then A 0 else B 0) ∧ B ⟨n, hn⟩ = (if n % 2 = 0 then B 0 else A 0) := by
    intro n
    induction n with
    | zero => intro hn; exact ⟨rfl, rfl⟩
    | succ n ih =>
      intro hn
      obtain ⟨i1, i2⟩ := ih (by omega)
      rw [h1 ⟨n, by omega⟩ ⟨n+1, hn⟩ rfl, h2 ⟨n, by omega⟩ ⟨n+1, hn⟩ rfl, i1, i2]
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · have : (n+1)%2 = 1 := by omega
        simp [h, this]
      · have : (n+1)%2 = 0 := by omega
        simp [h, this]
  have hne : A 0 ≠ B 0 := by
    intro h
    apply hA
    intro i
    rw [(key i.1 i.2).1, ← h]; simp
  have eq : ∀ d, d ≤ m → (ov A A d ↔ ov B B d) := by
    intro d hd
    have a : ov A A d ↔ d % 2 = 0 := by
      constructor
      · intro h
        have := h ⟨0, by omega⟩ ⟨d, by omega⟩ (by simp)
        rw [(key _ _).1, (key _ _).1] at this
        by_contra hh
        simp [hh] at this; exact hne this.symm
      · intro h i j hij
        rw [(key i.1 i.2).1, (key j.1 j.2).1, hij, show (i.val+d)%2 = i.val%2 by omega]
    have b : ov B B d ↔ d % 2 = 0 := by
      constructor
      · intro h
        have := h ⟨0, by omega⟩ ⟨d, by omega⟩ (by simp)
        rw [(key _ _).2, (key _ _).2] at this
        by_contra hh
        simp [hh] at this; exact hne this
      · intro h i j hij
        rw [(key i.1 i.2).2, (key j.1 j.2).2, hij, show (i.val+d)%2 = i.val%2 by omega]
    rw [a, b]
  unfold ovp
  apply Finset.sum_congr rfl
  intro d hd
  have := Finset.mem_Ico.1 hd
  simp only [eq d (by omega)]

theorem nc1 {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) (A B : Fin (m+1) → Fin q) (hA : ¬ ∀ i, A i = A 0) (hB : ¬ ∀ i, B i = B 0)
    (h1 : ov A B 1) (hxy : ovp A A ((q:ℝ)⁻¹) ≠ ovp B B ((q:ℝ)⁻¹)) :
    ovp A A ((q:ℝ)⁻¹) < 1 + ovp A A ((q:ℝ)⁻¹) + ovp B B ((q:ℝ)⁻¹) - ovp A B ((q:ℝ)⁻¹) - ovp B A ((q:ℝ)⁻¹) ∧
    ovp B B ((q:ℝ)⁻¹) < 1 + ovp A A ((q:ℝ)⁻¹) + ovp B B ((q:ℝ)⁻¹) - ovp A B ((q:ℝ)⁻¹) - ovp B A ((q:ℝ)⁻¹) := by
  have hq0 : (0:ℝ) < q := by positivity
  have n1 : ¬ ov B A 1 := fun h => hxy (alt_eq hm A B hA h1 h _)
  have hρ : 0 < (q:ℝ)⁻¹ := by positivity
  have x0 := ovp_nonneg A A _ hρ
  have y0 := ovp_nonneg B B _ hρ
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · exfalso
    apply hxy
    have : m = 1 := by omega
    rw [ovp_zero A A, ovp_zero B B]
    · intro d h1 h2 h; have : d = 1 := by omega
      subst this; exact hB (ov_one_const _ h)
    · intro d h1 h2 h; have : d = 1 := by omega
      subst this; exact hA (ov_one_const _ h)
  have n2 : ¬ ov A B 2 := by
    intro h
    have hAc : ∀ n (hn : n+1 < m+1), A ⟨n+1, hn⟩ = A ⟨1, by omega⟩ := by
      intro n
      induction n with
      | zero => intro hn; rfl
      | succ n ih =>
        intro hn
        rw [h ⟨n, by omega⟩ ⟨n+1+1, hn⟩ rfl, ← h1 ⟨n, by omega⟩ ⟨n+1, by omega⟩ rfl]; exact ih _
    have hBc : ∀ n (hn : n < m), B ⟨n, by omega⟩ = A ⟨1, by omega⟩ := by
      intro n hn
      rw [← h1 ⟨n, by omega⟩ ⟨n+1, by omega⟩ rfl]; exact hAc n _
    have hA0 : A ⟨0, by omega⟩ ≠ A ⟨1, by omega⟩ := by
      intro h0
      apply hA
      rintro ⟨n, hn⟩
      show _ = A ⟨0, by omega⟩
      rcases n with _ | n
      · rfl
      · rw [hAc, h0]
    have hBm : B ⟨m, by omega⟩ ≠ A ⟨1, by omega⟩ := by
      intro h0
      apply hB
      rintro ⟨n, hn⟩
      show _ = B ⟨0, by omega⟩
      rw [hBc 0 (by omega)]
      rcases Nat.lt_or_ge n m with h | h
      · exact hBc n h
      · have : n = m := by omega
        subst this; exact h0
    apply hxy
    rw [ovp_zero A A, ovp_zero B B]
    · intro d h1 h2 h
      apply hBm
      rw [h ⟨m-d, by omega⟩ ⟨m, by omega⟩ (by simp; omega)]
      exact hBc _ (by omega)
    · intro d h1 h2 h
      apply hA0
      rw [← h ⟨0, by omega⟩ ⟨d, by omega⟩ (by simp)]
      obtain ⟨d', rfl⟩ : ∃ d', d = d'+1 := ⟨d-1, by omega⟩
      exact hAc _ _
  have b1 := ovp_add_le A B _ hρ {2} (by intro x; simp; omega) (by simpa using n2)
  have b2 := ovp_add_le B A _ hρ {1} (by intro x; simp; omega) (by simpa using n1)
  have g := geoM m ((q:ℝ)⁻¹)
  have pm : 0 < ((q:ℝ)⁻¹)^m := by positivity
  simp only [Finset.sum_singleton, pow_one] at b1 b2
  rcases Nat.lt_or_ge 2 q with hq3 | hq3
  · have : (q:ℝ)⁻¹ ≤ 1/3 := by
      rw [inv_le_comm₀ hq0 (by norm_num)]; norm_num; exact_mod_cast hq3
    generalize (q:ℝ)⁻¹ = ρ at *
    have hM : (∑ d ∈ Finset.Ico 1 (m+1), ρ^d) ≤ 1/2 := by
      generalize (∑ d ∈ Finset.Ico 1 (m+1), ρ^d) = M at *
      by_contra hh
      push Not at hh
      nlinarith [mul_pos hρ pm]
    constructor <;> nlinarith
  have : q = 2 := by omega
  subst this
  have e : ((2:ℕ):ℝ)⁻¹ = 1/2 := by norm_num
  rw [e] at *
  set M := (∑ d ∈ Finset.Ico 1 (m+1), (1/2:ℝ)^d) with hM
  by_cases h2 : ov B A 2
  · rcases Nat.lt_or_ge m 3 with hm3 | hm3
    · have : m = 2 := by omega
      subst this
      norm_num at g
      constructor <;> linarith
    have p1 : ov A A 3 := by
      intro i j hij
      have := j.2
      rw [h1 ⟨i.val+2, by omega⟩ j (by simp; omega)]
      exact h2 i _ rfl
    have p2 : ov B B 3 := by
      intro i j hij
      have := j.2
      rw [h2 ⟨i.val+1, by omega⟩ j (by simp; omega)]
      exact h1 i _ rfl
    have q1 := le_ovp A A (1/2:ℝ) (by norm_num) 3 (by norm_num) hm3 p1
    have q2 := le_ovp B B (1/2:ℝ) (by norm_num) 3 (by norm_num) hm3 p2
    rcases Nat.lt_or_ge m 4 with hm4 | hm4
    · have : m = 3 := by omega
      subst this
      norm_num at g q1 q2
      constructor <;> linarith
    have n3 : ¬ ov A B 3 := by
      intro h
      have r2 : ∀ n (hn : n+3 < m+1), A ⟨n+3, hn⟩ = A ⟨n+1, by omega⟩ := by
        intro n hn
        rw [h ⟨n, by omega⟩ ⟨n+3, hn⟩ rfl, ← h1 ⟨n, by omega⟩ ⟨n+1, by omega⟩ rfl]
      have a1 : A ⟨4, by omega⟩ = A ⟨2, by omega⟩ := r2 1 (by omega)
      have a2 : A ⟨4, by omega⟩ = A ⟨1, by omega⟩ := p1 ⟨1, by omega⟩ ⟨4, by omega⟩ rfl
      have a3 : A ⟨3, by omega⟩ = A ⟨0, by omega⟩ := p1 ⟨0, by omega⟩ ⟨3, by omega⟩ rfl
      have a4 : A ⟨3, by omega⟩ = A ⟨1, by omega⟩ := r2 0 (by omega)
      apply hA
      have : ∀ n, (∀ hn : n < m+1, A ⟨n, hn⟩ = A ⟨0, by omega⟩) ∧ (∀ hn : n+1 < m+1, A ⟨n+1, hn⟩ = A ⟨0, by omega⟩) ∧ (∀ hn : n+2 < m+1, A ⟨n+2, hn⟩ = A ⟨0, by omega⟩) := by
        intro n
        induction n with
        | zero => exact ⟨fun _ => rfl, fun _ => a4.symm.trans a3, fun _ => a1.symm.trans (a2.trans (a4.symm.trans a3))⟩
        | succ n ih =>
          refine ⟨ih.2.1, ih.2.2, fun hn => ?_⟩
          exact (r2 n hn).trans (ih.2.1 _)
      rintro ⟨n, hn⟩
      exact (this n).1 hn
    have b3 := ovp_add_le A B (1/2:ℝ) (by norm_num) {2, 3} (by intro x; simp; omega) (by
      intro d hd; simp at hd; rcases hd with rfl | rfl
      · exact n2
      · exact n3)
    rw [Finset.sum_pair (by norm_num)] at b3
    norm_num at b3 q1 q2 g b2
    constructor <;> nlinarith
  · have b3 := ovp_add_le B A (1/2:ℝ) (by norm_num) {1, 2} (by intro x; simp; omega) (by
      intro d hd; simp at hd; rcases hd with rfl | rfl
      · exact n1
      · exact h2)
    rw [Finset.sum_pair (by norm_num)] at b3
    norm_num at b3 g b1
    constructor <;> nlinarith

theorem nc {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) (A B : Fin (m+1) → Fin q) (hA : ¬ ∀ i, A i = A 0) (hB : ¬ ∀ i, B i = B 0)
    (hxy : ovp A A ((q:ℝ)⁻¹) ≠ ovp B B ((q:ℝ)⁻¹)) :
    ovp B B ((q:ℝ)⁻¹) < 1 + ovp A A ((q:ℝ)⁻¹) + ovp B B ((q:ℝ)⁻¹) - ovp A B ((q:ℝ)⁻¹) - ovp B A ((q:ℝ)⁻¹) := by
  by_cases h1 : ov A B 1
  · exact (nc1 hq hm A B hA hB h1 hxy).2
  by_cases h2 : ov B A 1
  · have := (nc1 hq hm B A hB hA h2 hxy.symm).1
    linarith
  have hq0 : (0:ℝ) < q := by positivity
  have hρ : 0 < (q:ℝ)⁻¹ := by positivity
  have x0 := ovp_nonneg A A _ hρ
  have b1 := ovp_add_le A B _ hρ {1} (by intro x; simp; omega) (by simpa using h1)
  have b2 := ovp_add_le B A _ hρ {1} (by intro x; simp; omega) (by simpa using h2)
  have g := geoM m ((q:ℝ)⁻¹)
  have pm : 0 < ((q:ℝ)⁻¹)^m := by positivity
  have hh : (q:ℝ)⁻¹ ≤ 1/2 := by
    rw [inv_le_comm₀ hq0 (by norm_num)]; norm_num; exact_mod_cast hq
  simp only [Finset.sum_singleton, pow_one] at b1 b2
  generalize (q:ℝ)⁻¹ = ρ at *
  generalize (∑ d ∈ Finset.Ico 1 (m+1), ρ^d) = M at *
  have hM : M < 1 := by
    by_contra h; push Not at h
    nlinarith [mul_pos hρ pm]
  have : M - ρ < 1/2 := by nlinarith [mul_pos hρ pm]
  linarith

set_option maxHeartbeats 1000000 in
theorem ineq_main {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) (A B : Fin (m+1) → Fin q) (hAB : A ≠ B)
    (hxy : ovp A A ((q:ℝ)⁻¹) < ovp B B ((q:ℝ)⁻¹)) (V M : ℝ)
    (hV : V = 1 + ovp A A ((q:ℝ)⁻¹) + ovp B B ((q:ℝ)⁻¹) - ovp A B ((q:ℝ)⁻¹) - ovp B A ((q:ℝ)⁻¹))
    (hM : M = ∑ d ∈ Finset.Ico 1 (m+1), ((q:ℝ)⁻¹)^d) :
    0 < V ∧ 0 < M ∧ (ovp B B ((q:ℝ)⁻¹) - ovp A A ((q:ℝ)⁻¹))^2 ≤ M^2 * V ∧
      ((ovp B B ((q:ℝ)⁻¹) - ovp A A ((q:ℝ)⁻¹))^2 = M^2 * V ↔ Maximizer (q := q) (k := m+1) A B) := by
  have hq0 : (0:ℝ) < q := by positivity
  have hρ : 0 < (q:ℝ)⁻¹ := by positivity
  have x0 := ovp_nonneg B B _ hρ
  have y0 := ovp_nonneg A A _ hρ
  have hMx := ovp_add_le B B _ hρ ∅ (by simp) (by simp)
  have hMρ : (q:ℝ)⁻¹ ≤ M := by
    rw [hM]
    have := Finset.single_le_sum (f := fun d => ((q:ℝ)⁻¹)^d) (s := Finset.Ico 1 (m+1)) (fun d _ => by positivity) (Finset.mem_Ico.2 ⟨le_refl 1, by omega⟩ : 1 ∈ _)
    simpa using this
  have hM0 : 0 < M := hρ.trans_le hMρ
  have hh : (q:ℝ)⁻¹ ≤ 1/2 := by
    rw [inv_le_comm₀ hq0 (by norm_num)]; norm_num; exact_mod_cast hq
  have hA : ¬ ∀ i, A i = A 0 := by
    intro h
    have : ovp A A ((q:ℝ)⁻¹) = _ := ovp_full A A _ (fun d _ i j _ => by rw [h i, h j])
    simp at hMx
    simp at this
    linarith
  by_cases hB : ∀ i, B i = B 0
  · set a := B 0 with ha
    have hx : ovp B B ((q:ℝ)⁻¹) = M := by
      rw [hM]; exact ovp_full B B _ (fun d _ i j _ => by rw [hB i, hB j])
    obtain ⟨p, hp⟩ : ∃ p, A p ≠ a := by
      by_contra h; push Not at h
      exact hAB (funext fun i => by rw [h i, hB i])
    have hp2 := p.2
    have bz := ovp_add_le A B _ hρ (Finset.Ico 1 (p.val+1)) (by intro x; simp; omega) (by
      intro d hd h
      have := Finset.mem_Ico.1 hd
      apply hp
      rw [h ⟨p.val-d, by omega⟩ p (by simp; omega), hB])
    have bw := ovp_add_le B A _ hρ (Finset.Ico 1 (m-p.val+1)) (by intro x; simp; omega) (by
      intro d hd h
      have := Finset.mem_Ico.1 hd
      apply hp
      rw [← h p ⟨p.val+d, by omega⟩ rfl, hB])
    have g1 := geoM m ((q:ℝ)⁻¹)
    have g2 := geoM p.val ((q:ℝ)⁻¹)
    have g3 := geoM (m-p.val) ((q:ℝ)⁻¹)
    rw [← hM] at g1 bz bw
    have hpow : ((q:ℝ)⁻¹)^p.val * ((q:ℝ)⁻¹)^(m-p.val) = ((q:ℝ)⁻¹)^m := by rw [← pow_add]; congr 1; omega
    have i1 : ((q:ℝ)⁻¹)^p.val ≤ 1 := pow_le_one₀ hρ.le (by linarith)
    have i2 : ((q:ℝ)⁻¹)^(m-p.val) ≤ 1 := pow_le_one₀ hρ.le (by linarith)
    have hsum : ovp A B ((q:ℝ)⁻¹) + ovp B A ((q:ℝ)⁻¹) ≤ M ∧ (ovp A B ((q:ℝ)⁻¹) + ovp B A ((q:ℝ)⁻¹) = M → p.val = 0 ∨ p.val = m) := by
      set S1 := ∑ d ∈ Finset.Ico 1 (p.val+1), ((q:ℝ)⁻¹)^d
      set S2 := ∑ d ∈ Finset.Ico 1 (m-p.val+1), ((q:ℝ)⁻¹)^d
      have e : (S1 + S2 - M) * (1 - (q:ℝ)⁻¹) = (q:ℝ)⁻¹ * ((1-((q:ℝ)⁻¹)^p.val) * (1-((q:ℝ)⁻¹)^(m-p.val))) := by
        rw [sub_mul, add_mul, g1, g2, g3, ← hpow]; ring
      constructor
      · have : 0 ≤ S1 + S2 - M := by
          by_contra h; push Not at h
          have : 0 ≤ (q:ℝ)⁻¹ * ((1-((q:ℝ)⁻¹)^p.val) * (1-((q:ℝ)⁻¹)^(m-p.val))) := by
            apply mul_nonneg hρ.le (mul_nonneg _ _) <;> linarith
          nlinarith
        linarith
      · intro h
        by_contra hh2
        push Not at hh2
        have j1 : ((q:ℝ)⁻¹)^p.val < 1 := pow_lt_one₀ hρ.le (by linarith) hh2.1
        have j2 : ((q:ℝ)⁻¹)^(m-p.val) < 1 := pow_lt_one₀ hρ.le (by linarith) (by omega)
        have : 0 < (q:ℝ)⁻¹ * ((1-((q:ℝ)⁻¹)^p.val) * (1-((q:ℝ)⁻¹)^(m-p.val))) := by
          apply mul_pos hρ (mul_pos _ _) <;> linarith
        nlinarith
    rw [hx] at hV hxy ⊢
    have hV1 : 1 ≤ V := by linarith [hsum.1]
    have hM2 : 0 < M^2 := by positivity
    have hsq : (M - ovp A A ((q:ℝ)⁻¹))^2 ≤ M^2 := by nlinarith
    refine ⟨by linarith, hM0, by nlinarith, ?_⟩
    constructor
    · intro heq
      have hV2 : V = 1 := by nlinarith
      have hy : ovp A A ((q:ℝ)⁻¹) = 0 := by linarith [hsum.1]
      have hzw : ovp A B ((q:ℝ)⁻¹) + ovp B A ((q:ℝ)⁻¹) = M := by linarith
      rcases hsum.2 hzw with h0 | h0
      · -- p = 0
        have hw0 : ovp B A ((q:ℝ)⁻¹) = 0 := by
          apply ovp_zero
          intro d h1 h2 h
          apply hp
          rw [← h p ⟨p.val+d, by omega⟩ rfl, hB]
        have hz1 : ov A B 1 := by
          by_contra hn
          have := ovp_add_le A B _ hρ {1} (by intro x; simp; omega) (by simpa using hn)
          simp only [Finset.sum_singleton, pow_one, ← hM] at this
          linarith
        refine ⟨a, A p, hp.symm, hB, Or.inl fun i => ?_⟩
        by_cases hi : i.val = 0
        · rw [if_pos hi]; congr 1; ext; omega
        · have := i.2
          rw [if_neg hi, hz1 ⟨i.val-1, by omega⟩ i (by simp; omega), hB]
      · have hw0 : ovp A B ((q:ℝ)⁻¹) = 0 := by
          apply ovp_zero
          intro d h1 h2 h
          apply hp
          rw [h ⟨p.val-d, by omega⟩ p (by simp; omega), hB]
        have hz1 : ov B A 1 := by
          by_contra hn
          have := ovp_add_le B A _ hρ {1} (by intro x; simp; omega) (by simpa using hn)
          simp only [Finset.sum_singleton, pow_one, ← hM] at this
          linarith
        refine ⟨a, A p, hp.symm, hB, Or.inr fun i => ?_⟩
        by_cases hi : i.val+1 = m+1
        · rw [if_pos hi]; congr 1; ext; omega
        · have := i.2
          rw [if_neg hi, ← hz1 i ⟨i.val+1, by omega⟩ rfl, hB]
    · rintro ⟨a', b, hab, hB', hA' | hA'⟩
      · have e1 : ovp A A ((q:ℝ)⁻¹) = 0 := by
          apply ovp_zero
          intro d h1 h2 h
          have := h ⟨0, by omega⟩ ⟨d, by omega⟩ (by simp)
          rw [hA', hA'] at this
          simp [show d ≠ 0 by omega] at this
          exact hab this
        have e2 : ovp A B ((q:ℝ)⁻¹) = M := by
          rw [hM]; apply ovp_full
          intro d h1 i j hij
          rw [hA', hB', if_neg (by omega)]
        have e3 : ovp B A ((q:ℝ)⁻¹) = 0 := by
          apply ovp_zero
          intro d h1 h2 h
          have := h ⟨0, by omega⟩ ⟨d, by omega⟩ (by simp)
          rw [hA', hB'] at this
          simp at this
          exact hab this
        rw [e1, e2, e3] at hV
        rw [e1, hV]; ring
      · have e1 : ovp A A ((q:ℝ)⁻¹) = 0 := by
          apply ovp_zero
          intro d h1 h2 h
          have := h ⟨m-d, by omega⟩ ⟨m, by omega⟩ (by simp; omega)
          rw [hA', hA'] at this
          simp [show m-d ≠ m by omega] at this
          exact hab this.symm
        have e2 : ovp B A ((q:ℝ)⁻¹) = M := by
          rw [hM]; apply ovp_full
          intro d h1 i j hij
          have := j.2
          rw [hA', hB', if_neg (by omega)]
        have e3 : ovp A B ((q:ℝ)⁻¹) = 0 := by
          apply ovp_zero
          intro d h1 h2 h
          have := h ⟨m-d, by omega⟩ ⟨m, by omega⟩ (by simp; omega)
          rw [hA', hB'] at this
          simp at this
          exact hab this.symm
        rw [e1, e2, e3] at hV
        rw [e1, hV]; ring
  · have hv := nc hq hm A B hA hB hxy.ne
    rw [← hV] at hv
    have hV0 : 0 < V := x0.trans_lt hv
    have b := ovp_add_le B B _ hρ {1} (by intro x; simp; omega) (by
      intro d hd h; simp at hd; subst hd; exact hB (ov_one_const _ h))
    have g := geoM m ((q:ℝ)⁻¹)
    have pm : 0 < ((q:ℝ)⁻¹)^m := by positivity
    simp only [Finset.sum_singleton, pow_one] at b
    rw [← hM] at b g
    have hxM : ovp B B ((q:ℝ)⁻¹) < M^2 := by nlinarith [mul_pos hρ pm]
    have hstrict : (ovp B B ((q:ℝ)⁻¹) - ovp A A ((q:ℝ)⁻¹))^2 < M^2 * V := by
      clear hV hM hMx b g
      generalize ovp B B ((q:ℝ)⁻¹) = x at *
      generalize ovp A A ((q:ℝ)⁻¹) = y at *
      have h1 : (x - y)^2 ≤ x * x := by nlinarith
      have h2 : x * x ≤ x * V := mul_le_mul_of_nonneg_left hv.le x0
      have h3 : x * V < M^2 * V := mul_lt_mul_of_pos_right hxM hV0
      linarith
    refine ⟨hV0, hM0, hstrict.le, ⟨fun h => absurd h hstrict.ne, ?_⟩⟩
    rintro ⟨a', b, hab, hB', _⟩
    exact absurd (fun i => by rw [hB' i, hB' 0]) hB

theorem avg_poisson (r : ℝ) (h0 : 0 < r) (h1 : r < 1) :
    ∫ θ in (0:ℝ)..2*Real.pi, (1/‖1 - circleMap 0 r θ‖^2) = 2*Real.pi/(1-r^2) := by
  have hC := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable (E := ℂ) (R := r) (c := 0) (w := ((r^2:ℝ):ℂ)) (s := ∅) (f := fun z => (1 - z)⁻¹) Set.countable_empty ?_ ?_ ?_
  · rw [circleIntegral] at hC
    have key : ∀ θ : ℝ, deriv (circleMap 0 r) θ • ((circleMap 0 r θ - ((r^2:ℝ):ℂ))⁻¹ • (1 - circleMap 0 r θ)⁻¹) = Complex.I * ((1/‖1 - circleMap 0 r θ‖^2 : ℝ) : ℂ) := by
      intro θ
      set w := circleMap 0 r θ with hw
      have hn : ‖w‖ = r := by simp [hw, abs_of_pos h0]
      have hw0 : w ≠ 0 := by intro h; rw [h] at hn; simp at hn; linarith
      have hns : w * (starRingEnd ℂ) w = ((r^2:ℝ):ℂ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
      have h1w : 1 - w ≠ 0 := by
        intro h; have : w = 1 := by linear_combination -h
        rw [this] at hn; simp at hn; linarith
      have h1w' : 1 - (starRingEnd ℂ) w ≠ 0 := by
        intro h; apply h1w; have := congrArg (starRingEnd ℂ) h; simpa using this
      have e : ((‖1 - w‖^2 : ℝ):ℂ) = (1-w) * (1 - (starRingEnd ℂ) w) := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; simp
      rw [deriv_circleMap, ← hw, ← hns]
      push_cast
      push_cast at e
      rw [e]
      have : w - w * (starRingEnd ℂ) w = w * (1 - (starRingEnd ℂ) w) := by ring
      rw [this]
      simp only [smul_eq_mul]
      field_simp
    simp_rw [key] at hC
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal] at hC
    have h2 : (1 - ((r^2:ℝ):ℂ)) ≠ 0 := by
      have : (1 - r^2 : ℝ) ≠ 0 := by nlinarith
      exact_mod_cast this
    have h3 : ((∫ θ in (0:ℝ)..2*Real.pi, (1/‖1 - circleMap 0 r θ‖^2) : ℝ) : ℂ) = ((2*Real.pi/(1-r^2) : ℝ):ℂ) := by
      apply mul_left_cancel₀ Complex.I_ne_zero
      rw [hC]
      push_cast
      push_cast at h2
      simp only [smul_eq_mul]
      field_simp
    exact_mod_cast h3
  · simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]; nlinarith
  · intro z hz
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.inv₀ (by fun_prop)
    intro h
    have : z = 1 := by linear_combination -h
    rw [this] at hz; simp at hz; linarith
  · intro z hz
    apply DifferentiableAt.inv (by fun_prop)
    intro h
    have : z = 1 := by linear_combination -h
    rw [this] at hz; simp at hz; linarith

theorem cb_asymp : Filter.Tendsto (fun n : ℕ => Real.sqrt n * ((Nat.centralBinom n : ℝ)/4^n)) Filter.atTop (nhds (1/Real.sqrt Real.pi)) := by
  have h1 := Stirling.tendsto_stirlingSeq_sqrt_pi
  have h2 : Filter.Tendsto (fun n:ℕ => Stirling.stirlingSeq (2*n)) Filter.atTop (nhds (Real.sqrt Real.pi)) :=
    h1.comp (Filter.tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))
  have hp : Real.sqrt Real.pi ≠ 0 := by positivity
  have h3 := h2.div (h1.mul h1) (mul_ne_zero hp hp)
  have e : Real.sqrt Real.pi / (Real.sqrt Real.pi * Real.sqrt Real.pi) = 1/Real.sqrt Real.pi := by field_simp
  rw [e] at h3
  refine h3.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hc : (Nat.centralBinom n : ℝ) * (n.factorial * n.factorial) = (2*n).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2*n by omega)
    rw [show 2*n-n = n by omega] at this
    rw [Nat.centralBinom]
    exact_mod_cast (by rw [← this]; ring)
  have hf : (n.factorial:ℝ) ≠ 0 := by positivity
  have hc' : (Nat.centralBinom n : ℝ) = (2*n).factorial / (n.factorial * n.factorial) := by field_simp; linarith
  simp only [Stirling.stirlingSeq, Pi.div_apply]
  rw [hc']
  push_cast
  have s1 : Real.sqrt (2*(2*n)) = 2 * Real.sqrt n := by
    rw [show (2*(2*n):ℝ) = 2^2 * n by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have s2 : Real.sqrt (2*n) * Real.sqrt (2*n) = 2 * n := Real.mul_self_sqrt (by positivity)
  have s3 : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (by positivity)
  have s4 : Real.sqrt (2*n) ≠ 0 := by positivity
  have s5 : Real.sqrt n ≠ 0 := by positivity
  rw [s1]
  have he : Real.exp 1 ≠ 0 := by positivity
  have e4 : ((2*n / Real.exp 1:ℝ))^(2*n) = 4^n * ((n/Real.exp 1)^n * (n/Real.exp 1)^n) := by
    rw [pow_mul, show (2*n / Real.exp 1:ℝ)^2 = 4 * ((n/Real.exp 1) * (n/Real.exp 1)) by ring, mul_pow, mul_pow]
  rw [e4]
  have hx : ((n/Real.exp 1:ℝ))^n ≠ 0 := by positivity
  generalize ((n/Real.exp 1:ℝ))^n = X at *
  have h4 : (4:ℝ)^n ≠ 0 := by positivity
  field_simp
  nlinarith [s2, s3]

theorem cb_series (z : ℂ) (hz : ‖z‖ < 1) : HasSum (fun n : ℕ => ((Nat.centralBinom n : ℂ)/4^n) * z^n) (1/(1-z)^(1/2:ℂ)) := by
  have hrec : ∀ n : ℕ, ((n:ℂ)+1) * ((Nat.centralBinom (n+1) : ℂ)/4^(n+1)) = ((n:ℂ)+1/2) * ((Nat.centralBinom n : ℂ)/4^n) := by
    intro n
    have := Nat.succ_mul_centralBinom_succ n
    have h' : ((n:ℂ)+1) * (Nat.centralBinom (n+1) : ℂ) = 2*(2*n+1) * (Nat.centralBinom n : ℂ) := by exact_mod_cast this
    rw [← mul_div_assoc, h', pow_succ]
    field_simp
    ring
  have hb : ∀ n : ℕ, ‖((Nat.centralBinom n : ℂ)/4^n)‖ ≤ 1 := by
    intro n
    have : (Nat.centralBinom n) ≤ 4^n := by
      have := Nat.choose_le_two_pow (2*n) n
      rw [pow_mul] at this
      simpa [Nat.centralBinom] using this
    rw [norm_div, norm_pow, Complex.norm_natCast]
    simp only [Complex.norm_ofNat]
    rw [div_le_one (by positivity)]
    exact_mod_cast this
  set c : ℕ → ℂ := fun n => ((Nat.centralBinom n : ℂ)/4^n) with hc
  let f : ℂ → ℂ := fun z => ∑' n, c n * z^n
  have hs : ∀ w : ℂ, ‖w‖ < 1 → Summable (fun n => c n * w^n) := by
    intro w hw
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg w) hw) ?_
    intro n
    rw [norm_mul, norm_pow]
    have := hb n
    have h2 : 0 ≤ ‖w‖^n := by positivity
    nlinarith
  have hd : ∀ w : ℂ, ‖w‖ < 1 → HasDerivAt f (∑' n:ℕ, c n * (n * w^(n-1))) w := by
    intro w hw
    obtain ⟨r, hr1, hr2⟩ := exists_between hw
    have hr0 : 0 ≤ r := (norm_nonneg w).trans hr1.le
    have hsum : Summable (fun n : ℕ => (n:ℝ) * r^(n-1)) := by
      have := (summable_pow_mul_geometric_of_norm_lt_one 1 (r := r) (by rwa [Real.norm_eq_abs, abs_of_nonneg hr0]))
      have h2 := (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one hr0 hr2)
      rw [← summable_nat_add_iff 1]
      have h3 := this.add (summable_geometric_of_lt_one hr0 hr2)
      refine h3.congr ?_
      intro n; simp; ring
    refine hasDerivAt_tsum_of_isPreconnected hsum (t := Metric.ball (0:ℂ) r) Metric.isOpen_ball (convex_ball (0:ℂ) r).isPreconnected (g := fun n z => c n * z^n) (g' := fun n z => c n * (n * z^(n-1))) ?_ ?_ (y₀ := 0) (by simp; exact (norm_nonneg w).trans_lt hr1) (hs 0 (by simp)) (by simpa using hr1)
    · intro n y _
      exact (hasDerivAt_pow n y).const_mul (c n)
    · intro n y hy
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
      have hy' : ‖y‖ ≤ r := by simpa using (Metric.mem_ball.1 hy).le
      calc ‖c n‖ * (n * ‖y‖^(n-1)) ≤ 1 * (n * r^(n-1)) := by gcongr; exact hb n
        _ = _ := one_mul _
  have hp : ∀ w : ℂ, ‖w‖ < 1 → 0 < (1-w).re := by
    intro w hw
    have := (Complex.abs_re_le_norm w)
    have := abs_le.1 this
    simp; linarith
  have hd2 : ∀ w : ℂ, ‖w‖ < 1 → HasDerivAt (fun w => (1-w)^(1/2:ℂ) * f w) 0 w := by
    intro w hw
    have h1 : HasDerivAt (fun w : ℂ => (1-w)^(1/2:ℂ)) ((1/2) * (1-w)^((1/2:ℂ)-1) * (-1)) w :=
      ((hasDerivAt_id w).const_sub 1).cpow_const (Or.inl (hp w hw))
    have h1w : 1 - w ≠ 0 := by intro h; have := hp w hw; rw [h] at this; simp at this
    have h2 : HasDerivAt (fun w => (1-w)^(1/2:ℂ) * f w) _ w := h1.mul (hd w hw)
    refine h2.congr_deriv ?_
    have hS := hs w hw
    have hS1 : Summable (fun n:ℕ => c n * (n * w^(n-1))) := by
      have h3 := (summable_pow_mul_geometric_of_norm_lt_one 1 (r := w) hw)
      rw [← summable_nat_add_iff 1]
      have h4 := (h3.add (summable_geometric_of_norm_lt_one hw)).norm
      refine Summable.of_norm_bounded h4 ?_
      intro n
      rw [norm_mul]
      have := hb (n+1)
      have e : ((n:ℂ)^1 * w^n + w^n) = (((n+1:ℕ):ℂ) * w^(n+1-1)) := by simp; ring
      rw [e]
      have h2 : 0 ≤ ‖(((n+1:ℕ):ℂ) * w^(n+1-1))‖ := norm_nonneg _
      nlinarith
    have key : (1-w) * (∑' n:ℕ, c n * (n * w^(n-1))) = (1/2) * f w := by
      have a1 : (∑' n:ℕ, c n * (n * w^(n-1))) = ∑' n:ℕ, (n+1/2) * c n * w^n := by
        rw [hS1.tsum_eq_zero_add]
        simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
        apply tsum_congr
        intro n
        have := hrec n
        simp only [hc] at *
        push_cast
        rw [← this]; ring
      have a2 : w * (∑' n:ℕ, c n * (n * w^(n-1))) = ∑' n:ℕ, n * c n * w^n := by
        rw [← tsum_mul_left]
        apply tsum_congr
        intro n
        rcases n with _ | n
        · simp
        · simp [pow_succ]; ring
      have s2 : Summable (fun n:ℕ => (n:ℂ) * c n * w^n) := by
        refine (hS1.mul_left w).congr ?_
        intro n
        rcases n with _ | n
        · simp
        · simp [pow_succ]; ring
      have s1 : Summable (fun n:ℕ => ((n:ℂ)+1/2) * c n * w^n) := by
        refine (s2.add (hS.mul_left (1/2))).congr ?_
        intro n; ring
      rw [sub_mul, one_mul, a2, a1, ← s1.tsum_sub s2]
      simp only [f]
      rw [← tsum_mul_left]
      apply tsum_congr; intro n; ring
    have h5 : (1-w)^(1/2:ℂ) = (1-w)^((1/2:ℂ)-1) * (1-w) := by
      rw [Complex.cpow_sub _ _ h1w, Complex.cpow_one]; field_simp
    rw [h5]
    linear_combination (1-w)^((1/2:ℂ)-1) * key
  have hconst : (1-z)^(1/2:ℂ) * f z = (1-0)^(1/2:ℂ) * f 0 := by
    have := (convex_ball (0:ℂ) 1).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ) (f := fun w => (1-w)^(1/2:ℂ) * f w) ?_ ?_ (x := z) (y := 0) (by simpa using hz) (by simp)
    · exact this
    · intro w hw
      exact (hd2 w (by simpa using hw)).differentiableAt.differentiableWithinAt
    · intro w hw
      rw [fderivWithin_eq_fderiv (Metric.isOpen_ball.uniqueDiffWithinAt hw) (hd2 w (by simpa using hw)).differentiableAt]
      have := (hd2 w (by simpa using hw)).hasFDerivAt.fderiv
      rw [this]; ext; simp
  have h0 : f 0 = 1 := by
    simp only [f]
    rw [tsum_eq_single 0]
    · simp [hc]
    · intro n hn; simp [hn]
  rw [h0] at hconst
  simp at hconst
  have h1z : (1-z)^(1/2:ℂ) ≠ 0 := by
    intro h
    simp at hconst h
    rw [h] at hconst; simp at hconst
  have : f z = 1/(1-z)^(1/2:ℂ) := by
    rw [eq_div_iff h1z, mul_comm]; simpa using hconst
  rw [← this]
  exact (hs z hz).hasSum

theorem coef_bound (e : ℕ → ℂ) (G : ℂ → ℂ) (K : ℝ) (hK : 0 ≤ K) (hG : ∀ z ∈ Metric.ball (0:ℂ) 1, DifferentiableAt ℂ G z)
   (hG' : ∀ z ∈ Metric.ball (0:ℂ) 1, ‖deriv G z‖^4 ≤ K^4 * (1/‖1-z‖^2))
   (hs : ∀ z ∈ Metric.ball (0:ℂ) 1, HasSum (fun n => e n * z^n) (G z))
   (n : ℕ) (r lam : ℝ) (h0 : 0 < r) (h1 : r < 1) (hl : 0 < lam) :
   ((n:ℝ)+1) * ‖e (n+1)‖ ≤ K * (lam + lam⁻¹^3 * (1/(1-r^2))) * r⁻¹^n := by
  have hGd : DifferentiableOn ℂ (deriv G) (Metric.ball 0 1) :=
    DifferentiableOn.deriv (fun z hz => (hG z hz).differentiableWithinAt) Metric.isOpen_ball
  have hsub : Metric.closedBall (0:ℂ) r ⊆ Metric.ball 0 1 := Metric.closedBall_subset_ball h1
  have hcont : ContinuousOn (deriv G) (Metric.closedBall 0 r) := hGd.continuousOn.mono hsub
  have P := Complex.hasFPowerSeriesOnBall_of_differentiable_off_countable (R := ⟨r, h0.le⟩) (c := (0:ℂ)) (f := deriv G) (s := ∅) Set.countable_empty hcont (fun z hz => (hGd z (hsub (Metric.ball_subset_closedBall hz.1))).differentiableAt (Metric.isOpen_ball.mem_nhds (hsub (Metric.ball_subset_closedBall hz.1)))) h0
  have P2 := P.analyticAt.hasFPowerSeriesAt
  have E1 := P.hasFPowerSeriesAt.eq_formalMultilinearSeries P2
  have hGa : AnalyticAt ℂ G 0 := by
    apply DifferentiableOn.analyticAt (s := Metric.ball 0 1) (fun z hz => (hG z hz).differentiableWithinAt)
    exact Metric.ball_mem_nhds _ one_pos
  have Q2 := hGa.hasFPowerSeriesAt
  have Q1 : HasFPowerSeriesAt G (FormalMultilinearSeries.ofScalars ℂ e) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) one_pos] with z hz
    have := hs z hz
    simpa [FormalMultilinearSeries.coeff_ofScalars, mul_comm] using this
  have E2 := Q1.eq_formalMultilinearSeries Q2
  have c2 : e (n+1) = iteratedDeriv (n+1) G 0 / (n+1).factorial := by
    have := congrArg (fun p => FormalMultilinearSeries.coeff p (n+1)) E2
    simpa [FormalMultilinearSeries.coeff_ofScalars] using this
  have b := norm_cauchyPowerSeries_le (deriv G) 0 r n
  have E1' : cauchyPowerSeries (deriv G) 0 r = _ := E1
  rw [E1', FormalMultilinearSeries.ofScalars_norm] at b
  rw [iteratedDeriv_succ', Nat.factorial_succ] at c2
  have c3 : ((n:ℝ)+1) * ‖e (n+1)‖ = ‖iteratedDeriv n (deriv G) 0 / n.factorial‖ := by
    rw [c2]
    have : ((n:ℝ)+1) = ‖((n+1:ℕ):ℂ)‖ := by rw [Complex.norm_natCast]; push_cast; ring
    rw [this, ← norm_mul]
    congr 1
    push_cast
    have h1 : ((n:ℂ)+1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have h2 : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    field_simp
  rw [c3]
  refine b.trans ?_
  rw [abs_of_pos h0]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hmem : ∀ θ, circleMap 0 r θ ∈ Metric.closedBall (0:ℂ) r := fun θ => circleMap_mem_closedBall 0 h0.le θ
  have h1w : ∀ θ, 1 - circleMap 0 r θ ≠ 0 := by
    intro θ h
    have := hsub (hmem θ)
    have h2 : circleMap 0 r θ = 1 := by linear_combination -h
    rw [h2] at this; simp at this
  have ic : Continuous (fun θ => 1/‖1 - circleMap 0 r θ‖^2) := by
    apply Continuous.div continuous_const
    · exact ((continuous_const.sub (continuous_circleMap 0 r)).norm.pow 2)
    · intro θ; have := norm_pos_iff.2 (h1w θ); positivity
  have hpt : ∀ θ, ‖deriv G (circleMap 0 r θ)‖ ≤ K * lam + K * lam⁻¹^3 * (1/‖1 - circleMap 0 r θ‖^2) := by
    intro θ
    have h4 := hG' _ (hsub (hmem θ))
    set x := 1/‖1 - circleMap 0 r θ‖^2 with hx
    have hx0 : 0 ≤ x := by positivity
    have : ‖deriv G (circleMap 0 r θ)‖^4 ≤ (K * lam + K * lam⁻¹^3 * x)^4 := by
      refine h4.trans ?_
      have e1 : (K * lam + K * lam⁻¹^3 * x)^4 = K^4 * (lam + lam⁻¹^3 * x)^4 := by ring
      rw [e1]
      gcongr
      set y := lam⁻¹^3*x with hy
      have hy0 : 0 ≤ y := by positivity
      have : x = lam^3 * y := by rw [hy]; field_simp
      rw [this]
      nlinarith [mul_nonneg (pow_nonneg hl.le 3) hy0, pow_nonneg hl.le 4, mul_nonneg (pow_nonneg hl.le 2) (pow_nonneg hy0 2), mul_nonneg hl.le (pow_nonneg hy0 3), pow_nonneg hy0 4]
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) this
  have hint : ∫ θ in (0:ℝ)..2*Real.pi, ‖deriv G (circleMap 0 r θ)‖ ≤ ∫ θ in (0:ℝ)..2*Real.pi, (K * lam + K * lam⁻¹^3 * (1/‖1 - circleMap 0 r θ‖^2)) := by
    apply intervalIntegral.integral_mono_on (by positivity)
    · apply Continuous.intervalIntegrable
      exact (hcont.comp_continuous (continuous_circleMap 0 r) hmem).norm
    · apply Continuous.intervalIntegrable
      exact continuous_const.add (continuous_const.mul ic)
    · intro θ _; exact hpt θ
  have ic2 : IntervalIntegrable (fun θ => K * lam⁻¹^3 * (1/‖1 - circleMap 0 r θ‖^2)) MeasureTheory.volume 0 (2*Real.pi) := (continuous_const.mul ic).intervalIntegrable _ _
  have ic1 : IntervalIntegrable (fun _ : ℝ => K * lam) MeasureTheory.volume 0 (2*Real.pi) := continuous_const.intervalIntegrable _ _
  rw [intervalIntegral.integral_add ic1 ic2, intervalIntegral.integral_const_mul (K * lam⁻¹^3), avg_poisson r h0 h1] at hint
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint
  have h2pi : (2*Real.pi) ≠ 0 := by positivity
  rw [← div_eq_inv_mul, div_le_iff₀ (by positivity)]
  refine hint.trans (le_of_eq ?_)
  ring

theorem transfer (d : ℕ → ℂ) (c : ℂ) (G : ℂ → ℂ) (K : ℝ) (hK : 0 ≤ K) (hG : ∀ z ∈ Metric.ball (0:ℂ) 1, DifferentiableAt ℂ G z)
   (hG' : ∀ z ∈ Metric.ball (0:ℂ) 1, ‖deriv G z‖^4 ≤ K^4 * (1/‖1-z‖^2))
   (hs : ∀ z ∈ Metric.ball (0:ℂ) 1, HasSum (fun n => d n * z^n) (c * (1/(1-z)^(1/2:ℂ)) + G z)) :
   Filter.Tendsto (fun n : ℕ => (Real.sqrt n : ℂ) * d n) Filter.atTop (nhds (c * ((1/Real.sqrt Real.pi : ℝ):ℂ))) := by
  set e : ℕ → ℂ := fun n => d n - c * ((Nat.centralBinom n : ℂ)/4^n) with he
  have hse : ∀ z ∈ Metric.ball (0:ℂ) 1, HasSum (fun n => e n * z^n) (G z) := by
    intro z hz
    have h := (hs z hz).sub ((cb_series z (by simpa using hz)).mul_left c)
    rw [add_sub_cancel_left] at h
    refine h.congr_fun ?_ |> fun x => x
    intro n; simp only [he]; ring
  have hbd : ∀ n : ℕ, Real.sqrt ((n+1:ℕ):ℝ) * ‖e (n+1)‖ ≤ 6 * K * Real.sqrt (Real.sqrt (1/((n:ℝ)+1) + (1/((n:ℝ)+1))^2)) := by
    intro n
    set N : ℝ := (n:ℝ)+1 with hN
    have hN1 : 1 ≤ N := by simp [hN]
    have hN0 : 0 < N := by linarith
    set lam := Real.sqrt (Real.sqrt (N+1)) with hlam
    have hl : 0 < lam := by positivity
    have hl4 : lam^4 = N+1 := by
      rw [show lam^4 = (lam^2)^2 by ring, hlam, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hr0 : 0 < N/(N+1) := by positivity
    have hr1 : N/(N+1) < 1 := by rw [div_lt_one (by positivity)]; linarith
    have h := coef_bound e G K hK hG hG' hse n (N/(N+1)) lam hr0 hr1 hl
    have h1 : 1/(1-(N/(N+1))^2) ≤ lam^4 := by
      rw [hl4]
      rw [div_le_iff₀ (by nlinarith)]
      have e1 : (N/(N+1)) * (N+1) = N := by field_simp
      nlinarith
    have h2 : (N/(N+1))⁻¹^n ≤ 3 := by
      have e1 : (N/(N+1))⁻¹ = 1 + 1/N := by field_simp
      rw [e1]
      have e2 : 1 + 1/N ≤ Real.exp (1/N) := by have := Real.add_one_le_exp (1/N); linarith
      calc (1+1/N)^n ≤ (Real.exp (1/N))^n := by gcongr
        _ = Real.exp (n * (1/N)) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp 1 := by
          apply Real.exp_le_exp.2
          rw [mul_one_div, div_le_one hN0]; linarith
        _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    have h3 : lam + lam⁻¹^3 * (1/(1-(N/(N+1))^2)) ≤ 2 * lam := by
      have : lam⁻¹^3 * (1/(1-(N/(N+1))^2)) ≤ lam⁻¹^3 * lam^4 := by gcongr
      have e3 : lam⁻¹^3 * lam^4 = lam := by field_simp
      linarith
    have h4 : N * ‖e (n+1)‖ ≤ 6 * K * lam := by
      calc N * ‖e (n+1)‖ ≤ _ := h
        _ ≤ K * (2 * lam) * 3 := by gcongr
        _ = _ := by ring
    have h5 : Real.sqrt (Real.sqrt (1/N + (1/N)^2)) = lam / Real.sqrt N := by
      have : 1/N + (1/N)^2 = (N+1)/N^2 := by field_simp
      rw [this, Real.sqrt_div (by positivity), Real.sqrt_sq hN0.le, Real.sqrt_div (by positivity)]
    rw [h5]
    push_cast
    rw [← hN]
    have hsN : 0 < Real.sqrt N := by positivity
    have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
    rw [mul_div_assoc', le_div_iff₀ hsN]
    calc _ = (Real.sqrt N * Real.sqrt N) * ‖e (n+1)‖ := by ring
      _ ≤ _ := by rw [hsq]; exact h4
  have he0 : Filter.Tendsto (fun n : ℕ => (Real.sqrt n : ℂ) * e n) Filter.atTop (nhds 0) := by
    rw [← Filter.tendsto_add_atTop_iff_nat 1]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hz : Filter.Tendsto (fun n : ℕ => 6 * K * Real.sqrt (Real.sqrt (1/((n:ℝ)+1) + (1/((n:ℝ)+1))^2))) Filter.atTop (nhds 0) := by
      have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have h2 := ((h1.add (h1.pow 2)).sqrt.sqrt).const_mul (6*K)
      simpa using h2
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hz
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hbd n
  have hc : Filter.Tendsto (fun n : ℕ => ((Real.sqrt n * ((Nat.centralBinom n : ℝ)/4^n) : ℝ) : ℂ)) Filter.atTop (nhds ((1/Real.sqrt Real.pi : ℝ):ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp cb_asymp
  have := (hc.const_mul c).add he0
  rw [add_zero] at this
  refine this.congr ?_
  intro n
  simp only [he]
  push_cast
  ring

theorem ths_tail {q m : ℕ} {R : Type*} [CommRing R] (A U : Fin (m+1) → Fin q) (ζ : R) : ths A ζ (Fin.tail U) = ovp U A ζ := by
  classical
  unfold ths ovp
  rw [Finset.sum_Ico_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j hj
  have h : (∀ (i : Fin (m+1)) (l : Fin m), l.val = i.val + j → Fin.tail U l = A i) ↔ ov U A (1+j) := by
    unfold ov Fin.tail
    constructor
    · intro h i l hl
      have := h i ⟨l.val-1, by omega⟩ (by simp; omega)
      rw [← this]; congr 1; ext; simp; omega
    · intro h i l hl
      exact h i l.succ (by simp; omega)
  simp only [h]
  rw [add_comm j 1]

theorem stationary {q m : ℕ} {R : Type*} [CommRing R] (G : (Fin m → Fin q) → R) : ∑ v, ∑ y, G (shft v y) = (q:R) * ∑ v, G v := by
  have h1 := Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (m+1) => Fin q)) (fun e : Fin (m+1) → Fin q => G (Fin.tail e))
  have h2 := Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Fin q)) (fun e : Fin (m+1) → Fin q => G (Fin.tail e))
  rw [Fintype.sum_prod_type] at h1 h2
  rw [Finset.sum_comm]
  refine (h1.trans h2.symm).trans ?_
  have : ∀ x : Fin q, ∑ v : Fin m → Fin q, G (Fin.tail ((Fin.consEquiv (fun _ : Fin (m+1) => Fin q)) (x, v))) = ∑ v, G v := by
    intro x
    apply Finset.sum_congr rfl
    intro v _
    rfl
  refine (Finset.sum_congr rfl (fun x _ => this x)).trans ?_
  simp

theorem ths_sum {q m : ℕ} {R : Type*} [CommRing R] (A : Fin (m+1) → Fin q) (z ι : R) (hι : (q:R) * ι = 1) :
    (1 - z) * (ι^m * ∑ v, ths A (z*ι) v) = z * ι^(m+1) * (1 - z^m) := by
  classical
  have h := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin m → Fin q)) = Finset.univ) (fun v _ => ths_step A (z*ι) v)
  rw [← Finset.mul_sum, stationary, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow] at h
  have hq : (q:R)^m * ι^m = 1 := by rw [← mul_pow, hι, one_pow]
  linear_combination (-ι^m) * h + (z * ι^m * ∑ v, ths A (z*ι) v) * hι - (z*ι)^(m+1) * hq

open PowerSeries in
theorem fix_unique {q m : ℕ} {S : Type*} [CommRing S] (W : (Fin m → Fin q) → Fin q → PowerSeries S) (ι : PowerSeries S) (g : (Fin m → Fin q) → PowerSeries S)
    (hg : ∀ v, g v = X * (ι * ∑ y, W v y * g (shft v y))) : ∀ v, g v = 0 := by
  have : ∀ n : ℕ, ∀ v, (X:PowerSeries S)^n ∣ g v := by
    intro n
    induction n with
    | zero => intro v; simp
    | succ n ih =>
      intro v
      rw [hg v, pow_succ']
      apply mul_dvd_mul_left
      apply Dvd.dvd.mul_left
      apply Finset.dvd_sum
      intro y _
      exact (ih _).mul_left _
  intro v
  ext n
  have := (PowerSeries.X_pow_dvd_iff.1 (this (n+1) v)) n (by omega)
  simpa using this

noncomputable def phi {q m : ℕ} {S : Type*} [CommRing S] (A B : Fin (m+1) → Fin q) (ι s t : S) (n : ℕ) : S :=
  ι^n * ∑ T : Fin n → Fin q, (1+s)^(count A T) * (1+t)^(count B T)

theorem phi_lt {q m : ℕ} {S : Type*} [CommRing S] (A B : Fin (m+1) → Fin q) (ι s t : S) (hι : (q:S)*ι = 1) (n : ℕ) (hn : n < m) : phi A B ι s t n = 1 := by
  classical
  unfold phi
  have h : ∀ (C : Fin (m+1) → Fin q) (T : Fin n → Fin q), count C T = 0 := by
    intro C T; unfold count; rw [show n+1-(m+1) = 0 by omega]; simp
  simp only [h, pow_zero, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
  rw [← mul_pow, mul_comm, hι, one_pow]

theorem phi_ge {q m : ℕ} {S : Type*} [CommRing S] (A B : Fin (m+1) → Fin q) (hAB : A ≠ B) (ι s t : S) (r : ℕ) :
    phi A B ι s t (m+r) = ι^m * ∑ v, ι^r * ((Kop A B s t)^[r] (fun _ => 1)) v := by
  unfold phi
  rw [← Finset.mul_sum, ← word_sum A B hAB s t r (fun _ => 1), pow_add]
  simp only [mul_one, mul_assoc]

open PowerSeries in
theorem wgt_C {q m : ℕ} {S : Type*} [CommRing S] (A B : Fin (m+1) → Fin q) (s t : S) (e : Fin (m+1) → Fin q) :
    wgt A B (C s : PowerSeries S) (C t) e = C (wgt A B s t e) := by
  classical
  unfold wgt
  split_ifs <;> simp

open PowerSeries in
theorem GF {q m : ℕ} {S : Type*} [CommRing S] (A B : Fin (m+1) → Fin q) (hAB : A ≠ B) (ι0 s0 t0 : S) (hι0 : (q:S)*ι0 = 1)
    (z ι s t a b c d : PowerSeries S) (hz : z = X) (hι : ι = C ι0) (hs : s = C s0) (ht : t = C t0)
    (ha : a = ovp A A (z*ι)) (hb : b = ovp B B (z*ι)) (hc : c = ovp A B (z*ι)) (hd : d = ovp B A (z*ι)) :
    ((1-z)*((1-s*a)*(1-t*b)-s*t*c*d) - (z*ι)^(m+1)*(s*(1-t*b+t*c)+t*(1-s*a+s*d))) * PowerSeries.mk (phi A B ι0 s0 t0) = (1-s*a)*(1-t*b)-s*t*c*d := by
  classical
  have hιq : (q:PowerSeries S) * ι = 1 := by
    rw [hι, ← map_natCast (C : S →+* PowerSeries S), ← map_mul, hι0, map_one]
  set D := (1-s*a)*(1-t*b)-s*t*c*d with hD
  set p := s*(1-t*b+t*c) with hp
  set r := t*(1-s*a+s*d) with hr
  set Q := (1-z)*D - (z*ι)^(m+1)*(p+r) with hQ
  let h : (Fin m → Fin q) → PowerSeries S := fun v => PowerSeries.mk (fun n => ι0^n * ((Kop A B s0 t0)^[n] (fun _ => 1)) v)
  have hfix : ∀ v, h v = 1 + z * (ι * ∑ y, wgt A B s t (Fin.snoc v y) * h (shft v y)) := by
    intro v
    ext n
    rw [hz, hι, hs, ht]
    simp only [wgt_C]
    rcases n with _ | n
    · simp [h]
    · rw [map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, map_sum]
      simp only [PowerSeries.coeff_C_mul, h, PowerSeries.coeff_mk, PowerSeries.coeff_one]
      rw [Function.iterate_succ_apply', Kop, if_neg (by omega), zero_add, pow_succ', mul_assoc, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro y _; ring
  have hans := ansatz A B z ι s t D p r hιq
    (by rw [ths_tail, ths_tail, ← ha, ← hc, hD, hr, hp]; ring) (by rw [ths_tail, ths_tail, ← hb, ← hd, hD, hr, hp]; ring)
  have huniq := fix_unique (fun v y => wgt A B s t (Fin.snoc v y)) ι (fun v => Q * h v - (D + p * ths A (z*ι) v + r * ths B (z*ι) v)) (by
    intro v
    beta_reduce
    rw [hans v]
    nth_rewrite 1 [hfix v]
    rw [← hQ, ← hz]
    have e : ∑ y, wgt A B s t (Fin.snoc v y) * (Q * h (shft v y) - (D + p * ths A (z*ι) (shft v y) + r * ths B (z*ι) (shft v y))) = Q * (∑ y, wgt A B s t (Fin.snoc v y) * h (shft v y)) - ∑ y, wgt A B s t (Fin.snoc v y) * (D + p * ths A (z*ι) (shft v y) + r * ths B (z*ι) (shft v y)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro y _; ring
    rw [e]; ring)
  have hsum : Q * (ι^m * ∑ v, h v) = D + p * (ι^m * ∑ v, ths A (z*ι) v) + r * (ι^m * ∑ v, ths B (z*ι) v) := by
    have e : ∑ v, Q * h v = ∑ v, (D + p * ths A (z*ι) v + r * ths B (z*ι) v) :=
      Finset.sum_congr rfl (fun v _ => sub_eq_zero.1 (huniq v))
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at e
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow] at e
    have hq : (q:PowerSeries S)^m * ι^m = 1 := by rw [← mul_pow, hιq, one_pow]
    linear_combination ι^m * e + D * hq
  have hF : PowerSeries.mk (phi A B ι0 s0 t0) = ∑ n ∈ Finset.range m, z^n + z^m * (ι^m * ∑ v, h v) := by
    ext n
    rw [PowerSeries.coeff_mk, map_add, map_sum, hz]
    simp only [PowerSeries.coeff_X_pow]
    rw [PowerSeries.coeff_X_pow_mul']
    rcases Nat.lt_or_ge n m with hn | hn
    · rw [phi_lt A B ι0 s0 t0 hι0 n hn, if_neg (by omega), add_zero, Finset.sum_ite_eq, if_pos (Finset.mem_range.2 hn)]
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [phi_ge A B hAB, if_pos hn, Finset.sum_ite_eq, if_neg (by simp), zero_add, hι, ← map_pow, PowerSeries.coeff_C_mul, map_sum, Nat.add_sub_cancel_left]
      simp only [h, PowerSeries.coeff_mk]
  have hA := ths_sum A z ι hιq
  have hB := ths_sum B z ι hιq
  have hgeo : (1-z) * ∑ n ∈ Finset.range m, z^n = 1 - z^m := mul_neg_geom_sum z m
  have hmain : (1-z) * (Q * PowerSeries.mk (phi A B ι0 s0 t0)) = (1-z) * D := by
    rw [hF]
    linear_combination Q * hgeo + z^m*(1-z)*hsum + z^m * p * hA + z^m * r * hB + (1 - z^m) * hQ
  have hunit := PowerSeries.mk_one_mul_one_sub_eq_one S
  rw [← hz] at hunit
  linear_combination (PowerSeries.mk 1) * hmain - (Q * PowerSeries.mk (phi A B ι0 s0 t0) - D) * hunit

theorem exL (l : ℤ → ℂ) : ∃ L : LaurentPolynomial ℂ →ₗ[ℂ] ℂ, ∀ j, L (LaurentPolynomial.T j) = l j := by
  refine ⟨(Finsupp.linearCombination ℂ l).comp (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap, fun j => ?_⟩
  show (Finsupp.linearCombination ℂ l) (LaurentPolynomial.T j : LaurentPolynomial ℂ).coeff = _
  rw [show (LaurentPolynomial.T j : LaurentPolynomial ℂ).coeff = Finsupp.single j 1 from rfl, Finsupp.linearCombination_single, one_smul]

theorem ovp_map {q m : ℕ} {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') (U V : Fin (m+1) → Fin q) (ζ : R) :
    f (ovp U V ζ) = ovp U V (f ζ) := by
  classical
  unfold ovp
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro d _
  split_ifs <;> simp

noncomputable def Psi {q m : ℕ} (A B : Fin (m+1) → Fin q) (l : ℤ → ℂ) (n : ℕ) : ℂ :=
  (1/(q:ℂ))^n * ∑ T : Fin n → Fin q, l ((count A T : ℤ) - (count B T : ℤ))

theorem KerPS {q m : ℕ} (hq : 0 < q) (A B : Fin (m+1) → Fin q) (hAB : A ≠ B) (l : ℤ → ℂ) (ζ a b c d e E : PowerSeries ℂ)
    (hζ : ζ = PowerSeries.X * PowerSeries.C (1/(q:ℂ)))
    (ha : a = ovp A A ζ) (hb : b = ovp B B ζ) (hc : c = ovp A B ζ) (hd : d = ovp B A ζ) (he : e = a*b-c*d) (hE : E = ζ^(m+1)*(1+a+b-c-d)) :
    ((1-PowerSeries.X)*(-a-e)-E) * PowerSeries.mk (Psi A B (fun j => l (j+1))) + ((1-PowerSeries.X)*(1+a+b+2*e)+2*E) * PowerSeries.mk (Psi A B l)
      + ((1-PowerSeries.X)*(-b-e)-E) * PowerSeries.mk (Psi A B (fun j => l (j-1))) = (-a-e) * PowerSeries.C (l 1) + (1+a+b+2*e) * PowerSeries.C (l 0) + (-b-e) * PowerSeries.C (l (-1)) := by
  classical
  obtain ⟨L, hL⟩ := exL l
  let Lh : PowerSeries (LaurentPolynomial ℂ) → PowerSeries ℂ := fun G => PowerSeries.mk (fun n => L (PowerSeries.coeff n G))
  have hLadd : ∀ G H, Lh (G + H) = Lh G + Lh H := by
    intro G H; ext n; simp [Lh]
  let κ := PowerSeries.map (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ)
  have hLmul : ∀ g G, Lh (κ g * G) = g * Lh G := by
    intro g G
    ext n
    simp only [Lh, κ, PowerSeries.coeff_mk, PowerSeries.coeff_mul, map_sum, PowerSeries.coeff_map]
    apply Finset.sum_congr rfl
    intro x _
    rw [← LaurentPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul]
  have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hι0 : ((q:ℕ) : LaurentPolynomial ℂ) * LaurentPolynomial.C (1/(q:ℂ)) = 1 := by
    rw [← map_natCast (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ), ← map_mul, mul_one_div_cancel hq', map_one]
  set τ : PowerSeries (LaurentPolynomial ℂ) := PowerSeries.C (LaurentPolynomial.T 1) with hτ
  set τ' : PowerSeries (LaurentPolynomial ℂ) := PowerSeries.C (LaurentPolynomial.T (-1)) with hτ'
  have hττ : τ * τ' = 1 := by
    rw [hτ, hτ', ← map_mul, ← LaurentPolynomial.T_add]; simp
  have hκζ : κ ζ = PowerSeries.X * PowerSeries.C (LaurentPolynomial.C (1/(q:ℂ))) := by
    rw [hζ]; simp only [κ, map_mul, PowerSeries.map_X, PowerSeries.map_C]
  have hκX : κ PowerSeries.X = PowerSeries.X := by simp only [κ, PowerSeries.map_X]
  have G := GF A B hAB (LaurentPolynomial.C (1/(q:ℂ))) (LaurentPolynomial.T 1 - 1) (LaurentPolynomial.T (-1) - 1) hι0
    PowerSeries.X (PowerSeries.C (LaurentPolynomial.C (1/(q:ℂ)))) (τ - 1) (τ' - 1) (κ a) (κ b) (κ c) (κ d) rfl rfl (by rw [hτ]; simp) (by rw [hτ']; simp)
    (by rw [ha, ovp_map, hκζ]) (by rw [hb, ovp_map, hκζ]) (by rw [hc, ovp_map, hκζ]) (by rw [hd, ovp_map, hκζ])
  rw [← hκζ] at G
  set F := PowerSeries.mk (phi A B (LaurentPolynomial.C (1/(q:ℂ))) (LaurentPolynomial.T 1 - 1) (LaurentPolynomial.T (-1) - 1)) with hF
  have hκe : κ e = κ a * κ b - κ c * κ d := by rw [he]; simp only [map_sub, map_mul]
  have hκE : κ E = κ ζ^(m+1) * (1 + κ a + κ b - κ c - κ d) := by rw [hE]; simp only [map_sub, map_mul, map_add, map_one, map_pow]
  have G2 : κ ((1-PowerSeries.X)*(-a-e)-E) * (τ * F) + κ ((1-PowerSeries.X)*(1+a+b+2*e)+2*E) * F + κ ((1-PowerSeries.X)*(-b-e)-E) * (τ' * F)
      = κ (-a-e) * τ + κ (1+a+b+2*e) * 1 + κ (-b-e) * τ' := by
    simp only [map_sub, map_mul, map_add, map_one, map_neg, map_ofNat, hκX, hκe, hκE]
    linear_combination G - ((κ a * κ b - κ c * κ d) * (1 - PowerSeries.X) * F - (κ a * κ b - κ c * κ d) + κ ζ^(m+1) * F * (κ a + κ b - κ c - κ d)) * hττ
  have hphi : ∀ n, phi A B (LaurentPolynomial.C (1/(q:ℂ))) (LaurentPolynomial.T 1 - 1) (LaurentPolynomial.T (-1) - 1) n = ((1/(q:ℂ))^n) • ∑ T : Fin n → Fin q, (LaurentPolynomial.T ((count A T : ℤ) - (count B T : ℤ)) : LaurentPolynomial ℂ) := by
    intro n
    unfold phi
    rw [LaurentPolynomial.smul_eq_C_mul, map_pow]
    congr 1
    apply Finset.sum_congr rfl
    intro T _
    rw [add_sub_cancel, add_sub_cancel, LaurentPolynomial.T_pow, LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add]
    congr 1; ring
  have hs : ∀ i : ℤ, Lh (PowerSeries.C (LaurentPolynomial.T i) * F) = PowerSeries.mk (Psi A B (fun j => l (j+i))) := by
    intro i
    ext n
    simp only [Lh, hF, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul]
    rw [hphi, mul_smul_comm, map_smul, smul_eq_mul, Finset.mul_sum, map_sum, Psi]
    congr 1
    apply Finset.sum_congr rfl
    intro T _
    rw [← LaurentPolynomial.T_add, hL]
    congr 1; ring
  have hs0 : Lh F = PowerSeries.mk (Psi A B l) := by
    have := hs 0
    rw [LaurentPolynomial.T_zero, map_one, one_mul] at this
    rw [this]; simp
  have hC : ∀ i : ℤ, Lh (PowerSeries.C (LaurentPolynomial.T i)) = PowerSeries.C (l i) := by
    intro i
    ext n
    simp only [Lh, PowerSeries.coeff_mk, PowerSeries.coeff_C]
    split_ifs
    · exact hL i
    · simp
  have hC0 : Lh 1 = PowerSeries.C (l 0) := by
    have := hC 0
    rwa [LaurentPolynomial.T_zero, map_one] at this
  have G3 := congrArg Lh G2
  rw [hLadd, hLadd, hLadd, hLadd, hLmul, hLmul, hLmul, hLmul, hLmul, hLmul, hs0, hC0, hτ, hτ', hs, hs, hC, hC] at G3
  exact G3

def EvP (z : ℂ) (g : PowerSeries ℂ) (v : ℂ) : Prop :=
  Summable (fun n => ‖PowerSeries.coeff n g * z^n‖) ∧ ∑' n, PowerSeries.coeff n g * z^n = v

theorem EvP.add {z : ℂ} {g h : PowerSeries ℂ} {v w : ℂ} (hg : EvP z g v) (hh : EvP z h w) : EvP z (g+h) (v+w) := by
  constructor
  · refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) (hg.1.add hh.1)
    rw [map_add, add_mul]; exact norm_add_le _ _
  · rw [← hg.2, ← hh.2, ← hg.1.of_norm.tsum_add hh.1.of_norm]
    apply tsum_congr; intro n; rw [map_add, add_mul]

theorem EvP.mul {z : ℂ} {g h : PowerSeries ℂ} {v w : ℂ} (hg : EvP z g v) (hh : EvP z h w) : EvP z (g*h) (v*w) := by
  have e : ∀ n, PowerSeries.coeff n (g*h) * z^n = ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, (PowerSeries.coeff kl.1 g * z^kl.1) * (PowerSeries.coeff kl.2 h * z^kl.2) := by
    intro n
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x hx
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, pow_add]; ring
  constructor
  · simp_rw [e]
    exact summable_norm_sum_mul_antidiagonal_of_summable_norm (f := fun n => PowerSeries.coeff n g * z^n) (g := fun n => PowerSeries.coeff n h * z^n) hg.1 hh.1
  · simp_rw [e]
    rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (f := fun n => PowerSeries.coeff n g * z^n) (g := fun n => PowerSeries.coeff n h * z^n) hg.1 hh.1, hg.2, hh.2]

theorem EvP.C (z x : ℂ) : EvP z (PowerSeries.C x) x := by
  have h : ∀ n, n ≠ 0 → PowerSeries.coeff n (PowerSeries.C x) * z^n = 0 := by
    intro n hn; rw [PowerSeries.coeff_C, if_neg hn, zero_mul]
  constructor
  · apply summable_of_ne_finset_zero (s := {0})
    intro n hn; rw [h n (by simpa using hn), norm_zero]
  · rw [tsum_eq_single 0 h]; simp

theorem EvP.X (z : ℂ) : EvP z PowerSeries.X z := by
  have h : ∀ n, n ≠ 1 → PowerSeries.coeff n (PowerSeries.X : PowerSeries ℂ) * z^n = 0 := by
    intro n hn; rw [PowerSeries.coeff_X, if_neg hn, zero_mul]
  constructor
  · apply summable_of_ne_finset_zero (s := {1})
    intro n hn; rw [h n (by simpa using hn), norm_zero]
  · rw [tsum_eq_single 1 h]; simp

theorem EvP.one (z : ℂ) : EvP z 1 1 := by simpa using EvP.C z 1
theorem EvP.zero (z : ℂ) : EvP z 0 0 := by simpa using EvP.C z 0
theorem EvP.neg {z : ℂ} {g : PowerSeries ℂ} {v : ℂ} (hg : EvP z g v) : EvP z (-g) (-v) := by
  have := (EvP.C z (-1)).mul hg
  simpa using this
theorem EvP.sub {z : ℂ} {g h : PowerSeries ℂ} {v w : ℂ} (hg : EvP z g v) (hh : EvP z h w) : EvP z (g-h) (v-w) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact hg.add hh.neg
theorem EvP.two (z : ℂ) : EvP z 2 2 := by
  have := (EvP.one z).add (EvP.one z)
  norm_num at this; exact this
theorem EvP.pow {z : ℂ} {g : PowerSeries ℂ} {v : ℂ} (hg : EvP z g v) (n : ℕ) : EvP z (g^n) (v^n) := by
  induction n with
  | zero => simpa using EvP.one z
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hg
theorem EvP.ovp {q m : ℕ} {z : ℂ} {g : PowerSeries ℂ} {v : ℂ} (hg : EvP z g v) (U V : Fin (m+1) → Fin q) : EvP z (ovp U V g) (ovp U V v) := by
  classical
  unfold Prove2MeEkhadZeilbergerMostUnfairBet.Proof_leading_advantage.ovp
  have : ∀ s : Finset ℕ, EvP z (∑ d ∈ s, if ov U V d then g^d else 0) (∑ d ∈ s, if ov U V d then v^d else 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using EvP.zero z
    | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx]
      apply EvP.add _ ih
      split_ifs
      · exact hg.pow x
      · exact EvP.zero z
  exact this _

noncomputable def psi {q m : ℕ} (A B : Fin (m+1) → Fin q) (l : ℤ → ℂ) (z : ℂ) : ℂ := ∑' n, Psi A B l n * z^n

theorem Psi_bound {q m : ℕ} (hq : 0 < q) (A B : Fin (m+1) → Fin q) (l : ℤ → ℂ) (hl : ∀ j, ‖l j‖ ≤ 1) (n : ℕ) : ‖Psi A B l n‖ ≤ 1 := by
  unfold Psi
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  rw [norm_mul, norm_pow, norm_div, norm_one, Complex.norm_natCast]
  calc _ ≤ (1/(q:ℝ))^n * ∑ T : Fin n → Fin q, (1:ℝ) := by
        gcongr
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => hl _))
    _ = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_one]
      rw [← mul_pow, one_div_mul_cancel hq'.ne', one_pow]

theorem Psi_summ {q m : ℕ} (hq : 0 < q) (A B : Fin (m+1) → Fin q) (l : ℤ → ℂ) (hl : ∀ j, ‖l j‖ ≤ 1) (z : ℂ) (hz : ‖z‖ < 1) :
    Summable (fun n => ‖Psi A B l n * z^n‖) := by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) (summable_geometric_of_lt_one (norm_nonneg z) hz)
  rw [norm_mul, norm_pow]
  have := Psi_bound hq A B l hl n
  have h2 : 0 ≤ ‖z‖^n := by positivity
  nlinarith

theorem psi_lin {q m : ℕ} (hq : 0 < q) (A B : Fin (m+1) → Fin q) (l l1 l2 : ℤ → ℂ) (hl1 : ∀ j, ‖l1 j‖ ≤ 1) (hl2 : ∀ j, ‖l2 j‖ ≤ 1) (x y : ℂ)
    (h : ∀ j, l j = x * l1 j + y * l2 j) (z : ℂ) (hz : ‖z‖ < 1) : psi A B l z = x * psi A B l1 z + y * psi A B l2 z := by
  unfold psi
  rw [← tsum_mul_left, ← tsum_mul_left, ← ((Psi_summ hq A B l1 hl1 z hz).of_norm.mul_left x).tsum_add ((Psi_summ hq A B l2 hl2 z hz).of_norm.mul_left y)]
  apply tsum_congr
  intro n
  unfold Psi
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem KerEv {q m : ℕ} (hq : 0 < q) (A B : Fin (m+1) → Fin q) (hAB : A ≠ B) (l : ℤ → ℂ) (hl : ∀ j, ‖l j‖ ≤ 1) (z : ℂ) (hz : ‖z‖ < 1) (ζ a b c d e E : ℂ)
    (hζ : ζ = z * (1/(q:ℂ)))
    (ha : a = ovp A A ζ) (hb : b = ovp B B ζ) (hc : c = ovp A B ζ) (hd : d = ovp B A ζ) (he : e = a*b-c*d) (hE : E = ζ^(m+1)*(1+a+b-c-d)) :
    ((1-z)*(-a-e)-E) * psi A B (fun j => l (j+1)) z + ((1-z)*(1+a+b+2*e)+2*E) * psi A B l z
      + ((1-z)*(-b-e)-E) * psi A B (fun j => l (j-1)) z = (-a-e) * l 1 + (1+a+b+2*e) * l 0 + (-b-e) * l (-1) := by
  have K := KerPS hq A B hAB l _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl
  have eζ : EvP z (PowerSeries.X * PowerSeries.C (1/(q:ℂ))) ζ := by rw [hζ]; exact (EvP.X z).mul (EvP.C z _)
  have ea := eζ.ovp A A
  have eb := eζ.ovp B B
  have ec := eζ.ovp A B
  have ed := eζ.ovp B A
  rw [← ha] at ea; rw [← hb] at eb; rw [← hc] at ec; rw [← hd] at ed
  have ee := (ea.mul eb).sub (ec.mul ed)
  rw [← he] at ee
  have eE := (eζ.pow (m+1)).mul ((((((EvP.one z).add ea).add eb).sub ec).sub ed))
  rw [← hE] at eE
  have e1 := (EvP.one z).sub (EvP.X z)
  have ep : ∀ l' : ℤ → ℂ, (∀ j, ‖l' j‖ ≤ 1) → EvP z (PowerSeries.mk (Psi A B l')) (psi A B l' z) := by
    intro l' hl'
    refine ⟨?_, ?_⟩
    · simpa only [PowerSeries.coeff_mk] using Psi_summ hq A B l' hl' z hz
    · simp only [PowerSeries.coeff_mk]; rfl
  have ed1 := (ea.neg).sub ee
  have ed0 := (((EvP.one z).add ea).add eb).add ((EvP.two z).mul ee)
  have edm := (eb.neg).sub ee
  have L1 := ((((e1.mul ed1).sub eE).mul (ep (fun j => l (j+1)) (fun j => hl _))).add (((e1.mul ed0).add ((EvP.two z).mul eE)).mul (ep l hl))).add (((e1.mul edm).sub eE).mul (ep (fun j => l (j-1)) (fun j => hl _)))
  have R1 := ((ed1.mul (EvP.C z (l 1))).add (ed0.mul (EvP.C z (l 0)))).add (edm.mul (EvP.C z (l (-1))))
  rw [K] at L1
  exact L1.2.symm.trans R1.2

theorem Dval {q m : ℕ} (hq : 0 < q) (A B : Fin (m+1) → Fin q) (hAB : A ≠ B) (z : ℂ) (hz : ‖z‖ < 1) (ζ a b c d e E : ℂ)
    (hζ : ζ = z * (1/(q:ℂ)))
    (ha : a = ovp A A ζ) (hb : b = ovp B B ζ) (hc : c = ovp A B ζ) (hd : d = ovp B A ζ) (he : e = a*b-c*d) (hE : E = ζ^(m+1)*(1+a+b-c-d))
    (M u v : ℂ) (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) (h1 : (1-z)*(-a-e)-E = -M*v) (h2 : (1-z)*(-b-e)-E = -M*u) (h3 : (1-z)*(1+a+b+2*e)+2*E = M*(1+u*v)) :
    psi A B (fun j => if 0 < j then 1 else if j < 0 then -1 else 0) z * (M^2*(1-u*v)) = E * (b-a) := by
  classical
  have K := fun l hl => KerEv hq A B hAB l hl z hz ζ a b c d e E hζ ha hb hc hd he hE
  rw [h1, h2, h3] at K
  let P : ℂ → ℤ → ℂ := fun u j => if 0 < j then u^j.toNat else 0
  let N : ℂ → ℤ → ℂ := fun u j => if j < 0 then u^(-j).toNat else 0
  let δ : ℤ → ℤ → ℂ := fun i j => if j = i then 1 else 0
  have bP : ∀ u : ℂ, ‖u‖ ≤ 1 → ∀ j, ‖P u j‖ ≤ 1 := by
    intro u hu j; simp only [P]; split_ifs
    · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hu
    · simp
  have bN : ∀ u : ℂ, ‖u‖ ≤ 1 → ∀ j, ‖N u j‖ ≤ 1 := by
    intro u hu j; simp only [N]; split_ifs
    · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hu
    · simp
  have bδ : ∀ i j, ‖δ i j‖ ≤ 1 := by
    intro i j; simp only [δ]; split_ifs <;> simp
  -- shifts
  have P1 : ∀ u : ℂ, ∀ j, P u (j+1) = u * P u j + u * δ 0 j := by
    intro u j; simp only [P, δ]
    rcases lt_trichotomy j 0 with h | h | h
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
    · subst h; simp
    · rw [if_pos (by omega), if_pos h, if_neg (by omega), show (j+1).toNat = j.toNat+1 by omega]; ring
  have P2 : ∀ u : ℂ, ∀ j, P u j = u * P u (j-1) + u * δ 1 j := by
    intro u j
    have := P1 u (j-1)
    rw [sub_add_cancel] at this
    rw [this]; simp only [δ]; congr 2; simp [sub_eq_zero]
  have N1 : ∀ u : ℂ, ∀ j, N u (j-1) = u * N u j + u * δ 0 j := by
    intro u j; simp only [N, δ]
    rcases lt_trichotomy j 0 with h | h | h
    · rw [if_pos (by omega), if_pos h, if_neg (by omega), show (-(j-1)).toNat = (-j).toNat+1 by omega]; ring
    · subst h; simp
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
  have N2 : ∀ u : ℂ, ∀ j, N u j = u * N u (j+1) + u * δ (-1) j := by
    intro u j
    have := N1 u (j+1)
    rw [add_sub_cancel_right] at this
    rw [this]; simp only [δ]; congr 2; simp [eq_neg_iff_add_eq_zero]
  have eP : ∀ w : ℂ, ‖w‖ ≤ 1 → w * (-M*v) * (w * psi A B (P w) z + w * psi A B (δ 0) z) + w * (M*(1+u*v)) * psi A B (P w) z + (-M*u) * (psi A B (P w) z - w * psi A B (δ 1) z) = w * ((-a-e)*w) := by
    intro w hw
    have k := K (P w) (bP w hw)
    have s1 := psi_lin hq A B (fun j => P w (j+1)) (P w) (δ 0) (bP w hw) (bδ 0) w w (P1 w) z hz
    have s2 := psi_lin hq A B (P w) (fun j => P w (j-1)) (δ 1) (fun j => bP w hw _) (bδ 1) w w (P2 w) z hz
    have v1 : P w 1 = w := by simp [P]
    have v0 : P w 0 = 0 := by simp [P]
    have vm : P w (-1) = 0 := by simp [P]
    rw [s1, v1, v0, vm] at k
    linear_combination w * k + (-M*u) * s2
  have eN : ∀ w : ℂ, ‖w‖ ≤ 1 → w * (-M*u) * (w * psi A B (N w) z + w * psi A B (δ 0) z) + w * (M*(1+u*v)) * psi A B (N w) z + (-M*v) * (psi A B (N w) z - w * psi A B (δ (-1)) z) = w * ((-b-e)*w) := by
    intro w hw
    have k := K (N w) (bN w hw)
    have s1 := psi_lin hq A B (fun j => N w (j-1)) (N w) (δ 0) (bN w hw) (bδ 0) w w (N1 w) z hz
    have s2 := psi_lin hq A B (N w) (fun j => N w (j+1)) (δ (-1)) (fun j => bN w hw _) (bδ (-1)) w w (N2 w) z hz
    have v1 : N w 1 = 0 := by simp [N]
    have v0 : N w 0 = 0 := by simp [N]
    have vm : N w (-1) = w := by simp [N]
    rw [s1, v1, v0, vm] at k
    linear_combination w * k + (-M*v) * s2
  have k0 := K (δ 0) (bδ 0)
  have d1 : (fun j => δ 0 (j+1)) = δ (-1) := by funext j; simp only [δ]; congr 1; simp [eq_neg_iff_add_eq_zero]
  have d2 : (fun j => δ 0 (j-1)) = δ 1 := by funext j; simp only [δ]; congr 1; simp [sub_eq_zero]
  rw [d1, d2] at k0
  have v1 : δ 0 1 = 0 := by simp [δ]
  have v0 : δ 0 0 = 1 := by simp [δ]
  have vm : δ 0 (-1) = 0 := by simp [δ]
  rw [v1, v0, vm] at k0
  have hD := psi_lin hq A B (fun j => if 0 < j then 1 else if j < 0 then -1 else 0) (P 1) (N 1) (bP 1 (by simp)) (bN 1 (by simp)) 1 (-1) (by
    intro j; simp only [P, N, one_pow]
    rcases lt_trichotomy j 0 with h | h | h
    · have h1 : ¬ 0 < j := by omega
      simp only [if_neg h1, if_pos h]; ring
    · simp [h]
    · have h1 : ¬ j < 0 := by omega
      simp only [if_neg h1, if_pos h]; ring) z hz
  rw [hD]
  have p1 := eP 1 (by simp)
  have n1 := eN 1 (by simp)
  have pu := eP u hu.le
  have nv := eN v hv.le
  generalize psi A B (P 1) z = p at *
  generalize psi A B (N 1) z = n at *
  generalize psi A B (δ 0) z = f0 at *
  generalize psi A B (δ 1) z = f1 at *
  generalize psi A B (δ (-1)) z = fm at *
  have K1 : (-M*u) * f1 = (-M*v) * u * f0 - (-a-e)*u := by
    by_cases h : u = 0
    · subst h; ring
    · apply mul_left_cancel₀ h
      linear_combination -pu
  have K2 : (-M*v) * fm = (-M*u) * v * f0 - (-b-e)*v := by
    by_cases h : v = 0
    · subst h; ring
    · apply mul_left_cancel₀ h
      linear_combination -nv
  have hZ : (1-z) ≠ 0 := by
    intro h
    have : z = 1 := by linear_combination -h
    rw [this] at hz; simp at hz
  have hZ2 : 1 - z = M*(1-u)*(1-v) := by linear_combination h1 + h2 + h3
  have F0 : f0 * (M*(1-u*v)) = (1+a+b+2*e) + (-a-e)*u + (-b-e)*v := by
    linear_combination k0 - K1 - K2
  have D1 : (1-z) * (p - n) = (-a-e)*(1-u) - (-b-e)*(1-v) - f0*(M*(u-v)) := by
    linear_combination p1 - n1 + K1 - K2 + (p-n)*hZ2
  apply mul_left_cancel₀ (pow_ne_zero 2 hZ)
  have r1 : (1-z)*(-a-e) = E - M*v := by linear_combination h1
  have r2 : (1-z)*(-b-e) = E - M*u := by linear_combination h2
  have r3 : (1-z)*(1+a+b+2*e) = M*(1+u*v) - 2*E := by linear_combination h3
  have S1 : (1-z)^2*((p-n)*(M^2*(1-u*v))) = M * (M*(1-u*v)*((E-M*v)*(1-u)-(E-M*u)*(1-v)) - (M*(1+u*v)-2*E+(E-M*v)*u+(E-M*u)*v)*(M*(u-v))) := by
    linear_combination (1-z)*(M^2*(1-u*v))*D1 - M*(1-z)*(M*(u-v))*F0 + M*(M*(1-u*v)*(1-u) - M*(u-v)*u)*r1 - M*(M*(1-u*v)*(1-v) + M*(u-v)*v)*r2 - M*M*(u-v)*r3
  have S2 : (1-z)*(b-a) = M*(u-v) := by linear_combination r1 - r2
  linear_combination S1 - (1-z)*E*S2 - M*(u-v)*E*hZ2

theorem NV {q m : ℕ} (hq : 0 < q) (A B : Fin (m+1) → Fin q) (hAB : A ≠ B) (z : ℂ) (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1)
    (hcase : ‖z‖ < 1 ∨ ∃ c : Fin q, (fun _ => c) ≠ A ∧ (fun _ => c) ≠ B) (ζ a b c d e E : ℂ)
    (hζ : ζ = z * (1/(q:ℂ)))
    (ha : a = ovp A A ζ) (hb : b = ovp B B ζ) (hc : c = ovp A B ζ) (hd : d = ovp B A ζ) (he : e = a*b-c*d) (hE : E = ζ^(m+1)*(1+a+b-c-d))
    (u : ℂ) (hu : ‖u‖ = 1) :
    ((1-z)*(-a-e)-E)*u^2 + ((1-z)*(1+a+b+2*e)+2*E)*u + ((1-z)*(-b-e)-E) ≠ 0 := by
  intro h0
  have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hu0 : u ≠ 0 := by intro h; rw [h] at hu; simp at hu
  by_cases hu1 : u = 1
  · subst hu1
    apply hz1
    linear_combination -h0
  have hs : u - 1 ≠ 0 := sub_ne_zero.2 hu1
  have ht : u⁻¹ - 1 ≠ 0 := by
    intro h; apply hu1
    have : u⁻¹ = 1 := by linear_combination h
    simpa using this
  have hui : u * u⁻¹ = 1 := mul_inv_cancel₀ hu0
  set s := u - 1 with hsd
  set t := u⁻¹ - 1 with htd
  have main : ∀ H p r : ℂ, p = s * (H + p * a + r * c) → r = t * (H + p * d + r * b) → (1-z)*H - ζ^(m+1)*(p+r) = 0 → (p ≠ 0 ∨ r ≠ 0) → False := by
    intro H p r hp hr h3 hne
    have hι : (q:ℂ) * (1/(q:ℂ)) = 1 := mul_one_div_cancel hq'
    have hans := ansatz A B z (1/(q:ℂ)) s t H p r hι (by rw [ths_tail, ths_tail, ← hζ, ← ha, ← hc]; exact hp) (by rw [ths_tail, ths_tail, ← hζ, ← hb, ← hd]; exact hr)
    rw [← hζ, h3] at hans
    have mp := max_principle hq A B hAB u hu z hz (fun v => H + p * ths A ζ v + r * ths B ζ v) (by
      by_contra hall
      push Not at hall
      have h1 := hall (Fin.tail A)
      have h2 := hall (Fin.tail B)
      rw [ths_tail, ths_tail, ← ha, ← hc] at h1
      rw [ths_tail, ths_tail, ← hb, ← hd] at h2
      rw [h1, mul_zero] at hp
      rw [h2, mul_zero] at hr
      rcases hne with h | h
      · exact h hp
      · exact h hr) (by
      intro v
      have := hans v
      rw [zero_add] at this
      exact this)
    rcases hcase with h | ⟨x, hx1, hx2⟩
    · linarith [mp.1]
    · exact hz1 (mp.2 x hx1 hx2)
  have hQ : (1-z)*((1-s*a)*(1-t*b)-s*t*c*d) - ζ^(m+1)*(s*(1-t*b+t*c) + t*(1-s*a+s*d)) = 0 := by
    apply mul_left_cancel₀ hu0
    rw [mul_zero, ← h0, hE, he, hsd, htd]
    linear_combination ((1-z)*(-b + (u-1)*(a*b-c*d)*(-1) + 0) * 0 + ((1-z)*(-b - u*(a*b-c*d) + 2*(a*b-c*d) - (a*b-c*d)) - 0) * 0) * hui + ((1-z)*(-b*1 + (a*b-c*d)*(u-1)) - ζ^(m+1)*(1 + (u-1)*(c+d-a-b))) * hui
  by_cases hpr : s*(1-t*b+t*c) ≠ 0 ∨ t*(1-s*a+s*d) ≠ 0
  · exact main ((1-s*a)*(1-t*b)-s*t*c*d) (s*(1-t*b+t*c)) (t*(1-s*a+s*d)) (by ring) (by ring) hQ hpr
  · push Not at hpr
    have e1 : 1-t*b+t*c = 0 := (mul_eq_zero.1 hpr.1).resolve_left hs
    have e2 : 1-s*a+s*d = 0 := (mul_eq_zero.1 hpr.2).resolve_left ht
    by_cases hx : ζ^(m+1)+(1-z)*c ≠ 0 ∨ -(ζ^(m+1)+(1-z)*d) ≠ 0
    · refine main (-d*(ζ^(m+1)+(1-z)*c) - c*(-(ζ^(m+1)+(1-z)*d))) (ζ^(m+1)+(1-z)*c) (-(ζ^(m+1)+(1-z)*d)) ?_ ?_ (by ring) hx
      · linear_combination (ζ^(m+1)+(1-z)*c) * e2
      · linear_combination (-(ζ^(m+1)+(1-z)*d)) * e1
    · push Not at hx
      refine main (-d) 1 0 ?_ ?_ ?_ (Or.inl one_ne_zero)
      · linear_combination e2
      · ring
      · linear_combination hx.2

theorem quad_dis (al be ga : ℂ) (hne : ∀ u : ℂ, ‖u‖ = 1 → al*u^2+be*u+ga ≠ 0) (M u v c x y : ℂ) (hv : ‖v‖ ≤ 1)
    (h1 : al = -M*v) (h2 : ga = -M*u) (h3 : be = M*(1+u*v)) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (g1 : al = c) (g2 : be = -c*(x+y)) (g3 : ga = c*(x*y)) : False := by
  by_cases hv0 : v = 0
  · have : c = 0 := by rw [← g1, h1, hv0]; ring
    apply hne 1 (by simp)
    rw [g1, g2, g3, this]; ring
  have hv1 : ‖v‖ ≠ 1 := by
    intro h
    apply hne v⁻¹ (by rw [norm_inv, h, inv_one])
    rw [h1, h2, h3]; field_simp; ring
  have hvlt := lt_of_le_of_ne hv hv1
  have hvi : 1 < ‖v⁻¹‖ := by rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.2 hv0)).2 hvlt
  have hr : c * ((v⁻¹ - x) * (v⁻¹ - y)) = 0 := by
    have : al*v⁻¹^2+be*v⁻¹+ga = 0 := by rw [h1, h2, h3]; field_simp; ring
    rw [g1, g2, g3] at this
    linear_combination this
  rcases mul_eq_zero.1 hr with h | h
  · apply hne 1 (by simp)
    rw [g1, g2, g3, h]; ring
  · rcases mul_eq_zero.1 h with h | h
    · rw [sub_eq_zero.1 h] at hvi; linarith
    · rw [sub_eq_zero.1 h] at hvi; linarith

def QS1 (al be ga : ℂ) : Prop := ∃ M u v : ℂ, ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ al = -M*v ∧ ga = -M*u ∧ be = M*(1+u*v)
def QS2 (al be ga : ℂ) : Prop := ∃ c x y : ℂ, ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ al = c ∧ be = -c*(x+y) ∧ ga = c*(x*y)

theorem quad_cover (al be ga : ℂ) : QS1 al be ga ∨ QS2 al be ga ∨ QS2 ga be al := by
  by_cases hal : al = 0
  · by_cases hbe : be = 0
    · right; right
      exact ⟨ga, 0, 0, by simp, by simp, rfl, by rw [hbe]; ring, by rw [hal]; ring⟩
    · by_cases hu : ‖-ga/be‖ ≤ 1
      · left
        exact ⟨be, -ga/be, 0, hu, by simp, by rw [hal]; ring, by field_simp, by ring⟩
      · right; right
        push Not at hu
        have hga : ga ≠ 0 := by rintro rfl; simp at hu; linarith
        refine ⟨ga, -be/ga, 0, ?_, by simp, rfl, by field_simp; ring, by rw [hal]; ring⟩
        rw [norm_div, norm_neg] at hu ⊢
        have h1 : 0 < ‖be‖ := norm_pos_iff.2 hbe
        have h2 : 0 < ‖ga‖ := norm_pos_iff.2 hga
        rw [lt_div_iff₀ h1] at hu
        rw [div_le_one h2]; linarith
  · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (be^2-4*al*ga) (by norm_num : 0 < 2)
    obtain ⟨x, hx⟩ : ∃ x, x = (-be+s)/(2*al) := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, y = (-be-s)/(2*al) := ⟨_, rfl⟩
    have e1 : be = -al*(x+y) := by rw [hx, hy]; field_simp; ring
    have e2 : ga = al*(x*y) := by
      rw [hx, hy]; field_simp; linear_combination hs
    have mk : ∀ x y : ℂ, ‖x‖ ≤ 1 → 1 < ‖y‖ → be = -al*(x+y) → ga = al*(x*y) → QS1 al be ga := by
      intro x y hx hy e1 e2
      have hy0 : y ≠ 0 := by rintro rfl; simp at hy; linarith
      refine ⟨-al*y, x, y⁻¹, hx, ?_, ?_, ?_, ?_⟩
      · rw [norm_inv]; exact inv_le_one_of_one_le₀ hy.le
      · field_simp
      · rw [e2]; ring
      · rw [e1]; field_simp; ring
    by_cases h1 : ‖x‖ ≤ 1
    · by_cases h2 : ‖y‖ ≤ 1
      · right; left; exact ⟨al, x, y, h1, h2, rfl, e1, e2⟩
      · left; exact mk x y h1 (not_le.1 h2) e1 e2
    · by_cases h2 : ‖y‖ ≤ 1
      · left; exact mk y x h2 (not_le.1 h1) (by rw [e1]; ring) (by rw [e2]; ring)
      · right; right
        push Not at h1 h2
        have hx0 : x ≠ 0 := by rintro rfl; simp at h1; linarith
        have hy0 : y ≠ 0 := by rintro rfl; simp at h2; linarith
        refine ⟨ga, x⁻¹, y⁻¹, ?_, ?_, rfl, ?_, ?_⟩
        · rw [norm_inv]; exact inv_le_one_of_one_le₀ h1.le
        · rw [norm_inv]; exact inv_le_one_of_one_le₀ h2.le
        · rw [e1, e2]; field_simp; ring
        · rw [e2]; field_simp

theorem QS_closed (al be ga : ℝ → ℂ) (ha : Continuous al) (hb : Continuous be) (hg : Continuous ga) :
    IsClosed {x | x ∈ Set.Icc (0:ℝ) 1 ∧ QS1 (al x) (be x) (ga x)} ∧ IsClosed {x | x ∈ Set.Icc (0:ℝ) 1 ∧ QS2 (al x) (be x) (ga x)} := by
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn ((ha.norm.add (hb.norm.add hg.norm)).continuousOn)
  have hR' : ∀ x ∈ Set.Icc (0:ℝ) 1, ‖al x‖ ≤ R ∧ ‖be x‖ + ‖ga x‖ ≤ R := by
    intro x hx
    have := hR x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by simp only [Pi.add_apply]; positivity)] at this
    simp only [Pi.add_apply] at this
    constructor <;> linarith [norm_nonneg (al x), norm_nonneg (be x), norm_nonneg (ga x)]
  have cpt : IsCompact (Set.Icc (0:ℝ) 1 ×ˢ (Metric.closedBall (0:ℂ) R ×ˢ (Metric.closedBall (0:ℂ) 1 ×ˢ Metric.closedBall (0:ℂ) 1))) :=
    isCompact_Icc.prod ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
  constructor
  · have hcl : IsClosed {p : ℝ × (ℂ × (ℂ × ℂ)) | al p.1 = -p.2.1*p.2.2.2 ∧ ga p.1 = -p.2.1*p.2.2.1 ∧ be p.1 = p.2.1*(1+p.2.2.1*p.2.2.2)} := by
      refine (isClosed_eq (by fun_prop) (by fun_prop)).inter ((isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop)))
    have := ((cpt.inter_right hcl).image continuous_fst).isClosed
    convert this using 1
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_image, Set.mem_inter_iff, Set.mem_prod, Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨hx, M, u, v, hu, hv, h1, h2, h3⟩
      refine ⟨(x, (M, (u, v))), ⟨⟨hx, ?_, hu, hv⟩, h1, h2, h3⟩, rfl⟩
      show ‖M‖ ≤ R
      have e : M = be x + ga x * v := by rw [h2, h3]; ring
      calc ‖M‖ = ‖be x + ga x * v‖ := by rw [← e]
        _ ≤ ‖be x‖ + ‖ga x‖ * ‖v‖ := by rw [← norm_mul]; exact norm_add_le _ _
        _ ≤ ‖be x‖ + ‖ga x‖ * 1 := by gcongr
        _ ≤ R := by rw [mul_one]; exact (hR' x hx).2
    · rintro ⟨⟨x', M, u, v⟩, ⟨⟨hx, _, hu, hv⟩, h1, h2, h3⟩, rfl⟩
      exact ⟨hx, M, u, v, hu, hv, h1, h2, h3⟩
  · have hcl : IsClosed {p : ℝ × (ℂ × (ℂ × ℂ)) | al p.1 = p.2.1 ∧ be p.1 = -p.2.1*(p.2.2.1+p.2.2.2) ∧ ga p.1 = p.2.1*(p.2.2.1*p.2.2.2)} := by
      refine (isClosed_eq (by fun_prop) (by fun_prop)).inter ((isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop)))
    have := ((cpt.inter_right hcl).image continuous_fst).isClosed
    convert this using 1
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_image, Set.mem_inter_iff, Set.mem_prod, Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨hx, M, u, v, hu, hv, h1, h2, h3⟩
      refine ⟨(x, (M, (u, v))), ⟨⟨hx, ?_, hu, hv⟩, h1, h2, h3⟩, rfl⟩
      show ‖M‖ ≤ R
      rw [← h1]; exact (hR' x hx).1
    · rintro ⟨⟨x', M, u, v⟩, ⟨⟨hx, _, hu, hv⟩, h1, h2, h3⟩, rfl⟩
      exact ⟨hx, M, u, v, hu, hv, h1, h2, h3⟩

theorem HOM (al be ga : ℝ → ℂ) (ha : Continuous al) (hb : Continuous be) (hg : Continuous ga)
    (hne : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ u : ℂ, ‖u‖ = 1 → al x*u^2+be x*u+ga x ≠ 0) (a0 : al 0 = 0) (b0 : be 0 = 1) (g0 : ga 0 = 0) :
    ∃ M u v : ℂ, ‖u‖ < 1 ∧ ‖v‖ < 1 ∧ M ≠ 0 ∧ al 1 = -M*v ∧ ga 1 = -M*u ∧ be 1 = M*(1+u*v) := by
  have hne' : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ u : ℂ, ‖u‖ = 1 → ga x*u^2+be x*u+al x ≠ 0 := by
    intro x hx u hu h
    have hu0 : u ≠ 0 := by rintro rfl; simp at hu
    apply hne x hx u⁻¹ (by rw [norm_inv, hu, inv_one])
    field_simp
    linear_combination h
  have c1 := (QS_closed al be ga ha hb hg).1
  have c2 := (QS_closed al be ga ha hb hg).2.union (QS_closed ga be al hg hb ha).2
  have hS : QS1 (al 1) (be 1) (ga 1) := by
    by_contra hcon
    have pc := isPreconnected_closed_iff.1 (isPreconnected_Icc (a := (0:ℝ)) (b := 1)) _ _ c1 c2 (by
      intro x hx
      rcases quad_cover (al x) (be x) (ga x) with h | h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr (Or.inl ⟨hx, h⟩)
      · exact Or.inr (Or.inr ⟨hx, h⟩)) ⟨0, by simp, by simp, 1, 0, 0, by simp, by simp, by simp [a0], by simp [g0], by simp [b0]⟩ (by
      refine ⟨1, by simp, ?_⟩
      rcases quad_cover (al 1) (be 1) (ga 1) with h | h | h
      · exact absurd h hcon
      · exact Or.inl ⟨by simp, h⟩
      · exact Or.inr ⟨by simp, h⟩)
    obtain ⟨x, hx, ⟨_, M, u, v, hu, hv, h1, h2, h3⟩, h | h⟩ := pc
    · obtain ⟨_, c, x', y, hx', hy, g1, g2, g3⟩ := h
      exact quad_dis _ _ _ (hne x hx) M u v c x' y hv h1 h2 h3 hx' hy g1 g2 g3
    · obtain ⟨_, c, x', y, hx', hy, g1, g2, g3⟩ := h
      exact quad_dis _ _ _ (hne' x hx) M v u c x' y hu h2 h1 (by rw [h3]; ring) hx' hy g1 g2 g3
  obtain ⟨M, u, v, hu, hv, h1, h2, h3⟩ := hS
  have m1 : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := by simp
  refine ⟨M, u, v, lt_of_le_of_ne hu ?_, lt_of_le_of_ne hv ?_, ?_, h1, h2, h3⟩
  · intro h
    apply hne 1 m1 u h
    rw [h1, h2, h3]; ring
  · intro h
    apply hne' 1 m1 v h
    rw [h1, h2, h3]; ring
  · rintro rfl
    apply hne 1 m1 1 (by simp)
    rw [h1, h2, h3]; ring

noncomputable def pp (z : ℂ) : ℂ := (1-z)^(1/2:ℂ)

theorem pp_sq (z : ℂ) : pp z ^ 2 = 1 - z := by
  unfold pp
  have := Complex.cpow_nat_inv_pow (1-z) (n := 2) (by norm_num)
  rw [show (1/2:ℂ) = ((2:ℕ):ℂ)⁻¹ by norm_num]; exact this

theorem re_pos_of (z : ℂ) (hz : ‖z‖ ≤ 1) (h1 : z ≠ 1) : 0 < (1-z).re := by
  have h := Complex.re_le_norm z
  rcases lt_or_eq_of_le (h.trans hz) with h2 | h2
  · simp; exact h2
  · exfalso; apply h1
    have h3 : z.re^2 + z.im^2 ≤ 1 := by
      have := Complex.sq_norm z
      rw [Complex.normSq_apply] at this
      nlinarith [norm_nonneg z]
    have : z.im = 0 := by rw [h2] at h3; nlinarith
    apply Complex.ext <;> simp [h2, this]

theorem pp_ne (z : ℂ) (h1 : z ≠ 1) : pp z ≠ 0 := by
  intro h
  have := pp_sq z
  rw [h] at this
  apply h1; linear_combination this

theorem pp_deriv (z : ℂ) (hz : ‖z‖ < 1) : HasDerivAt pp (-1/(2*pp z)) z := by
  have h1 : z ≠ 1 := by rintro rfl; simp at hz
  have h := re_pos_of z hz.le h1
  have h2 : HasDerivAt (fun w : ℂ => (1-w)^(1/2:ℂ)) ((1/2) * (1-z)^((1/2:ℂ)-1) * (-1)) z :=
      ((hasDerivAt_id z).const_sub 1).cpow_const (Or.inl h)
  have h1w : 1 - z ≠ 0 := sub_ne_zero.2 h1.symm
  refine HasDerivAt.congr_deriv (f := pp) h2 ?_
  rw [Complex.cpow_sub _ _ h1w, Complex.cpow_one]
  have e : (1-z)^(1/2:ℂ) = pp z := rfl
  have hp := pp_ne z h1
  rw [e, ← pp_sq z]
  field_simp

theorem pp_cont (z : ℂ) (hz : ‖z‖ ≤ 1) : ContinuousAt pp z := by
  have h : 0 ≤ (1-z).re := by
    have h := Complex.re_le_norm z
    simp; linarith
  have h2 : ContinuousAt (fun w : ℂ => w^(1/2:ℂ)) (1-z) := by
    apply Complex.continuousAt_cpow_const_of_re_pos (Or.inl h)
    norm_num
  exact ContinuousAt.comp (f := fun w : ℂ => 1 - w) (g := fun w : ℂ => w^(1/2:ℂ)) h2 (by fun_prop)

theorem pp_norm4 (z : ℂ) : ‖pp z‖^4 = ‖1-z‖^2 := by
  rw [← pp_sq z, norm_pow]; ring

def Cl (f : ℂ → ℂ) : Prop := (∀ z ∈ Metric.ball (0:ℂ) 1, DifferentiableAt ℂ f z) ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ Metric.ball (0:ℂ) 1, ‖f z‖ ≤ K ∧ ‖pp z * deriv f z‖ ≤ K

def An (f : ℂ → ℂ) : Prop := ∀ z ∈ Metric.closedBall (0:ℂ) 1, AnalyticAt ℂ f z

theorem An.cont {f : ℂ → ℂ} (h : An f) : ContinuousOn f (Metric.closedBall 0 1) := fun z hz => (h z hz).continuousAt.continuousWithinAt

theorem Cl_pp : Cl pp := by
  refine ⟨fun z hz => (pp_deriv z (by simpa using hz)).differentiableAt, ?_⟩
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn (f := pp) (fun z hz => (pp_cont z (by simpa using hz)).continuousWithinAt)
  refine ⟨max K 1, by positivity, fun z hz => ⟨(hK z (Metric.ball_subset_closedBall hz)).trans (le_max_left _ _), ?_⟩⟩
  have hz' : ‖z‖ < 1 := by simpa using hz
  have h1 : z ≠ 1 := by rintro rfl; simp at hz'
  have hp := pp_ne z h1
  rw [(pp_deriv z hz').deriv]
  have : pp z * (-1/(2*pp z)) = -1/2 := by field_simp
  rw [this]
  refine le_trans ?_ (le_max_right _ _)
  norm_num

theorem An.cl {f : ℂ → ℂ} (h : An f) : Cl f := by
  refine ⟨fun z hz => (h z (Metric.ball_subset_closedBall hz)).differentiableAt, ?_⟩
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn h.cont
  have hd : An (deriv f) := fun z hz => (h z hz).deriv
  obtain ⟨K2, hK2⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn (f := fun z => pp z * deriv f z) (fun z hz => ((pp_cont z (by simpa using hz)).mul (hd z hz).continuousAt).continuousWithinAt)
  refine ⟨max (max K K2) 0, le_max_right _ _, fun z hz => ⟨(hK z (Metric.ball_subset_closedBall hz)).trans ((le_max_left _ _).trans (le_max_left _ _)), (hK2 z (Metric.ball_subset_closedBall hz)).trans ((le_max_right _ _).trans (le_max_left _ _))⟩⟩

theorem Cl.add {f g : ℂ → ℂ} (hf : Cl f) (hg : Cl g) : Cl (fun z => f z + g z) := by
  obtain ⟨hf1, K, hK, hf2⟩ := hf
  obtain ⟨hg1, L, hL, hg2⟩ := hg
  refine ⟨fun z hz => (hf1 z hz).add (hg1 z hz), K + L, by positivity, fun z hz => ⟨(norm_add_le _ _).trans (add_le_add (hf2 z hz).1 (hg2 z hz).1), ?_⟩⟩
  have e : deriv (fun z => f z + g z) z = deriv f z + deriv g z := ((hf1 z hz).hasDerivAt.add (hg1 z hz).hasDerivAt).deriv
  rw [e, mul_add]
  exact (norm_add_le _ _).trans (add_le_add (hf2 z hz).2 (hg2 z hz).2)

theorem Cl.mul {f g : ℂ → ℂ} (hf : Cl f) (hg : Cl g) : Cl (fun z => f z * g z) := by
  obtain ⟨hf1, K, hK, hf2⟩ := hf
  obtain ⟨hg1, L, hL, hg2⟩ := hg
  refine ⟨fun z hz => (hf1 z hz).mul (hg1 z hz), 2*(K * L), by positivity, fun z hz => ⟨?_, ?_⟩⟩
  · rw [norm_mul]
    have : ‖f z‖ * ‖g z‖ ≤ K * L := mul_le_mul (hf2 z hz).1 (hg2 z hz).1 (norm_nonneg _) hK
    have : 0 ≤ K * L := by positivity
    linarith
  · have e : deriv (fun z => f z * g z) z = deriv f z * g z + f z * deriv g z := ((hf1 z hz).hasDerivAt.mul (hg1 z hz).hasDerivAt).deriv
    rw [e, show pp z * (deriv f z * g z + f z * deriv g z) = (pp z * deriv f z) * g z + f z * (pp z * deriv g z) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul (pp z * deriv f z), norm_mul (f z)]
    have h1 := mul_le_mul (hf2 z hz).2 (hg2 z hz).1 (norm_nonneg _) hK
    have h2 := mul_le_mul (hf2 z hz).1 (hg2 z hz).2 (norm_nonneg _) hK
    linarith

theorem Cl.inv {f : ℂ → ℂ} (hf : Cl f) (δ : ℝ) (hδ : 0 < δ) (hb : ∀ z ∈ Metric.ball (0:ℂ) 1, δ ≤ ‖f z‖) : Cl (fun z => (f z)⁻¹) := by
  obtain ⟨hf1, K, hK, hf2⟩ := hf
  have hne : ∀ z ∈ Metric.ball (0:ℂ) 1, f z ≠ 0 := fun z hz => norm_pos_iff.1 (hδ.trans_le (hb z hz))
  refine ⟨fun z hz => (hf1 z hz).inv (hne z hz), δ⁻¹ + K * (δ⁻¹)^2, by positivity, fun z hz => ?_⟩
  have h1 : ‖(f z)⁻¹‖ ≤ δ⁻¹ := by rw [norm_inv]; exact inv_anti₀ hδ (hb z hz)
  constructor
  · have : 0 ≤ K * (δ⁻¹)^2 := by positivity
    linarith
  · have e : deriv (fun z => (f z)⁻¹) z = -deriv f z / f z^2 := ((hf1 z hz).hasDerivAt.inv (hne z hz)).deriv
    rw [e, show pp z * (-deriv f z / f z^2) = -((pp z * deriv f z) * ((f z)⁻¹)^2) by field_simp, norm_neg, norm_mul, norm_pow]
    have : ‖pp z * deriv f z‖ * ‖(f z)⁻¹‖^2 ≤ K * (δ⁻¹)^2 := by
      gcongr
      exact (hf2 z hz).2
    have : 0 < δ⁻¹ := by positivity
    linarith

theorem An_div (F : ℂ → ℂ) (hF : An F) (h1 : F 1 = 0) : ∃ m : ℂ → ℂ, An m ∧ ∀ z, F z = (1-z) * m z := by
  refine ⟨fun z => - dslope F 1 z, ?_, ?_⟩
  · intro z hz
    apply AnalyticAt.neg
    have hU : IsOpen {z | AnalyticAt ℂ F z} := isOpen_analyticAt ℂ F
    have h1U : (1:ℂ) ∈ {z | AnalyticAt ℂ F z} := hF 1 (by simp)
    have := (Complex.differentiableOn_dslope (hU.mem_nhds h1U)).2 (fun w hw => (AnalyticAt.differentiableAt hw).differentiableWithinAt)
    exact this.analyticAt (hU.mem_nhds (hF z hz))
  · intro z
    have := sub_smul_dslope F 1 z
    rw [h1, sub_zero, smul_eq_mul] at this
    rw [← this]; ring

theorem An_sqrt (P : Polynomial ℂ) (hP : ∀ z : ℂ, ‖z‖ ≤ 1 → P.eval z ≠ 0) : ∃ g : ℂ → ℂ, An g ∧ ∀ z, ‖z‖ ≤ 1 → g z^2 = P.eval z := by
  have hsp : P.Splits := IsAlgClosed.splits P
  have hP0 : P ≠ 0 := by rintro rfl; exact hP 0 (by simp) (by simp)
  have key : ∀ s : Multiset ℂ, (∀ a ∈ s, 1 < ‖a‖) → ∃ g : ℂ → ℂ, An g ∧ ∀ z, ‖z‖ ≤ 1 → g z^2 = ((s.map (fun a => Polynomial.X - Polynomial.C a)).prod).eval z := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; exact ⟨fun _ => 1, fun z _ => analyticAt_const, by simp⟩
    | cons a s ih =>
      intro hs
      obtain ⟨g, hg, hg2⟩ := ih (fun b hb => hs b (Multiset.mem_cons_of_mem hb))
      have ha := hs a (Multiset.mem_cons_self a s)
      have ha0 : a ≠ 0 := by rintro rfl; simp at ha; linarith
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (-a) (by norm_num : 0 < 2)
      have hlt : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖z/a‖ < 1 := by
        intro z hz; rw [norm_div, div_lt_one (by linarith)]; linarith
      refine ⟨fun z => (r * (1 - z/a)^(1/2:ℂ)) * g z, ?_, ?_⟩
      · intro z hz
        have hz' : ‖z‖ ≤ 1 := by simpa using hz
        refine AnalyticAt.mul (AnalyticAt.mul analyticAt_const ?_) (hg z hz)
        apply AnalyticAt.cpow
        · exact analyticAt_const.sub (analyticAt_id.div analyticAt_const ha0)
        · exact analyticAt_const
        · left
          have h1 := Complex.re_le_norm (z/a)
          have h2 := hlt z hz'
          show 0 < (1 - z/a).re
          rw [Complex.sub_re, Complex.one_re]; linarith
      · intro z hz
        have h1 := pp_sq (z/a)
        unfold pp at h1
        rw [mul_pow, mul_pow, h1, hr, hg2 z hz, Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul]
        congr 1
        simp; field_simp; ring
  obtain ⟨g, hg, hg2⟩ := key P.roots (by
    intro a ha
    by_contra h
    exact hP a (not_lt.1 h) ((Polynomial.mem_roots hP0).1 ha))
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq P.leadingCoeff (by norm_num : 0 < 2)
  refine ⟨fun z => r * g z, fun z hz => analyticAt_const.mul (hg z hz), fun z hz => ?_⟩
  have := hsp.eq_prod_roots
  conv_rhs => rw [this]
  rw [mul_pow, hr, hg2 z hz, Polynomial.eval_mul, Polynomial.eval_C]

theorem ANA (d : ℕ → ℂ) (be E δ g : ℂ → ℂ) (hbe : An be) (hE : An E) (hδ : An δ) (hg : An g)
    (hg0 : ∀ z, ‖z‖ ≤ 1 → g z ≠ 0) (hW : ∀ z, ‖z‖ ≤ 1 → be z + pp z * g z ≠ 0) (hbe1 : be 1 = 2 * E 1) (hE1 : E 1 ≠ 0)
    (hser : ∀ z, ‖z‖ < 1 → ∃ D, HasSum (fun n => d n * z^n) D ∧ D * (pp z * g z * (be z + pp z * g z)) = 2 * E z * δ z) :
    Filter.Tendsto (fun n : ℕ => (Real.sqrt n : ℂ) * d n) Filter.atTop (nhds (δ 1 / g 1 * ((1/Real.sqrt Real.pi : ℝ):ℂ))) := by
  set N := be 1 with hN
  have hN0 : N ≠ 0 := by rw [hbe1]; exact mul_ne_zero two_ne_zero hE1
  let h : ℂ → ℂ := fun z => 2 * E z * δ z * (g z)⁻¹
  have hh : An h := fun z hz => ((analyticAt_const.mul (hE z hz)).mul (hδ z hz)).mul ((hg z hz).inv (hg0 z (by simpa using hz)))
  have hg1 : g 1 ≠ 0 := hg0 1 (by simp)
  obtain ⟨m, hm, hm2⟩ := An_div (fun z => N - be z) (fun z hz => analyticAt_const.sub (hbe z hz)) (by simp [hN])
  obtain ⟨m', hm', hm2'⟩ := An_div (fun z => h z * N⁻¹ - δ 1 / g 1) (fun z hz => ((hh z hz).mul analyticAt_const).sub analyticAt_const) (by
    simp only [h]; rw [hbe1]; field_simp; ring)
  -- W bounded below
  have hWc : ContinuousOn (fun z => be z + pp z * g z) (Metric.closedBall 0 1) := fun z hz =>
    ((hbe z hz).continuousAt.add ((pp_cont z (by simpa using hz)).mul (hg z hz).continuousAt)).continuousWithinAt
  obtain ⟨z0, hz0, hmin⟩ := (isCompact_closedBall (0:ℂ) 1).exists_isMinOn ⟨0, by simp⟩ hWc.norm
  have hW0 : 0 < ‖be z0 + pp z0 * g z0‖ := norm_pos_iff.2 (hW z0 (by simpa using hz0))
  have clW : Cl (fun z => (be z + pp z * g z)⁻¹) := (hbe.cl.add (Cl_pp.mul hg.cl)).inv _ hW0 (fun z hz => hmin (Metric.ball_subset_closedBall hz))
  have cN : An (fun _ => N⁻¹) := fun z _ => analyticAt_const
  have cneg : An (fun _ => (-1:ℂ)) := fun z _ => analyticAt_const
  have clG := (Cl_pp.mul hm'.cl).add ((hh.cl.mul ((Cl_pp.mul hm.cl).add (cneg.cl.mul hg.cl))).mul (cN.cl.mul clW))
  obtain ⟨hG1, K, hK, hG2⟩ := clG
  refine transfer d (δ 1 / g 1) _ K hK hG1 ?_ ?_
  · intro z hz
    have hz' : ‖z‖ < 1 := by simpa using hz
    have h1 : z ≠ 1 := by rintro rfl; simp at hz'
    have := (hG2 z hz).2
    have h1z : 0 < ‖1-z‖^2 := by have := norm_pos_iff.2 (sub_ne_zero.2 h1.symm); positivity
    rw [mul_one_div, le_div_iff₀ h1z, ← pp_norm4, ← mul_pow, mul_comm, ← norm_mul]
    gcongr
  · intro z hz
    have hz' : ‖z‖ < 1 := by simpa using hz
    have h1 : z ≠ 1 := by rintro rfl; simp at hz'
    obtain ⟨D, hD, hD2⟩ := hser z hz'
    have hp := pp_ne z h1
    have hgz := hg0 z hz'.le
    have hWz := hW z hz'.le
    convert hD using 1
    have e : (1-z)^(1/2:ℂ) = pp z := rfl
    rw [e]
    have e1 := hm2 z
    have e2 := hm2' z
    beta_reduce at e1 e2
    rw [← pp_sq z] at e1 e2
    have hh2 : h z * g z = 2 * E z * δ z := by simp only [h]; field_simp
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hp hgz) hWz)
    rw [hD2, ← hh2]
    generalize be z = β at *
    generalize pp z = p at *
    generalize g z = G at *
    generalize h z = H at *
    generalize δ 1 / g 1 = c at *
    have e3 : c = H * N⁻¹ - p^2 * m' z := by linear_combination -e2
    have e4 : β = N - p^2 * m z := by linear_combination -e1
    rw [e3]
    field_simp
    rw [e4]
    ring

theorem ovp_at_zero {q m : ℕ} {R : Type*} [CommRing R] (U V : Fin (m+1) → Fin q) : ovp U V (0:R) = 0 := by
  classical
  unfold ovp
  apply Finset.sum_eq_zero
  intro d hd
  have := (Finset.mem_Ico.1 hd).1
  split_ifs
  · exact zero_pow (by omega)
  · rfl

def sgnf : ℤ → ℂ := fun j => if 0 < j then 1 else if j < 0 then -1 else 0

theorem sgnf_bd (j : ℤ) : ‖sgnf j‖ ≤ 1 := by unfold sgnf; split_ifs <;> simp

theorem roots_ex {q m : ℕ} (hq : 0 < q) (A B : Fin (m+1) → Fin q) (hAB : A ≠ B) (z : ℂ) (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1)
    (hcase : ‖z‖ < 1 ∨ ∃ c : Fin q, (fun _ => c) ≠ A ∧ (fun _ => c) ≠ B) (aP bP cP dP eP EP : Polynomial ℂ)
    (ha : ∀ z, aP.eval z = ovp A A (z*(1/(q:ℂ)))) (hb : ∀ z, bP.eval z = ovp B B (z*(1/(q:ℂ)))) (hc : ∀ z, cP.eval z = ovp A B (z*(1/(q:ℂ)))) (hd : ∀ z, dP.eval z = ovp B A (z*(1/(q:ℂ))))
    (he : ∀ z, eP.eval z = aP.eval z * bP.eval z - cP.eval z * dP.eval z) (hE : ∀ z, EP.eval z = (z*(1/(q:ℂ)))^(m+1)*(1+aP.eval z+bP.eval z-cP.eval z-dP.eval z)) :
    ∃ M u v : ℂ, ‖u‖ < 1 ∧ ‖v‖ < 1 ∧ M ≠ 0 ∧ (1-z)*(-aP.eval z-eP.eval z)-EP.eval z = -M*v ∧ (1-z)*(-bP.eval z-eP.eval z)-EP.eval z = -M*u ∧
      (1-z)*(1+aP.eval z+bP.eval z+2*eP.eval z)+2*EP.eval z = M*(1+u*v) := by
  have cp : ∀ P : Polynomial ℂ, Continuous (fun τ : ℝ => P.eval ((τ:ℂ)*z)) := fun P => P.continuous.comp (by fun_prop)
  have ca := cp aP
  have cb := cp bP
  have ce := cp eP
  have cE := cp EP
  have a0 : aP.eval 0 = 0 := by rw [ha, zero_mul, ovp_at_zero]
  have b0 : bP.eval 0 = 0 := by rw [hb, zero_mul, ovp_at_zero]
  have c0 : cP.eval 0 = 0 := by rw [hc, zero_mul, ovp_at_zero]
  have e0 : eP.eval 0 = 0 := by rw [he, a0, c0]; ring
  have E0 : EP.eval 0 = 0 := by rw [hE, zero_mul, zero_pow (by omega), zero_mul]
  have H := HOM (fun τ : ℝ => (1-(τ:ℂ)*z)*(-aP.eval ((τ:ℂ)*z)-eP.eval ((τ:ℂ)*z))-EP.eval ((τ:ℂ)*z))
    (fun τ : ℝ => (1-(τ:ℂ)*z)*(1+aP.eval ((τ:ℂ)*z)+bP.eval ((τ:ℂ)*z)+2*eP.eval ((τ:ℂ)*z))+2*EP.eval ((τ:ℂ)*z))
    (fun τ : ℝ => (1-(τ:ℂ)*z)*(-bP.eval ((τ:ℂ)*z)-eP.eval ((τ:ℂ)*z))-EP.eval ((τ:ℂ)*z))
    (by fun_prop) (by fun_prop) (by fun_prop) ?_ (by simp [a0, e0, E0]) (by simp [a0, b0, e0, E0]) (by simp [b0, e0, E0])
  · simpa using H
  · intro τ hτ u hu
    have hn : ‖(τ:ℂ)*z‖ = τ * ‖z‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hτ.1]
    have hle : ‖(τ:ℂ)*z‖ ≤ ‖z‖ := by rw [hn]; nlinarith [hτ.2, norm_nonneg z]
    apply NV hq A B hAB ((τ:ℂ)*z) (hle.trans hz) ?_ (hcase.imp (fun h => hle.trans_lt h) id) _ _ _ _ _ _ _ rfl (ha _) (hb _) (hc _) (hd _) (he _) (hE _) u hu
    intro h1
    rw [h1, norm_one] at hn hle
    have : τ = 1 := by nlinarith [hτ.2, hτ.1, norm_nonneg z]
    rw [this] at h1
    apply hz1; simpa using h1

theorem polys {q m : ℕ} (A B : Fin (m+1) → Fin q) : ∃ aP bP cP dP eP EP : Polynomial ℂ,
    (∀ z, aP.eval z = ovp A A (z*(1/(q:ℂ)))) ∧ (∀ z, bP.eval z = ovp B B (z*(1/(q:ℂ)))) ∧ (∀ z, cP.eval z = ovp A B (z*(1/(q:ℂ)))) ∧ (∀ z, dP.eval z = ovp B A (z*(1/(q:ℂ)))) ∧
    (∀ z, eP.eval z = aP.eval z * bP.eval z - cP.eval z * dP.eval z) ∧ (∀ z, EP.eval z = (z*(1/(q:ℂ)))^(m+1)*(1+aP.eval z+bP.eval z-cP.eval z-dP.eval z)) := by
  let ζ : Polynomial ℂ := Polynomial.X * Polynomial.C (1/(q:ℂ))
  have key : ∀ U V : Fin (m+1) → Fin q, ∀ z, (ovp U V ζ).eval z = ovp U V (z*(1/(q:ℂ))) := by
    intro U V z
    have := ovp_map (Polynomial.evalRingHom z) U V ζ
    rw [Polynomial.coe_evalRingHom] at this
    rw [this]; congr 1
    simp only [ζ, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  refine ⟨ovp A A ζ, ovp B B ζ, ovp A B ζ, ovp B A ζ, ovp A A ζ * ovp B B ζ - ovp A B ζ * ovp B A ζ, ζ^(m+1)*(1+ovp A A ζ+ovp B B ζ-ovp A B ζ-ovp B A ζ), key _ _, key _ _, key _ _, key _ _, ?_, ?_⟩
  · intro z; simp only [Polynomial.eval_sub, Polynomial.eval_mul]
  · intro z; simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, ζ, Polynomial.eval_X, Polynomial.eval_C]

theorem An_poly (P : Polynomial ℂ) : An (fun z => P.eval z) := fun z _ => (P.differentiable.analyticAt z)

theorem pos_re_of_norm (x y : ℂ) (h : ‖x - y‖ < ‖x + y‖) : 0 < (x * (starRingEnd ℂ) y).re := by
  have h1 : ‖x-y‖^2 < ‖x+y‖^2 := by gcongr
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_add] at h1
  linarith

theorem MAINLIM {q m : ℕ} (hq : 0 < q) (A B : Fin (m+1) → Fin q) (hAB : A ≠ B)
    (hcc : ∃ c : Fin q, (fun _ => c) ≠ A ∧ (fun _ => c) ≠ B) (V : ℝ) (hV0 : 0 < V)
    (hV : V = 1 + ovp A A ((q:ℝ)⁻¹) + ovp B B ((q:ℝ)⁻¹) - ovp A B ((q:ℝ)⁻¹) - ovp B A ((q:ℝ)⁻¹)) :
    Filter.Tendsto (fun n : ℕ => (Real.sqrt n : ℂ) * Psi A B sgnf n) Filter.atTop
      (nhds (((ovp B B ((q:ℝ)⁻¹) - ovp A A ((q:ℝ)⁻¹)) / (2 * Real.sqrt (((q:ℝ)⁻¹)^(m+1) * V)) * (1/Real.sqrt Real.pi) : ℝ):ℂ)) := by
  obtain ⟨aP, bP, cP, dP, eP, EP, ha, hb, hc, hd, he, hE⟩ := polys A B
  have cast1 : ∀ U W : Fin (m+1) → Fin q, ovp U W ((1:ℂ)*(1/(q:ℂ))) = ((ovp U W ((q:ℝ)⁻¹) : ℝ) : ℂ) := by
    intro U W
    have := ovp_map Complex.ofRealHom U W ((q:ℝ)⁻¹)
    simp only [Complex.ofRealHom_eq_coe] at this
    rw [this]; congr 1; push_cast; ring
  set Er : ℝ := ((q:ℝ)⁻¹)^(m+1) * V with hEr
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have hEr0 : 0 < Er := by positivity
  have hE1 : EP.eval 1 = (Er:ℂ) := by
    rw [hE, ha, hb, hc, hd, cast1, cast1, cast1, cast1, hEr, hV]; push_cast; ring
  have hEc : EP.eval 1 ≠ 0 := by rw [hE1]; exact_mod_cast hEr0.ne'
  let be : Polynomial ℂ := (1-Polynomial.X)*(1+aP+bP+2*eP)+2*EP
  have hbe : ∀ z, be.eval z = (1-z)*(1+aP.eval z+bP.eval z+2*eP.eval z)+2*EP.eval z := by intro z; simp [be]
  let RP : Polynomial ℂ := (1-Polynomial.X)*(1+(bP-aP)^2+2*aP+2*bP+4*eP)+4*EP
  have hRP : ∀ z, RP.eval z = (1-z)*(1+(bP.eval z-aP.eval z)^2+2*aP.eval z+2*bP.eval z+4*eP.eval z)+4*EP.eval z := by intro z; simp [RP]
  have hdisc : ∀ z M u v : ℂ, (1-z)*(-aP.eval z-eP.eval z)-EP.eval z = -M*v → (1-z)*(-bP.eval z-eP.eval z)-EP.eval z = -M*u →
      (1-z)*(1+aP.eval z+bP.eval z+2*eP.eval z)+2*EP.eval z = M*(1+u*v) → (1-z) * RP.eval z = (M*(1-u*v))^2 := by
    intro z M u v h1 h2 h3
    have e : (M*(1-u*v))^2 = (M*(1+u*v))^2 - 4*(-M*v)*(-M*u) := by ring
    rw [e, ← h1, ← h2, ← h3, hRP]; ring
  have huv : ∀ u v : ℂ, ‖u‖ < 1 → ‖v‖ < 1 → ‖u*v‖ < 1 := by
    intro u v hu hv; rw [norm_mul]; nlinarith [norm_nonneg u, norm_nonneg v]
  have huv1 : ∀ u v : ℂ, ‖u‖ < 1 → ‖v‖ < 1 → 1 - u*v ≠ 0 := by
    intro u v hu hv h
    have h1 := huv u v hu hv
    rw [show u*v = 1 by linear_combination -h] at h1; simp at h1
  have rts := fun z hz hz1 => roots_ex hq A B hAB z hz hz1 (Or.inr hcc) aP bP cP dP eP EP ha hb hc hd he hE
  have hR0 : ∀ z : ℂ, ‖z‖ ≤ 1 → RP.eval z ≠ 0 := by
    intro z hz h
    by_cases hz1 : z = 1
    · rw [hz1, hRP] at h
      apply hEc
      linear_combination h/4
    · obtain ⟨M, u, v, hu, hv, hM, h1, h2, h3⟩ := rts z hz hz1
      have := hdisc z M u v h1 h2 h3
      rw [h, mul_zero] at this
      exact pow_ne_zero 2 (mul_ne_zero hM (huv1 u v hu hv)) this.symm
  have a0 : aP.eval 0 = 0 := by rw [ha, zero_mul, ovp_at_zero]
  have b0 : bP.eval 0 = 0 := by rw [hb, zero_mul, ovp_at_zero]
  have c0 : cP.eval 0 = 0 := by rw [hc, zero_mul, ovp_at_zero]
  have e0 : eP.eval 0 = 0 := by rw [he, a0, c0]; ring
  have E0 : EP.eval 0 = 0 := by rw [hE, zero_mul, zero_pow (by omega), zero_mul]
  have R00 : RP.eval 0 = 1 := by rw [hRP, a0, b0, e0, E0]; ring
  obtain ⟨g, hgA, hg2, hg0⟩ : ∃ g : ℂ → ℂ, An g ∧ (∀ z, ‖z‖ ≤ 1 → g z^2 = RP.eval z) ∧ g 0 = 1 := by
    obtain ⟨g, h1, h2⟩ := An_sqrt RP hR0
    have h3 := h2 0 (by simp)
    rw [R00] at h3
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h3.trans (one_pow 2).symm) with h | h
    · exact ⟨g, h1, h2, h⟩
    · exact ⟨fun z => - g z, fun z hz => (h1 z hz).neg, fun z hz => by rw [neg_sq]; exact h2 z hz, by show -g 0 = 1; rw [h]; ring⟩
  have two : ∀ z : ℂ, ‖z‖ ≤ 1 → z ≠ 1 → ∃ M u v : ℂ, ‖u‖ < 1 ∧ ‖v‖ < 1 ∧ M ≠ 0 ∧ (1-z)*(-aP.eval z-eP.eval z)-EP.eval z = -M*v ∧ (1-z)*(-bP.eval z-eP.eval z)-EP.eval z = -M*u ∧
      (1-z)*(1+aP.eval z+bP.eval z+2*eP.eval z)+2*EP.eval z = M*(1+u*v) ∧
      ((pp z * g z = M*(1-u*v) ∧ ‖be.eval z - pp z * g z‖ < ‖be.eval z + pp z * g z‖) ∨ ‖be.eval z + pp z * g z‖ < ‖be.eval z - pp z * g z‖) := by
    intro z hz hz1
    obtain ⟨M, u, v, hu, hv, hM, h1, h2, h3⟩ := rts z hz hz1
    refine ⟨M, u, v, hu, hv, hM, h1, h2, h3, ?_⟩
    have h4 : (pp z * g z)^2 = (M*(1-u*v))^2 := by
      rw [mul_pow, pp_sq, hg2 z hz]; exact hdisc z M u v h1 h2 h3
    have hlt : ‖2*M*(u*v)‖ < ‖2*M‖ := by
      rw [norm_mul]
      have : 0 < ‖2*M‖ := norm_pos_iff.2 (mul_ne_zero two_ne_zero hM)
      nlinarith [huv u v hu hv]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h4 with h | h
    · left
      refine ⟨h, ?_⟩
      rw [h, hbe, h3, show M*(1+u*v) - M*(1-u*v) = 2*M*(u*v) by ring, show M*(1+u*v) + M*(1-u*v) = 2*M by ring]
      exact hlt
    · right
      rw [h, hbe, h3, show M*(1+u*v) - -(M*(1-u*v)) = 2*M by ring, show M*(1+u*v) + -(M*(1-u*v)) = 2*M*(u*v) by ring]
      exact hlt
  have pp0 : pp 0 = 1 := by unfold pp; simp
  have sign : ∀ z : ℂ, ‖z‖ ≤ 1 → z ≠ 1 → ‖be.eval z - pp z * g z‖ < ‖be.eval z + pp z * g z‖ := by
    intro z hz hz1
    by_contra hcon
    push Not at hcon
    have hin : ∀ τ ∈ Set.Icc (0:ℝ) 1, ‖(τ:ℂ)*z‖ ≤ 1 ∧ (τ:ℂ)*z ≠ 1 := by
      intro τ hτ
      have hn : ‖(τ:ℂ)*z‖ = τ * ‖z‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hτ.1]
      refine ⟨by rw [hn]; nlinarith [hτ.1, hτ.2, norm_nonneg z], ?_⟩
      intro h1
      rw [h1, norm_one] at hn
      have : τ = 1 := by nlinarith [hτ.2, hτ.1, norm_nonneg z]
      rw [this] at h1
      apply hz1; simpa using h1
    have hcomp : ∀ f : ℂ → ℂ, (∀ z, ‖z‖ ≤ 1 → ContinuousAt f z) → ContinuousOn (fun τ : ℝ => f ((τ:ℂ)*z)) (Set.Icc 0 1) := by
      intro f hf τ hτ
      apply ContinuousAt.continuousWithinAt
      exact ContinuousAt.comp (f := fun τ : ℝ => (τ:ℂ)*z) (g := f) (hf _ (hin τ hτ).1) (by fun_prop)
    have c1 := hcomp (fun z => be.eval z - pp z * g z) (fun z hz => be.continuous.continuousAt.sub ((pp_cont z hz).mul (hgA z (by simpa using hz)).continuousAt))
    have c2 := hcomp (fun z => be.eval z + pp z * g z) (fun z hz => be.continuous.continuousAt.add ((pp_cont z hz).mul (hgA z (by simpa using hz)).continuousAt))
    have iv := intermediate_value_Icc' (zero_le_one (α := ℝ)) (c2.norm.sub c1.norm)
    obtain ⟨τ, hτ, h0⟩ := iv (show (0:ℝ) ∈ _ by
      constructor
      · simpa using hcon
      · simp [hg0, pp0, hbe, a0, b0, e0, E0])
    have h0' : ‖be.eval ((τ:ℂ)*z) + pp ((τ:ℂ)*z) * g ((τ:ℂ)*z)‖ - ‖be.eval ((τ:ℂ)*z) - pp ((τ:ℂ)*z) * g ((τ:ℂ)*z)‖ = 0 := h0
    obtain ⟨M, u, v, _, _, _, _, _, _, h | h⟩ := two _ (hin τ hτ).1 (hin τ hτ).2
    · have := h.2; linarith
    · linarith
  have good : ∀ z : ℂ, ‖z‖ ≤ 1 → z ≠ 1 → ∃ M u v : ℂ, ‖u‖ < 1 ∧ ‖v‖ < 1 ∧ M ≠ 0 ∧ (1-z)*(-aP.eval z-eP.eval z)-EP.eval z = -M*v ∧ (1-z)*(-bP.eval z-eP.eval z)-EP.eval z = -M*u ∧
      (1-z)*(1+aP.eval z+bP.eval z+2*eP.eval z)+2*EP.eval z = M*(1+u*v) ∧ pp z * g z = M*(1-u*v) := by
    intro z hz hz1
    obtain ⟨M, u, v, h1, h2, h3, h4, h5, h6, h | h⟩ := two z hz hz1
    · exact ⟨M, u, v, h1, h2, h3, h4, h5, h6, h.1⟩
    · exact absurd (sign z hz hz1) (by linarith)
  have pp1 : pp 1 = 0 := by
    have := pp_sq 1
    simpa using this
  have hbe1 : be.eval 1 = 2 * EP.eval 1 := by rw [hbe]; ring
  have A1 := ANA (Psi A B sgnf) (fun z => be.eval z) (fun z => EP.eval z) (fun z => (bP-aP).eval z) g (An_poly _) (An_poly _) (An_poly _) hgA
    (fun z hz h => hR0 z hz (by rw [← hg2 z hz, h]; ring)) (by
      intro z hz
      by_cases hz1 : z = 1
      · rw [hz1, pp1, zero_mul, add_zero, hbe1]; exact mul_ne_zero two_ne_zero hEc
      · obtain ⟨M, u, v, h1, h2, h3, h4, h5, h6, h⟩ := good z hz hz1
        rw [h, hbe, h6, show M*(1+u*v) + M*(1-u*v) = 2*M by ring]
        exact mul_ne_zero two_ne_zero h3) hbe1 hEc (by
      intro z hz
      have hz1 : z ≠ 1 := by rintro rfl; simp at hz
      obtain ⟨M, u, v, h1, h2, h3, h4, h5, h6, h⟩ := good z hz.le hz1
      refine ⟨psi A B sgnf z, (Psi_summ hq A B sgnf sgnf_bd z hz).of_norm.hasSum, ?_⟩
      have D := Dval hq A B hAB z hz _ _ _ _ _ _ _ rfl (ha z) (hb z) (hc z) (hd z) (he z) (hE z) M u v h1 h2 h4 h5 h6
      rw [h, hbe, h6, Polynomial.eval_sub, show M*(1+u*v) + M*(1-u*v) = 2*M by ring]
      have D' : psi A B sgnf z * (M^2*(1-u*v)) = EP.eval z * (bP.eval z - aP.eval z) := D
      linear_combination 2 * D')
  -- determine g 1
  have hg1 : g 1 = ((2 * Real.sqrt Er : ℝ):ℂ) := by
    have h1 := hg2 1 (by simp)
    rw [hRP, hE1] at h1
    have h2 : g 1^2 = ((2 * Real.sqrt Er : ℝ):ℂ)^2 := by
      rw [h1, ← Complex.ofReal_pow, mul_pow, Real.sq_sqrt hEr0.le]; push_cast; ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h | h
    · exact h
    · exfalso
      have hc1 : ContinuousAt (fun τ : ℝ => (be.eval (τ:ℂ) * (starRingEnd ℂ) (g (τ:ℂ))).re) 1 := by
        have hg' : ContinuousAt (fun τ : ℝ => g (τ:ℂ)) 1 :=
          ContinuousAt.comp (f := fun τ : ℝ => (τ:ℂ)) (g := g) (by simpa using (hgA 1 (by simp)).continuousAt) (by fun_prop)
        have hb' : ContinuousAt (fun τ : ℝ => be.eval (τ:ℂ)) 1 := (be.continuous.comp Complex.continuous_ofReal).continuousAt
        exact Complex.continuous_re.continuousAt.comp (hb'.mul (Complex.continuous_conj.continuousAt.comp hg'))
      have hge : 0 ≤ (be.eval ((1:ℝ):ℂ) * (starRingEnd ℂ) (g ((1:ℝ):ℂ))).re := by
        refine ge_of_tendsto (hc1.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))) ?_
        have : Set.Ioo (0:ℝ) 1 ∈ nhdsWithin (1:ℝ) (Set.Iio 1) := Ioo_mem_nhdsLT zero_lt_one
        filter_upwards [this] with τ hτ
        have hn : ‖(τ:ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ.1]; exact hτ.2.le
        have hn1 : (τ:ℂ) ≠ 1 := by exact_mod_cast hτ.2.ne
        have hs := pos_re_of_norm _ _ (sign _ hn hn1)
        have hp : pp (τ:ℂ) = (((1-τ)^(1/2:ℝ) : ℝ):ℂ) := by
          unfold pp
          rw [Complex.ofReal_cpow (by linarith [hτ.2])]; push_cast; rfl
        have hp0 : 0 < (1-τ)^(1/2:ℝ) := Real.rpow_pos_of_pos (by linarith [hτ.2]) _
        rw [hp, map_mul, Complex.conj_ofReal, mul_left_comm, Complex.re_ofReal_mul] at hs
        exact (pos_of_mul_pos_right hs hp0.le).le
      rw [Complex.ofReal_one, h, hbe1, hE1] at hge
      rw [map_neg, Complex.conj_ofReal] at hge
      have e : (2 * (Er:ℂ) * -((2 * Real.sqrt Er : ℝ):ℂ)) = ((-(2*Er*(2*Real.sqrt Er)) : ℝ):ℂ) := by push_cast; ring
      rw [e, Complex.ofReal_re] at hge
      have : 0 < 2*Er*(2*Real.sqrt Er) := by positivity
      linarith
  have hfin : (bP-aP).eval 1 / g 1 * ((1/Real.sqrt Real.pi : ℝ):ℂ) = (((ovp B B ((q:ℝ)⁻¹) - ovp A A ((q:ℝ)⁻¹)) / (2 * Real.sqrt Er) * (1/Real.sqrt Real.pi) : ℝ):ℂ) := by
    rw [hg1, Polynomial.eval_sub, ha, hb, cast1, cast1]; push_cast; ring
  rw [← hfin]
  exact A1

theorem gap_eq {q m : ℕ} (A B : Fin (m+1) → Fin q) (n : ℕ) : Psi A B sgnf n = ((gap (q := q) (k := m+1) A B n : ℝ) : ℂ) := by
  classical
  have h1 : ∀ T : Fin n → Fin q, sgnf ((count A T : ℤ) - (count B T : ℤ)) = (if count B T < count A T then 1 else 0) - (if count A T < count B T then 1 else 0) := by
    intro T
    unfold sgnf
    rcases lt_trichotomy (count A T) (count B T) with h | h | h
    · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos h]; ring
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
    · rw [if_pos (by omega), if_pos h, if_neg (by omega)]; ring
  have h2 : ∀ C D : Fin (m+1) → Fin q, (Set.ncard {T : Fin n → Fin q | count D T < count C T}) = (Finset.univ.filter (fun T : Fin n → Fin q => count D T < count C T)).card := by
    intro C D
    rw [← Set.ncard_coe_finset]; congr 1; ext T; simp
  unfold Psi gap winProbability
  rw [h2, h2]
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_boole]
  push_cast
  rw [one_div, inv_pow]
  ring

theorem eqov {q m : ℕ} (hq : 2 ≤ q) (A B : Fin (m+1) → Fin q) (h : ovp A A ((q:ℝ)⁻¹) = ovp B B ((q:ℝ)⁻¹)) :
    ∀ d ∈ Finset.Ico 1 (m+1), (ov A A d ↔ ov B B d) := by
  classical
  have hq0 : (q:ℝ) ≠ 0 := by positivity
  have key : ∀ U : Fin (m+1) → Fin q, ovp U U ((q:ℝ)⁻¹) * (q:ℝ)^m = ((∑ i ∈ ((Finset.Ico 1 (m+1)).filter (ov U U)).image (fun d => m - d), q^i : ℕ) : ℝ) := by
    intro U
    rw [Finset.sum_image (by
      intro x hx y hy hxy
      have h1 := Finset.mem_Ico.1 (Finset.mem_filter.1 hx).1
      have h2 := Finset.mem_Ico.1 (Finset.mem_filter.1 hy).1
      simp only at hxy; omega)]
    unfold ovp
    rw [← Finset.sum_filter, Finset.sum_mul]
    push_cast
    apply Finset.sum_congr rfl
    intro d hd
    have h1 := Finset.mem_Ico.1 (Finset.mem_filter.1 hd).1
    have : (q:ℝ)^m = (q:ℝ)^d * (q:ℝ)^(m-d) := by rw [← pow_add]; congr 1; omega
    rw [this, inv_pow]; field_simp
  have h1 := key A
  rw [h, key B] at h1
  have h2 := Finset.geomSum_injective hq (Nat.cast_injective (R := ℝ) h1)
  intro d hd
  have hd' := Finset.mem_Ico.1 hd
  have tr : ∀ U : Fin (m+1) → Fin q, ov U U d ↔ m - d ∈ ((Finset.Ico 1 (m+1)).filter (ov U U)).image (fun d => m - d) := by
    intro U
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · intro hh; exact ⟨d, ⟨hd, hh⟩, rfl⟩
    · rintro ⟨d', ⟨h3, h4⟩, h5⟩
      have := Finset.mem_Ico.1 h3
      have : d' = d := by omega
      rwa [this] at h4
  rw [tr A, tr B, h2]

theorem fair {q m : ℕ} (hq : 2 ≤ q) (A B : Fin (m+1) → Fin q) (hAB : A ≠ B) (h : ovp A A ((q:ℝ)⁻¹) = ovp B B ((q:ℝ)⁻¹)) (n : ℕ) :
    Psi A B sgnf n = 0 := by
  classical
  have hq0 : 0 < q := by omega
  have hab : ∀ ζ : ℂ, ovp A A ζ = ovp B B ζ := by
    intro ζ; unfold ovp
    apply Finset.sum_congr rfl
    intro d hd
    simp only [eqov hq A B h d hd]
  obtain ⟨aP, bP, cP, dP, eP, EP, ha, hb, hc, hd, he, hE⟩ := polys A B
  have hs : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n => Psi A B sgnf n * z^n) 0 := by
    intro z hz
    have hz1 : z ≠ 1 := by rintro rfl; simp at hz
    obtain ⟨M, u, v, hu, hv, hM, h1, h2, h3⟩ := roots_ex hq0 A B hAB z hz.le hz1 (Or.inl hz) aP bP cP dP eP EP ha hb hc hd he hE
    have D : psi A B sgnf z * (M^2*(1-u*v)) = EP.eval z * (bP.eval z - aP.eval z) := Dval hq0 A B hAB z hz _ _ _ _ _ _ _ rfl (ha z) (hb z) (hc z) (hd z) (he z) (hE z) M u v hu hv h1 h2 h3
    rw [ha, hb, hab, sub_self, mul_zero] at D
    have hn : M^2*(1-u*v) ≠ 0 := by
      apply mul_ne_zero (pow_ne_zero 2 hM)
      intro h
      have h1 : ‖u*v‖ < 1 := by rw [norm_mul]; nlinarith [norm_nonneg u, norm_nonneg v]
      rw [show u*v = 1 by linear_combination -h] at h1; simp at h1
    have := (Psi_summ hq0 A B sgnf sgnf_bd z hz).of_norm.hasSum
    rwa [show (∑' n, Psi A B sgnf n * z^n) = 0 from (mul_eq_zero.1 D).resolve_right hn] at this
  have Q1 : HasFPowerSeriesAt (0 : ℂ → ℂ) (FormalMultilinearSeries.ofScalars ℂ (Psi A B sgnf)) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) one_pos] with z hz
    have := hs z (by simpa using hz)
    simpa [FormalMultilinearSeries.coeff_ofScalars, mul_comm] using this
  have := congrArg (fun p => FormalMultilinearSeries.coeff p n) Q1.eq_zero
  have h0 : FormalMultilinearSeries.coeff (0 : FormalMultilinearSeries ℂ ℂ ℂ) n = 0 := rfl
  simpa [FormalMultilinearSeries.coeff_ofScalars, h0] using this

theorem maximizer_lt {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) (A B : Fin (m+1) → Fin q) (h : Maximizer (q := q) (k := m+1) A B) :
    ovp A A ((q:ℝ)⁻¹) < ovp B B ((q:ℝ)⁻¹) := by
  obtain ⟨a, b, hab, hB, hA⟩ := h
  have hρ : 0 < (q:ℝ)⁻¹ := by positivity
  rw [ovp_full B B _ (fun d _ i j _ => by rw [hB i, hB j])]
  have := ovp_add_le A A _ hρ {1} (by intro x; simp; omega) (by
    intro d hd h; simp at hd; subst hd
    have h1 := ov_one_const _ h ⟨m, by omega⟩
    rcases hA with hA | hA
    · rw [hA, hA, if_neg (by simp; omega), if_pos (by simp)] at h1; exact hab h1
    · rw [hA, hA, if_pos (by simp), if_neg (by simp; omega)] at h1; exact hab h1.symm)
  simp only [Finset.sum_singleton, pow_one] at this
  linarith

theorem cc_ex {q m : ℕ} (hq : 2 ≤ q) (A B : Fin (m+1) → Fin q) (h : ovp A A ((q:ℝ)⁻¹) < ovp B B ((q:ℝ)⁻¹)) :
    ∃ c : Fin q, (fun _ => c) ≠ A ∧ (fun _ => c) ≠ B := by
  have hρ : 0 < (q:ℝ)⁻¹ := by positivity
  haveI : Nontrivial (Fin q) := Fin.nontrivial_iff_two_le.2 hq
  obtain ⟨c, hc⟩ := exists_ne (B 0)
  refine ⟨c, ?_, ?_⟩
  · rintro rfl
    have h1 := ovp_full (fun _ : Fin (m+1) => c) (fun _ => c) ((q:ℝ)⁻¹) (fun d _ i j _ => rfl)
    have h2 := ovp_add_le B B _ hρ ∅ (by simp) (by simp)
    rw [Finset.sum_empty, add_zero] at h2
    linarith
  · intro h; exact hc (congrFun h 0)

end Prove2MeEkhadZeilbergerMostUnfairBet.Proof_leading_advantage

open Prove2MeEkhadZeilbergerMostUnfairBet.Proof_leading_advantage

theorem Prove2MeEkhadZeilbergerMostUnfairBet.leading_advantage (q k : ℕ) (hq : 2 ≤ q) (hk : 2 ≤ k) (A B : Word q k) (hAB : A ≠ B) :
    ∃ L : ℝ, Filter.Tendsto (fun n : ℕ => Real.sqrt n * gap A B n) Filter.atTop (nhds L) ∧
      L ≤ optimum q k ∧ (L=optimum q k ↔ Maximizer A B) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m+1 := ⟨k-1, by omega⟩
  have hm : 1 ≤ m := by omega
  have hqr : (0:ℝ) < q := by positivity
  have hρ : 0 < (q:ℝ)⁻¹ := by positivity
  set M : ℝ := ∑ d ∈ Finset.Ico 1 (m+1), ((q:ℝ)⁻¹)^d with hM
  set K0 : ℝ := (q:ℝ)^(((m+1:ℕ):ℝ)/2)/(2*Real.sqrt Real.pi) with hK0
  have hK0p : 0 < K0 := by
    have : 0 < (q:ℝ)^(((m+1:ℕ):ℝ)/2) := Real.rpow_pos_of_pos hqr _
    positivity
  have hopt : optimum q (m+1) = K0 * M := by
    unfold optimum
    rw [hK0, hM]; congr 1
    apply Finset.sum_congr rfl
    intro d _; rw [inv_pow]
  have hMp : 0 < M := by
    rw [hM]
    apply Finset.sum_pos (fun d _ => by positivity) ⟨1, by simp; omega⟩
  have hoptp : 0 < optimum q (m+1) := by rw [hopt]; positivity
  have lim : ∀ V : ℝ, 0 < V → V = 1 + ovp A A ((q:ℝ)⁻¹) + ovp B B ((q:ℝ)⁻¹) - ovp A B ((q:ℝ)⁻¹) - ovp B A ((q:ℝ)⁻¹) →
      (∃ c : Fin q, (fun _ => c) ≠ A ∧ (fun _ => c) ≠ B) →
      Filter.Tendsto (fun n : ℕ => Real.sqrt n * gap A B n) Filter.atTop (nhds (K0 * ((ovp B B ((q:ℝ)⁻¹) - ovp A A ((q:ℝ)⁻¹)) / Real.sqrt V))) := by
    intro V hV0 hV hcc
    have h := MAINLIM (by omega) A B hAB hcc V hV0 hV
    have h2 := (Complex.continuous_re.tendsto _).comp h
    rw [Complex.ofReal_re] at h2
    have e : (ovp B B ((q:ℝ)⁻¹) - ovp A A ((q:ℝ)⁻¹)) / (2 * Real.sqrt (((q:ℝ)⁻¹)^(m+1) * V)) * (1/Real.sqrt Real.pi) = K0 * ((ovp B B ((q:ℝ)⁻¹) - ovp A A ((q:ℝ)⁻¹)) / Real.sqrt V) := by
      have e1 : Real.sqrt (((q:ℝ)⁻¹)^(m+1)) = ((q:ℝ)^(((m+1:ℕ):ℝ)/2))⁻¹ := by
        rw [inv_pow, Real.sqrt_inv]
        congr 1
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hqr.le]
        congr 1; ring
      rw [Real.sqrt_mul (by positivity), e1, hK0]
      have h1 : (q:ℝ)^(((m+1:ℕ):ℝ)/2) ≠ 0 := (Real.rpow_pos_of_pos hqr _).ne'
      have h2 : Real.sqrt V ≠ 0 := by positivity
      have h3 : Real.sqrt Real.pi ≠ 0 := by positivity
      generalize (q:ℝ)^(((m+1:ℕ):ℝ)/2) = Y at *
      field_simp
    rw [e] at h2
    refine h2.congr ?_
    intro n
    simp only [Function.comp]
    rw [gap_eq, ← Complex.ofReal_mul, Complex.ofReal_re]
  rcases lt_trichotomy (ovp A A ((q:ℝ)⁻¹)) (ovp B B ((q:ℝ)⁻¹)) with hlt | heq | hgt
  · set V : ℝ := 1 + ovp A A ((q:ℝ)⁻¹) + ovp B B ((q:ℝ)⁻¹) - ovp A B ((q:ℝ)⁻¹) - ovp B A ((q:ℝ)⁻¹) with hV
    obtain ⟨hV0, _, h1, h2⟩ := ineq_main hq hm A B hAB hlt V M hV hM
    refine ⟨_, lim V hV0 hV (cc_ex hq A B hlt), ?_, ?_⟩
    all_goals rw [hopt]
    all_goals set D := ovp B B ((q:ℝ)⁻¹) - ovp A A ((q:ℝ)⁻¹) with hD
    all_goals have hsV : 0 < Real.sqrt V := by positivity
    all_goals have hsq : Real.sqrt V ^ 2 = V := Real.sq_sqrt hV0.le
    all_goals have hD0 : 0 < D := by rw [hD]; linarith
    · apply mul_le_mul_of_nonneg_left _ hK0p.le
      rw [div_le_iff₀ hsV]
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, hsq]; exact h1
    · rw [← h2, mul_right_inj' hK0p.ne', div_eq_iff hsV.ne']
      constructor
      · intro h; rw [h, mul_pow, hsq]
      · intro h
        rw [← hsq, ← mul_pow] at h
        exact (pow_left_inj₀ hD0.le (by positivity) two_ne_zero).1 h
  · refine ⟨0, ?_, hoptp.le, ?_⟩
    · refine tendsto_const_nhds.congr ?_
      intro n
      have h1 := fair hq A B hAB heq n
      rw [gap_eq] at h1
      have h2 : gap (q := q) (k := m+1) A B n = 0 := by exact_mod_cast h1
      rw [h2, mul_zero]
    · constructor
      · intro h; exact absurd h hoptp.ne
      · intro h; exact absurd heq (maximizer_lt hq hm A B h).ne
  · set V : ℝ := 1 + ovp A A ((q:ℝ)⁻¹) + ovp B B ((q:ℝ)⁻¹) - ovp A B ((q:ℝ)⁻¹) - ovp B A ((q:ℝ)⁻¹) with hV
    obtain ⟨hV0, _⟩ := ineq_main hq hm B A hAB.symm hgt V M (by rw [hV]; ring) hM
    obtain ⟨c, hc1, hc2⟩ := cc_ex hq B A hgt
    have hneg : K0 * ((ovp B B ((q:ℝ)⁻¹) - ovp A A ((q:ℝ)⁻¹)) / Real.sqrt V) < 0 := by
      apply mul_neg_of_pos_of_neg hK0p
      apply div_neg_of_neg_of_pos (by linarith)
      positivity
    refine ⟨_, lim V hV0 hV ⟨c, hc2, hc1⟩, by linarith, ?_⟩
    constructor
    · intro h; linarith
    · intro h; exact absurd (maximizer_lt hq hm A B h) (not_lt.2 hgt.le)
