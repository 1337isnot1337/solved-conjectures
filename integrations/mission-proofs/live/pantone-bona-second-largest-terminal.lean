-- Archive notice added by solved-conjectures. Prove2Me accepted the following adaptation on 28 December 2026.
-- https://prove2.me/submissions/dacaa50c-477b-4d9d-a3f7-145761c50ee3
-- @garyholm combined the third-largest estimate with the second-largest corollary,
-- renamed the conclusion and imported the all-length comparison.
-- Corollary by OpenAI Codex for Cinna Davis, 27 December 2026.
-- Both inputs come from Jaaaayden's proofs in PR 3077.
-- https://github.com/1337isnot1337/solved-conjectures/pull/3077
-- https://github.com/1337isnot1337/solved-conjectures/blob/660f80b8aa75a573f1bc283cbe1c57db55e24dbc/integrations/mission-proofs/Prove2MeThirdLargestTerminalAvoidance_explicit_leading_term.lean
-- https://github.com/1337isnot1337/solved-conjectures/blob/660f80b8aa75a573f1bc283cbe1c57db55e24dbc/integrations/mission-proofs/Prove2MeSecondLargestTerminalAvoidance_explicit_leading_term.lean
-- The inherited header refers to the original contribution.
-- End of archive notice.
-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeThirdLargestTerminalAvoidance.Proof_explicit_leading_term.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 and Claude Opus 5.5 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeThirdLargestTerminalAvoidance
import Definitions.Def_Prove2MeSecondLargestTerminalAvoidance
import Theorems.Thm_Prove2MeSecondLargestTerminalAvoidance_all_pattern_lengths

open Prove2MeThirdLargestTerminalAvoidance

open scoped BigOperators

namespace Prove2MeThirdLargestTerminalAvoidance.Proof_explicit_leading_term

def extF {n : ℕ} (v : Fin (n+1)) (σ : Equiv.Perm (Fin n)) : Fin (n+1) → Fin (n+1) :=
  fun i => Fin.lastCases v (fun j => v.succAbove (σ j)) i

theorem extF_inj {n : ℕ} (v : Fin (n+1)) (σ : Equiv.Perm (Fin n)) : Function.Injective (extF v σ) := by
  intro a b h
  unfold extF at h
  induction a using Fin.lastCases with
  | last =>
    induction b using Fin.lastCases with
    | last => rfl
    | cast j =>
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
      exact absurd h.symm (Fin.succAbove_ne _ _)
  | cast i =>
    induction b using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
      exact absurd h (Fin.succAbove_ne _ _)
    | cast j =>
      simp only [Fin.lastCases_castSucc] at h
      have := σ.injective (Fin.succAbove_right_injective h)
      rw [this]

noncomputable def extP {n : ℕ} (v : Fin (n+1)) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) :=
  Equiv.ofBijective (extF v σ) ((Finite.injective_iff_bijective).mp (extF_inj v σ))

theorem extP_castSucc {n : ℕ} (v : Fin (n+1)) (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    extP v σ j.castSucc = v.succAbove (σ j) := by
  simp [extP, extF]

theorem extP_last {n : ℕ} (v : Fin (n+1)) (σ : Equiv.Perm (Fin n)) :
    extP v σ (Fin.last n) = v := by
  simp [extP, extF]

theorem extP_inj {n : ℕ} : Function.Injective (fun x : Fin (n+1) × Equiv.Perm (Fin n) => extP x.1 x.2) := by
  rintro ⟨v, σ⟩ ⟨w, τ⟩ h
  simp only at h
  have hv : v = w := by
    have := congrArg (fun p => p (Fin.last n)) h
    simpa [extP_last] using this
  subst hv
  have : σ = τ := by
    ext j
    have := congrArg (fun p => p j.castSucc) h
    simp only [extP_castSucc] at this
    rw [Fin.succAbove_right_injective this]
  rw [this]

theorem ne_last_val {n : ℕ} (p : Equiv.Perm (Fin (n+1))) (j : Fin n) :
    p j.castSucc ≠ p (Fin.last n) := fun h => (Fin.castSucc_lt_last j).ne (p.injective h)

noncomputable def stdG {n : ℕ} (p : Equiv.Perm (Fin (n+1))) (j : Fin n) : Fin n :=
  Classical.choose (Fin.exists_succAbove_eq (ne_last_val p j))

theorem stdG_spec {n : ℕ} (p : Equiv.Perm (Fin (n+1))) (j : Fin n) :
    (p (Fin.last n)).succAbove (stdG p j) = p j.castSucc :=
  Classical.choose_spec (Fin.exists_succAbove_eq (ne_last_val p j))

theorem stdG_inj {n : ℕ} (p : Equiv.Perm (Fin (n+1))) : Function.Injective (stdG p) := by
  intro a b h
  have := congrArg (p (Fin.last n)).succAbove h
  rw [stdG_spec, stdG_spec] at this
  exact Fin.castSucc_injective _ (p.injective this)

noncomputable def stdP {n : ℕ} (p : Equiv.Perm (Fin (n+1))) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (stdG p) ((Finite.injective_iff_bijective).mp (stdG_inj p))

theorem extP_stdP {n : ℕ} (p : Equiv.Perm (Fin (n+1))) : extP (p (Fin.last n)) (stdP p) = p := by
  ext i
  induction i using Fin.lastCases with
  | last => rw [extP_last]
  | cast j =>
    rw [extP_castSucc]
    simp only [stdP, Equiv.ofBijective_apply]
    rw [stdG_spec]

noncomputable def avS (m : ℕ) : Finset (Perm m) := by
  classical
  exact Finset.univ.filter (fun σ : Perm m =>
      ¬ ∃ pos : Fin (3+1) ↪o Fin m, StrictMono (fun i => σ (pos i)))

theorem avS_card (m : ℕ) : (avS m).card = increasingAvoidance m 3 := rfl

abbrev MM := (ℕ × ℕ × ℕ) →₀ ℝ
noncomputable def ee (a b c : ℕ) : MM := Finsupp.single (a,b,c) 1
noncomputable def upv : ℕ × ℕ × ℕ → MM
  | (a,b,c) => ee (a+1) b c + (match a with | 0 => 0 | a+1 => ee a (b+1) c) + (match b with | 0 => 0 | b+1 => ee a b (c+1))
noncomputable def up2v : ℕ × ℕ × ℕ → MM
  | (a,b,c) => ee (a+1) b c + (match a with | 0 => 0 | a+1 => ee a (b+1) c)
noncomputable def dnv : ℕ × ℕ × ℕ → MM
  | (a,b,c) => (match a with | 0 => 0 | a+1 => ee a b c) + (match b with | 0 => 0 | b+1 => ee (a+1) b c) + (match c with | 0 => 0 | c+1 => ee a (b+1) c)
noncomputable def pi2v : ℕ × ℕ × ℕ → MM
  | (a,b,c) => match c with | 0 => ee a b 0 | _+1 => 0
noncomputable def pi1v : ℕ × ℕ × ℕ → MM
  | (a,b,c) => match b, c with | 0, 0 => ee a 0 0 | _, _ => 0
noncomputable def UU : MM →ₗ[ℝ] MM := Finsupp.linearCombination ℝ upv
noncomputable def U2 : MM →ₗ[ℝ] MM := Finsupp.linearCombination ℝ up2v
noncomputable def DD : MM →ₗ[ℝ] MM := Finsupp.linearCombination ℝ dnv
noncomputable def P2 : MM →ₗ[ℝ] MM := Finsupp.linearCombination ℝ pi2v
noncomputable def P1 : MM →ₗ[ℝ] MM := Finsupp.linearCombination ℝ pi1v
noncomputable def BB : MM →ₗ[ℝ] MM →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ (fun c => Finsupp.lapply c)
theorem UU_ee (a b c : ℕ) : UU (ee a b c) = upv (a,b,c) := by simp [UU, ee]
theorem U2_ee (a b c : ℕ) : U2 (ee a b c) = up2v (a,b,c) := by simp [U2, ee]
theorem DD_ee (a b c : ℕ) : DD (ee a b c) = dnv (a,b,c) := by simp [DD, ee]
theorem P2_ee (a b c : ℕ) : P2 (ee a b c) = pi2v (a,b,c) := by simp [P2, ee]
theorem P1_ee (a b c : ℕ) : P1 (ee a b c) = pi1v (a,b,c) := by simp [P1, ee]
theorem BB_ee (a b c : ℕ) (y : MM) : BB (ee a b c) y = y (a,b,c) := by simp [BB, ee]
theorem ee_app (a b c a' b' c' : ℕ) : ee a b c (a',b',c') = if a = a' ∧ b = b' ∧ c = c' then 1 else 0 := by
  simp [ee, Finsupp.single_apply]
theorem MM_ext {N : Type*} [AddCommMonoid N] [Module ℝ N] (f g : MM →ₗ[ℝ] N) (h : ∀ a b c, f (ee a b c) = g (ee a b c)) : f = g := by
  apply Finsupp.lhom_ext'
  rintro ⟨a,b,c⟩
  apply LinearMap.ext_ring
  exact h a b c
theorem DU_comm : DD ∘ₗ UU = UU ∘ₗ DD + P2 := by
  apply MM_ext
  intro a b c
  rcases a with _|a <;> rcases b with _|b <;> rcases c with _|c <;>
    simp [UU_ee, DD_ee, P2_ee, upv, dnv, pi2v] <;> abel
theorem P2U : P2 ∘ₗ UU = U2 ∘ₗ P2 := by
  apply MM_ext
  intro a b c
  rcases a with _|a <;> rcases b with _|b <;> rcases c with _|c <;>
    simp [UU_ee, U2_ee, P2_ee, upv, up2v, pi2v]
theorem DU2_comm : DD ∘ₗ U2 ∘ₗ P2 = U2 ∘ₗ DD ∘ₗ P2 + P1 := by
  apply MM_ext
  intro a b c
  rcases a with _|a <;> rcases b with _|b <;> rcases c with _|c <;>
    simp [U2_ee, DD_ee, P2_ee, P1_ee, up2v, dnv, pi2v, pi1v] <;> abel
theorem P2U2 : P2 ∘ₗ U2 = U2 ∘ₗ P2 := by
  apply MM_ext
  intro a b c
  rcases a with _|a <;> rcases b with _|b <;> rcases c with _|c <;>
    simp [U2_ee, P2_ee, up2v, pi2v]
theorem BB_adj (x y : MM) : BB (UU x) y = BB x (DD y) := by
  have : BB ∘ₗ UU = (LinearMap.lcomp ℝ ℝ DD) ∘ₗ BB := by
    apply MM_ext
    intro a b c
    apply MM_ext
    intro a' b' c'
    simp only [LinearMap.comp_apply, LinearMap.lcomp_apply, UU_ee, DD_ee, BB_ee]
    rcases a with _|a <;> rcases b with _|b <;> rcases a' with _|a' <;> rcases b' with _|b' <;> rcases c' with _|c' <;>
      simp only [upv, dnv, map_add, map_zero, LinearMap.add_apply, LinearMap.zero_apply, BB_ee, Finsupp.add_apply, Finsupp.zero_apply, ee_app, true_and, and_true, false_and, and_false, if_false, if_true, reduceCtorEq] <;>
      (try split_ifs) <;> first | omega | (norm_num; done) | (exfalso; omega)
  exact LinearMap.congr_fun₂ this x y
noncomputable def T1 : MM →ₗ[ℝ] MM := Finsupp.linearCombination ℝ (fun c => ee (c.1+1) c.2.1 c.2.2)
theorem T1_ee (a b c : ℕ) : T1 (ee a b c) = ee (a+1) b c := by simp [T1, ee]
theorem P1U2 : P1 ∘ₗ U2 = T1 ∘ₗ P1 := by
  apply MM_ext
  intro a b c
  rcases a with _|a <;> rcases b with _|b <;> rcases c with _|c <;>
    simp [U2_ee, P1_ee, T1_ee, up2v, pi1v]
theorem P2_iter (i : ℕ) (x : MM) : P2 ((UU^i) x) = (U2^i) (P2 x) := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]; exact LinearMap.congr_fun P2U _
theorem P2_iter2 (i : ℕ) (x : MM) : P2 ((U2^i) x) = (U2^i) (P2 x) := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]; exact LinearMap.congr_fun P2U2 _
theorem P1_iter (i p : ℕ) : P1 ((U2^i) (ee p 0 0)) = ee (p+i) 0 0 := by
  induction i with
  | zero => simp [P1_ee, pi1v]
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply]
    have := LinearMap.congr_fun P1U2 ((U2^i) (ee p 0 0))
    simp only [LinearMap.comp_apply] at this
    rw [this, ih, T1_ee, add_assoc]
theorem D_iter (k : ℕ) (x : MM) : DD ((UU^k) x) = (UU^k) (DD x) +
    ∑ i ∈ Finset.range k, (UU^(k-1-i)) (P2 ((UU^i) x)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply]
    have := LinearMap.congr_fun DU_comm ((UU^k) x)
    simp only [LinearMap.comp_apply, LinearMap.add_apply] at this
    rw [this, ih, map_add, map_sum, Finset.sum_range_succ, add_assoc]
    congr 1
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      have hi := Finset.mem_range.mp hi
      rw [show k+1-1-i = (k-1-i)+1 by omega, pow_succ', Module.End.mul_apply]
    · simp
theorem D_iter2 (k p : ℕ) : DD ((U2^k) (ee p 0 0)) = (U2^k) (DD (ee p 0 0)) +
    ∑ i ∈ Finset.range k, (U2^(k-1-i)) (ee (p+i) 0 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply]
    have := LinearMap.congr_fun DU2_comm ((U2^k) (ee p 0 0))
    have hp : P2 (ee p 0 0) = ee p 0 0 := by simp [P2_ee, pi2v]
    simp only [LinearMap.comp_apply, LinearMap.add_apply] at this
    rw [P2_iter2, hp] at this
    rw [this, ih, map_add, map_sum, Finset.sum_range_succ, add_assoc, P1_iter]
    congr 1
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      have hi := Finset.mem_range.mp hi
      rw [show k+1-1-i = (k-1-i)+1 by omega, pow_succ', Module.End.mul_apply]
    · simp
noncomputable def RR (n p q : ℕ) : MM := (UU^(n-q)) ((U2^(q-p)) (ee p 0 0))
theorem DD_RR (n p q : ℕ) (hpq : p ≤ q) (hq : q ≤ n+1) : DD (RR (n+1) p q) =
    (if 1 ≤ p then RR n (p-1) (q-1) else 0) + ∑ x ∈ Finset.Ico p q, RR n x (q-1)
      + ∑ y ∈ Finset.Ico q (n+1), RR n p y := by
  unfold RR
  rw [D_iter, D_iter2, map_add, map_sum, Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
  congr 1
  · congr 1
    · split_ifs with h
      · obtain ⟨p, rfl⟩ : ∃ r, p = r+1 := ⟨p-1, by omega⟩
        rw [show n - (q-1) = n+1-q by omega, show q - 1 - (p+1-1) = q-(p+1) by omega]
        simp [DD_ee, dnv]
      · obtain rfl : p = 0 := by omega
        simp [DD_ee, dnv]
    · apply Finset.sum_congr rfl
      intro i hi
      have hi := Finset.mem_range.mp hi
      rw [show n - (q-1) = n+1-q by omega, show q - 1 - (p+i) = q-p-1-i by omega]
  · apply Finset.sum_congr rfl
    intro i hi
    have hi := Finset.mem_range.mp hi
    have hp : P2 (ee p 0 0) = ee p 0 0 := by simp [P2_ee, pi2v]
    rw [P2_iter, P2_iter2, hp, show n - (q+i) = n+1-q-1-i by omega, show q+i-p = i+(q-p) by omega, pow_add, Module.End.mul_apply]
def Pr2 {n : ℕ} (σ : Perm n) (p : ℕ) : Prop := ∃ i j : Fin n, i < j ∧ (σ i : ℕ) < σ j ∧ (σ j : ℕ) < p
def Pr3 {n : ℕ} (σ : Perm n) (p : ℕ) : Prop := ∃ i j k : Fin n, i < j ∧ j < k ∧ (σ i : ℕ) < σ j ∧ (σ j : ℕ) < σ k ∧ (σ k : ℕ) < p
def Pr4 {n : ℕ} (σ : Perm n) : Prop := ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ (σ i : ℕ) < σ j ∧ (σ j : ℕ) < σ k ∧ (σ k : ℕ) < σ l
theorem Pr2_mono {n : ℕ} (σ : Perm n) {p q : ℕ} (h : p ≤ q) : Pr2 σ p → Pr2 σ q := by
  rintro ⟨i,j,a,b,c⟩; exact ⟨i,j,a,b,by omega⟩
theorem Pr3_mono {n : ℕ} (σ : Perm n) {p q : ℕ} (h : p ≤ q) : Pr3 σ p → Pr3 σ q := by
  rintro ⟨i,j,k,a,b,c,d,e⟩; exact ⟨i,j,k,a,b,c,d,by omega⟩
theorem Pr3_Pr2 {n : ℕ} (σ : Perm n) {p : ℕ} : Pr3 σ p → Pr2 σ p := by
  rintro ⟨i,j,k,a,b,c,d,e⟩; exact ⟨i,j,a,c,by omega⟩
theorem ext_val {n : ℕ} (v : Fin (n+1)) (σ : Perm n) (j : Fin n) :
    ((σ j : ℕ) < v ∧ (extP v σ j.castSucc : ℕ) = σ j) ∨ ((v : ℕ) ≤ σ j ∧ (extP v σ j.castSucc : ℕ) = σ j + 1) := by
  rw [extP_castSucc]
  rcases lt_or_ge (σ j : ℕ) (v : ℕ) with h | h
  · left; refine ⟨h, ?_⟩
    rw [Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simpa using h)]; simp
  · right; refine ⟨h, ?_⟩
    rw [Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simpa using h)]; simp
theorem Pr2_ext {n : ℕ} (v : Fin (n+1)) (σ : Perm n) (p : ℕ) :
    Pr2 (extP v σ) p ↔ Pr2 σ (if (v:ℕ) < p then p-1 else p) ∨ ((v:ℕ) < p ∧ 1 ≤ (v:ℕ)) := by
  constructor
  · rintro ⟨i, j, h1, h2, h3⟩
    induction i using Fin.lastCases with
    | last => exact absurd h1 (not_lt.mpr (Fin.le_last _))
    | cast i =>
      induction j using Fin.lastCases with
      | last => rw [extP_last] at h2 h3; right; omega
      | cast j =>
        left
        have a := ext_val v σ i
        have b := ext_val v σ j
        refine ⟨i, j, by simpa using h1, by omega, ?_⟩
        split_ifs <;> omega
  · rintro (⟨i, j, h1, h2, h3⟩ | ⟨h1, h2⟩)
    · have a := ext_val v σ i
      have b := ext_val v σ j
      refine ⟨i.castSucc, j.castSucc, by simpa using h1, by omega, ?_⟩
      split_ifs at h3 <;> omega
    · have hn : 0 < n := by have := v.isLt; omega
      refine ⟨(σ.symm ⟨0, hn⟩).castSucc, Fin.last n, Fin.castSucc_lt_last _, ?_, ?_⟩
      · have a := ext_val v σ (σ.symm ⟨0, hn⟩)
        rw [extP_last]
        simp only [Equiv.apply_symm_apply] at a
        omega
      · rw [extP_last]; exact h1
theorem Pr3_ext {n : ℕ} (v : Fin (n+1)) (σ : Perm n) (p : ℕ) :
    Pr3 (extP v σ) p ↔ Pr3 σ (if (v:ℕ) < p then p-1 else p) ∨ ((v:ℕ) < p ∧ Pr2 σ v) := by
  constructor
  · rintro ⟨i, j, k, h1, h1', h2, h2', h3⟩
    induction j using Fin.lastCases with
    | last => exact absurd h1' (not_lt.mpr (Fin.le_last _))
    | cast j =>
    induction i using Fin.lastCases with
    | last => exact absurd h1 (not_lt.mpr (Fin.le_last _))
    | cast i =>
      have a := ext_val v σ i
      have b := ext_val v σ j
      induction k using Fin.lastCases with
      | last => rw [extP_last] at h2' h3; right; exact ⟨h3, i, j, by simpa using h1, by omega, by omega⟩
      | cast k =>
        left
        have c := ext_val v σ k
        refine ⟨i, j, k, by simpa using h1, by simpa using h1', by omega, by omega, ?_⟩
        split_ifs <;> omega
  · rintro (⟨i, j, k, h1, h1', h2, h2', h3⟩ | ⟨h1, i, j, h2, h3, h4⟩)
    · have a := ext_val v σ i
      have b := ext_val v σ j
      have c := ext_val v σ k
      refine ⟨i.castSucc, j.castSucc, k.castSucc, by simpa using h1, by simpa using h1', by omega, by omega, ?_⟩
      split_ifs at h3 <;> omega
    · have a := ext_val v σ i
      have b := ext_val v σ j
      refine ⟨i.castSucc, j.castSucc, Fin.last n, by simpa using h2, Fin.castSucc_lt_last _, by omega, ?_, ?_⟩
      · rw [extP_last]; omega
      · rw [extP_last]; exact h1
theorem Pr4_ext {n : ℕ} (v : Fin (n+1)) (σ : Perm n) :
    Pr4 (extP v σ) ↔ Pr4 σ ∨ Pr3 σ v := by
  constructor
  · rintro ⟨i, j, k, l, h1, h1', h1'', h2, h2', h2''⟩
    induction k using Fin.lastCases with
    | last => exact absurd h1'' (not_lt.mpr (Fin.le_last _))
    | cast k =>
    induction j using Fin.lastCases with
    | last => exact absurd h1' (not_lt.mpr (Fin.le_last _))
    | cast j =>
    induction i using Fin.lastCases with
    | last => exact absurd h1 (not_lt.mpr (Fin.le_last _))
    | cast i =>
      have a := ext_val v σ i
      have b := ext_val v σ j
      have c := ext_val v σ k
      induction l using Fin.lastCases with
      | last => rw [extP_last] at h2''; right; exact ⟨i, j, k, by simpa using h1, by simpa using h1', by omega, by omega, by omega⟩
      | cast l =>
        left
        have d := ext_val v σ l
        exact ⟨i, j, k, l, by simpa using h1, by simpa using h1', by simpa using h1'', by omega, by omega, by omega⟩
  · rintro (⟨i, j, k, l, h1, h1', h1'', h2, h2', h2''⟩ | ⟨i, j, k, h1, h1', h2, h3, h4⟩)
    · have a := ext_val v σ i
      have b := ext_val v σ j
      have c := ext_val v σ k
      have d := ext_val v σ l
      exact ⟨i.castSucc, j.castSucc, k.castSucc, l.castSucc, by simpa using h1, by simpa using h1', by simpa using h1'', by omega, by omega, by omega⟩
    · have a := ext_val v σ i
      have b := ext_val v σ j
      have c := ext_val v σ k
      refine ⟨i.castSucc, j.castSucc, k.castSucc, Fin.last n, by simpa using h1, by simpa using h1', Fin.castSucc_lt_last _, by omega, by omega, ?_⟩
      rw [extP_last]; omega
def Gd {n : ℕ} (σ : Perm n) (p q : ℕ) : Prop := ¬ Pr4 σ ∧ ¬ Pr3 σ q ∧ ¬ Pr2 σ p
theorem Gd_low {n : ℕ} (v : Fin (n+1)) (σ : Perm n) (p q : ℕ) (hpq : p ≤ q) (hv : (v:ℕ) < q) :
    Gd (extP v σ) p q ↔ (((v:ℕ) = 0 ∨ p ≤ v) ∧ Gd σ (if (v:ℕ) = 0 then p-1 else v) (q-1)) := by
  unfold Gd
  rw [Pr4_ext, Pr3_ext, Pr2_ext, if_pos hv]
  have m1 := @Pr3_Pr2 n σ v
  have hz : (v:ℕ) = 0 → ¬ Pr2 σ v := by
    intro h; rintro ⟨i,j,a,b,c⟩; omega
  by_cases h0 : (v:ℕ) = 0
  · rw [if_pos h0]
    have hz := hz h0
    by_cases hp : (v:ℕ) < p
    · rw [if_pos hp]
      have : ¬ (1 ≤ (v:ℕ)) := by omega
      tauto
    · rw [if_neg hp, show p - 1 = p by omega]; tauto
  · rw [if_neg h0]
    by_cases hp : (v:ℕ) < p
    · have : 1 ≤ (v:ℕ) := by omega
      have : ¬ (p ≤ (v:ℕ)) := by omega
      tauto
    · rw [if_neg hp]
      have m2 := @Pr2_mono n σ p v (by omega)
      have : p ≤ (v:ℕ) := by omega
      tauto
theorem Gd_high {n : ℕ} (v : Fin (n+1)) (σ : Perm n) (p q : ℕ) (hpq : p ≤ q) (hv : q ≤ (v:ℕ)) :
    Gd (extP v σ) p q ↔ Gd σ p v := by
  unfold Gd
  rw [Pr4_ext, Pr3_ext, Pr2_ext, if_neg (by omega), if_neg (by omega)]
  have m1 := @Pr3_mono n σ q v hv
  have h1 : ¬ ((v:ℕ) < q) := by omega
  have h2 : ¬ ((v:ℕ) < p) := by omega
  tauto
noncomputable def cG (n p q : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun σ : Perm n => Gd σ p q)).card
theorem cG_split (n p q : ℕ) : cG (n+1) p q = ∑ v : Fin (n+1), (by
    classical exact (Finset.univ.filter (fun σ : Perm n => Gd (extP v σ) p q)).card) := by
  classical
  unfold cG
  let e : Fin (n+1) × Perm n → Perm (n+1) := fun x => extP x.1 x.2
  have he : Function.Injective e := extP_inj
  have hs : Function.Surjective e := fun p => ⟨(p (Fin.last n), stdP p), extP_stdP p⟩
  have : (Finset.univ.filter (fun σ : Perm (n+1) => Gd σ p q)) = (Finset.univ.filter (fun x : Fin (n+1) × Perm n => Gd (e x) p q)).image e := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h; obtain ⟨x, rfl⟩ := hs σ; exact ⟨x, h, rfl⟩
    · rintro ⟨x, h, rfl⟩; exact h
  rw [this, Finset.card_image_of_injective _ he]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x : Fin (n+1) × Perm n => x.1) (t := Finset.univ) (by intro x _; simp)]
  apply Finset.sum_congr rfl
  intro v _
  symm
  apply Finset.card_bij (fun σ _ => (v, σ))
  · intro σ h; simpa [e] using h
  · intro a _ b _ h; simpa using h
  · rintro ⟨w, σ⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    obtain ⟨h1, rfl⟩ := h
    exact ⟨σ, by simpa [e] using h1, rfl⟩
theorem cG_rec (n p q : ℕ) (hpq : p ≤ q) (hq : q ≤ n+1) : cG (n+1) p q =
    (if 1 ≤ p then cG n (p-1) (q-1) else 0) + ∑ x ∈ Finset.Ico p q, cG n x (q-1) + ∑ y ∈ Finset.Ico q (n+1), cG n p y := by
  classical
  rw [cG_split]
  have h1 : ∀ v : Fin (n+1), (Finset.univ.filter (fun σ : Perm n => Gd (extP v σ) p q)).card =
      (fun v : ℕ => if v < q then (if v = 0 ∨ p ≤ v then cG n (if v = 0 then p-1 else v) (q-1) else 0) else cG n p v) (v:ℕ) := by
    intro v
    simp only
    split_ifs with a b c <;> (try unfold cG)
    · congr 1; apply Finset.filter_congr; intro σ _
      rw [Gd_low v σ p q hpq a, if_pos c]; tauto
    · congr 1; apply Finset.filter_congr; intro σ _
      rw [Gd_low v σ p q hpq a, if_neg c]; tauto
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro σ _
      rw [Gd_low v σ p q hpq a]; tauto
    · congr 1; apply Finset.filter_congr; intro σ _
      rw [Gd_high v σ p q hpq (by omega)]
  have h2 := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin (n+1))) = Finset.univ) (fun v _ => h1 v)
  refine Eq.trans ?_ (h2.trans ?_)
  · apply Finset.sum_congr rfl; intro v _; congr!
  rw [Fin.sum_univ_eq_sum_range (fun v : ℕ => if v < q then (if v = 0 ∨ p ≤ v then cG n (if v = 0 then p-1 else v) (q-1) else 0) else cG n p v),
    Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le q) hq]
  congr 1
  · rcases Nat.eq_zero_or_pos p with h0 | h0
    · subst h0
      simp only [show ¬ (1 ≤ 0) by omega, if_false, zero_add]
      apply Finset.sum_congr rfl
      intro x hx
      have hx := Finset.mem_Ico.mp hx
      rw [if_pos hx.2, if_pos (by omega)]
      split_ifs with h <;> simp_all
    · rw [← Finset.sum_Ico_consecutive _ (Nat.zero_le p) hpq, if_pos (show 1 ≤ p from h0)]
      congr 1
      · rw [Finset.sum_eq_single 0]
        · rw [if_pos (by omega)]; simp
        · intro b hb hb0
          have hb := Finset.mem_Ico.mp hb
          rw [if_pos (by omega), if_neg (by omega)]
        · intro h; exact absurd (Finset.mem_Ico.mpr ⟨le_refl 0, h0⟩) h
      · apply Finset.sum_congr rfl
        intro x hx
        have hx := Finset.mem_Ico.mp hx
        rw [if_pos hx.2, if_pos (by omega), if_neg (by omega)]
  · apply Finset.sum_congr rfl
    intro x hx
    have hx := Finset.mem_Ico.mp hx
    rw [if_neg (by omega)]
theorem cG_main (n : ℕ) : ∀ p q : ℕ, p ≤ q → q ≤ n → (cG n p q : ℝ) = BB ((UU^n) (ee 0 0 0)) (RR n p q) := by
  induction n with
  | zero =>
    intro p q h1 h2
    obtain rfl : q = 0 := by omega
    obtain rfl : p = 0 := by omega
    have : cG 0 0 0 = 1 := by
      classical
      unfold cG
      rw [Finset.filter_true_of_mem]
      · simp
      · intro σ _
        refine ⟨?_, ?_, ?_⟩
        · rintro ⟨i, _⟩; exact i.elim0
        · rintro ⟨i, _⟩; exact i.elim0
        · rintro ⟨i, _⟩; exact i.elim0
    rw [this]
    simp [RR, BB_ee, ee_app]
  | succ n ih =>
    intro p q h1 h2
    rw [pow_succ', Module.End.mul_apply, BB_adj, DD_RR n p q h1 h2, cG_rec n p q h1 h2, map_add, map_add, map_sum, map_sum]
    push_cast
    congr 1
    · congr 1
      · split_ifs with h
        · exact ih _ _ (by omega) (by omega)
        · simp
      · apply Finset.sum_congr rfl
        intro x hx
        have hx := Finset.mem_Ico.mp hx
        exact ih _ _ (by omega) (by omega)
    · apply Finset.sum_congr rfl
      intro x hx
      have hx := Finset.mem_Ico.mp hx
      exact ih _ _ (by omega) (by omega)
theorem mom_int (b : ℝ) (hb : 0 < b) (k : ℕ) : MeasureTheory.Integrable (fun x : ℝ => x^k * Real.exp (-b * x^2)) := by
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have := integrable_rpow_mul_exp_neg_mul_sq hb (s := (k:ℝ)) (by linarith)
  simpa [Real.rpow_natCast] using this
theorem mom_rec (b : ℝ) (hb : 0 < b) (k : ℕ) : ∫ x : ℝ, x^(k+2) * Real.exp (-b * x^2) =
    ((k:ℝ)+1)/(2*b) * ∫ x : ℝ, x^k * Real.exp (-b * x^2) := by
  have h := MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable (f := fun x : ℝ => x^(k+1) * Real.exp (-b*x^2))
    (f' := fun x : ℝ => ((k:ℝ)+1) * (x^k * Real.exp (-b*x^2)) - (2*b) * (x^(k+2) * Real.exp (-b*x^2)))
    (by
      intro x
      have h1 : HasDerivAt (fun x : ℝ => x^(k+1)) (((k+1:ℕ):ℝ) * x^k) x := by simpa using hasDerivAt_pow (k+1) x
      have h2 : HasDerivAt (fun x : ℝ => Real.exp (-b*x^2)) (Real.exp (-b*x^2) * (-b * (2*x))) x := by
        have := ((hasDerivAt_pow 2 x).const_mul (-b)).exp
        simpa using this
      exact (h1.mul h2).congr_deriv (by push_cast; ring))
    (((mom_int b hb k).const_mul _).sub ((mom_int b hb (k+2)).const_mul _)) (mom_int b hb (k+1))
  rw [MeasureTheory.integral_sub ((mom_int b hb k).const_mul _) ((mom_int b hb (k+2)).const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at h
  have hb' := hb.ne'
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
  linarith
theorem lin3 (f g h : ℝ → ℝ) (a b c : ℝ) (hf : MeasureTheory.Integrable f) (hg : MeasureTheory.Integrable g) (hh : MeasureTheory.Integrable h) :
    ∫ x, (a * f x - b * g x + c * h x) = a * (∫ x, f x) - b * (∫ x, g x) + c * ∫ x, h x := by
  have h1 := MeasureTheory.integral_add ((hf.const_mul a).sub (hg.const_mul b)) (hh.const_mul c)
  have h2 := MeasureTheory.integral_sub (hf.const_mul a) (hg.const_mul b)
  simp only [Pi.sub_apply] at h1
  rw [h1, h2, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
theorem mom0 (b : ℝ) : ∫ x : ℝ, x^0 * Real.exp (-b * x^2) = Real.sqrt (Real.pi / b) := by
  simpa using integral_gaussian b
noncomputable def LL (p : ℝ × ℝ) : ℝ := Real.exp (-(p.1^2+p.2^2+(p.1-p.2)^2)/9) * (p.1^2*p.2^2*(p.1-p.2)^2)
noncomputable def bdd (c : ℝ) (p : ℝ × ℝ) : ℝ := Real.exp (-c*(p.1^2+p.2^2)) * (p.1^2*p.2^2*(p.1-p.2)^2)
theorem bdd_int (c : ℝ) (hc : 0 < c) : MeasureTheory.Integrable (bdd c) := by
  have h1 := (mom_int c hc 4).mul_prod (mom_int c hc 2)
  have h2 := (mom_int c hc 3).mul_prod (mom_int c hc 3)
  have h3 := (mom_int c hc 2).mul_prod (mom_int c hc 4)
  have := (h1.sub (h2.const_mul 2)).add h3
  apply this.congr
  filter_upwards with p
  simp only [Pi.add_apply, Pi.sub_apply, bdd]
  rw [show -c*(p.1^2+p.2^2) = -c*p.1^2 + -c*p.2^2 by ring, Real.exp_add]
  ring
theorem LL_int : MeasureTheory.Integrable LL := by
  apply (bdd_int (1/9) (by norm_num)).mono' (by unfold LL; fun_prop)
  filter_upwards with p
  unfold LL bdd
  rw [Real.norm_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg (p.1-p.2)]
theorem LL_val : ∫ p : ℝ × ℝ, LL p = 243 * Real.sqrt 3 * Real.pi / 2 := by
  have h := MeasureTheory.integral_prod_symm (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ)) (ν := (MeasureTheory.volume : MeasureTheory.Measure ℝ)) LL LL_int
  rw [← MeasureTheory.Measure.volume_eq_prod] at h
  rw [h]
  have h2 : ∀ y : ℝ, ∫ x : ℝ, LL (x,y) = ∫ u : ℝ, LL (u + y/2, y) := fun y =>
    (MeasureTheory.integral_add_right_eq_self (fun x : ℝ => LL (x,y)) (y/2)).symm
  have hb : (0:ℝ) < 2/9 := by norm_num
  have hb' : (0:ℝ) < 1/6 := by norm_num
  set M0 := ∫ x : ℝ, x^0 * Real.exp (-(2/9:ℝ) * x^2) with hM0
  set m0 := ∫ x : ℝ, x^0 * Real.exp (-(1/6:ℝ) * x^2) with hm0
  have h3 : ∀ y : ℝ, ∫ u : ℝ, LL (u + y/2, y) = (243/16 * M0) * (y^2 * Real.exp (-(1/6:ℝ) * y^2))
      - (9/8 * M0) * (y^4 * Real.exp (-(1/6:ℝ) * y^2)) + (1/16 * M0) * (y^6 * Real.exp (-(1/6:ℝ) * y^2)) := by
    intro y
    have e : ∀ u : ℝ, LL (u + y/2, y) = (y^2 * Real.exp (-(1/6:ℝ) * y^2)) * (u^4 * Real.exp (-(2/9:ℝ) * u^2))
      - (y^4/2 * Real.exp (-(1/6:ℝ) * y^2)) * (u^2 * Real.exp (-(2/9:ℝ) * u^2))
      + (y^6/16 * Real.exp (-(1/6:ℝ) * y^2)) * (u^0 * Real.exp (-(2/9:ℝ) * u^2)) := by
      intro u
      unfold LL
      simp only
      rw [show -((u+y/2)^2+y^2+(u+y/2-y)^2)/9 = -(1/6:ℝ) * y^2 + -(2/9:ℝ) * u^2 by ring, Real.exp_add]
      ring
    simp_rw [e]
    rw [lin3 _ _ _ _ _ _ (mom_int _ hb 4) (mom_int _ hb 2) (mom_int _ hb 0)]
    have M2' : ∫ x : ℝ, x^2 * Real.exp (-(2/9:ℝ) * x^2) = 9/4 * M0 := by
      have := mom_rec (2/9) hb 0
      rw [this, hM0]; norm_num
    have M4' : ∫ x : ℝ, x^4 * Real.exp (-(2/9:ℝ) * x^2) = 243/16 * M0 := by
      have := mom_rec (2/9) hb 2
      rw [this, M2']; push_cast; ring
    rw [M2', M4', ← hM0]
    ring
  simp_rw [h2, h3]
  rw [lin3 _ _ _ _ _ _ (mom_int _ hb' 2) (mom_int _ hb' 4) (mom_int _ hb' 6)]
  have m2' : ∫ x : ℝ, x^2 * Real.exp (-(1/6:ℝ) * x^2) = 3 * m0 := by
    have := mom_rec (1/6) hb' 0
    rw [this, hm0]; norm_num
  have m4' : ∫ x : ℝ, x^4 * Real.exp (-(1/6:ℝ) * x^2) = 27 * m0 := by
    have := mom_rec (1/6) hb' 2
    rw [this, m2']; push_cast; ring
  have m6' : ∫ x : ℝ, x^6 * Real.exp (-(1/6:ℝ) * x^2) = 405 * m0 := by
    have := mom_rec (1/6) hb' 4
    rw [this, m4']; push_cast; ring
  rw [m2', m4', m6']
  have hp : M0 * m0 = 3 * Real.sqrt 3 * Real.pi := by
    rw [hM0, hm0, mom0, mom0, ← Real.sqrt_mul (by positivity)]
    rw [show Real.pi / (2/9) * (Real.pi / (1/6)) = 3 * (3*Real.pi)^2 by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by positivity)]
    ring
  linear_combination (81/2) * hp
noncomputable def GG (p : ℝ × ℝ) : ℝ := 3 + 2*Real.cos p.1 + 2*Real.cos p.2 + 2*Real.cos (p.1-p.2)
noncomputable def VV (p : ℝ × ℝ) : ℝ := (2-2*Real.cos p.1)*(2-2*Real.cos p.2)*(2-2*Real.cos (p.1-p.2))
def SQ : Set (ℝ × ℝ) := Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi
noncomputable def JJ (n : ℕ) : ℝ := ∫ p in SQ, GG p ^ n * VV p
theorem two_cos_le (x : ℝ) : 2 - 2*Real.cos x ≤ x^2 := by
  have := @Real.one_sub_sq_div_two_le_cos x
  linarith
theorem two_cos_nn (x : ℝ) : 0 ≤ 2 - 2*Real.cos x := by
  have := Real.cos_le_one x
  linarith
theorem VV_nn (p : ℝ × ℝ) : 0 ≤ VV p := mul_nonneg (mul_nonneg (two_cos_nn _) (two_cos_nn _)) (two_cos_nn _)
theorem VV_le (p : ℝ × ℝ) : VV p ≤ p.1^2*p.2^2*(p.1-p.2)^2 := by
  unfold VV
  exact mul_le_mul (mul_le_mul (two_cos_le _) (two_cos_le _) (two_cos_nn _) (by positivity)) (two_cos_le _) (two_cos_nn _) (by positivity)
theorem GG_nn (p : ℝ × ℝ) : 0 ≤ GG p := by
  unfold GG
  rw [Real.cos_sub]
  have h1 := Real.sin_sq_add_cos_sq p.1
  have h2 := Real.sin_sq_add_cos_sq p.2
  nlinarith [sq_nonneg (1 + Real.cos p.1 + Real.cos p.2), sq_nonneg (Real.sin p.1 + Real.sin p.2)]
theorem GG_le (p : ℝ × ℝ) (hp : p ∈ SQ) : GG p / 9 ≤ Real.exp (-(4/(9*Real.pi^2)) * (p.1^2+p.2^2)) := by
  obtain ⟨h1, h2⟩ := hp
  have c1 := Real.cos_le_one_sub_mul_cos_sq (abs_le.mpr h1)
  have c2 := Real.cos_le_one_sub_mul_cos_sq (abs_le.mpr h2)
  have c3 := Real.cos_le_one (p.1-p.2)
  refine le_trans ?_ (Real.add_one_le_exp _)
  unfold GG
  have e : -(4/(9*Real.pi^2)) * (p.1^2+p.2^2) = -(2/9) * (2/Real.pi^2*p.1^2) - (2/9) * (2/Real.pi^2*p.2^2) := by
    have := Real.pi_pos
    field_simp
    ring
  rw [e]
  linarith
noncomputable def FF (n : ℕ) (p : ℝ × ℝ) : ℝ := SQ.indicator (fun p => (GG p / 9)^n * VV p) p
theorem SQ_meas : MeasurableSet SQ := measurableSet_Icc.prod measurableSet_Icc
theorem scaled_eq (n : ℕ) (hn : 1 ≤ n) : (n:ℝ)^4 * JJ n / 9^n =
    ∫ p : ℝ × ℝ, (n:ℝ)^3 * FF n ((1/Real.sqrt n) • p) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  rw [MeasureTheory.integral_const_mul, MeasureTheory.Measure.integral_comp_smul]
  have h2 : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  rw [h2]
  have h3 : |((1/Real.sqrt (n:ℝ))^2)⁻¹| = (n:ℝ) := by
    rw [div_pow, Real.sq_sqrt hn0.le]; simp
  have h4 : ∫ p : ℝ × ℝ, FF n p = JJ n / 9^n := by
    unfold FF JJ
    rw [MeasureTheory.integral_indicator SQ_meas, ← MeasureTheory.integral_div]
    congr 1
    ext p
    rw [div_pow]; ring
  rw [h3, h4, smul_eq_mul]
  ring
theorem cos_lim (t : ℝ) : Filter.Tendsto (fun n : ℕ => (n:ℝ) * (2 - 2*Real.cos (1/Real.sqrt n * t))) Filter.atTop (nhds (t^2)) := by
  have h0 : Filter.Tendsto (fun n : ℕ => 1/Real.sqrt (n:ℝ)) Filter.atTop (nhds 0) := by
    apply Filter.Tendsto.div_atTop tendsto_const_nhds
    exact Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hl : Filter.Tendsto (fun n : ℕ => t^2 - (5/48) * t^4 * (1/Real.sqrt (n:ℝ))^2) Filter.atTop (nhds (t^2)) := by
    simpa using (((h0.pow 2).const_mul ((5/48) * t^4)).const_sub (t^2))
  have hsm : ∀ᶠ n : ℕ in Filter.atTop, |1/Real.sqrt (n:ℝ) * t| < 1 := by
    have : Filter.Tendsto (fun n : ℕ => |1/Real.sqrt (n:ℝ) * t|) Filter.atTop (nhds 0) := by
      simpa using (h0.mul_const t).abs
    exact this.eventually (gt_mem_nhds (by norm_num))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [Filter.eventually_ge_atTop 1, hsm] with n hn hs
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have hq : (1/Real.sqrt (n:ℝ))^2 = 1/n := by rw [div_pow, Real.sq_sqrt hn0.le]; simp
    have hb := Real.cos_bound hs.le
    set x := 1/Real.sqrt (n:ℝ) * t with hx
    have hx2 : x^2 = t^2/n := by rw [hx, mul_pow, hq]; ring
    have hx4 : |x|^4 = t^4/n^2 := by
      rw [show |x|^4 = (|x|^2)^2 by ring, sq_abs, hx2]; ring
    rw [hx4, hx2] at hb
    have hb := (abs_le.mp hb).2
    have h1 : (n:ℝ) * (2 - 2*Real.cos x) ≥ n * (2 - 2*(1 - t^2/n/2 + t^4/n^2*(5/96))) := by
      apply mul_le_mul_of_nonneg_left _ hn0.le
      linarith
    refine le_trans (le_of_eq ?_) h1
    rw [hq]; field_simp; ring
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have hq : (1/Real.sqrt (n:ℝ))^2 = 1/n := by rw [div_pow, Real.sq_sqrt hn0.le]; simp
    have := mul_le_mul_of_nonneg_left (two_cos_le (1/Real.sqrt n * t)) hn0.le
    refine this.trans (le_of_eq ?_)
    rw [mul_pow, hq]; field_simp
theorem JJ_lim : Filter.Tendsto (fun n : ℕ => (n:ℝ)^4 * JJ n / 9^n) Filter.atTop (nhds (∫ p, LL p)) := by
  have hpi := Real.pi_pos
  have hc : 0 < 4/(9*Real.pi^2) := by positivity
  have key : Filter.Tendsto (fun n : ℕ => ∫ p : ℝ × ℝ, (n:ℝ)^3 * FF n ((1/Real.sqrt n) • p)) Filter.atTop (nhds (∫ p, LL p)) := by
    apply MeasureTheory.tendsto_integral_of_dominated_convergence (bdd (4/(9*Real.pi^2))) _ (bdd_int _ hc)
    · intro n
      filter_upwards with p
      rcases Nat.eq_zero_or_pos n with h0 | hn
      · subst h0
        simp only [Nat.cast_zero]
        norm_num
        unfold bdd; positivity
      have hn0 : (0:ℝ) < n := by exact_mod_cast hn
      have hq : (1/Real.sqrt (n:ℝ))^2 = 1/n := by rw [div_pow, Real.sq_sqrt hn0.le]; simp
      set r := 1/Real.sqrt (n:ℝ) with hr
      unfold FF
      by_cases hm : r • p ∈ SQ
      · rw [Set.indicator_of_mem hm]
        have hG := GG_nn (r • p)
        have hV := VV_nn (r • p)
        rw [Real.norm_of_nonneg (by positivity)]
        have g1 := pow_le_pow_left₀ (by positivity) (GG_le _ hm) n
        have g2 := VV_le (r • p)
        rw [← Real.exp_nat_mul] at g1
        have e1 : (n:ℝ) * (-(4/(9*Real.pi^2)) * ((r • p).1^2+(r • p).2^2)) = -(4/(9*Real.pi^2)) * (p.1^2+p.2^2) := by
          simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, hq]
          field_simp
        have e2 : (r • p).1^2*(r • p).2^2*((r • p).1-(r • p).2)^2 = (1/(n:ℝ))^3 * (p.1^2*p.2^2*(p.1-p.2)^2) := by
          simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          rw [← hq]; ring
        rw [e1] at g1
        rw [e2] at g2
        have g3 := mul_le_mul g1 g2 hV (Real.exp_pos _).le
        have g4 := mul_le_mul_of_nonneg_left g3 (show (0:ℝ) ≤ (n:ℝ)^3 by positivity)
        refine g4.trans (le_of_eq ?_)
        unfold bdd
        field_simp
      · rw [Set.indicator_of_notMem hm]
        simp only [mul_zero, norm_zero]
        unfold bdd; positivity
    · filter_upwards with p
      have h1 := cos_lim p.1
      have h2 := cos_lim p.2
      have h3 := cos_lim (p.1-p.2)
      have hV := (h1.mul h2).mul h3
      have hE := Real.tendsto_one_add_pow_exp_of_tendsto (g := fun n : ℕ => -((2 - 2*Real.cos (1/Real.sqrt n * p.1)) + (2 - 2*Real.cos (1/Real.sqrt n * p.2)) + (2 - 2*Real.cos (1/Real.sqrt n * (p.1-p.2))))/9)
        (t := -(p.1^2+p.2^2+(p.1-p.2)^2)/9) (by
          have := (((h1.add h2).add h3).neg).div_const 9
          refine this.congr (fun n => ?_)
          ring)
      have hall := hE.mul hV
      unfold LL
      refine hall.congr' ?_
      have h0 : Filter.Tendsto (fun n : ℕ => 1/Real.sqrt (n:ℝ)) Filter.atTop (nhds 0) := by
        apply Filter.Tendsto.div_atTop tendsto_const_nhds
        exact Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      have s : ∀ t : ℝ, ∀ᶠ n : ℕ in Filter.atTop, |1/Real.sqrt (n:ℝ) * t| < Real.pi := by
        intro t
        have : Filter.Tendsto (fun n : ℕ => |1/Real.sqrt (n:ℝ) * t|) Filter.atTop (nhds 0) := by
          simpa using (h0.mul_const t).abs
        exact this.eventually (gt_mem_nhds hpi)
      filter_upwards [s p.1, s p.2] with n s1 s2
      have hm : (1/Real.sqrt (n:ℝ)) • p ∈ SQ := ⟨abs_le.mp s1.le, abs_le.mp s2.le⟩
      unfold FF
      rw [Set.indicator_of_mem hm]
      unfold GG VV
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rw [← mul_sub]
      ring
    · intro n
      apply MeasureTheory.AEStronglyMeasurable.const_mul
      apply Measurable.aestronglyMeasurable
      unfold FF
      apply Measurable.comp (g := SQ.indicator (fun p => (GG p / 9)^n * VV p)) _ (by fun_prop)
      apply Measurable.indicator _ SQ_meas
      unfold GG VV
      fun_prop
  apply key.congr'
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact (scaled_eq n hn).symm
noncomputable def zz (a : ℝ) : ℂ := Complex.exp (a * Complex.I)
theorem zz_cont : Continuous zz := by unfold zz; fun_prop
theorem zz_re (a : ℝ) : (zz a).re = Real.cos a := by unfold zz; exact Complex.exp_ofReal_mul_I_re a
theorem zz_im (a : ℝ) : (zz a).im = Real.sin a := by unfold zz; exact Complex.exp_ofReal_mul_I_im a
def AA (z w : ℂ) (i j k : ℕ) : ℂ := z^i*w^j - z^j*w^i + z^j*w^k - z^k*w^j + z^k*w^i - z^i*w^k
noncomputable def Ev (z w : ℂ) : MM →ₗ[ℝ] ℂ := Finsupp.linearCombination ℝ (fun c => AA z w (c.1+c.2.1+c.2.2+2) (c.2.1+c.2.2+1) c.2.2)
theorem Ev_ee (z w : ℂ) (a b c : ℕ) : Ev z w (ee a b c) = AA z w (a+b+c+2) (b+c+1) c := by simp [Ev, ee]
theorem Ev_UU (z w : ℂ) (x : MM) : Ev z w (UU x) = (z+w+1) * Ev z w x := by
  have : Ev z w ∘ₗ UU = (LinearMap.mulLeft ℝ (z+w+1)) ∘ₗ Ev z w := by
    apply MM_ext
    intro a b c
    rcases a with _|a <;> rcases b with _|b <;>
      simp only [LinearMap.comp_apply, UU_ee, upv, map_add, map_zero, Ev_ee, LinearMap.mulLeft_apply, AA] <;> ring
  exact LinearMap.congr_fun this x
theorem Ev_iter (z w : ℂ) (n : ℕ) (x : MM) : Ev z w ((UU^n) x) = (z+w+1)^n * Ev z w x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Module.End.mul_apply, Ev_UU, ih]; ring
theorem AA_del (z w : ℂ) : AA z w 2 1 0 = (z-w)*(z-1)*(w-1) := by unfold AA; ring
theorem e1_sq (p : ℝ × ℝ) : ‖zz p.1 + zz p.2 + 1‖^2 = GG p := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, zz_re, zz_im, Complex.one_re, Complex.one_im]
  unfold GG
  rw [Real.cos_sub]
  linear_combination Real.sin_sq_add_cos_sq p.1 + Real.sin_sq_add_cos_sq p.2
theorem del_sq (p : ℝ × ℝ) : ‖AA (zz p.1) (zz p.2) 2 1 0‖^2 = VV p := by
  rw [AA_del, norm_mul, norm_mul, mul_pow, mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, zz_re, zz_im, Complex.one_re, Complex.one_im]
  unfold VV
  rw [Real.cos_sub]
  have h1 := Real.sin_sq_add_cos_sq p.1
  have h2 := Real.sin_sq_add_cos_sq p.2
  have a1 : (Real.cos p.1 - 1) * (Real.cos p.1 - 1) + (Real.sin p.1 - 0) * (Real.sin p.1 - 0) = 2 - 2*Real.cos p.1 := by linear_combination h1
  have a2 : (Real.cos p.2 - 1) * (Real.cos p.2 - 1) + (Real.sin p.2 - 0) * (Real.sin p.2 - 0) = 2 - 2*Real.cos p.2 := by linear_combination h2
  have a3 : (Real.cos p.1 - Real.cos p.2) * (Real.cos p.1 - Real.cos p.2) + (Real.sin p.1 - Real.sin p.2) * (Real.sin p.1 - Real.sin p.2) = 2 - 2*(Real.cos p.1*Real.cos p.2 + Real.sin p.1*Real.sin p.2) := by linear_combination h1 + h2
  rw [a1, a2, a3]; ring
theorem F1 (i j : ℕ) : ∫ a in Set.Icc (-Real.pi) Real.pi, (starRingEnd ℂ) (zz a^i) * zz a^j = if i = j then 2*(Real.pi:ℂ) else 0 := by
  have hpi := Real.pi_pos
  have e : ∀ a : ℝ, (starRingEnd ℂ) (zz a^i) * zz a^j = Complex.exp ((((j:ℂ)-i)*Complex.I) * a) := by
    intro a
    unfold zz
    rw [map_pow, ← Complex.exp_conj, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  simp_rw [e]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  split_ifs with h
  · subst h; simp; ring
  · have hne : ((j:ℂ)-i) ≠ 0 := by
      intro h0; apply h; have : (j:ℂ) = i := sub_eq_zero.mp h0
      exact_mod_cast this.symm
    rw [integral_exp_mul_complex (mul_ne_zero hne Complex.I_ne_zero)]
    rw [div_eq_zero_iff]; left
    rw [sub_eq_zero, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨(j:ℤ)-i, ?_⟩
    push_cast; ring
theorem SQ_int (f : ℝ × ℝ → ℂ) (hf : Continuous f) : MeasureTheory.IntegrableOn f SQ :=
  hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
theorem F2 (i k j m : ℕ) : ∫ p in SQ, (starRingEnd ℂ) (zz p.1^i * zz p.2^k) * (zz p.1^j * zz p.2^m) = if i = j ∧ k = m then 4*(Real.pi:ℂ)^2 else 0 := by
  have h := MeasureTheory.setIntegral_prod_mul (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ)) (ν := (MeasureTheory.volume : MeasureTheory.Measure ℝ)) (fun a : ℝ => (starRingEnd ℂ) (zz a^i) * zz a^j) (fun a : ℝ => (starRingEnd ℂ) (zz a^k) * zz a^m) (Set.Icc (-Real.pi) Real.pi) (Set.Icc (-Real.pi) Real.pi)
  rw [F1, F1, ← MeasureTheory.Measure.volume_eq_prod] at h
  unfold SQ
  refine Eq.trans ?_ (h.trans ?_)
  · congr 1; ext p; simp only [map_mul]; ring
  · split_ifs <;> first | (exfalso; omega) | (simp; done) | ring
def sg : Fin 6 → ℂ := ![1,-1,1,-1,1,-1]
def XX (i j k : ℕ) : Fin 6 → ℕ := ![i,j,j,k,k,i]
def YY (i j k : ℕ) : Fin 6 → ℕ := ![j,i,k,j,i,k]
theorem AA_sum (z w : ℂ) (i j k : ℕ) : AA z w i j k = ∑ s : Fin 6, sg s * (z^(XX i j k s) * w^(YY i j k s)) := by
  rw [Fin.sum_univ_six]; simp [sg, XX, YY, AA]; ring
theorem sg_conj (s : Fin 6) : (starRingEnd ℂ) (sg s) = sg s := by fin_cases s <;> simp [sg]
theorem F3 (i j k i' j' k' : ℕ) : ∫ p in SQ, (starRingEnd ℂ) (AA (zz p.1) (zz p.2) i j k) * AA (zz p.1) (zz p.2) i' j' k' =
    ∑ s : Fin 6, ∑ t : Fin 6, sg s * sg t * (if XX i j k s = XX i' j' k' t ∧ YY i j k s = YY i' j' k' t then 4*(Real.pi:ℂ)^2 else 0) := by
  have e : ∀ p : ℝ × ℝ, (starRingEnd ℂ) (AA (zz p.1) (zz p.2) i j k) * AA (zz p.1) (zz p.2) i' j' k' =
      ∑ s : Fin 6, ∑ t : Fin 6, sg s * sg t * ((starRingEnd ℂ) (zz p.1^(XX i j k s) * zz p.2^(YY i j k s)) * (zz p.1^(XX i' j' k' t) * zz p.2^(YY i' j' k' t))) := by
    intro p
    rw [AA_sum, AA_sum, map_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro s _
    apply Finset.sum_congr rfl; intro t _
    rw [map_mul (starRingEnd ℂ) (sg s), sg_conj]; ring
  have hc : ∀ s t : Fin 6, Continuous (fun p : ℝ × ℝ => sg s * sg t * ((starRingEnd ℂ) (zz p.1^(XX i j k s) * zz p.2^(YY i j k s)) * (zz p.1^(XX i' j' k' t) * zz p.2^(YY i' j' k' t)))) := by
    intro s t
    have h1 := zz_cont.comp (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))
    have h2 := zz_cont.comp (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))
    exact continuous_const.mul ((Complex.continuous_conj.comp ((h1.pow _).mul (h2.pow _))).mul ((h1.pow _).mul (h2.pow _)))
  simp_rw [e]
  rw [MeasureTheory.integral_finset_sum _ (fun s _ => SQ_int _ (continuous_finset_sum _ (fun t _ => hc s t)))]
  apply Finset.sum_congr rfl; intro s _
  rw [MeasureTheory.integral_finset_sum _ (fun t _ => SQ_int _ (hc s t))]
  apply Finset.sum_congr rfl; intro t _
  rw [MeasureTheory.integral_const_mul, F2]
theorem F4 (a b c a' b' c' : ℕ) (h : a+2*b+3*c = a'+2*b'+3*c') :
    ∫ p in SQ, (starRingEnd ℂ) (Ev (zz p.1) (zz p.2) (ee a b c)) * Ev (zz p.1) (zz p.2) (ee a' b' c') =
      24*(Real.pi:ℂ)^2 * ((BB (ee a b c) (ee a' b' c') : ℝ) : ℂ) := by
  simp_rw [Ev_ee]
  rw [F3, BB_ee, ee_app]
  by_cases hh : a' = a ∧ b' = b ∧ c' = c
  · obtain ⟨rfl, rfl, rfl⟩ := hh
    have e1 : a'+b'+c'+2 ≠ b'+c'+1 := by omega
    have e2 : a'+b'+c'+2 ≠ c' := by omega
    have e3 : b'+c'+1 ≠ c' := by omega
    generalize a'+b'+c'+2 = u at *
    generalize b'+c'+1 = v at *
    simp [Fin.sum_univ_six, sg, XX, YY, e1, e2, e3, e1.symm, e2.symm, e3.symm]
    ring
  · rw [if_neg hh]
    simp only [Complex.ofReal_zero, mul_zero]
    apply Finset.sum_eq_zero; intro s _
    apply Finset.sum_eq_zero; intro t _
    rw [if_neg, mul_zero]
    rintro ⟨h1, h2⟩
    apply hh
    fin_cases s <;> fin_cases t <;> simp [XX, YY] at h1 h2 <;> omega
noncomputable def HH (n : ℕ) : Submodule ℝ MM := Submodule.span ℝ {m | ∃ a b c, a+2*b+3*c = n ∧ m = ee a b c}
theorem Ev_cont (x : MM) : Continuous (fun p : ℝ × ℝ => Ev (zz p.1) (zz p.2) x) := by
  have h1 := zz_cont.comp (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))
  have h2 := zz_cont.comp (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))
  simp only [Function.comp_def] at h1 h2
  unfold Ev AA
  simp only [Finsupp.linearCombination_apply, Finsupp.sum]
  apply continuous_finset_sum
  intro c _
  apply Continuous.const_smul
  fun_prop
theorem orth (n : ℕ) (x y : MM) (hx : x ∈ HH n) (hy : y ∈ HH n) :
    ∫ p in SQ, (starRingEnd ℂ) (Ev (zz p.1) (zz p.2) x) * Ev (zz p.1) (zz p.2) y = 24*(Real.pi:ℂ)^2 * ((BB x y : ℝ) : ℂ) := by
  have hci : ∀ x y : MM, MeasureTheory.IntegrableOn (fun p : ℝ × ℝ => (starRingEnd ℂ) (Ev (zz p.1) (zz p.2) x) * Ev (zz p.1) (zz p.2) y) SQ := fun x y =>
    SQ_int _ ((Complex.continuous_conj.comp (Ev_cont x)).mul (Ev_cont y))
  unfold HH at hx hy
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, b, c, h, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a', b', c', h', rfl⟩ := hy
      exact F4 _ _ _ _ _ _ (by omega)
    | zero => simp
    | add y z _ _ h1 h2 =>
      simp only [map_add, mul_add]
      rw [MeasureTheory.integral_add (hci _ _) (hci _ _), h1, h2]
      push_cast; ring
    | smul r y _ h1 =>
      simp only [map_smul, mul_smul_comm]
      rw [MeasureTheory.integral_smul, h1]
      simp only [Complex.real_smul, smul_eq_mul]
      push_cast; ring
  | zero => simp
  | add x z _ _ h1 h2 =>
    simp only [map_add, add_mul, LinearMap.add_apply]
    rw [MeasureTheory.integral_add (hci _ _) (hci _ _), h1, h2]
    push_cast; ring
  | smul r x _ h1 =>
    simp only [map_smul, LinearMap.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal, mul_assoc]
    rw [MeasureTheory.integral_const_mul, h1]
    simp only [smul_eq_mul]
    push_cast; ring
theorem ee_HH (a b c n : ℕ) (h : a+2*b+3*c = n) : ee a b c ∈ HH n := Submodule.subset_span ⟨a, b, c, h, rfl⟩
theorem UU_HH (n : ℕ) (x : MM) (hx : x ∈ HH n) : UU x ∈ HH (n+1) := by
  unfold HH at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, b, c, h, rfl⟩ := hx
    rw [UU_ee]
    rcases a with _|a <;> rcases b with _|b <;> simp only [upv] <;>
      refine Submodule.add_mem _ (Submodule.add_mem _ (ee_HH _ _ _ _ (by omega)) ?_) ?_ <;>
      first | exact Submodule.zero_mem _ | exact ee_HH _ _ _ _ (by omega)
  | zero => simp
  | add x y _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
  | smul r x _ h1 => rw [map_smul]; exact Submodule.smul_mem _ _ h1
theorem UU_it_HH (k n : ℕ) (x : MM) (hx : x ∈ HH n) : (UU^k) x ∈ HH (n+k) := by
  induction k with
  | zero => simpa using hx
  | succ k ih => rw [pow_succ', Module.End.mul_apply]; exact UU_HH _ _ ih
theorem JJ_BB (m : ℕ) : JJ m = 24*Real.pi^2 * BB ((UU^m) (ee 0 0 0)) ((UU^m) (ee 0 0 0)) := by
  have h0 := UU_it_HH m 0 _ (ee_HH 0 0 0 0 rfl)
  have h := orth _ _ _ h0 h0
  have e : ∀ p : ℝ × ℝ, (starRingEnd ℂ) (Ev (zz p.1) (zz p.2) ((UU^m) (ee 0 0 0))) * Ev (zz p.1) (zz p.2) ((UU^m) (ee 0 0 0)) = ((GG p^m * VV p : ℝ) : ℂ) := by
    intro p
    rw [Complex.conj_mul', ← Complex.ofReal_pow]
    congr 1
    rw [Ev_iter, Ev_ee, norm_mul, mul_pow, norm_pow, ← pow_mul, mul_comm m 2, pow_mul, e1_sq]
    simp only [zero_add]
    rw [del_sq]
  simp_rw [e] at h
  rw [integral_complex_ofReal] at h
  unfold JJ
  exact_mod_cast h
theorem mem_avS {m : ℕ} (σ : Perm m) : σ ∈ avS m ↔ ¬ Pr4 σ := by
  classical
  unfold avS
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  apply not_congr
  constructor
  · rintro ⟨pos, h⟩
    have a : (0:Fin 4) < 1 := by decide
    have b : (1:Fin 4) < 2 := by decide
    have c : (2:Fin 4) < 3 := by decide
    exact ⟨pos 0, pos 1, pos 2, pos 3, pos.strictMono a, pos.strictMono b, pos.strictMono c, h a, h b, h c⟩
  · rintro ⟨i, j, k, l, h1, h2, h3, h4, h5, h6⟩
    have hs : StrictMono (![i,j,k,l] : Fin 4 → Fin m) := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro t; fin_cases t
      · exact h1
      · exact h2
      · exact h3
    refine ⟨OrderEmbedding.ofStrictMono _ hs, ?_⟩
    apply Fin.strictMono_iff_lt_succ.mpr
    intro t; fin_cases t
    · exact h4
    · exact h5
    · exact h6
theorem f_cG (m : ℕ) : increasingAvoidance m 3 = cG m 0 0 := by
  classical
  rw [← avS_card]
  unfold cG
  congr 1
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [mem_avS]
  unfold Gd
  have : ¬ Pr2 σ 0 := by rintro ⟨i,j,a,b,c⟩; omega
  have : ¬ Pr3 σ 0 := by rintro ⟨i,j,k,a,b,c,d,e⟩; omega
  tauto
theorem f_BB (m : ℕ) : (increasingAvoidance m 3 : ℝ) = BB ((UU^m) (ee 0 0 0)) ((UU^m) (ee 0 0 0)) := by
  rw [f_cG, cG_main m 0 0 (le_refl 0) (Nat.zero_le m)]
  simp [RR]
theorem f_JJ (m : ℕ) : JJ m = 24*Real.pi^2 * (increasingAvoidance m 3 : ℝ) := by rw [f_BB, JJ_BB]
theorem regev_d3 :
    Filter.Tendsto (fun n : ℕ => (increasingAvoidance n 3 : ℝ) /
      scale (81*Real.sqrt 3/(16*Real.pi)) 9 4 n) Filter.atTop (nhds 1) := by
  have hA := JJ_lim
  rw [LL_val] at hA
  have hpi := Real.pi_pos
  have h3 : (0:ℝ) < Real.sqrt 3 := by positivity
  have h := hA.div_const (243 * Real.sqrt 3 * Real.pi / 2)
  rw [div_self (by positivity)] at h
  apply h.congr'
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hs : scale (81*Real.sqrt 3/(16*Real.pi)) 9 4 n = 81*Real.sqrt 3/(16*Real.pi) * 9^n / (n:ℝ)^4 := by
    unfold scale
    rw [Real.rpow_neg hn0.le, show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    field_simp
  rw [f_JJ, hs]
  field_simp
  try ring

end Prove2MeThirdLargestTerminalAvoidance.Proof_explicit_leading_term

open Prove2MeSecondLargestTerminalAvoidance

/-- The d = 3 comparison contributes n / 6. Regev's constant is
81 √3 / (16 π), so the second-largest-terminal constant is 27 √3 / (32 π). -/
theorem solution :
    Filter.Tendsto (fun n : ℕ => (Prove2MeSecondLargestTerminalAvoidance.avoidanceCount n 4 4 : ℝ) /
      Prove2MeSecondLargestTerminalAvoidance.scale (27*Real.sqrt 3/(32*Real.pi)) 9 3 n) Filter.atTop (nhds 1) := by
  have hr : Filter.Tendsto (fun n : ℕ => (Prove2MeSecondLargestTerminalAvoidance.increasingAvoidance n 3 : ℝ) /
      Prove2MeSecondLargestTerminalAvoidance.scale (81*Real.sqrt 3/(16*Real.pi)) 9 4 n) Filter.atTop (nhds 1) :=
    Prove2MeThirdLargestTerminalAvoidance.Proof_explicit_leading_term.regev_d3
  have h := (all_pattern_lengths 3 (by decide)).mul hr
  rw [one_mul] at h
  have hpos : ∀ᶠ n : ℕ in Filter.atTop, (0 : ℝ) < (Prove2MeSecondLargestTerminalAvoidance.increasingAvoidance n 3 : ℝ) /
      Prove2MeSecondLargestTerminalAvoidance.scale (81*Real.sqrt 3/(16*Real.pi)) 9 4 n :=
    hr.eventually (lt_mem_nhds (by norm_num))
  apply h.congr'
  filter_upwards [hpos, Filter.eventually_ge_atTop 1] with n hp hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hf : (Prove2MeSecondLargestTerminalAvoidance.increasingAvoidance n 3 : ℝ) ≠ 0 := by
    intro hz
    rw [hz, zero_div] at hp
    exact lt_irrefl _ hp
  have hpi := Real.pi_pos
  have hs : (0 : ℝ) < Real.sqrt 3 := by positivity
  have pow3 : (n : ℝ) ^ (-(3 : ℝ)) = 1 / (n : ℝ) ^ 3 := by
    rw [Real.rpow_neg hn'.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, one_div]
  have pow4 : (n : ℝ) ^ (-(4 : ℝ)) = 1 / (n : ℝ) ^ 4 := by
    rw [Real.rpow_neg hn'.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, one_div]
  unfold Prove2MeSecondLargestTerminalAvoidance.scale
  rw [pow3, pow4]
  norm_num only [Nat.cast_ofNat, Nat.reduceAdd]
  field_simp <;> ring
