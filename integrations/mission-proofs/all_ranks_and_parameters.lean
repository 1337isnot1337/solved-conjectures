-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeCKSJack.Proof_all_ranks_and_parameters.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeCKSJack

open Prove2MeCKSJack

open scoped BigOperators

namespace Prove2MeCKSJack.Proof_all_ranks_and_parameters

def hA_key {n : ℕ} (a : Fin n → ℕ) : Multiset ℕ :=
  (((List.ofFn a).filter (fun j => 0 < j) : List ℕ) : Multiset ℕ)

noncomputable def hA_mon (n : ℕ) (q : Multiset ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ a : Fin n → Fin 6, if hA_key (fun i => (a i).val) = q then ∏ i, (x i)^(a i).val else 0

theorem hA_mon_succ (n : ℕ) (q : Multiset ℕ) (x : Fin (n+1) → ℝ) :
    hA_mon (n+1) q x = hA_mon n q (fun i => x i.succ) +
      ∑ j : Fin 5, if (j.val+1) ∈ q then
        (x 0)^(j.val+1) * hA_mon n (q.erase (j.val+1)) (fun i => x i.succ) else 0 := by
  unfold hA_mon
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin 6)).sum_comp, Fintype.sum_prod_type,
    Fin.sum_univ_succ]
  congr 1
  · apply Finset.sum_congr rfl
    intro a _
    simp [Fin.consEquiv, hA_key, List.ofFn_succ, Fin.prod_univ_succ]
  · apply Finset.sum_congr rfl
    intro j _
    split_ifs with h
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      have : (hA_key (fun i => ((Fin.consEquiv (fun _ : Fin (n+1) => Fin 6)) (j.succ, a) i).val) = q)
          ↔ hA_key (fun i => (a i).val) = q.erase (j.val+1) := by
        have e : hA_key (fun i => ((Fin.consEquiv (fun _ : Fin (n+1) => Fin 6)) (j.succ, a) i).val)
            = (j.val+1) ::ₘ hA_key (fun i => (a i).val) := by
          simp [Fin.consEquiv, hA_key, List.ofFn_succ]
        rw [e]
        constructor
        · intro h2; rw [← h2]; simp
        · intro h2; rw [h2]; exact Multiset.cons_erase h
      simp only [this]
      split_ifs
      · simp [Fin.consEquiv, Fin.prod_univ_succ]
      · simp
    · apply Finset.sum_eq_zero
      intro a _
      rw [if_neg]
      intro h2
      apply h
      rw [← h2]
      simp [Fin.consEquiv, hA_key, List.ofFn_succ]

set_option maxHeartbeats 2000000 in
theorem hA_mon_all (n : ℕ) : ∀ (x : Fin n → ℝ),
  hA_mon n (([] : List ℕ) : Multiset ℕ) x = (1) ∧
  hA_mon n (([1] : List ℕ) : Multiset ℕ) x = (1)*(∑ i, x i^1) ∧
  hA_mon n (([2] : List ℕ) : Multiset ℕ) x = (1)*(∑ i, x i^2) ∧
  hA_mon n (([1,1] : List ℕ) : Multiset ℕ) x = (-1/2)*(∑ i, x i^2)+(1/2)*(∑ i, x i^1)*(∑ i, x i^1) ∧
  hA_mon n (([3] : List ℕ) : Multiset ℕ) x = (1)*(∑ i, x i^3) ∧
  hA_mon n (([2,1] : List ℕ) : Multiset ℕ) x = (-1)*(∑ i, x i^3)+(1)*(∑ i, x i^2)*(∑ i, x i^1) ∧
  hA_mon n (([1,1,1] : List ℕ) : Multiset ℕ) x = (1/3)*(∑ i, x i^3)+(-1/2)*(∑ i, x i^2)*(∑ i, x i^1)+(1/6)*(∑ i, x i^1)*(∑ i, x i^1)*(∑ i, x i^1) ∧
  hA_mon n (([4] : List ℕ) : Multiset ℕ) x = (1)*(∑ i, x i^4) ∧
  hA_mon n (([3,1] : List ℕ) : Multiset ℕ) x = (-1)*(∑ i, x i^4)+(1)*(∑ i, x i^3)*(∑ i, x i^1) ∧
  hA_mon n (([2,2] : List ℕ) : Multiset ℕ) x = (-1/2)*(∑ i, x i^4)+(1/2)*(∑ i, x i^2)*(∑ i, x i^2) ∧
  hA_mon n (([2,1,1] : List ℕ) : Multiset ℕ) x = (1)*(∑ i, x i^4)+(-1)*(∑ i, x i^3)*(∑ i, x i^1)+(-1/2)*(∑ i, x i^2)*(∑ i, x i^2)+(1/2)*(∑ i, x i^2)*(∑ i, x i^1)*(∑ i, x i^1) ∧
  hA_mon n (([1,1,1,1] : List ℕ) : Multiset ℕ) x = (-1/4)*(∑ i, x i^4)+(1/3)*(∑ i, x i^3)*(∑ i, x i^1)+(1/8)*(∑ i, x i^2)*(∑ i, x i^2)+(-1/4)*(∑ i, x i^2)*(∑ i, x i^1)*(∑ i, x i^1)+(1/24)*(∑ i, x i^1)*(∑ i, x i^1)*(∑ i, x i^1)*(∑ i, x i^1) ∧
  hA_mon n (([5] : List ℕ) : Multiset ℕ) x = (1)*(∑ i, x i^5) ∧
  hA_mon n (([4,1] : List ℕ) : Multiset ℕ) x = (-1)*(∑ i, x i^5)+(1)*(∑ i, x i^4)*(∑ i, x i^1) ∧
  hA_mon n (([3,2] : List ℕ) : Multiset ℕ) x = (-1)*(∑ i, x i^5)+(1)*(∑ i, x i^3)*(∑ i, x i^2) ∧
  hA_mon n (([3,1,1] : List ℕ) : Multiset ℕ) x = (1)*(∑ i, x i^5)+(-1)*(∑ i, x i^4)*(∑ i, x i^1)+(-1/2)*(∑ i, x i^3)*(∑ i, x i^2)+(1/2)*(∑ i, x i^3)*(∑ i, x i^1)*(∑ i, x i^1) ∧
  hA_mon n (([2,2,1] : List ℕ) : Multiset ℕ) x = (1)*(∑ i, x i^5)+(-1/2)*(∑ i, x i^4)*(∑ i, x i^1)+(-1)*(∑ i, x i^3)*(∑ i, x i^2)+(1/2)*(∑ i, x i^2)*(∑ i, x i^2)*(∑ i, x i^1) ∧
  hA_mon n (([2,1,1,1] : List ℕ) : Multiset ℕ) x = (-1)*(∑ i, x i^5)+(1)*(∑ i, x i^4)*(∑ i, x i^1)+(5/6)*(∑ i, x i^3)*(∑ i, x i^2)+(-1/2)*(∑ i, x i^3)*(∑ i, x i^1)*(∑ i, x i^1)+(-1/2)*(∑ i, x i^2)*(∑ i, x i^2)*(∑ i, x i^1)+(1/6)*(∑ i, x i^2)*(∑ i, x i^1)*(∑ i, x i^1)*(∑ i, x i^1) ∧
  hA_mon n (([1,1,1,1,1] : List ℕ) : Multiset ℕ) x = (1/5)*(∑ i, x i^5)+(-1/4)*(∑ i, x i^4)*(∑ i, x i^1)+(-1/6)*(∑ i, x i^3)*(∑ i, x i^2)+(1/6)*(∑ i, x i^3)*(∑ i, x i^1)*(∑ i, x i^1)+(1/8)*(∑ i, x i^2)*(∑ i, x i^2)*(∑ i, x i^1)+(-1/12)*(∑ i, x i^2)*(∑ i, x i^1)*(∑ i, x i^1)*(∑ i, x i^1)+(1/120)*(∑ i, x i^1)*(∑ i, x i^1)*(∑ i, x i^1)*(∑ i, x i^1)*(∑ i, x i^1) := by
  induction n with
  | zero => intro x; simp [hA_mon, hA_key]; decide
  | succ n ih =>
    intro x
    obtain ⟨h, h1, h2, h11, h3, h21, h111, h4, h31, h22, h211, h1111, h5, h41, h32, h311, h221, h2111, h11111⟩ := ih (fun i => x i.succ)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [hA_mon_succ]
      simp [Fin.sum_univ_succ, List.erase_cons, -Multiset.coe_nil, -Multiset.coe_singleton, -Multiset.cons_coe, h, h1, h2, h11, h3, h21, h111, h4, h31, h22, h211, h1111, h5, h41, h32, h311, h221, h2111, h11111]
      try ring

theorem hA_split (l : List ℕ) :
    l.Perm (l.filter (fun j => 0 < j) ++ List.replicate (l.length - (l.filter (fun j => 0 < j)).length) 0) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases h : 0 < a
    · simpa [h] using ih
    · have h0 : a = 0 := by omega
      subst h0
      have hle : (t.filter (fun j => 0 < j)).length ≤ t.length := List.length_filter_le _ _
      simp only [List.filter_cons, lt_irrefl, decide_false, Bool.false_eq_true, if_false, List.length_cons]
      rw [Nat.succ_sub hle, List.replicate_succ]
      exact (List.Perm.cons 0 ih).trans List.perm_middle.symm

theorem hA_perm {n : ℕ} (a b : Fin n → ℕ) (h : (List.ofFn a).Perm (List.ofFn b)) :
    ∃ σ : Equiv.Perm (Fin n), a = fun i => b (σ i) := by
  have h1 : List.ofFn (a ∘ Tuple.sort a) = List.ofFn (b ∘ Tuple.sort b) := by
    apply List.Perm.eq_of_sortedLE
    · exact List.sortedLE_ofFn_iff.2 (Tuple.monotone_sort a)
    · exact List.sortedLE_ofFn_iff.2 (Tuple.monotone_sort b)
    · exact (Equiv.Perm.ofFn_comp_perm _ _).trans (h.trans (Equiv.Perm.ofFn_comp_perm _ _).symm)
  have h2 := List.ofFn_injective h1
  refine ⟨(Tuple.sort a)⁻¹.trans (Tuple.sort b), ?_⟩
  funext i
  have := congrFun h2 ((Tuple.sort a)⁻¹ i)
  simpa using this

theorem hA_bridge (n : ℕ) (p : List ℕ) (hl : p.length ≤ n) (hp : ∀ x ∈ p, 0 < x ∧ x < 6)
    (x : Fin n → ℝ) : monomial p x = hA_mon n (p : Multiset ℕ) x := by
  classical
  have hb : List.ofFn (fun i : Fin n => p.getD i.val 0) = p ++ List.replicate (n - p.length) 0 := by
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      simp only [List.getElem_ofFn]
      by_cases h : i < p.length
      · simp [h, List.getElem_append]
      · simp [h, List.getElem_append]
  have hf : p.filter (fun j => 0 < j) = p := by
    apply List.filter_eq_self.2
    intro a ha
    simpa using (hp a ha).1
  have hbk : (List.ofFn (fun i : Fin n => p.getD i.val 0)).filter (fun j => 0 < j) = p := by
    rw [hb, List.filter_append, hf]
    simp
  have key : ∀ a : Fin n → ℕ, a ∈ ((Finset.univ : Finset (Equiv.Perm (Fin n))).image (fun σ =>
      fun i : Fin n => p.getD (σ i).val 0)) ↔ hA_key a = (p : Multiset ℕ) := by
    intro a
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨σ, rfl⟩
      unfold hA_key
      rw [Multiset.coe_eq_coe]
      have := (Equiv.Perm.ofFn_comp_perm σ (fun i : Fin n => p.getD i.val 0)).filter (fun j => 0 < j)
      rw [hbk] at this
      exact this
    · intro h
      unfold hA_key at h
      rw [Multiset.coe_eq_coe] at h
      have h1 := hA_split (List.ofFn a)
      have h2 := hA_split (List.ofFn (fun i : Fin n => p.getD i.val 0))
      rw [hbk] at h2
      rw [h.length_eq] at h1
      simp only [List.length_ofFn] at h1 h2
      obtain ⟨σ, hσ⟩ := hA_perm a (fun i : Fin n => p.getD i.val 0)
        (h1.trans ((h.append_right _).trans h2.symm))
      exact ⟨σ, hσ.symm⟩
  unfold monomial hA_mon
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun (a : Fin n → Fin 6) _ => fun i => (a i).val)
  · intro a ha
    rw [key]
    simpa using ha
  · intro a _ b _ h
    funext i
    exact Fin.ext (congrFun h i)
  · intro b hbm
    have hk := (key b).1 hbm
    have hlt : ∀ i, b i < 6 := by
      intro i
      by_cases h0 : 0 < b i
      · have : b i ∈ hA_key b := by
          unfold hA_key
          simp [h0]
        rw [hk] at this
        exact (hp _ (by simpa using this)).2
      · omega
    exact ⟨fun i => ⟨b i, hlt i⟩, by simpa using hk, rfl⟩
  · intro a _
    rfl

def hB_L : List Part := [[5], [4,1], [3,2], [3,1,1], [2,2,1], [2,1,1,1], [1,1,1,1,1]]

def hB_en : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | f+1, k => [] :: (List.range k).flatMap (fun j => (hB_en f (k-1-j)).map (fun l => (j+1)::l))

theorem hB_mem_en : ∀ (f k : ℕ) (p : List ℕ), (∀ x ∈ p, 0 < x) → p.sum ≤ k → k ≤ f → p ∈ hB_en f k := by
  intro f
  induction f with
  | zero =>
    intro k p hp hs hk
    cases p with
    | nil => simp [hB_en]
    | cons a t =>
      have := hp a (by simp)
      simp at hs
      omega
  | succ f ih =>
    intro k p hp hs hk
    cases p with
    | nil => simp [hB_en]
    | cons a t =>
      have ha := hp a (by simp)
      simp only [List.sum_cons] at hs
      simp only [hB_en, List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_range]
      right
      refine ⟨a-1, by omega, t, ih _ t (fun x hx => hp x (by simp [hx])) (by omega) (by omega), ?_⟩
      congr 1
      omega

def hB_L19 : List Part := [[], [1], [2], [1,1], [3], [2,1], [1,1,1], [4], [3,1], [2,2], [2,1,1], [1,1,1,1], [5], [4,1], [3,2], [3,1,1], [2,2,1], [2,1,1,1], [1,1,1,1,1]]

theorem hB_enum19 (p : Part) (hp : Partition p) (hs : p.sum ≤ 5) : p ∈ hB_L19 := by
  have h := hB_mem_en 5 5 p hp.2 hs le_rfl
  have key : ∀ p ∈ hB_en 5 5, p.Pairwise (· ≥ ·) → p ∈ hB_L19 := by decide
  exact key p h hp.1

theorem hB_enum (p : Part) (hp : Shape 5 p) : p ∈ hB_L := by
  have h := hB_enum19 p hp.1 hp.2.le
  have key : ∀ p ∈ hB_L19, p.sum = 5 → p ∈ hB_L := by decide
  exact key p h hp.2

theorem hB_shape (p : Part) (hp : p ∈ hB_L) : Shape 5 p := by
  have key : ∀ p ∈ hB_L, (p.Pairwise (· ≥ ·) ∧ ∀ x ∈ p, 0 < x) ∧ p.sum = 5 := by decide
  exact key p hp

theorem hB_dom (p q : Part) (h : p.length ≤ 5 ∧ q.length ≤ 5 ∧ p.sum = q.sum ∧
    ∀ k < 6, (q.take k).sum ≤ (p.take k).sum) : Dominates p q := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h3, fun k => ?_⟩
  by_cases hk : k < 6
  · exact h4 k hk
  · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega), h3]

def hB_row (c1 c2 c3 c4 c5 c6 c7 : ℝ) (q : Part) : ℝ :=
  if q = [5] then c1 else
  if q = [4,1] then c2 else
  if q = [3,2] then c3 else
  if q = [3,1,1] then c4 else
  if q = [2,2,1] then c5 else
  if q = [2,1,1,1] then c6 else
  if q = [1,1,1,1,1] then c7 else
  0

noncomputable def hB_M (a : ℝ) (p : Part) : Part → ℝ :=
  if p = [5] then hB_row (1) (5/(4*a + 1)) (10*(a + 1)/((3*a + 1)*(4*a + 1))) (20/((3*a + 1)*(4*a + 1))) (30*(a + 1)/((2*a + 1)*(3*a + 1)*(4*a + 1))) (60/((2*a + 1)*(3*a + 1)*(4*a + 1))) (120/((a + 1)*(2*a + 1)*(3*a + 1)*(4*a + 1))) else
  if p = [4,1] then hB_row (0) (1) (3/(2*a + 1)) (2*(8*a + 7)/((2*a + 1)*(3*a + 2))) (6*(a + 4)/((2*a + 1)*(3*a + 2))) (18*(2*a + 3)/((a + 1)*(2*a + 1)*(3*a + 2))) (120/((a + 1)*(2*a + 1)*(3*a + 2))) else
  if p = [3,2] then hB_row (0) (0) (1) (2/(a + 1)) ((3*a + 5)/(a + 1)^2) (12/(a + 1)^2) (60/((a + 1)^2*(a + 2))) else
  if p = [3,1,1] then hB_row (0) (0) (0) (1) (2/(a + 1)) (3*(3*a + 7)/((a + 1)*(2*a + 3))) (60/((a + 1)*(2*a + 3))) else
  if p = [2,2,1] then hB_row (0) (0) (0) (0) (1) (6/(a + 2)) (60/((a + 2)*(a + 3))) else
  if p = [2,1,1,1] then hB_row (0) (0) (0) (0) (0) (1) (20/(a + 4)) else
  if p = [1,1,1,1,1] then hB_row (0) (0) (0) (0) (0) (0) (1) else
  fun _ => 0

noncomputable def hB_B (a : ℝ) (p : Part) : Part → ℝ :=
  if p = [5] then hB_row (24*a^4/((a + 1)*(2*a + 1)*(3*a + 1)*(4*a + 1))) (30*a^3/((a + 1)*(2*a + 1)*(3*a + 1)*(4*a + 1))) (20*a^3/((a + 1)*(2*a + 1)*(3*a + 1)*(4*a + 1))) (20*a^2/((a + 1)*(2*a + 1)*(3*a + 1)*(4*a + 1))) (15*a^2/((a + 1)*(2*a + 1)*(3*a + 1)*(4*a + 1))) (10*a/((a + 1)*(2*a + 1)*(3*a + 1)*(4*a + 1))) (1/((a + 1)*(2*a + 1)*(3*a + 1)*(4*a + 1))) else
  if p = [4,1] then hB_row (-6*a^3/((a + 1)*(2*a + 1)*(3*a + 2))) (6*a^2*(a - 1)/((a + 1)*(2*a + 1)*(3*a + 2))) (-5*a^2/((a + 1)*(2*a + 1)*(3*a + 2))) (a*(8*a - 3)/((a + 1)*(2*a + 1)*(3*a + 2))) (3*a*(a - 1)/((a + 1)*(2*a + 1)*(3*a + 2))) ((6*a - 1)/((a + 1)*(2*a + 1)*(3*a + 2))) (1/((a + 1)*(2*a + 1)*(3*a + 2))) else
  if p = [3,2] then hB_row (-a^2*(a - 1)/((a + 1)^2*(a + 2))) (-a*(7*a - 1)/(2*(a + 1)^2*(a + 2))) (a*(a^2 + 1)/((a + 1)^2*(a + 2))) (a*(a - 3)/((a + 1)^2*(a + 2))) ((3*a^2 - a + 1)/(2*(a + 1)^2*(a + 2))) ((2*a - 1)/((a + 1)^2*(a + 2))) (1/(2*(a + 1)^2*(a + 2))) else
  if p = [3,1,1] then hB_row (2*a^2/((a + 1)*(2*a + 3))) (-2*a*(a - 1)/((a + 1)*(2*a + 3))) (-a*(a - 1)/((a + 1)*(2*a + 3))) ((a - 1)^2/((a + 1)*(2*a + 3))) (-5*a/(2*(a + 1)*(2*a + 3))) (3*(a - 1)/(2*(a + 1)*(2*a + 3))) (1/(2*(a + 1)*(2*a + 3))) else
  if p = [2,2,1] then hB_row (a*(a - 1)/((a + 2)*(a + 3))) (-a*(a - 7)/(2*(a + 2)*(a + 3))) (-(a^2 + 1)/((a + 2)*(a + 3))) (-(3*a - 1)/((a + 2)*(a + 3))) ((a^2 - a + 3)/(2*(a + 2)*(a + 3))) ((a - 2)/((a + 2)*(a + 3))) (1/(2*(a + 2)*(a + 3))) else
  if p = [2,1,1,1] then hB_row (-a/(a + 4)) ((a - 1)/(a + 4)) (5*a/(6*(a + 4))) (-(3*a - 8)/(6*(a + 4))) (-(a - 1)/(2*(a + 4))) ((a - 6)/(6*(a + 4))) (1/(6*(a + 4))) else
  if p = [1,1,1,1,1] then hB_row (1/5) (-1/4) (-1/6) (1/6) (1/8) (-1/12) (1/120) else
  fun _ => 0

theorem hB_row_supp (c1 c2 c3 c4 c5 c6 c7 : ℝ) (q : Part) (h : hB_row c1 c2 c3 c4 c5 c6 c7 q ≠ 0) :
    q ∈ hB_L := by
  by_contra hq
  simp only [hB_L, List.mem_cons, not_or, List.not_mem_nil] at hq
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, _⟩ := hq
  apply h
  simp [hB_row, h1, h2, h3, h4, h5, h6, h7]

theorem hB_M_supp (a : ℝ) (p q : Part) (h : hB_M a p q ≠ 0) : q ∈ hB_L.toFinset := by
  rw [List.mem_toFinset]
  unfold hB_M at h
  split_ifs at h
  all_goals first | exact hB_row_supp _ _ _ _ _ _ _ q h | exact absurd rfl h

theorem hB_B_supp (a : ℝ) (p q : Part) (h : hB_B a p q ≠ 0) : q ∈ hB_L.toFinset := by
  rw [List.mem_toFinset]
  unfold hB_B at h
  split_ifs at h
  all_goals first | exact hB_row_supp _ _ _ _ _ _ _ q h | exact absurd rfl h

theorem hB_sum (g : Part → ℝ) (hg : ∀ q, g q ≠ 0 → q ∈ hB_L.toFinset) (k : Part → ℝ) :
    ∑ q ∈ (Finsupp.onFinset hB_L.toFinset g hg).support, (Finsupp.onFinset hB_L.toFinset g hg) q * k q =
     g [5] * k [5] + g [4,1] * k [4,1] + g [3,2] * k [3,2] + g [3,1,1] * k [3,1,1] + g [2,2,1] * k [2,2,1] + g [2,1,1,1] * k [2,1,1,1] + g [1,1,1,1,1] * k [1,1,1,1,1] := by
  have h1 : ∑ q ∈ (Finsupp.onFinset hB_L.toFinset g hg).support, (Finsupp.onFinset hB_L.toFinset g hg) q * k q
      = ∑ q ∈ hB_L.toFinset, g q * k q := by
    apply Finset.sum_subset Finsupp.support_onFinset_subset
    intro q _ hq
    rw [Finsupp.notMem_support_iff] at hq
    rw [hq, zero_mul]
  rw [h1, List.sum_toFinset _ (by decide)]
  simp [hB_L]
  ring

noncomputable def hB_F (n : ℕ) (a : ℝ) : FunctionFamily n := fun p x =>
  hB_B a p [5] * powerSum [5] x + hB_B a p [4,1] * powerSum [4,1] x + hB_B a p [3,2] * powerSum [3,2] x + hB_B a p [3,1,1] * powerSum [3,1,1] x + hB_B a p [2,2,1] * powerSum [2,2,1] x + hB_B a p [2,1,1,1] * powerSum [2,1,1,1] x + hB_B a p [1,1,1,1,1] * powerSum [1,1,1,1,1] x

theorem hB_M_dom (a : ℝ) (p q : Part) (hp : p ∈ hB_L) (h : hB_M a p q ≠ 0) : Dominates p q := by
  have hq := hB_M_supp a p q h
  rw [List.mem_toFinset] at hq
  simp only [hB_L, List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first
  | exact hB_dom _ _ (by decide)
  | (exfalso; apply h; simp [hB_M, hB_row])

theorem hB_M_one (a : ℝ) (p : Part) (hp : p ∈ hB_L) : hB_M a p p = 1 := by
  simp only [hB_L, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hB_M, hB_row]

theorem hB_w5 (τ : ℝ) : jackWeight τ [5] = 5 * (1/τ)^1 := by
  have : multiplicityFactor [5] = 5 := by decide
  simp [jackWeight, this]

theorem hB_w41 (τ : ℝ) : jackWeight τ [4,1] = 4 * (1/τ)^2 := by
  have : multiplicityFactor [4,1] = 4 := by decide
  simp [jackWeight, this]

theorem hB_w32 (τ : ℝ) : jackWeight τ [3,2] = 6 * (1/τ)^2 := by
  have : multiplicityFactor [3,2] = 6 := by decide
  simp [jackWeight, this]

theorem hB_w311 (τ : ℝ) : jackWeight τ [3,1,1] = 6 * (1/τ)^3 := by
  have : multiplicityFactor [3,1,1] = 6 := by decide
  simp [jackWeight, this]

theorem hB_w221 (τ : ℝ) : jackWeight τ [2,2,1] = 8 * (1/τ)^3 := by
  have : multiplicityFactor [2,2,1] = 8 := by decide
  simp [jackWeight, this]

theorem hB_w2111 (τ : ℝ) : jackWeight τ [2,1,1,1] = 12 * (1/τ)^4 := by
  have : multiplicityFactor [2,1,1,1] = 12 := by decide
  simp [jackWeight, this]

theorem hB_w11111 (τ : ℝ) : jackWeight τ [1,1,1,1,1] = 120 * (1/τ)^5 := by
  have : multiplicityFactor [1,1,1,1,1] = 120 := by decide
  simp [jackWeight, this]

set_option maxHeartbeats 2000000 in
theorem hB_orth (a : ℝ) (ha : 0 < a) (p q : Part) (hp : p ∈ hB_L) (hq : q ∈ hB_L) (h : p ≠ q) :
    hB_B a p [5] * (hB_B a q [5] * (5 * a^1)) + hB_B a p [4,1] * (hB_B a q [4,1] * (4 * a^2)) + hB_B a p [3,2] * (hB_B a q [3,2] * (6 * a^2)) + hB_B a p [3,1,1] * (hB_B a q [3,1,1] * (6 * a^3)) + hB_B a p [2,2,1] * (hB_B a q [2,2,1] * (8 * a^3)) + hB_B a p [2,1,1,1] * (hB_B a q [2,1,1,1] * (12 * a^4)) + hB_B a p [1,1,1,1,1] * (hB_B a q [1,1,1,1,1] * (120 * a^5)) = 0 := by
  simp only [hB_L, List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first
  | exact absurd rfl h
  | (simp [hB_B, hB_row]; field_simp; ring)

noncomputable def hC_h {R : Type*} [CommRing R] (N n k : ℕ) (x : Fin n → R) : R :=
  ∑ a : Fin n → Fin N, if (∑ i, (a i).val) = k then ∏ i, (x i)^(a i).val else 0

theorem hC_succ {R : Type*} [CommRing R] (N n k : ℕ) (x : Fin (n+1) → R) :
    hC_h N (n+1) k x = ∑ j : Fin N, if j.val ≤ k then
      (x 0)^j.val * hC_h N n (k - j.val) (fun i => x i.succ) else 0 := by
  unfold hC_h
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin N)).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs with h
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    have : (∑ i, ((Fin.consEquiv (fun _ : Fin (n+1) => Fin N)) (j, a) i).val = k)
        ↔ (∑ i, (a i).val) = k - j.val := by
      simp [Fin.consEquiv, Fin.sum_univ_succ]
      omega
    simp only [this]
    split_ifs
    · simp [Fin.consEquiv, Fin.prod_univ_succ]
    · simp
  · apply Finset.sum_eq_zero
    intro a _
    rw [if_neg]
    simp [Fin.consEquiv, Fin.sum_univ_succ]
    omega

theorem hC_newton1 {R : Type*} [CommRing R] (n : ℕ) : ∀ x : Fin n → R,
    hC_h 1 n 0 x = 1 := by
  induction n with
  | zero => intro x; simp [hC_h]
  | succ n ih =>
    intro x
    have ih := ih (fun i => x i.succ)
    have h0 := ih
    · simp only [hC_succ, Fin.sum_univ_succ]
      simp
      linear_combination h0

theorem hC_newton2 {R : Type*} [CommRing R] (n : ℕ) : ∀ x : Fin n → R,
    hC_h 2 n 0 x = 1 ∧
    (1:R) * hC_h 2 n 1 x = hC_h 2 n 0 x * (∑ i, x i^1) := by
  induction n with
  | zero => intro x; simp [hC_h]
  | succ n ih =>
    intro x
    have ih := ih (fun i => x i.succ)
    simp only [pow_one] at ih
    obtain ⟨h0, h1⟩ := ih
    refine ⟨?_, ?_⟩
    · simp only [hC_succ, Fin.sum_univ_succ]
      simp
      linear_combination h0
    · simp only [hC_succ, Fin.sum_univ_succ]
      simp
      linear_combination (x 0)^0 * h1

theorem hC_newton3 {R : Type*} [CommRing R] (n : ℕ) : ∀ x : Fin n → R,
    hC_h 3 n 0 x = 1 ∧
    (1:R) * hC_h 3 n 1 x = hC_h 3 n 0 x * (∑ i, x i^1) ∧
    (2:R) * hC_h 3 n 2 x = hC_h 3 n 1 x * (∑ i, x i^1) + hC_h 3 n 0 x * (∑ i, x i^2) := by
  induction n with
  | zero => intro x; simp [hC_h]
  | succ n ih =>
    intro x
    have ih := ih (fun i => x i.succ)
    simp only [pow_one] at ih
    obtain ⟨h0, h1, h2⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · simp only [hC_succ, Fin.sum_univ_succ]
      simp
      linear_combination h0
    · simp only [hC_succ, Fin.sum_univ_succ]
      simp
      linear_combination (x 0)^0 * h1
    · simp only [hC_succ, Fin.sum_univ_succ]
      simp
      linear_combination (x 0)^0 * h2 + (x 0)^1 * h1

theorem hC_newton4 {R : Type*} [CommRing R] (n : ℕ) : ∀ x : Fin n → R,
    hC_h 4 n 0 x = 1 ∧
    (1:R) * hC_h 4 n 1 x = hC_h 4 n 0 x * (∑ i, x i^1) ∧
    (2:R) * hC_h 4 n 2 x = hC_h 4 n 1 x * (∑ i, x i^1) + hC_h 4 n 0 x * (∑ i, x i^2) ∧
    (3:R) * hC_h 4 n 3 x = hC_h 4 n 2 x * (∑ i, x i^1) + hC_h 4 n 1 x * (∑ i, x i^2) + hC_h 4 n 0 x * (∑ i, x i^3) := by
  induction n with
  | zero => intro x; simp [hC_h]
  | succ n ih =>
    intro x
    have ih := ih (fun i => x i.succ)
    simp only [pow_one] at ih
    obtain ⟨h0, h1, h2, h3⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [hC_succ, Fin.sum_univ_succ]
      simp
      linear_combination h0
    · simp only [hC_succ, Fin.sum_univ_succ]
      simp
      linear_combination (x 0)^0 * h1
    · simp only [hC_succ, Fin.sum_univ_succ]
      simp
      linear_combination (x 0)^0 * h2 + (x 0)^1 * h1
    · simp only [hC_succ, Fin.sum_univ_succ]
      simp
      linear_combination (x 0)^0 * h3 + (x 0)^1 * h2 + (x 0)^2 * h1

theorem hC_newton5 {R : Type*} [CommRing R] (n : ℕ) : ∀ x : Fin n → R,
    hC_h 5 n 0 x = 1 ∧
    (1:R) * hC_h 5 n 1 x = hC_h 5 n 0 x * (∑ i, x i^1) ∧
    (2:R) * hC_h 5 n 2 x = hC_h 5 n 1 x * (∑ i, x i^1) + hC_h 5 n 0 x * (∑ i, x i^2) ∧
    (3:R) * hC_h 5 n 3 x = hC_h 5 n 2 x * (∑ i, x i^1) + hC_h 5 n 1 x * (∑ i, x i^2) + hC_h 5 n 0 x * (∑ i, x i^3) ∧
    (4:R) * hC_h 5 n 4 x = hC_h 5 n 3 x * (∑ i, x i^1) + hC_h 5 n 2 x * (∑ i, x i^2) + hC_h 5 n 1 x * (∑ i, x i^3) + hC_h 5 n 0 x * (∑ i, x i^4) := by
  induction n with
  | zero => intro x; simp [hC_h]
  | succ n ih =>
    intro x
    have ih := ih (fun i => x i.succ)
    simp only [pow_one] at ih
    obtain ⟨h0, h1, h2, h3, h4⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [hC_succ, Fin.sum_univ_succ]
      simp
      linear_combination h0
    · simp only [hC_succ, Fin.sum_univ_succ]
      simp
      linear_combination (x 0)^0 * h1
    · simp only [hC_succ, Fin.sum_univ_succ]
      simp
      linear_combination (x 0)^0 * h2 + (x 0)^1 * h1
    · simp only [hC_succ, Fin.sum_univ_succ]
      simp
      linear_combination (x 0)^0 * h3 + (x 0)^1 * h2 + (x 0)^2 * h1
    · simp only [hC_succ, Fin.sum_univ_succ]
      simp
      linear_combination (x 0)^0 * h4 + (x 0)^1 * h3 + (x 0)^2 * h2 + (x 0)^3 * h1

theorem hC_newton6 {R : Type*} [CommRing R] (n : ℕ) : ∀ x : Fin n → R,
    hC_h 6 n 0 x = 1 ∧
    (1:R) * hC_h 6 n 1 x = hC_h 6 n 0 x * (∑ i, x i^1) ∧
    (2:R) * hC_h 6 n 2 x = hC_h 6 n 1 x * (∑ i, x i^1) + hC_h 6 n 0 x * (∑ i, x i^2) ∧
    (3:R) * hC_h 6 n 3 x = hC_h 6 n 2 x * (∑ i, x i^1) + hC_h 6 n 1 x * (∑ i, x i^2) + hC_h 6 n 0 x * (∑ i, x i^3) ∧
    (4:R) * hC_h 6 n 4 x = hC_h 6 n 3 x * (∑ i, x i^1) + hC_h 6 n 2 x * (∑ i, x i^2) + hC_h 6 n 1 x * (∑ i, x i^3) + hC_h 6 n 0 x * (∑ i, x i^4) ∧
    (5:R) * hC_h 6 n 5 x = hC_h 6 n 4 x * (∑ i, x i^1) + hC_h 6 n 3 x * (∑ i, x i^2) + hC_h 6 n 2 x * (∑ i, x i^3) + hC_h 6 n 1 x * (∑ i, x i^4) + hC_h 6 n 0 x * (∑ i, x i^5) := by
  induction n with
  | zero => intro x; simp [hC_h]
  | succ n ih =>
    intro x
    have ih := ih (fun i => x i.succ)
    simp only [pow_one] at ih
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hC_succ, Fin.sum_univ_succ]
      simp
      linear_combination h0
    · simp only [hC_succ, Fin.sum_univ_succ]
      simp
      linear_combination (x 0)^0 * h1
    · simp only [hC_succ, Fin.sum_univ_succ]
      simp
      linear_combination (x 0)^0 * h2 + (x 0)^1 * h1
    · simp only [hC_succ, Fin.sum_univ_succ]
      simp
      linear_combination (x 0)^0 * h3 + (x 0)^1 * h2 + (x 0)^2 * h1
    · simp only [hC_succ, Fin.sum_univ_succ]
      simp
      linear_combination (x 0)^0 * h4 + (x 0)^1 * h3 + (x 0)^2 * h2 + (x 0)^3 * h1
    · simp only [hC_succ, Fin.sum_univ_succ]
      simp
      linear_combination (x 0)^0 * h5 + (x 0)^1 * h4 + (x 0)^2 * h3 + (x 0)^3 * h2 + (x 0)^4 * h1

noncomputable def hD_c {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) (d : ℤ) : R :=
  if d < 0 then 0 else hC_h (d.toNat+1) n d.toNat x

noncomputable def hD_s {R : Type*} [CommRing R] (h : ℤ → R) (p : List ℕ) : R :=
  (Matrix.of (fun i j : Fin p.length => h ((p.getD i.val 0 : ℤ)+(j.val : ℤ)-(i.val : ℤ)))).det

theorem hD_schur {n : ℕ} (p : Part) (x : Vars n) : schur p x = hD_s (hD_c x) p := rfl

theorem hD_h_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (N n k : ℕ) (x : Fin n → R) :
    f (hC_h N n k x) = hC_h N n k (fun i => f (x i)) := by
  unfold hC_h
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> simp

theorem hD_s_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) (x : Fin n → R) (p : List ℕ) :
    f (hD_s (hD_c x) p) = hD_s (hD_c (fun i => f (x i))) p := by
  unfold hD_s
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, hD_c]
  split_ifs
  · simp
  · exact hD_h_map f _ _ _ _

theorem hD_h_hom (N n k : ℕ) :
    (hC_h N n k (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℝ)).IsHomogeneous k := by
  unfold hC_h
  apply MvPolynomial.IsHomogeneous.sum
  intro a _
  split_ifs with h
  · rw [← h]
    apply MvPolynomial.IsHomogeneous.prod
    intro i _
    simpa using (MvPolynomial.isHomogeneous_X ℝ i).pow (a i).val
  · exact MvPolynomial.isHomogeneous_zero _ _ _

theorem hD_s_hom (n : ℕ) (p : List ℕ) :
    (hD_s (hD_c (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℝ)) p).IsHomogeneous p.sum := by
  unfold hD_s
  rw [Matrix.det_apply]
  apply MvPolynomial.IsHomogeneous.sum
  intro σ _
  have key : (∏ i, (Matrix.of (fun i j : Fin p.length => hD_c (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℝ)
      ((p.getD i.val 0 : ℤ)+(j.val : ℤ)-(i.val : ℤ)))) (σ i) i).IsHomogeneous p.sum := by
    by_cases h : ∃ i : Fin p.length, ((p.getD (σ i).val 0 : ℤ)+(i.val : ℤ)-((σ i).val : ℤ)) < 0
    · obtain ⟨i, hi⟩ := h
      rw [Finset.prod_eq_zero (Finset.mem_univ i)]
      · exact MvPolynomial.isHomogeneous_zero _ _ _
      · simp only [Matrix.of_apply, hD_c]
        rw [if_pos hi]
    · push Not at h
      have hs : p.sum = ∑ i : Fin p.length, ((p.getD (σ i).val 0 : ℤ)+(i.val : ℤ)-((σ i).val : ℤ)).toNat := by
        have h0 : p.sum = ∑ i : Fin p.length, p.getD i.val 0 := by
          conv_lhs => rw [← List.ofFn_getElem (xs := p)]
          rw [List.sum_ofFn]
          simp
        rw [← Nat.cast_inj (R := ℤ)]
        conv_lhs => rw [h0]
        rw [Nat.cast_sum, Nat.cast_sum]
        rw [Finset.sum_congr rfl (fun i _ => Int.toNat_of_nonneg (h i))]
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
        rw [Equiv.sum_comp σ (fun i : Fin p.length => ((i.val : ℕ) : ℤ)),
          Equiv.sum_comp σ (fun i : Fin p.length => ((p.getD i.val 0 : ℕ) : ℤ))]
        ring
      conv => arg 2; rw [hs]
      apply MvPolynomial.IsHomogeneous.prod
      intro i _
      simp only [Matrix.of_apply, hD_c]
      rw [if_neg (not_lt.2 (h i))]
      exact hD_h_hom _ _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h, one_smul]; exact key
  · rw [h, Units.neg_smul, one_smul]; exact key.neg

set_option maxHeartbeats 2000000 in
theorem hD_s19 {R : Type*} [CommRing R] (h : ℤ → R) (hneg : ∀ d < 0, h d = 0) (h0 : h 0 = 1) :
    hD_s h [] = 1 ∧
    hD_s h [1] = h 1 ∧
    hD_s h [2] = h 2 ∧
    hD_s h [1,1] = h 1^2 - h 2 ∧
    hD_s h [3] = h 3 ∧
    hD_s h [2,1] = h 1*h 2 - h 3 ∧
    hD_s h [1,1,1] = h 1^3 - 2*h 1*h 2 + h 3 ∧
    hD_s h [4] = h 4 ∧
    hD_s h [3,1] = h 1*h 3 - h 4 ∧
    hD_s h [2,2] = -h 1*h 3 + h 2^2 ∧
    hD_s h [2,1,1] = h 1^2*h 2 - h 1*h 3 - h 2^2 + h 4 ∧
    hD_s h [1,1,1,1] = h 1^4 - 3*h 1^2*h 2 + 2*h 1*h 3 + h 2^2 - h 4 ∧
    hD_s h [5] = h 5 ∧
    hD_s h [4,1] = h 1*h 4 - h 5 ∧
    hD_s h [3,2] = -h 1*h 4 + h 2*h 3 ∧
    hD_s h [3,1,1] = h 1^2*h 3 - h 1*h 4 - h 2*h 3 + h 5 ∧
    hD_s h [2,2,1] = -h 1^2*h 3 + h 1*h 2^2 + h 1*h 4 - h 2*h 3 ∧
    hD_s h [2,1,1,1] = h 1^3*h 2 - h 1^2*h 3 - 2*h 1*h 2^2 + h 1*h 4 + 2*h 2*h 3 - h 5 ∧
    hD_s h [1,1,1,1,1] = h 1^5 - 4*h 1^3*h 2 + 3*h 1^2*h 3 + 3*h 1*h 2^2 - 2*h 1*h 4 - 2*h 2*h 3 + h 5 := by
  have e1 : h (-1) = 0 := hneg _ (by norm_num)
  have e2 : h (-2) = 0 := hneg _ (by norm_num)
  have e3 : h (-3) = 0 := hneg _ (by norm_num)
  have e4 : h (-4) = 0 := hneg _ (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp [hD_s, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, e1, e2, e3, e4, h0]
    try ring

def hD_KP (d : ℕ) (v a b e : ℝ) : Prop :=
  (0 < v ∧ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ e ∧ (d ≤ 1 → 0 < a)) ∨
  (v = 0 ∧ e ≤ 0 ∧ (0 < a ∨ (a = 0 ∧ 0 ≤ b)) ∧ 2 ≤ d ∧ (d = 2 → 0 < a) ∧
    (d = 3 → (0 < a ∨ (a = 0 ∧ 0 < b)))) ∨
  (v = 0 ∧ 4 ≤ d ∧ (0 < a ∨ (a = 0 ∧ 0 < b)))

theorem hD_KP_PD (d d' : ℕ) (v a b e v' a' b' e' : ℝ) (hd : d + d' ≤ 5)
    (h : 0 < v ∧ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ e ∧ (d ≤ 1 → 0 < a)) (h' : hD_KP d' v' a' b' e') :
    hD_KP (d+d') (v*v') (a*a') (a*b'+a'*b) (e*e') := by
  obtain ⟨hv, ha, hb, he, h1⟩ := h
  rcases h' with ⟨hv', ha', hb', he', h1'⟩ | ⟨hv', he', hl, hd2, h2, h3⟩ | ⟨hv', hd4, hl⟩
  · left
    refine ⟨by positivity, by positivity, by positivity, by positivity, fun h => ?_⟩
    have := h1 (by omega)
    have := h1' (by omega)
    positivity
  · right; left
    refine ⟨by simp [hv'], mul_nonpos_of_nonneg_of_nonpos he he', ?_, by omega, ?_, ?_⟩
    · rcases hl with hl | ⟨hl, hl2⟩
      · rcases ha.eq_or_lt with ha | ha
        · right; subst ha
          exact ⟨by simp, by simp; positivity⟩
        · left; positivity
      · right; subst hl
        exact ⟨by simp, by simp; positivity⟩
    · intro h
      have := h1 (by omega)
      have := h2 (by omega)
      positivity
    · intro h
      have := h1 (by omega)
      rcases (show d' = 2 ∨ d' = 3 by omega) with h' | h'
      · left; have := h2 h'; positivity
      · rcases h3 h' with h | ⟨h, h4⟩
        · left; positivity
        · right; subst h; exact ⟨by simp, by simp; positivity⟩
  · right; right
    refine ⟨by simp [hv'], by omega, ?_⟩
    have := h1 (by omega)
    rcases hl with h | ⟨h, h4⟩
    · left; positivity
    · right; subst h; exact ⟨by simp, by simp; positivity⟩

theorem hD_KP_mul (d d' : ℕ) (v a b e v' a' b' e' : ℝ) (hd : d + d' ≤ 5)
    (h : hD_KP d v a b e) (h' : hD_KP d' v' a' b' e') :
    hD_KP (d+d') (v*v') (a*a') (a*b'+a'*b) (e*e') := by
  rcases id h with h1 | ⟨hv, he, hl, hd2, h2, h3⟩ | ⟨hv, hd4, hl⟩
  · exact hD_KP_PD d d' v a b e v' a' b' e' hd h1 h'
  · rcases id h' with h1' | ⟨hv', he', hl', hd2', h2', h3'⟩ | ⟨hv', hd4', hl'⟩
    · have := hD_KP_PD d' d v' a' b' e' v a b e (by omega) h1' h
      rw [add_comm d d', mul_comm v, mul_comm a a', mul_comm e, add_comm (a*b')]
      exact this
    · right; right
      refine ⟨by simp [hv], by omega, ?_⟩
      rcases (show d = 2 ∨ d' = 2 by omega) with h4 | h4
      · have ha := h2 h4
        rcases (show d' = 2 ∨ d' = 3 by omega) with h5 | h5
        · left; have := h2' h5; positivity
        · rcases h3' h5 with h6 | ⟨h6, h7⟩
          · left; positivity
          · right; subst h6; exact ⟨by simp, by simp; positivity⟩
      · have ha := h2' h4
        rcases (show d = 2 ∨ d = 3 by omega) with h5 | h5
        · left; have := h2 h5; positivity
        · rcases h3 h5 with h6 | ⟨h6, h7⟩
          · left; positivity
          · right; subst h6; exact ⟨by simp, by simp; positivity⟩
    · omega
  · rcases id h' with h1' | ⟨hv', he', hl', hd2', h2', h3'⟩ | ⟨hv', hd4', hl'⟩
    · have := hD_KP_PD d' d v' a' b' e' v a b e (by omega) h1' h
      rw [add_comm d d', mul_comm v, mul_comm a a', mul_comm e, add_comm (a*b')]
      exact this
    · omega
    · omega

def hD_LL (v a b e : ℝ) : Prop :=
  0 < v ∨ (v = 0 ∧ (0 < a ∨ (a = 0 ∧ (0 < b ∨ (b = 0 ∧ e ≤ 0)))))

theorem hD_LL_add (v a b e v' a' b' e' : ℝ) (h : hD_LL v a b e) (h' : hD_LL v' a' b' e') :
    hD_LL (v+v') (a+a') (b+b') (e+e') := by
  unfold hD_LL at *
  rcases h with h | ⟨h, h | ⟨h1, h | ⟨h2, h3⟩⟩⟩ <;>
  rcases h' with h' | ⟨h', h' | ⟨h1', h' | ⟨h2', h3'⟩⟩⟩ <;>
  first
  | (left; linarith)
  | (right; refine ⟨by linarith, ?_⟩; left; linarith)
  | (right; refine ⟨by linarith, ?_⟩; right; refine ⟨by linarith, ?_⟩; left; linarith)
  | (right; refine ⟨by linarith, ?_⟩; right; refine ⟨by linarith, ?_⟩; right; exact ⟨by linarith, by linarith⟩)

theorem hD_KP_LL (v a b e : ℝ) (h : hD_KP 5 v a b e) : hD_LL v a b e := by
  unfold hD_LL
  rcases h with ⟨h, _⟩ | ⟨hv, he, hl, _⟩ | ⟨hv, _, hl⟩
  · left; exact h
  · right; refine ⟨hv, ?_⟩
    rcases hl with h | ⟨h, h2⟩
    · left; exact h
    · right; refine ⟨h, ?_⟩
      rcases h2.eq_or_lt with h3 | h3
      · right; exact ⟨h3.symm, he⟩
      · left; exact h3
  · right; refine ⟨hv, ?_⟩
    rcases hl with h | ⟨h, h2⟩
    · left; exact h
    · right; exact ⟨h, Or.inl h2⟩

theorem hE_vals {R : Type*} [CommRing R] (canc : ∀ c : ℕ, c ≠ 0 → ∀ x y : R, (c:R)*x = c*y → x = y)
    {n : ℕ} (x : Fin n → R) (p1 p2 p3 p4 p5 V1 V2 V3 V4 V5 : R)
    (s1 : ∑ i, x i^1 = p1) (s2 : ∑ i, x i^2 = p2) (s3 : ∑ i, x i^3 = p3) (s4 : ∑ i, x i^4 = p4)
    (s5 : ∑ i, x i^5 = p5)
    (r1 : V1 = p1) (r2 : 2*V2 = V1*p1+p2) (r3 : 3*V3 = V2*p1+V1*p2+p3)
    (r4 : 4*V4 = V3*p1+V2*p2+V1*p3+p4) (r5 : 5*V5 = V4*p1+V3*p2+V2*p3+V1*p4+p5) :
    hD_c x 0 = 1 ∧ hD_c x 1 = V1 ∧ hD_c x 2 = V2 ∧ hD_c x 3 = V3 ∧ hD_c x 4 = V4 ∧ hD_c x 5 = V5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show hC_h 1 n 0 x = 1
    exact hC_newton1 n x
  · show hC_h 2 n 1 x = V1
    obtain ⟨h0, h1⟩ := hC_newton2 n x
    simp only [s1, h0] at h1
    have a1 : hC_h 2 n 1 x = V1 := by
      apply canc 1 (by norm_num)
      push_cast
      linear_combination h1 - r1
    exact a1
  · show hC_h 3 n 2 x = V2
    obtain ⟨h0, h1, h2⟩ := hC_newton3 n x
    simp only [s1, s2, h0] at h1 h2
    have a1 : hC_h 3 n 1 x = V1 := by
      apply canc 1 (by norm_num)
      push_cast
      linear_combination h1 - r1
    have a2 : hC_h 3 n 2 x = V2 := by
      rw [a1] at h2
      apply canc 2 (by norm_num)
      push_cast
      linear_combination h2 - r2
    exact a2
  · show hC_h 4 n 3 x = V3
    obtain ⟨h0, h1, h2, h3⟩ := hC_newton4 n x
    simp only [s1, s2, s3, h0] at h1 h2 h3
    have a1 : hC_h 4 n 1 x = V1 := by
      apply canc 1 (by norm_num)
      push_cast
      linear_combination h1 - r1
    have a2 : hC_h 4 n 2 x = V2 := by
      rw [a1] at h2
      apply canc 2 (by norm_num)
      push_cast
      linear_combination h2 - r2
    have a3 : hC_h 4 n 3 x = V3 := by
      rw [a2, a1] at h3
      apply canc 3 (by norm_num)
      push_cast
      linear_combination h3 - r3
    exact a3
  · show hC_h 5 n 4 x = V4
    obtain ⟨h0, h1, h2, h3, h4⟩ := hC_newton5 n x
    simp only [s1, s2, s3, s4, h0] at h1 h2 h3 h4
    have a1 : hC_h 5 n 1 x = V1 := by
      apply canc 1 (by norm_num)
      push_cast
      linear_combination h1 - r1
    have a2 : hC_h 5 n 2 x = V2 := by
      rw [a1] at h2
      apply canc 2 (by norm_num)
      push_cast
      linear_combination h2 - r2
    have a3 : hC_h 5 n 3 x = V3 := by
      rw [a2, a1] at h3
      apply canc 3 (by norm_num)
      push_cast
      linear_combination h3 - r3
    have a4 : hC_h 5 n 4 x = V4 := by
      rw [a3, a2, a1] at h4
      apply canc 4 (by norm_num)
      push_cast
      linear_combination h4 - r4
    exact a4
  · show hC_h 6 n 5 x = V5
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hC_newton6 n x
    simp only [s1, s2, s3, s4, s5, h0] at h1 h2 h3 h4 h5
    have a1 : hC_h 6 n 1 x = V1 := by
      apply canc 1 (by norm_num)
      push_cast
      linear_combination h1 - r1
    have a2 : hC_h 6 n 2 x = V2 := by
      rw [a1] at h2
      apply canc 2 (by norm_num)
      push_cast
      linear_combination h2 - r2
    have a3 : hC_h 6 n 3 x = V3 := by
      rw [a2, a1] at h3
      apply canc 3 (by norm_num)
      push_cast
      linear_combination h3 - r3
    have a4 : hC_h 6 n 4 x = V4 := by
      rw [a3, a2, a1] at h4
      apply canc 4 (by norm_num)
      push_cast
      linear_combination h4 - r4
    have a5 : hC_h 6 n 5 x = V5 := by
      rw [a4, a3, a2, a1] at h5
      apply canc 5 (by norm_num)
      push_cast
      linear_combination h5 - r5
    exact a5

def hE_pt {R : Type*} [CommRing R] (m : ℕ) (z0 z1 z2 z3 z4 : R) : Fin (m+5) → R :=
  Fin.cons z0 (Fin.cons z1 (Fin.cons z2 (Fin.cons z3 (Fin.cons z4 (fun _ : Fin m => 0)))))

theorem hE_pt_sum {R : Type*} [CommRing R] (m k : ℕ) (z0 z1 z2 z3 z4 : R) :
    ∑ i, hE_pt m z0 z1 z2 z3 z4 i^(k+1) = z0^(k+1)+z1^(k+1)+z2^(k+1)+z3^(k+1)+z4^(k+1) := by
  simp [hE_pt, Fin.sum_univ_succ]
  ring

theorem hE_w : ∃ w : ℂ, w^2 = w - 1 := by
  refine ⟨⟨1/2, √3/2⟩, ?_⟩
  have h : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp [pow_two]; nlinarith
  · simp [pow_two]; ring

noncomputable def hE_dp (m : ℕ) : Fin (m+5) → DualNumber ℝ := hE_pt m 1 DualNumber.eps 0 0 0

theorem hE_canc_dual : ∀ c : ℕ, c ≠ 0 → ∀ x y : DualNumber ℝ, (c:DualNumber ℝ)*x = c*y → x = y := by
  intro c hc x y h
  have hc' : (c:ℝ) ≠ 0 := by exact_mod_cast hc
  rw [← nsmul_eq_mul, ← nsmul_eq_mul] at h
  have h1 := congrArg TrivSqZeroExt.fst h
  have h2 := congrArg TrivSqZeroExt.snd h
  rw [TrivSqZeroExt.fst_smul, TrivSqZeroExt.fst_smul, nsmul_eq_mul, nsmul_eq_mul] at h1
  rw [TrivSqZeroExt.snd_smul, TrivSqZeroExt.snd_smul, nsmul_eq_mul, nsmul_eq_mul] at h2
  exact TrivSqZeroExt.ext (mul_left_cancel₀ hc' h1) (mul_left_cancel₀ hc' h2)

theorem hE_canc_field {K : Type*} [Field K] [CharZero K] :
    ∀ c : ℕ, c ≠ 0 → ∀ x y : K, (c:K)*x = c*y → x = y := by
  intro c hc x y h
  exact mul_left_cancel₀ (by exact_mod_cast hc) h

theorem hE_neg {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) : ∀ d < 0, hD_c x d = 0 := by
  intro d hd
  simp [hD_c, hd]

theorem hE_dvals (m : ℕ) : hD_c (hE_dp m) 0 = 1 ∧ hD_c (hE_dp m) 1 = 1 + DualNumber.eps ∧
    hD_c (hE_dp m) 2 = 1 + DualNumber.eps ∧ hD_c (hE_dp m) 3 = 1 + DualNumber.eps ∧
    hD_c (hE_dp m) 4 = 1 + DualNumber.eps ∧ hD_c (hE_dp m) 5 = 1 + DualNumber.eps := by
  have he : (DualNumber.eps : DualNumber ℝ) * DualNumber.eps = 0 := DualNumber.eps_mul_eps
  apply hE_vals hE_canc_dual (hE_dp m) (1+DualNumber.eps) 1 1 1 1
  · rw [hE_dp, hE_pt_sum m 0]; ring
  · rw [hE_dp, hE_pt_sum m 1]; linear_combination he
  · rw [hE_dp, hE_pt_sum m 2]; linear_combination DualNumber.eps * he
  · rw [hE_dp, hE_pt_sum m 3]; linear_combination DualNumber.eps^2 * he
  · rw [hE_dp, hE_pt_sum m 4]; linear_combination DualNumber.eps^3 * he
  · rfl
  · linear_combination -he
  · linear_combination -he
  · linear_combination -he
  · linear_combination -he

noncomputable def hE_cp (m : ℕ) (w : ℂ) : Fin (m+5) → ℂ := hE_pt m 1 w (w-1) (-w) (1-w)

theorem hE_csum (m : ℕ) (w : ℂ) (hw : w^2 = w-1) :
    ∑ i, hE_cp m w i^1 = 1 ∧ ∑ i, hE_cp m w i^2 = -1 ∧ ∑ i, hE_cp m w i^3 = 1 ∧
    ∑ i, hE_cp m w i^4 = -1 ∧ ∑ i, hE_cp m w i^5 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hE_cp, hE_pt_sum m 0]; linear_combination (0) * hw
  · rw [hE_cp, hE_pt_sum m 1]; linear_combination (4) * hw
  · rw [hE_cp, hE_pt_sum m 2]; linear_combination (0) * hw
  · rw [hE_cp, hE_pt_sum m 3]; linear_combination (4*w^2 - 4*w + 4) * hw
  · rw [hE_cp, hE_pt_sum m 4]; linear_combination (0) * hw

theorem hE_cvals (m : ℕ) (w : ℂ) (hw : w^2 = w-1) : hD_c (hE_cp m w) 0 = 1 ∧ hD_c (hE_cp m w) 1 = 1 ∧
    hD_c (hE_cp m w) 2 = 0 ∧ hD_c (hE_cp m w) 3 = 0 ∧ hD_c (hE_cp m w) 4 = 0 ∧ hD_c (hE_cp m w) 5 = 0 := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := hE_csum m w hw
  apply hE_vals hE_canc_field (hE_cp m w) 1 (-1) 1 (-1) 1 1 0 0 0 0 s1 s2 s3 s4 s5 <;> norm_num

theorem hE_vvals (m : ℕ) : hD_c (fun _ : Fin (m+5) => (1:ℝ)) 0 = 1 ∧ hD_c (fun _ : Fin (m+5) => (1:ℝ)) 1 = (m+5:ℝ) ∧
    hD_c (fun _ : Fin (m+5) => (1:ℝ)) 2 = (m+5:ℝ)*(m+6)/2 ∧
    hD_c (fun _ : Fin (m+5) => (1:ℝ)) 3 = (m+5:ℝ)*(m+6)*(m+7)/6 ∧
    hD_c (fun _ : Fin (m+5) => (1:ℝ)) 4 = (m+5:ℝ)*(m+6)*(m+7)*(m+8)/24 ∧
    hD_c (fun _ : Fin (m+5) => (1:ℝ)) 5 = (m+5:ℝ)*(m+6)*(m+7)*(m+8)*(m+9)/120 := by
  apply hE_vals hE_canc_field _ (m+5:ℝ) (m+5:ℝ) (m+5:ℝ) (m+5:ℝ) (m+5:ℝ) <;> first | (simp; done) | ring

def hE_A (p : List ℕ) : ℕ := if p.length ≤ 1 then 1 else 0
def hE_B (p : List ℕ) : ℕ := if 1 ≤ p.sum ∧ (p.length ≤ 1 ∨ (p.length = 2 ∧ p.getD 1 0 = 1)) then 1 else 0
def hE_E (p : List ℕ) : ℕ := if ∀ x ∈ p, x = 1 then 1 else 0

set_option maxHeartbeats 4000000 in
theorem hE_tab (m : ℕ) (w : ℂ) (hw : w^2 = w-1) (p : List ℕ) (hp : p ∈ hB_L19) :
    0 < hD_s (hD_c (fun _ : Fin (m+5) => (1:ℝ))) p ∧
    hD_s (hD_c (hE_dp m)) p = (hE_A p : DualNumber ℝ) + (hE_B p : DualNumber ℝ) * DualNumber.eps ∧
    hD_s (hD_c (hE_cp m w)) p = (hE_E p : ℂ) := by
  have he : (DualNumber.eps : DualNumber ℝ) * DualNumber.eps = 0 := DualNumber.eps_mul_eps
  obtain ⟨v0, v1, v2, v3, v4, v5⟩ := hE_vvals m
  obtain ⟨d0, d1, d2, d3, d4, d5⟩ := hE_dvals m
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := hE_cvals m w hw
  obtain ⟨fv0, fv1, fv2, fv3, fv4, fv5, fv6, fv7, fv8, fv9, fv10, fv11, fv12, fv13, fv14, fv15, fv16, fv17, fv18⟩ := hD_s19 (hD_c (fun _ : Fin (m+5) => (1:ℝ))) (hE_neg _) v0
  obtain ⟨fd0, fd1, fd2, fd3, fd4, fd5, fd6, fd7, fd8, fd9, fd10, fd11, fd12, fd13, fd14, fd15, fd16, fd17, fd18⟩ := hD_s19 (hD_c (hE_dp m)) (hE_neg _) d0
  obtain ⟨fc0, fc1, fc2, fc3, fc4, fc5, fc6, fc7, fc8, fc9, fc10, fc11, fc12, fc13, fc14, fc15, fc16, fc17, fc18⟩ := hD_s19 (hD_c (hE_cp m w)) (hE_neg _) c0
  simp only [hB_L19, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨?_, ?_, ?_⟩
    · rw [fv0]; try simp only [v1, v2, v3, v4, v5]
      ring_nf; positivity
    · rw [fd0, show hE_A [] = 1 by decide, show hE_B [] = 0 by decide]
      try simp only [d1, d2, d3, d4, d5]
      push_cast; linear_combination (0) * he
    · rw [fc0, show hE_E [] = 1 by decide]
      try simp only [c1, c2, c3, c4, c5]
      norm_num
  · refine ⟨?_, ?_, ?_⟩
    · rw [fv1]; try simp only [v1, v2, v3, v4, v5]
      ring_nf; positivity
    · rw [fd1, show hE_A [1] = 1 by decide, show hE_B [1] = 1 by decide]
      try simp only [d1, d2, d3, d4, d5]
      push_cast; linear_combination (0) * he
    · rw [fc1, show hE_E [1] = 1 by decide]
      try simp only [c1, c2, c3, c4, c5]
      norm_num
  · refine ⟨?_, ?_, ?_⟩
    · rw [fv2]; try simp only [v1, v2, v3, v4, v5]
      ring_nf; positivity
    · rw [fd2, show hE_A [2] = 1 by decide, show hE_B [2] = 1 by decide]
      try simp only [d1, d2, d3, d4, d5]
      push_cast; linear_combination (0) * he
    · rw [fc2, show hE_E [2] = 0 by decide]
      try simp only [c1, c2, c3, c4, c5]
      norm_num
  · refine ⟨?_, ?_, ?_⟩
    · rw [fv3]; try simp only [v1, v2, v3, v4, v5]
      ring_nf; positivity
    · rw [fd3, show hE_A [1,1] = 0 by decide, show hE_B [1,1] = 1 by decide]
      try simp only [d1, d2, d3, d4, d5]
      push_cast; linear_combination (1) * he
    · rw [fc3, show hE_E [1,1] = 1 by decide]
      try simp only [c1, c2, c3, c4, c5]
      norm_num
  · refine ⟨?_, ?_, ?_⟩
    · rw [fv4]; try simp only [v1, v2, v3, v4, v5]
      ring_nf; positivity
    · rw [fd4, show hE_A [3] = 1 by decide, show hE_B [3] = 1 by decide]
      try simp only [d1, d2, d3, d4, d5]
      push_cast; linear_combination (0) * he
    · rw [fc4, show hE_E [3] = 0 by decide]
      try simp only [c1, c2, c3, c4, c5]
      norm_num
  · refine ⟨?_, ?_, ?_⟩
    · rw [fv5]; try simp only [v1, v2, v3, v4, v5]
      ring_nf; positivity
    · rw [fd5, show hE_A [2,1] = 0 by decide, show hE_B [2,1] = 1 by decide]
      try simp only [d1, d2, d3, d4, d5]
      push_cast; linear_combination (1) * he
    · rw [fc5, show hE_E [2,1] = 0 by decide]
      try simp only [c1, c2, c3, c4, c5]
      norm_num
  · refine ⟨?_, ?_, ?_⟩
    · rw [fv6]; try simp only [v1, v2, v3, v4, v5]
      ring_nf; positivity
    · rw [fd6, show hE_A [1,1,1] = 0 by decide, show hE_B [1,1,1] = 0 by decide]
      try simp only [d1, d2, d3, d4, d5]
      push_cast; linear_combination (DualNumber.eps + 1) * he
    · rw [fc6, show hE_E [1,1,1] = 1 by decide]
      try simp only [c1, c2, c3, c4, c5]
      norm_num
  · refine ⟨?_, ?_, ?_⟩
    · rw [fv7]; try simp only [v1, v2, v3, v4, v5]
      ring_nf; positivity
    · rw [fd7, show hE_A [4] = 1 by decide, show hE_B [4] = 1 by decide]
      try simp only [d1, d2, d3, d4, d5]
      push_cast; linear_combination (0) * he
    · rw [fc7, show hE_E [4] = 0 by decide]
      try simp only [c1, c2, c3, c4, c5]
      norm_num
  · refine ⟨?_, ?_, ?_⟩
    · rw [fv8]; try simp only [v1, v2, v3, v4, v5]
      ring_nf; positivity
    · rw [fd8, show hE_A [3,1] = 0 by decide, show hE_B [3,1] = 1 by decide]
      try simp only [d1, d2, d3, d4, d5]
      push_cast; linear_combination (1) * he
    · rw [fc8, show hE_E [3,1] = 0 by decide]
      try simp only [c1, c2, c3, c4, c5]
      norm_num
  · refine ⟨?_, ?_, ?_⟩
    · rw [fv9]; try simp only [v1, v2, v3, v4, v5]
      ring_nf; positivity
    · rw [fd9, show hE_A [2,2] = 0 by decide, show hE_B [2,2] = 0 by decide]
      try simp only [d1, d2, d3, d4, d5]
      push_cast; linear_combination (0) * he
    · rw [fc9, show hE_E [2,2] = 0 by decide]
      try simp only [c1, c2, c3, c4, c5]
      norm_num
  · refine ⟨?_, ?_, ?_⟩
    · rw [fv10]; try simp only [v1, v2, v3, v4, v5]
      ring_nf; positivity
    · rw [fd10, show hE_A [2,1,1] = 0 by decide, show hE_B [2,1,1] = 0 by decide]
      try simp only [d1, d2, d3, d4, d5]
      push_cast; linear_combination (DualNumber.eps + 1) * he
    · rw [fc10, show hE_E [2,1,1] = 0 by decide]
      try simp only [c1, c2, c3, c4, c5]
      norm_num
  · refine ⟨?_, ?_, ?_⟩
    · rw [fv11]; try simp only [v1, v2, v3, v4, v5]
      ring_nf; positivity
    · rw [fd11, show hE_A [1,1,1,1] = 0 by decide, show hE_B [1,1,1,1] = 0 by decide]
      try simp only [d1, d2, d3, d4, d5]
      push_cast; linear_combination (DualNumber.eps^2 + DualNumber.eps) * he
    · rw [fc11, show hE_E [1,1,1,1] = 1 by decide]
      try simp only [c1, c2, c3, c4, c5]
      norm_num
  · refine ⟨?_, ?_, ?_⟩
    · rw [fv12]; try simp only [v1, v2, v3, v4, v5]
      ring_nf; positivity
    · rw [fd12, show hE_A [5] = 1 by decide, show hE_B [5] = 1 by decide]
      try simp only [d1, d2, d3, d4, d5]
      push_cast; linear_combination (0) * he
    · rw [fc12, show hE_E [5] = 0 by decide]
      try simp only [c1, c2, c3, c4, c5]
      norm_num
  · refine ⟨?_, ?_, ?_⟩
    · rw [fv13]; try simp only [v1, v2, v3, v4, v5]
      ring_nf; positivity
    · rw [fd13, show hE_A [4,1] = 0 by decide, show hE_B [4,1] = 1 by decide]
      try simp only [d1, d2, d3, d4, d5]
      push_cast; linear_combination (1) * he
    · rw [fc13, show hE_E [4,1] = 0 by decide]
      try simp only [c1, c2, c3, c4, c5]
      norm_num
  · refine ⟨?_, ?_, ?_⟩
    · rw [fv14]; try simp only [v1, v2, v3, v4, v5]
      ring_nf; positivity
    · rw [fd14, show hE_A [3,2] = 0 by decide, show hE_B [3,2] = 0 by decide]
      try simp only [d1, d2, d3, d4, d5]
      push_cast; linear_combination (0) * he
    · rw [fc14, show hE_E [3,2] = 0 by decide]
      try simp only [c1, c2, c3, c4, c5]
      norm_num
  · refine ⟨?_, ?_, ?_⟩
    · rw [fv15]; try simp only [v1, v2, v3, v4, v5]
      ring_nf; positivity
    · rw [fd15, show hE_A [3,1,1] = 0 by decide, show hE_B [3,1,1] = 0 by decide]
      try simp only [d1, d2, d3, d4, d5]
      push_cast; linear_combination (DualNumber.eps + 1) * he
    · rw [fc15, show hE_E [3,1,1] = 0 by decide]
      try simp only [c1, c2, c3, c4, c5]
      norm_num
  · refine ⟨?_, ?_, ?_⟩
    · rw [fv16]; try simp only [v1, v2, v3, v4, v5]
      ring_nf; positivity
    · rw [fd16, show hE_A [2,2,1] = 0 by decide, show hE_B [2,2,1] = 0 by decide]
      try simp only [d1, d2, d3, d4, d5]
      push_cast; linear_combination (0) * he
    · rw [fc16, show hE_E [2,2,1] = 0 by decide]
      try simp only [c1, c2, c3, c4, c5]
      norm_num
  · refine ⟨?_, ?_, ?_⟩
    · rw [fv17]; try simp only [v1, v2, v3, v4, v5]
      ring_nf; positivity
    · rw [fd17, show hE_A [2,1,1,1] = 0 by decide, show hE_B [2,1,1,1] = 0 by decide]
      try simp only [d1, d2, d3, d4, d5]
      push_cast; linear_combination (DualNumber.eps^2 + DualNumber.eps) * he
    · rw [fc17, show hE_E [2,1,1,1] = 0 by decide]
      try simp only [c1, c2, c3, c4, c5]
      norm_num
  · refine ⟨?_, ?_, ?_⟩
    · rw [fv18]; try simp only [v1, v2, v3, v4, v5]
      ring_nf; positivity
    · rw [fd18, show hE_A [1,1,1,1,1] = 0 by decide, show hE_B [1,1,1,1,1] = 0 by decide]
      try simp only [d1, d2, d3, d4, d5]
      push_cast; linear_combination (DualNumber.eps^3 + DualNumber.eps^2) * he
    · rw [fc18, show hE_E [1,1,1,1,1] = 1 by decide]
      try simp only [c1, c2, c3, c4, c5]
      norm_num

noncomputable def hF_S (n : ℕ) (p : List ℕ) : MvPolynomial (Fin n) ℝ := hD_s (hD_c MvPolynomial.X) p

noncomputable def hF_d (m : ℕ) : MvPolynomial (Fin (m+5)) ℝ →+* DualNumber ℝ :=
  MvPolynomial.eval₂Hom (algebraMap ℝ (DualNumber ℝ)) (hE_dp m)

noncomputable def hF_e (m : ℕ) (w : ℂ) : MvPolynomial (Fin (m+5)) ℝ →+* ℂ :=
  MvPolynomial.eval₂Hom (algebraMap ℝ ℂ) (hE_cp m w)

theorem hF_S_eval (n : ℕ) (p : List ℕ) (x : Fin n → ℝ) : MvPolynomial.eval x (hF_S n p) = schur p x := by
  rw [hD_schur, hF_S, hD_s_map]
  simp

def hF_good (m : ℕ) (w : ℂ) (P : MvPolynomial (Fin (m+5)) ℝ) : Prop :=
  ∃ d, P.IsHomogeneous d ∧ (d ≤ 5 → ∃ e : ℝ, hF_e m w P = (e:ℂ) ∧
    hD_KP d (MvPolynomial.eval (fun _ => (1:ℝ)) P) (TrivSqZeroExt.fst (hF_d m P)) (TrivSqZeroExt.snd (hF_d m P)) e)

theorem hF_good_zero (m : ℕ) (w : ℂ) : hF_good m w 0 :=
  ⟨6, MvPolynomial.isHomogeneous_zero _ _ _, fun h => absurd h (by norm_num)⟩

theorem hF_good_mul (m : ℕ) (w : ℂ) (P Q : MvPolynomial (Fin (m+5)) ℝ) (hP : hF_good m w P)
    (hQ : hF_good m w Q) : hF_good m w (P*Q) := by
  obtain ⟨d, h1, h2⟩ := hP
  obtain ⟨d', h1', h2'⟩ := hQ
  refine ⟨d+d', h1.mul h1', fun h => ?_⟩
  obtain ⟨e, h3, h4⟩ := h2 (by omega)
  obtain ⟨e', h3', h4'⟩ := h2' (by omega)
  refine ⟨e*e', by rw [map_mul, h3, h3']; push_cast; rfl, ?_⟩
  have := hD_KP_mul d d' _ _ _ _ _ _ _ _ h h4 h4'
  rw [map_mul, map_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul]
  simpa [mul_comm] using this

theorem hF_good_C (m : ℕ) (w : ℂ) (c : ℝ) (hc : 0 ≤ c) : hF_good m w (MvPolynomial.C c) := by
  rcases hc.eq_or_lt with h | h
  · rw [← h, map_zero]; exact hF_good_zero m w
  · refine ⟨0, MvPolynomial.isHomogeneous_C _ _, fun _ => ⟨c, by simp [hF_e], ?_⟩⟩
    left
    simp [hF_d, TrivSqZeroExt.algebraMap_eq_inl, h, h.le]

noncomputable def hF_N (n : ℕ) (p : List ℕ) : MvPolynomial (Fin n) ℝ :=
  MvPolynomial.C (schur p (fun _ : Fin n => (1:ℝ)))⁻¹ * hF_S n p

theorem hF_N_eval (n : ℕ) (p : List ℕ) :
    normalized (@schur n p) = fun x => MvPolynomial.eval x (hF_N n p) := by
  funext x
  rw [hF_N, map_mul, hF_S_eval, MvPolynomial.eval_C, normalized]
  ring

theorem hF_N_hom (n : ℕ) (p : List ℕ) : (hF_N n p).IsHomogeneous p.sum := by
  have := (MvPolynomial.isHomogeneous_C (Fin n) (schur p (fun _ : Fin n => (1:ℝ)))⁻¹).mul (hD_s_hom n p)
  rw [zero_add] at this
  exact this

theorem hF_N_vals (m : ℕ) (w : ℂ) (hw : w^2 = w-1) (p : List ℕ) (hp : p ∈ hB_L19) :
    ∃ c : ℝ, 0 < c ∧ MvPolynomial.eval (fun _ => (1:ℝ)) (hF_N (m+5) p) = 1 ∧
      TrivSqZeroExt.fst (hF_d m (hF_N (m+5) p)) = c * (hE_A p : ℝ) ∧
      TrivSqZeroExt.snd (hF_d m (hF_N (m+5) p)) = c * (hE_B p : ℝ) ∧
      hF_e m w (hF_N (m+5) p) = ((c * (hE_E p : ℝ) : ℝ) : ℂ) := by
  obtain ⟨h1, h2, h3⟩ := hE_tab m w hw p hp
  rw [← hD_schur] at h1
  have hd : hF_d m (hF_S (m+5) p) = hD_s (hD_c (hE_dp m)) p := by
    rw [hF_S, hD_s_map]; simp [hF_d]
  have he : hF_e m w (hF_S (m+5) p) = hD_s (hD_c (hE_cp m w)) p := by
    rw [hF_S, hD_s_map]; simp [hF_e]
  refine ⟨(schur p (fun _ : Fin (m+5) => (1:ℝ)))⁻¹, inv_pos.2 h1, ?_, ?_, ?_, ?_⟩
  · rw [hF_N, map_mul, hF_S_eval, MvPolynomial.eval_C]
    exact inv_mul_cancel₀ h1.ne'
  · rw [hF_N, map_mul, hd, h2]
    simp [hF_d, TrivSqZeroExt.algebraMap_eq_inl]
  · rw [hF_N, map_mul, hd, h2]
    simp [hF_d, TrivSqZeroExt.algebraMap_eq_inl]
  · rw [hF_N, map_mul, he, h3]
    simp [hF_e]

theorem hF_good_pure (m : ℕ) (w : ℂ) (hw : w^2 = w-1) (p : List ℕ) (hp : Partition p) :
    hF_good m w (hF_N (m+5) p) := by
  refine ⟨p.sum, hF_N_hom _ _, fun h => ?_⟩
  have hp' := hB_enum19 p hp h
  obtain ⟨c, hc, h1, h2, h3, h4⟩ := hF_N_vals m w hw p hp'
  refine ⟨_, h4, ?_⟩
  rw [h1, h2, h3]
  left
  refine ⟨one_pos, by positivity, by positivity, by positivity, fun h => ?_⟩
  have key : ∀ p ∈ hB_L19, p.sum ≤ 1 → hE_A p = 1 := by decide
  rw [key p hp' h]
  simpa using hc

theorem hF_good_diff (m : ℕ) (w : ℂ) (hw : w^2 = w-1) (p q : List ℕ) (hp : Partition p) (hq : Partition q)
    (hpq : Dominates p q) : hF_good m w (hF_N (m+5) p - hF_N (m+5) q) := by
  by_cases hne : p = q
  · rw [hne, sub_self]; exact hF_good_zero m w
  refine ⟨p.sum, (hF_N_hom _ _).sub (by rw [hpq.1]; exact hF_N_hom _ _), fun h => ?_⟩
  have hp' := hB_enum19 p hp h
  have hq' := hB_enum19 q hq (by rw [← hpq.1]; exact h)
  have key : ∀ p ∈ hB_L19, ∀ q ∈ hB_L19, p.sum = q.sum → (∀ k < 6, (q.take k).sum ≤ (p.take k).sum) → p ≠ q →
      2 ≤ p.sum ∧ hE_E p = 0 ∧ hE_A q = 0 ∧ (hE_A p = 1 ∨ (hE_A p = 0 ∧ hE_B q = 0)) ∧
      (p.sum = 2 → hE_A p = 1) ∧ (p.sum = 3 → hE_A p = 1 ∨ (hE_A p = 0 ∧ hE_B p = 1)) := by decide
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := key p hp' q hq' hpq.1 (fun k _ => hpq.2 k) hne
  obtain ⟨c, hc, h1, h2, h3, h4⟩ := hF_N_vals m w hw p hp'
  obtain ⟨c', hc', h1', h2', h3', h4'⟩ := hF_N_vals m w hw q hq'
  refine ⟨_, by rw [map_sub, h4, h4', ← Complex.ofReal_sub], ?_⟩
  rw [map_sub, map_sub, TrivSqZeroExt.fst_sub, TrivSqZeroExt.snd_sub, h1, h2, h3, h1', h2', h3', k2, k3]
  right; left
  refine ⟨by ring, ?_, ?_, k1, ?_, ?_⟩
  · have : 0 ≤ c' * (hE_E q : ℝ) := by positivity
    simpa using this
  · rcases k4 with h | ⟨h, h'⟩
    · left; rw [h]; simpa using hc
    · right; rw [h, h']; refine ⟨by simp, ?_⟩
      have : 0 ≤ c * (hE_B p : ℝ) := by positivity
      simpa using this
  · intro h; rw [k5 h]; simpa using hc
  · intro h
    rcases k6 h with h5 | ⟨h5, h6⟩
    · left; rw [h5]; simpa using hc
    · right
      rcases k4 with h | ⟨_, h'⟩
      · omega
      · rw [h5, h6, h']; exact ⟨by simp, by simpa using hc⟩

def hF_sum (m : ℕ) (w : ℂ) (P : MvPolynomial (Fin (m+5)) ℝ) : Prop :=
  hD_LL (MvPolynomial.eval (fun _ => (1:ℝ)) (MvPolynomial.homogeneousComponent 5 P))
    (TrivSqZeroExt.fst (hF_d m (MvPolynomial.homogeneousComponent 5 P)))
    (TrivSqZeroExt.snd (hF_d m (MvPolynomial.homogeneousComponent 5 P)))
    (hF_e m w (MvPolynomial.homogeneousComponent 5 P)).re

theorem hF_sum_zero (m : ℕ) (w : ℂ) (P : MvPolynomial (Fin (m+5)) ℝ)
    (h : MvPolynomial.homogeneousComponent 5 P = 0) : hF_sum m w P := by
  unfold hF_sum
  rw [h]
  simp [hD_LL]

theorem hF_good_sum (m : ℕ) (w : ℂ) (P : MvPolynomial (Fin (m+5)) ℝ) (h : hF_good m w P) : hF_sum m w P := by
  obtain ⟨d, h1, h2⟩ := h
  have h3 := MvPolynomial.homogeneousComponent_of_mem (m := 5)
    ((MvPolynomial.mem_homogeneousSubmodule d P).2 h1)
  by_cases hd : 5 = d
  · subst hd
    rw [if_pos rfl] at h3
    obtain ⟨e, h4, h5⟩ := h2 le_rfl
    unfold hF_sum
    rw [h3, h4]
    exact hD_KP_LL _ _ _ _ h5
  · rw [if_neg hd] at h3
    exact hF_sum_zero m w P h3

theorem hF_closure (m : ℕ) (w : ℂ) (hw : w^2 = w-1) (g : Vars (m+5) → ℝ) (hg : InSemiring (@schur (m+5)) g) :
    ∃ P : MvPolynomial (Fin (m+5)) ℝ, g = (fun x => MvPolynomial.eval x P) ∧ hF_sum m w P := by
  unfold InSemiring at hg
  rw [Subsemiring.mem_closure_iff] at hg
  induction hg using AddSubmonoid.closure_induction with
  | mem x hx =>
    have : ∃ P : MvPolynomial (Fin (m+5)) ℝ, x = (fun x => MvPolynomial.eval x P) ∧ hF_good m w P := by
      have hx' : x ∈ Submonoid.closure (Generator (@schur (m+5))) := hx
      clear hx
      induction hx' using Submonoid.closure_induction with
      | mem y hy =>
        rcases hy with ⟨c, hc, rfl⟩ | ⟨p, hp, _, rfl⟩ | ⟨p, q, hp, hq, _, _, hpq, rfl⟩
        · exact ⟨MvPolynomial.C c, by simp, hF_good_C m w c hc⟩
        · exact ⟨_, hF_N_eval _ p, hF_good_pure m w hw p hp⟩
        · refine ⟨_, ?_, hF_good_diff m w hw p q hp hq hpq⟩
          rw [hF_N_eval, hF_N_eval]
          funext x
          simp
      | one => exact ⟨MvPolynomial.C 1, by funext x; simp, hF_good_C m w 1 zero_le_one⟩
      | mul a b _ _ ha hb =>
        obtain ⟨P, rfl, hP⟩ := ha
        obtain ⟨Q, rfl, hQ⟩ := hb
        exact ⟨P*Q, by funext x; simp, hF_good_mul m w P Q hP hQ⟩
    obtain ⟨P, h1, h2⟩ := this
    exact ⟨P, h1, hF_good_sum m w P h2⟩
  | zero => exact ⟨0, by funext x; simp, hF_sum_zero m w 0 (by simp)⟩
  | add a b _ _ ha hb =>
    obtain ⟨P, rfl, hP⟩ := ha
    obtain ⟨Q, rfl, hQ⟩ := hb
    refine ⟨P+Q, by funext x; simp, ?_⟩
    have := hD_LL_add _ _ _ _ _ _ _ _ hP hQ
    unfold hF_sum
    rw [map_add, map_add, map_add, map_add, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, Complex.add_re]
    exact this

theorem hF_main (m : ℕ) (w : ℂ) (hw : w^2 = w-1) (Q : MvPolynomial (Fin (m+5)) ℝ) (hQ : Q.IsHomogeneous 5)
    (h1 : MvPolynomial.eval (fun _ => (1:ℝ)) Q = 0) (h2 : TrivSqZeroExt.fst (hF_d m Q) = 0)
    (h3 : TrivSqZeroExt.snd (hF_d m Q) = 0) (h4 : 0 < (hF_e m w Q).re) :
    ¬ InSemiring (@schur (m+5)) (fun x => MvPolynomial.eval x Q) := by
  intro h
  obtain ⟨P, h5, h6⟩ := hF_closure m w hw _ h
  have : Q = P := MvPolynomial.funext (fun x => congrFun h5 x)
  subst this
  have h7 := MvPolynomial.homogeneousComponent_of_mem (m := 5)
    ((MvPolynomial.mem_homogeneousSubmodule 5 Q).2 hQ)
  rw [if_pos rfl] at h7
  unfold hF_sum at h6
  rw [h7, h1, h2, h3] at h6
  rcases h6 with h | ⟨_, h | ⟨_, h | ⟨_, h⟩⟩⟩ <;> linarith

theorem hG_ps1 {n : ℕ} (x : Vars n) : powerSum [5] x = (∑ i, x i^5) ∧
    powerSum [4,1] x = (∑ i, x i^4) * (∑ i, x i^1) ∧
    powerSum [3,2] x = (∑ i, x i^3) * (∑ i, x i^2) ∧
    powerSum [3,1,1] x = (∑ i, x i^3) * (∑ i, x i^1) * (∑ i, x i^1) ∧
    powerSum [2,2,1] x = (∑ i, x i^2) * (∑ i, x i^2) * (∑ i, x i^1) ∧
    powerSum [2,1,1,1] x = (∑ i, x i^2) * (∑ i, x i^1) * (∑ i, x i^1) * (∑ i, x i^1) ∧
    powerSum [1,1,1,1,1] x = (∑ i, x i^1) * (∑ i, x i^1) * (∑ i, x i^1) * (∑ i, x i^1) * (∑ i, x i^1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [powerSum, mul_assoc]

set_option maxHeartbeats 2000000 in
theorem hG_FM (n : ℕ) (hn : 5 ≤ n) (a : ℝ) (ha : 0 < a) (p : Part) (hp : p ∈ hB_L) (x : Vars n) :
    hB_F n a p x = hB_M a p [5] * monomial [5] x + hB_M a p [4,1] * monomial [4,1] x + hB_M a p [3,2] * monomial [3,2] x + hB_M a p [3,1,1] * monomial [3,1,1] x + hB_M a p [2,2,1] * monomial [2,2,1] x + hB_M a p [2,1,1,1] * monomial [2,1,1,1] x + hB_M a p [1,1,1,1,1] * monomial [1,1,1,1,1] x := by
  have b5 := hA_bridge n [5] (by simp; try omega) (by decide) x
  have b41 := hA_bridge n [4,1] (by simp; try omega) (by decide) x
  have b32 := hA_bridge n [3,2] (by simp; try omega) (by decide) x
  have b311 := hA_bridge n [3,1,1] (by simp; try omega) (by decide) x
  have b221 := hA_bridge n [2,2,1] (by simp; try omega) (by decide) x
  have b2111 := hA_bridge n [2,1,1,1] (by simp; try omega) (by decide) x
  have b11111 := hA_bridge n [1,1,1,1,1] (by simp; try omega) (by decide) x
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, m5, m41, m32, m311, m221, m2111, m11111⟩ := hA_mon_all n x
  obtain ⟨s5, s41, s32, s311, s221, s2111, s11111⟩ := hG_ps1 x
  rw [m5] at b5
  rw [m41] at b41
  rw [m32] at b32
  rw [m311] at b311
  rw [m221] at b221
  rw [m2111] at b2111
  rw [m11111] at b11111
  unfold hB_F
  rw [b5, b41, b32, b311, b221, b2111, b11111, s5, s41, s32, s311, s221, s2111, s11111]
  generalize (∑ i, x i^1) = p1
  generalize (∑ i, x i^2) = p2
  generalize (∑ i, x i^3) = p3
  generalize (∑ i, x i^4) = p4
  generalize (∑ i, x i^5) = p5
  simp only [hB_L, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp [hB_B, hB_M, hB_row]
    field_simp
    try ring

theorem hG_hall (n : ℕ) (hn : 5 ≤ n) (τ : ℝ) (hτ : 0 < 1/τ) :
    HallFamily n 5 (jackWeight τ) (hB_F n (1/τ)) := by
  refine ⟨fun p => Finsupp.onFinset hB_L.toFinset (hB_M (1/τ) p) (hB_M_supp _ p),
    fun p => Finsupp.onFinset hB_L.toFinset (hB_B (1/τ) p) (hB_B_supp _ p), ?_, ?_⟩
  · intro p hp
    have hp' := hB_enum p hp
    refine ⟨hB_M_one _ p hp', ?_, ?_, ?_⟩
    · intro q hq
      exact ⟨hB_shape q (List.mem_toFinset.1 (hB_M_supp _ p q hq)), hB_M_dom _ p q hp' hq⟩
    · intro q hq
      exact hB_shape q (List.mem_toFinset.1 (hB_B_supp _ p q hq))
    · intro x
      constructor
      · rw [hB_sum, hG_FM n hn _ hτ p hp' x]
      · rw [hB_sum, hB_F]
  · intro p q hp hq hpq
    have h := hB_sum (hB_B (1/τ) p) (hB_B_supp _ p) (fun r => hB_B (1/τ) q r * jackWeight τ r)
    have h2 := hB_orth (1/τ) hτ p q (hB_enum p hp) (hB_enum q hq) hpq
    rw [hB_w5, hB_w41, hB_w32, hB_w311, hB_w221, hB_w2111, hB_w11111] at h
    rw [h2] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro r _
    simp only [Finsupp.onFinset_apply]
    try ring

noncomputable def hG_ps {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) (q : List ℕ) : R :=
  (q.map (fun k => ∑ i, x i^k)).prod

theorem hG_ps_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ} (x : Fin n → R) (q : List ℕ) :
    f (hG_ps x q) = hG_ps (fun i => f (x i)) q := by
  unfold hG_ps
  rw [map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  simp

theorem hG_ps_hom (n : ℕ) (q : List ℕ) :
    (hG_ps (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℝ) q).IsHomogeneous q.sum := by
  induction q with
  | nil => simpa [hG_ps] using MvPolynomial.isHomogeneous_one (Fin n) ℝ
  | cons k t ih =>
    have h : (∑ i, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ)^k).IsHomogeneous k := by
      apply MvPolynomial.IsHomogeneous.sum
      intro i _
      simpa using (MvPolynomial.isHomogeneous_X ℝ i).pow k
    have := h.mul ih
    simpa [hG_ps] using this

noncomputable def hG_G (n : ℕ) (a : ℝ) (p : List ℕ) : MvPolynomial (Fin n) ℝ :=
  MvPolynomial.C (hB_B a p [5]) * hG_ps MvPolynomial.X [5] + MvPolynomial.C (hB_B a p [4,1]) * hG_ps MvPolynomial.X [4,1] + MvPolynomial.C (hB_B a p [3,2]) * hG_ps MvPolynomial.X [3,2] + MvPolynomial.C (hB_B a p [3,1,1]) * hG_ps MvPolynomial.X [3,1,1] + MvPolynomial.C (hB_B a p [2,2,1]) * hG_ps MvPolynomial.X [2,2,1] + MvPolynomial.C (hB_B a p [2,1,1,1]) * hG_ps MvPolynomial.X [2,1,1,1] + MvPolynomial.C (hB_B a p [1,1,1,1,1]) * hG_ps MvPolynomial.X [1,1,1,1,1]

theorem hG_G_eval (n : ℕ) (a : ℝ) (p : List ℕ) (x : Vars n) : MvPolynomial.eval x (hG_G n a p) = hB_F n a p x := by
  unfold hG_G hB_F
  simp only [map_add, map_mul, MvPolynomial.eval_C, hG_ps_map, MvPolynomial.eval_X]
  rfl

theorem hG_G_hom (n : ℕ) (a : ℝ) (p : List ℕ) : (hG_G n a p).IsHomogeneous 5 := by
  have key : ∀ (c : ℝ) (q : List ℕ), q.sum = 5 →
      (MvPolynomial.C c * hG_ps (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℝ) q).IsHomogeneous 5 := by
    intro c q hq
    have := (MvPolynomial.isHomogeneous_C (Fin n) c).mul (hG_ps_hom n q)
    rw [zero_add, hq] at this
    exact this
  unfold hG_G
  exact (((((((key _ _ rfl).add (key _ _ rfl)).add (key _ _ rfl)).add (key _ _ rfl)).add (key _ _ rfl)).add
    (key _ _ rfl)).add (key _ _ rfl))

theorem hG_dp (m : ℕ) : ∑ i, hE_dp m i^1 = 1 + DualNumber.eps ∧ ∑ i, hE_dp m i^2 = 1 ∧
    ∑ i, hE_dp m i^3 = 1 ∧ ∑ i, hE_dp m i^4 = 1 ∧ ∑ i, hE_dp m i^5 = 1 := by
  have he : (DualNumber.eps : DualNumber ℝ) * DualNumber.eps = 0 := DualNumber.eps_mul_eps
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hE_dp, hE_pt_sum m 0]; ring
  · rw [hE_dp, hE_pt_sum m 1]; linear_combination he
  · rw [hE_dp, hE_pt_sum m 2]; linear_combination DualNumber.eps * he
  · rw [hE_dp, hE_pt_sum m 3]; linear_combination DualNumber.eps^2 * he
  · rw [hE_dp, hE_pt_sum m 4]; linear_combination DualNumber.eps^3 * he

theorem hG_dual (m : ℕ) (a : ℝ) (ha : 0 < a) (p : List ℕ) (hp : p = [3,2] ∨ p = [3,1,1]) :
    TrivSqZeroExt.fst (hF_d m (hG_G (m+5) a p)) = 0 ∧ TrivSqZeroExt.snd (hF_d m (hG_G (m+5) a p)) = 0 := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := hG_dp m
  have hX : (fun i => hF_d m (MvPolynomial.X i)) = hE_dp m := by funext i; simp [hF_d]
  have hC : ∀ c : ℝ, hF_d m (MvPolynomial.C c) = TrivSqZeroExt.inl c := by
    intro c; simp [hF_d, TrivSqZeroExt.algebraMap_eq_inl]
  unfold hG_G
  simp only [map_add, map_mul, hG_ps_map, hX, hC]
  simp only [hG_ps, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, s1, s2, s3, s4, s5]
  rcases hp with rfl | rfl <;>
  · constructor <;>
    · simp [hB_B, hB_row]
      field_simp
      try ring

theorem hG_e (m : ℕ) (w : ℂ) (hw : w^2 = w-1) (a : ℝ) (p : List ℕ) :
    hF_e m w (hG_G (m+5) a p) = ((hB_B a p [5] * (1) + hB_B a p [4,1] * (-1) + hB_B a p [3,2] * (-1) + hB_B a p [3,1,1] * (1) + hB_B a p [2,2,1] * (1) + hB_B a p [2,1,1,1] * (-1) + hB_B a p [1,1,1,1,1] * (1) : ℝ) : ℂ) := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := hE_csum m w hw
  have hX : (fun i => hF_e m w (MvPolynomial.X i)) = hE_cp m w := by funext i; simp [hF_e]
  have hC : ∀ c : ℝ, hF_e m w (MvPolynomial.C c) = (c:ℂ) := by
    intro c; simp [hF_e]
  unfold hG_G
  simp only [map_add, map_mul, hG_ps_map, hX, hC]
  simp only [hG_ps, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, s1, s2, s3, s4, s5]
  push_cast
  try ring

theorem hG_v (m : ℕ) (a : ℝ) (p : List ℕ) :
    hB_F (m+5) a p (fun _ => 1) = hB_B a p [5] * (m+5:ℝ)^1 + hB_B a p [4,1] * (m+5:ℝ)^2 + hB_B a p [3,2] * (m+5:ℝ)^2 + hB_B a p [3,1,1] * (m+5:ℝ)^3 + hB_B a p [2,2,1] * (m+5:ℝ)^3 + hB_B a p [2,1,1,1] * (m+5:ℝ)^4 + hB_B a p [1,1,1,1,1] * (m+5:ℝ)^5 := by
  unfold hB_F
  simp [powerSum]
  try ring

theorem hG_v32 (m : ℕ) (a : ℝ) (ha : 0 < a) : hB_F (m+5) a [3,2] (fun _ => 1) =
    (m+5:ℝ)*(a+m+5)*(2*a+m+5)*(m+4)*(a+m+4)/(2*(a+1)^2*(a+2)) := by
  rw [hG_v]
  simp [hB_B, hB_row]
  field_simp
  try ring

theorem hG_v311 (m : ℕ) (a : ℝ) (ha : 0 < a) : hB_F (m+5) a [3,1,1] (fun _ => 1) =
    (m+5:ℝ)*(a+m+5)*(2*a+m+5)*(m+3)*(m+4)/(2*(a+1)*(2*a+3)) := by
  rw [hG_v]
  simp [hB_B, hB_row]
  field_simp
  try ring

theorem hG_e32 (a : ℝ) (ha : 0 < a) : hB_B a [3,2] [5] * (1) + hB_B a [3,2] [4,1] * (-1) + hB_B a [3,2] [3,2] * (-1) + hB_B a [3,2] [3,1,1] * (1) + hB_B a [3,2] [2,2,1] * (1) + hB_B a [3,2] [2,1,1,1] * (-1) + hB_B a [3,2] [1,1,1,1,1] * (1) =
    -(a-2)*(a-1)*(2*a-1)/((a+1)^2*(a+2)) := by
  simp [hB_B, hB_row]
  field_simp
  try ring

theorem hG_e311 (a : ℝ) (ha : 0 < a) : hB_B a [3,1,1] [5] * (1) + hB_B a [3,1,1] [4,1] * (-1) + hB_B a [3,1,1] [3,2] * (-1) + hB_B a [3,1,1] [3,1,1] * (1) + hB_B a [3,1,1] [2,2,1] * (1) + hB_B a [3,1,1] [2,1,1,1] * (-1) + hB_B a [3,1,1] [1,1,1,1,1] * (1) =
    3*(a-1)*(2*a-1)/((a+1)*(2*a+3)) := by
  simp [hB_B, hB_row]
  field_simp
  try ring

theorem hG_outside (m : ℕ) (a : ℝ) (h1 : 1/2 < a) (h2 : a < 1) : Outside (hB_F (m+5) a) := by
  have ha : 0 < a := by linarith
  have v32 := hG_v32 m a ha
  have v311 := hG_v311 m a ha
  have p32 : 0 < hB_F (m+5) a [3,2] (fun _ => 1) := by rw [v32]; positivity
  have p311 : 0 < hB_F (m+5) a [3,1,1] (fun _ => 1) := by rw [v311]; positivity
  refine ⟨p32, p311, ?_⟩
  obtain ⟨w, hw⟩ := hE_w
  have hQ : normalized (hB_F (m+5) a [3,2]) - normalized (hB_F (m+5) a [3,1,1]) = fun x => MvPolynomial.eval x
      (MvPolynomial.C (hB_F (m+5) a [3,2] (fun _ => 1))⁻¹ * hG_G (m+5) a [3,2] -
       MvPolynomial.C (hB_F (m+5) a [3,1,1] (fun _ => 1))⁻¹ * hG_G (m+5) a [3,1,1]) := by
    funext x
    simp only [Pi.sub_apply, normalized, map_sub, map_mul, MvPolynomial.eval_C, hG_G_eval]
    try ring
  rw [hQ]
  have key : ∀ (c : ℝ) (p : List ℕ), (MvPolynomial.C c * hG_G (m+5) a p).IsHomogeneous 5 := by
    intro c p
    have := (MvPolynomial.isHomogeneous_C (Fin (m+5)) c).mul (hG_G_hom (m+5) a p)
    rw [zero_add] at this
    exact this
  obtain ⟨d1, d2⟩ := hG_dual m a ha [3,2] (Or.inl rfl)
  obtain ⟨d3, d4⟩ := hG_dual m a ha [3,1,1] (Or.inr rfl)
  have hCd : ∀ c : ℝ, hF_d m (MvPolynomial.C c) = TrivSqZeroExt.inl c := by
    intro c; simp [hF_d, TrivSqZeroExt.algebraMap_eq_inl]
  have hCe : ∀ c : ℝ, hF_e m w (MvPolynomial.C c) = (c:ℂ) := by
    intro c; simp [hF_e]
  apply hF_main m w hw _ ((key _ _).sub (key _ _))
  · rw [map_sub, map_mul, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_C, hG_G_eval, hG_G_eval,
      inv_mul_cancel₀ p32.ne', inv_mul_cancel₀ p311.ne', sub_self]
  · rw [map_sub, map_mul, map_mul, hCd, hCd, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_mul, d1, d3]
    simp
  · rw [map_sub, map_mul, map_mul, hCd, hCd, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_mul,
      d1, d2, d3, d4]
    simp
  · rw [map_sub, map_mul, map_mul, hCe, hCe, hG_e m w hw, hG_e m w hw, hG_e32 a ha, hG_e311 a ha,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re, v32, v311]
    have e : ((m+5:ℝ)*(a+m+5)*(2*a+m+5)*(m+4)*(a+m+4)/(2*(a+1)^2*(a+2)))⁻¹ *
        (-(a-2)*(a-1)*(2*a-1)/((a+1)^2*(a+2))) -
        ((m+5:ℝ)*(a+m+5)*(2*a+m+5)*(m+3)*(m+4)/(2*(a+1)*(2*a+3)))⁻¹ * (3*(a-1)*(2*a-1)/((a+1)*(2*a+3))) =
        2*(1-a)*(a+1)*(2*a-1)*(m+6)/((m+5:ℝ)*(a+m+5)*(2*a+m+5)*(m+3)*(m+4)*(a+m+4)) := by
      field_simp
      try ring
    rw [e]
    have h3 : 0 < 1 - a := by linarith
    have h4 : 0 < 2*a - 1 := by linarith
    positivity

end Prove2MeCKSJack.Proof_all_ranks_and_parameters

open Prove2MeCKSJack.Proof_all_ranks_and_parameters

theorem Prove2MeCKSJack.all_ranks_and_parameters (n : ℕ) (_hn : 5 ≤ n) (τ : ℝ) (_hτ₀ : 1<τ) (_hτ₁ : τ<2) :
    ∃ F : FunctionFamily n, HallFamily n 5 (jackWeight τ) F ∧ Outside F := by
  have hτ : 0 < τ := by linarith
  refine ⟨hB_F n (1/τ), hG_hall n _hn τ (by positivity), ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m+5 := ⟨n-5, by omega⟩
  apply hG_outside
  · rw [div_lt_div_iff₀ (by norm_num) hτ]; linarith
  · rw [div_lt_one hτ]; exact _hτ₀
