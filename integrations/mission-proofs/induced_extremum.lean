-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeGirthSix.Proof_induced_extremum.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeGirthSix

open Prove2MeGirthSix

namespace Prove2MeGirthSix.Proof_induced_extremum

open Classical in
noncomputable def dg {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : Fin n) : ℕ :=
  (S.filter (fun w => G.Adj v w)).card

noncomputable def DS {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : ℕ :=
  ∑ v ∈ S, dg G S v

structure Loc {n : ℕ} (G : SimpleGraph (Fin n)) : Prop where
  c3 : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False
  c4 : ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ≠ c → b ≠ d → False
  c5 : ∀ a b c d e, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → G.Adj e a → False

theorem loc_of_girth {n : ℕ} (G : SimpleGraph (Fin n)) (h : 6 ≤ G.egirth) : Loc G := by
  have key : ∀ (a : Fin n) (w : G.Walk a a), w.IsCycle → 6 ≤ w.length := by
    intro a w hw
    have := SimpleGraph.le_egirth.1 h a w hw
    exact_mod_cast this
  have c3 : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False := by
    intro a b c h1 h2 h3
    have := key a (.cons h1 (.cons h2 (.cons h3 .nil))) (by
      have := h1.ne; have := h2.ne; have := h3.ne
      simp [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]
      aesop)
    simp at this
  refine ⟨c3, ?_, ?_⟩
  · intro a b c d h1 h2 h3 h4 hac hbd
    have := key a (.cons h1 (.cons h2 (.cons h3 (.cons h4 .nil)))) (by
      have := h1.ne; have := h2.ne; have := h3.ne; have := h4.ne
      simp [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]
      aesop)
    simp at this
  · intro a b c d e h1 h2 h3 h4 h5
    have hac : a ≠ c := by rintro rfl; exact c3 _ _ _ h3 h4 h5
    have hbd : b ≠ d := by rintro rfl; exact c3 _ _ _ h4 h5 h1
    have hce : c ≠ e := by rintro rfl; exact c3 _ _ _ h5 h1 h2
    have hda : d ≠ a := by rintro rfl; exact c3 _ _ _ h1 h2 h3
    have heb : e ≠ b := by rintro rfl; exact c3 _ _ _ h2 h3 h4
    have := key a (.cons h1 (.cons h2 (.cons h3 (.cons h4 (.cons h5 .nil))))) (by
      have := h1.ne; have := h2.ne; have := h3.ne; have := h4.ne; have := h5.ne
      simp [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]
      aesop)
    simp at this

theorem girth_of_loc {n : ℕ} (G : SimpleGraph (Fin n)) (h : Loc G) : 6 ≤ G.egirth := by
  rw [SimpleGraph.le_egirth]
  intro a w hw
  by_contra hlt
  have hlt : w.length < 6 := by
    by_contra h'
    exact hlt (by exact_mod_cast not_lt.1 h')
  have h3 := hw.three_le_length
  match w, hw, hlt, h3 with
  | .cons h1 (.cons h2 (.cons h3 .nil)), _, _, _ => exact h.c3 _ _ _ h1 h2 h3
  | .cons h1 (.cons h2 (.cons h3 (.cons h4 .nil))), hw, _, _ =>
    have := hw.support_nodup
    simp at this
    exact h.c4 _ _ _ _ h1 h2 h3 h4 (by rintro rfl; simp_all) (by rintro rfl; simp_all)
  | .cons h1 (.cons h2 (.cons h3 (.cons h4 (.cons h5 .nil)))), _, _, _ => exact h.c5 _ _ _ _ _ h1 h2 h3 h4 h5
  | .cons h1 (.cons h2 (.cons h3 (.cons h4 (.cons h5 (.cons h6 w))))), _, hh, _ => simp at hh; omega

theorem adm_fwd {n : ℕ} (G : SimpleGraph (Fin n)) (h : InducedAdmissible G) (S : Finset (Fin n))
    (h1 : S.Nonempty) (h2 : S ≠ Finset.univ) : ∃ v ∈ S, dg G S v ≤ 2 := by
  classical
  by_contra hc
  push Not at hc
  apply h.2
  refine ⟨(⊤ : G.Subgraph).induce (S : Set (Fin n)), ?_, ?_, ?_, ?_⟩
  · intro v hv w hw hvw
    simp at hv hw ⊢
    exact ⟨hv, hw, hvw⟩
  · intro he
    apply h2
    have := congrArg SimpleGraph.Subgraph.verts he
    simpa using this
  · simpa using h1
  · intro v hv
    have := hc v (by simpa using hv)
    have e : ((⊤ : G.Subgraph).induce (S : Set (Fin n))).neighborSet v = ((S.filter (fun w => G.Adj v w) : Finset (Fin n)) : Set (Fin n)) := by
      ext w
      simp at hv
      simp [hv]
    rw [e, Set.ncard_coe_finset]
    unfold dg at this
    refine Nat.succ_le_of_lt ?_
    convert this

theorem adm_bwd {n : ℕ} (G : SimpleGraph (Fin n)) (hg : 6 ≤ G.egirth)
    (h : ∀ S : Finset (Fin n), S.Nonempty → (∀ v ∈ S, 3 ≤ dg G S v) → S = Finset.univ) :
    InducedAdmissible G := by
  classical
  refine ⟨hg, ?_⟩
  rintro ⟨H, hi, h1, h2, h3⟩
  have := h H.verts.toFinset (by simpa using h2) (by
    intro v hv
    have hv' : v ∈ H.verts := by simpa using hv
    refine (h3 v hv').trans ?_
    unfold dg
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard
    · intro w hw
      have hw : H.Adj v w := hw
      simp
      exact ⟨hw.snd_mem, hw.adj_sub⟩
    · exact Set.toFinite _)
  apply h1
  have hall : ∀ v, v ∈ H.verts := by
    intro v
    have : v ∈ H.verts.toFinset := by rw [this]; simp
    simpa using this
  ext v w
  · simp [hall]
  · simp
    exact ⟨fun h => h.adj_sub, fun h => hi (hall v) (hall w) h⟩

open Classical in
theorem dg_insert {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v u : Fin n) (hv : v ∉ S) :
    dg G (insert v S) u = dg G S u + (if G.Adj v u then 1 else 0) := by
  classical
  unfold dg
  rw [Finset.filter_insert]
  by_cases h : G.Adj v u
  · rw [if_pos h.symm, if_pos h, Finset.card_insert_of_notMem (by simp [hv])]
  · rw [if_neg (fun h' => h h'.symm), if_neg h]; rfl

theorem DS_insert {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : Fin n) (hv : v ∉ S) :
    DS G (insert v S) = DS G S + 2 * dg G S v := by
  classical
  unfold DS
  rw [Finset.sum_insert hv]
  simp only [dg_insert G S v _ hv, Finset.sum_add_distrib]
  have : ∑ x ∈ S, (if G.Adj v x then 1 else 0) = dg G S v := by
    unfold dg
    rw [Finset.card_filter]
  rw [this]
  simp
  ring

theorem DS_erase {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : Fin n) (hv : v ∈ S) :
    DS G S = DS G (S.erase v) + 2 * dg G S v := by
  have h := DS_insert G (S.erase v) v (by simp)
  have h2 := dg_insert G (S.erase v) v v (by simp)
  rw [Finset.insert_erase hv] at h h2
  simp at h2
  rw [h, h2]

theorem DS_even {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Even (DS G S) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [DS]
  | insert v S hv ih => rw [DS_insert G S v hv]; exact ih.add (even_two_mul _)

theorem dart_swap {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (f : Fin n → ℤ) :
    (open Classical in ∑ u ∈ S, ∑ v ∈ S.filter (fun w => G.Adj u w), f v) = ∑ v ∈ S, (dg G S v : ℤ) * f v := by
  classical
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  unfold dg
  simp only [G.adj_comm]

open Classical in
theorem edge_local {n : ℕ} (G : SimpleGraph (Fin n)) (hL : Loc G) (S : Finset (Fin n)) (u v : Fin n)
    (hu : u ∈ S) (hv : v ∈ S) (huv : G.Adj u v) :
    2 + ∑ x ∈ S.filter (fun w => G.Adj u w), ((dg G S x : ℤ) - 1)
      + ∑ x ∈ S.filter (fun w => G.Adj v w), ((dg G S x : ℤ) - 1) ≤ S.card := by
  have aux : ∀ u v, u ∈ S → v ∈ S → G.Adj u v →
      ((((S.filter (fun w => G.Adj u w)).erase v).biUnion
        (fun x => (S.filter (fun w => G.Adj x w)).erase u)).card : ℤ)
      = ∑ x ∈ S.filter (fun w => G.Adj u w), ((dg G S x : ℤ) - 1) - ((dg G S v : ℤ) - 1) := by
    intro u v hu hv huv
    rw [Finset.card_biUnion]
    · rw [← Finset.sum_erase_add _ _ (show v ∈ S.filter (fun w => G.Adj u w) by simp [hv, huv])]
      push_cast
      rw [add_sub_cancel_right]
      apply Finset.sum_congr rfl
      intro x hx
      simp at hx
      have hm : u ∈ S.filter (fun w => G.Adj x w) := by simp [hu, hx.2.2.symm]
      rw [Finset.card_erase_of_mem hm, Nat.cast_sub (Finset.card_pos.2 ⟨u, hm⟩)]
      simp [dg]
    · intro x hx y hy hxy
      simp at hx hy
      rw [Function.onFun, Finset.disjoint_left]
      intro z hz hz'
      simp at hz hz'
      exact hL.c4 u x z y hx.1.2 hz.2.2 hz'.2.2.symm hy.1.2.symm (Ne.symm hz.1) hxy
  have h1 := aux u v hu hv huv
  have h2 := aux v u hv hu huv.symm
  set A := ((S.filter (fun w => G.Adj u w)).erase v).biUnion
        (fun x => (S.filter (fun w => G.Adj x w)).erase u) with hA
  set B := ((S.filter (fun w => G.Adj v w)).erase u).biUnion
        (fun x => (S.filter (fun w => G.Adj x w)).erase v) with hB
  have hsub : ((S.filter (fun w => G.Adj u w) ∪ S.filter (fun w => G.Adj v w)) ∪ (A ∪ B)).card ≤ S.card := by
    apply Finset.card_le_card
    intro x hx
    simp [hA, hB] at hx
    tauto
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    simp [hA, hB] at hz hz'
    obtain ⟨x, ⟨_, _, hx⟩, _, _, hxz⟩ := hz
    obtain ⟨y, ⟨_, _, hy⟩, _, _, hyz⟩ := hz'
    exact hL.c5 u x z y v hx hxz hyz.symm hy.symm huv.symm
  have hUV : Disjoint (S.filter (fun w => G.Adj u w)) (S.filter (fun w => G.Adj v w)) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    simp at hz hz'
    exact hL.c3 u z v hz.2 hz'.2.symm huv.symm
  have hall : Disjoint (S.filter (fun w => G.Adj u w) ∪ S.filter (fun w => G.Adj v w)) (A ∪ B) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    simp [hA, hB] at hz hz'
    rcases hz with ⟨_, hz⟩ | ⟨_, hz⟩ <;> rcases hz' with ⟨x, ⟨hx1, _, hx⟩, hx2, _, hxz⟩ | ⟨x, ⟨hx1, _, hx⟩, hx2, _, hxz⟩
    · exact hL.c3 u x z hx hxz hz.symm
    · exact hL.c4 u z x v hz hxz.symm hx.symm huv.symm (Ne.symm hx1) hx2
    · exact hL.c4 v z x u hz hxz.symm hx.symm huv (Ne.symm hx1) hx2
    · exact hL.c3 v x z hx hxz hz.symm
  rw [Finset.card_union_of_disjoint hall, Finset.card_union_of_disjoint hAB, Finset.card_union_of_disjoint hUV] at hsub
  have e1 : (S.filter (fun w => G.Adj u w)).card = dg G S u := rfl
  have e2 : (S.filter (fun w => G.Adj v w)).card = dg G S v := rfl
  rw [e1, e2] at hsub
  have hsub' : ((dg G S u : ℤ) + dg G S v + (A.card + B.card)) ≤ S.card := by exact_mod_cast hsub
  rw [h1, h2] at hsub'
  linarith

theorem base_two {n : ℕ} (G : SimpleGraph (Fin n)) (hL : Loc G) (S : Finset (Fin n))
    (h2 : ∀ v ∈ S, 2 ≤ dg G S v) : (24 - (S.card : ℤ)) * DS G S ≤ 36 * S.card := by
  classical
  set S1 : Fin n → ℤ := fun u => ∑ x ∈ S.filter (fun w => G.Adj u w), ((dg G S x : ℤ) - 1) with hS1
  have hD : (DS G S : ℤ) = ∑ v ∈ S, (dg G S v : ℤ) := by simp [DS]
  have a1 : ∑ u ∈ S, ∑ v ∈ S.filter (fun w => G.Adj u w), (2 + S1 u + S1 v) ≤
      ∑ u ∈ S, ∑ v ∈ S.filter (fun w => G.Adj u w), (S.card : ℤ) := by
    apply Finset.sum_le_sum; intro u hu
    apply Finset.sum_le_sum; intro v hv
    simp at hv
    exact edge_local G hL S u v hu hv.1 hv.2
  have cst : ∀ u, ∀ c : ℤ, ∑ v ∈ S.filter (fun w => G.Adj u w), c = dg G S u * c := by
    intro u c; rw [Finset.sum_const, nsmul_eq_mul]; rfl
  have a2 : ∑ u ∈ S, ∑ v ∈ S.filter (fun w => G.Adj u w), (2 + S1 u + S1 v) =
      2 * DS G S + 2 * ∑ u ∈ S, (dg G S u : ℤ) * S1 u := by
    simp only [Finset.sum_add_distrib, cst]
    rw [dart_swap, hD]
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    ring
  have a3 : ∑ u ∈ S, ∑ v ∈ S.filter (fun w => G.Adj u w), (S.card : ℤ) = S.card * DS G S := by
    simp only [cst]
    rw [hD, Finset.mul_sum]
    simp only [mul_comm]
  have a4 : ∑ u ∈ S, ∑ v ∈ S.filter (fun w => G.Adj u w), ((dg G S u : ℤ) + 2 * dg G S v - 4)
      ≤ ∑ u ∈ S, (dg G S u : ℤ) * S1 u := by
    apply Finset.sum_le_sum; intro u hu
    rw [hS1]
    simp only
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro v hv
    simp at hv
    have := h2 u hu
    have := h2 v hv.1
    have : (2 : ℤ) ≤ dg G S u := by exact_mod_cast h2 u hu
    have : (2 : ℤ) ≤ dg G S v := by exact_mod_cast h2 v hv.1
    nlinarith
  have a5 : ∑ u ∈ S, ∑ v ∈ S.filter (fun w => G.Adj u w), ((dg G S u : ℤ) + 2 * dg G S v - 4)
      = 3 * ∑ u ∈ S, (dg G S u : ℤ) * dg G S u - 4 * DS G S := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, cst]
    rw [dart_swap G S (fun v => 2 * (dg G S v : ℤ)), hD, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intros; ring
  have a6 : 5 * (DS G S : ℤ) - 6 * S.card ≤ ∑ u ∈ S, (dg G S u : ℤ) * dg G S u := by
    have : 5 * (DS G S : ℤ) - 6 * S.card = ∑ u ∈ S, (5 * (dg G S u : ℤ) - 6) := by
      rw [Finset.sum_sub_distrib, hD, Finset.mul_sum]; simp; ring
    rw [this]
    apply Finset.sum_le_sum; intro u hu
    have h := h2 u hu
    rcases Nat.lt_or_ge (dg G S u) 3 with h3 | h3
    · have : dg G S u = 2 := by omega
      rw [this]; norm_num
    · have : (3 : ℤ) ≤ dg G S u := by exact_mod_cast h3
      nlinarith
  rw [a2, a3] at a1
  rw [a5] at a4
  linarith

theorem base_bd {n : ℕ} (G : SimpleGraph (Fin n)) (hL : Loc G) (m : ℕ) : ∀ S : Finset (Fin n),
    S.card = m → m ≤ 9 → DS G S ≤ 2 * m + 2 := by
  induction m with
  | zero =>
    intro S hS _
    rw [Finset.card_eq_zero] at hS
    subst hS
    simp [DS]
  | succ m ih =>
    intro S hS hm
    by_cases h : ∀ v ∈ S, 2 ≤ dg G S v
    · have h1 := base_two G hL S h
      rw [hS] at h1
      obtain ⟨k, hk⟩ := DS_even G S
      by_contra hc
      rw [hk] at h1 hc
      have : m ≤ 8 := by omega
      push_cast at h1
      interval_cases m <;> norm_num at h1 <;> omega
    · push Not at h
      obtain ⟨v, hv, hd⟩ := h
      have := ih (S.erase v) (by rw [Finset.card_erase_of_mem hv]; omega) (by omega)
      rw [DS_erase G S v hv]
      omega

theorem mid_bd {n : ℕ} (G : SimpleGraph (Fin n)) (h : InducedAdmissible G) (m : ℕ) (hm : 9 ≤ m) :
    ∀ S : Finset (Fin n), S.card = m → m < n → DS G S + 16 ≤ 4 * m := by
  induction m, hm using Nat.le_induction with
  | base =>
    intro S hS _
    have := base_bd G (loc_of_girth G h.1) 9 S hS le_rfl
    omega
  | succ m hm ih =>
    intro S hS hn
    obtain ⟨v, hv, hd⟩ := adm_fwd G h S (Finset.card_pos.1 (by omega)) (by
      rintro rfl; simp at hS; omega)
    have := ih (S.erase v) (by rw [Finset.card_erase_of_mem hv]; omega) (by omega)
    rw [DS_erase G S v hv]
    omega

theorem DS_univ {n : ℕ} (G : SimpleGraph (Fin n)) : DS G Finset.univ = 2 * G.edgeSet.ncard := by
  classical
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  unfold DS
  apply Finset.sum_congr rfl
  intro v _
  unfold dg
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp

theorem upper {n : ℕ} (hn : 10 ≤ n) (G : SimpleGraph (Fin n)) (h : InducedAdmissible G) :
    G.edgeSet.ncard ≤ 2 * n - 7 := by
  have hne : ∀ v : Fin n, (Finset.univ.erase v).card = n - 1 := by
    intro v; rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
  let v0 : Fin n := ⟨0, by omega⟩
  obtain ⟨v, hv, hd⟩ := adm_fwd G h (Finset.univ.erase v0) (Finset.card_pos.1 (by rw [hne]; omega)) (by
    intro he; have := congrArg Finset.card he; rw [hne] at this; simp at this; omega)
  have h2 := dg_insert G (Finset.univ.erase v0) v0 v (by simp)
  rw [Finset.insert_erase (Finset.mem_univ _)] at h2
  have h3 : dg G Finset.univ v ≤ 3 := by
    rw [h2]; split_ifs <;> omega
  have h4 := mid_bd G h (n-1) (by omega) (Finset.univ.erase v) (hne v) (by omega)
  have h5 := DS_erase G Finset.univ v (Finset.mem_univ _)
  rw [DS_univ] at h5
  omega

def bkD (x : ℕ) : List ℕ :=
  [[], [], [], [1, 2], [3], [0, 4], [5], [1, 6], [0, 2], [7, 8], [2, 6], [4, 9], [10, 11], [1, 12]].getD x []

def colD (x : ℕ) : Bool :=
  [false, false, false, true, false, true, false, true, true, false, true, true, false, true].getD x false

def DA (x y : ℕ) : Bool := decide (x ∈ bkD y) || decide (y ∈ bkD x)

def bk (lab : ℕ → ℕ) (b n x : ℕ) : List ℕ :=
  if x < 14 then bkD x else if x = 14 then [0, 1]
  else if x + 1 = n then [x - 1, lab (x - 15), b] else [x - 1, lab (x - 15)]

def GG (lab : ℕ → ℕ) (b n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun x y => y.val ∈ bk lab b n x.val)

theorem bkD_lt : ∀ x < 14, ∀ y ∈ bkD x, y < x := by decide

theorem bk_lt (lab : ℕ → ℕ) (b n : ℕ) (hl : ∀ i, lab i < 14) (hb : b < 14) (x y : ℕ)
    (h : y ∈ bk lab b n x) : y < x := by
  unfold bk at h
  have := hl (x - 15)
  split_ifs at h with h1 h2 h3
  · exact bkD_lt x h1 y h
  · simp at h; omega
  · simp at h; omega
  · simp at h; omega

theorem bk_ge (lab : ℕ → ℕ) (b n : ℕ) (hl : ∀ i, lab i < 14) (hb : b < 14) (x y : ℕ)
    (h : y ∈ bk lab b n x) (hy : 14 ≤ y) : x = y + 1 := by
  unfold bk at h
  have := hl (x - 15)
  split_ifs at h with h1 h2 h3
  · have := bkD_lt x h1 y h; omega
  · simp at h; omega
  · simp at h; omega
  · simp at h; omega

theorem GG_adj (lab : ℕ → ℕ) (b n : ℕ) (hl : ∀ i, lab i < 14) (hb : b < 14) (x y : Fin n) :
    (GG lab b n).Adj x y ↔ (y.val ∈ bk lab b n x.val ∨ x.val ∈ bk lab b n y.val) := by
  unfold GG
  rw [SimpleGraph.fromRel_adj]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rintro rfl
  rcases h with h | h <;> exact absurd (bk_lt lab b n hl hb _ _ h) (lt_irrefl _)

theorem bkD_len : ∀ x < 14, (bkD x).length ≤ 2 := by decide

theorem sub_list {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : Fin n) (T : List ℕ)
    (h : ∀ w ∈ S, G.Adj v w → w.val ∈ T) :
    dg G S v ≤ T.length ∧ (T.length ≤ dg G S v → ∀ y (hy : y < n), y ∈ T → (⟨y, hy⟩ : Fin n) ∈ S) := by
  classical
  have h1 : (S.filter (fun w => G.Adj v w)).image Fin.val ⊆ T.toFinset := by
    intro y hy
    simp at hy
    obtain ⟨w, ⟨hw, hvw⟩, rfl⟩ := hy
    simpa using h w hw hvw
  have h2 : ((S.filter (fun w => G.Adj v w)).image Fin.val).card = dg G S v := by
    rw [Finset.card_image_of_injective _ Fin.val_injective]
    unfold dg; congr
  have h3 := T.toFinset_card_le
  refine ⟨h2 ▸ (Finset.card_le_card h1).trans h3, ?_⟩
  intro hT y hy hyT
  have h4 := Finset.eq_of_subset_of_card_le h1 (by omega)
  have h5 : y ∈ (S.filter (fun w => G.Adj v w)).image Fin.val := by rw [h4]; simpa using hyT
  simp at h5
  obtain ⟨w, ⟨hw, _⟩, rfl⟩ := h5
  exact hw

theorem GG_adm (lab : ℕ → ℕ) (b n : ℕ) (hn : 17 ≤ n) (hl : ∀ i, lab i < 14) (hb : b < 14)
    (hg : 6 ≤ (GG lab b n).egirth)
    (hc : ∀ d < 14, d = 0 ∨ d = 1 ∨ d = b ∨ ∃ i, i + 15 < n ∧ lab i = d) :
    InducedAdmissible (GG lab b n) := by
  classical
  apply adm_bwd _ hg
  intro S hS h3
  have hadj := GG_adj lab b n hl hb
  -- last vertex
  have hlast : (⟨n - 1, by omega⟩ : Fin n) ∈ S := by
    have hm := S.max'_mem hS
    set m := S.max' hS with hmdef
    have := (sub_list (GG lab b n) S m (bk lab b n m.val) (by
      intro w hw hvw
      rcases (hadj _ _).1 hvw with h | h
      · exact h
      · have h1 := bk_lt lab b n hl hb _ _ h
        have h2 : w ≤ m := S.le_max' w hw
        have h2 : w.val ≤ m.val := h2
        omega)).1
    have h4 := h3 m hm
    have h5 : m.val + 1 = n := by
      by_contra hne
      have : (bk lab b n m.val).length ≤ 2 := by
        unfold bk
        split_ifs with h1 h2
        · exact bkD_len _ h1
        · simp
        · simp
      omega
    have : m = ⟨n - 1, by omega⟩ := by ext; simp; omega
    rw [← this]; exact hm
  have hstep : ∀ v ∈ S, 14 ≤ v.val → ∀ y (hy : y < n), y ∈ bk lab b n v.val → (⟨y, hy⟩ : Fin n) ∈ S := by
    intro v hv hv14 y hy hyb
    refine (sub_list (GG lab b n) S v (bk lab b n v.val ++ if v.val + 1 = n then [] else [v.val + 1]) ?_).2 ?_ y hy ?_
    · intro w hw hvw
      rw [List.mem_append]
      rcases (hadj _ _).1 hvw with h | h
      · exact Or.inl h
      · right
        have := bk_ge lab b n hl hb _ _ h hv14
        rw [if_neg (by have := w.isLt; omega)]
        simp; omega
    · refine le_trans ?_ (h3 v hv)
      unfold bk
      split_ifs <;> first | omega | simp
    · simp [hyb]
  have hdown : ∀ k, ∀ v : Fin n, v.val + k + 1 = n → 14 ≤ v.val → v ∈ S := by
    intro k
    induction k with
    | zero =>
      intro v hv _
      have : v = ⟨n - 1, by omega⟩ := by ext; simp; omega
      rw [this]; exact hlast
    | succ k ih =>
      intro v hv hv14
      have h1 := ih ⟨v.val + 1, by omega⟩ (by simp; omega) (by simp; omega)
      refine hstep _ h1 (by simp; omega) v.val v.isLt ?_
      unfold bk
      simp only
      split_ifs <;> first | omega | simp
  have hhigh : ∀ v : Fin n, 14 ≤ v.val → v ∈ S := fun v hv => hdown (n - 1 - v.val) v (by omega) hv
  ext v
  simp only [Finset.mem_univ, iff_true]
  by_cases hv : 14 ≤ v.val
  · exact hhigh v hv
  rcases hc v.val (by omega) with h | h | h | ⟨i, hi, h⟩
  · exact hstep ⟨14, by omega⟩ (hhigh _ (by simp)) (by simp) v.val v.isLt (by simp [bk, h])
  · exact hstep ⟨14, by omega⟩ (hhigh _ (by simp)) (by simp) v.val v.isLt (by simp [bk, h])
  · refine hstep ⟨n - 1, by omega⟩ hlast (by simp; omega) v.val v.isLt ?_
    unfold bk
    simp only
    split_ifs <;> first | omega | simp [h]
  · refine hstep ⟨i + 15, by omega⟩ (hhigh _ (by simp)) (by simp) v.val v.isLt ?_
    unfold bk
    simp only
    split_ifs <;> first | omega | simp [h]

theorem dg_ge (lab : ℕ → ℕ) (b n : ℕ) (hl : ∀ i, lab i < 14) (hb : b < 14) (x : Fin n) :
    (bk lab b n x.val).toFinset.card ≤ dg (GG lab b n) (Finset.univ.filter (fun y => y.val < x.val)) x := by
  classical
  unfold dg
  rw [← Finset.card_image_of_injective _ Fin.val_injective]
  apply Finset.card_le_card
  intro y hy
  simp at hy
  have h := bk_lt lab b n hl hb _ _ hy
  simp
  refine ⟨⟨y, by omega⟩, ⟨h, ?_⟩, rfl⟩
  rw [GG_adj lab b n hl hb]
  exact Or.inl hy

theorem GG_edges (lab : ℕ → ℕ) (b n : ℕ) (hn : 17 ≤ n) (hl : ∀ i, lab i < 14) (hb : b < 14)
    (hne : lab (n - 16) ≠ b) : 2 * n - 7 ≤ (GG lab b n).edgeSet.ncard := by
  classical
  have hs : ∀ m (hm : m < n), DS (GG lab b n) (Finset.univ.filter (fun y => y.val < m + 1)) ≥
      DS (GG lab b n) (Finset.univ.filter (fun y => y.val < m)) + 2 * (bk lab b n m).toFinset.card := by
    intro m hm
    have h1 : (Finset.univ.filter (fun y : Fin n => y.val < m + 1)) =
        insert ⟨m, hm⟩ (Finset.univ.filter (fun y : Fin n => y.val < m)) := by
      ext y
      simp [Fin.ext_iff]; omega
    rw [h1, DS_insert _ _ _ (by simp)]
    have := dg_ge lab b n hl hb ⟨m, hm⟩
    simp only at this
    omega
  have h1 : ∀ m ≤ 14, 2 * ∑ x ∈ Finset.range m, (bkD x).toFinset.card ≤
      DS (GG lab b n) (Finset.univ.filter (fun y => y.val < m)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      have h2 := ih (by omega)
      have h3 := hs m (by omega)
      have h4 : bk lab b n m = bkD m := by unfold bk; rw [if_pos (by omega)]
      rw [h4] at h3
      rw [Finset.sum_range_succ]
      omega
  have h2 : ∀ m, 14 ≤ m → m < n → 4 * m ≤ 16 +
      DS (GG lab b n) (Finset.univ.filter (fun y => y.val < m)) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro _
      have := h1 14 le_rfl
      have h5 : ∑ x ∈ Finset.range 14, (bkD x).toFinset.card = 20 := by decide
      omega
    | succ m hm ih =>
      intro hm'
      have h2 := ih (by omega)
      have h3 := hs m (by omega)
      have h4 : (bk lab b n m).toFinset.card = 2 := by
        unfold bk
        have := hl (m - 15)
        split_ifs
        · omega
        · rfl
        · omega
        · rw [List.toFinset_card_of_nodup (by simp; omega)]; rfl
      omega
  have h3 := h2 (n - 1) (by omega) (by omega)
  have h4 := hs (n - 1) (by omega)
  have h5 : (bk lab b n (n - 1)).toFinset.card = 3 := by
    unfold bk
    have := hl (n - 1 - 15)
    have e : n - 1 - 15 = n - 16 := by omega
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), e]
    rw [e] at this
    rw [List.toFinset_card_of_nodup (by simp [hne]; omega)]; rfl
  have h6 : (Finset.univ.filter (fun y : Fin n => y.val < n - 1 + 1)) = Finset.univ := by
    ext y; simp; omega
  rw [h6, DS_univ] at h4
  omega

structure Good (lab : ℕ → ℕ) (b n : ℕ) : Prop where
  l0 : lab 0 = 11
  l1 : lab 1 = 2
  col : ∀ i, i + 15 < n → colD (lab i) = decide (i % 2 = 0)
  colb : colD b = colD (lab (n - 16))
  h1 : ∀ i, i + 16 < n → DA (lab i) (lab (i + 1)) = false
  h2 : ∀ i, i + 17 < n → lab i ≠ lab (i + 2)
  e1 : DA (lab (n - 17)) b = false
  e2 : lab (n - 18) ≠ b
  e3 : lab (n - 16) ≠ b
  e4 : ∀ c < 14, DA c (lab (n - 16)) = true → DA c b = true → False
  e5 : 2 ≤ lab (n - 16) ∨ 2 ≤ b

def cl (x : ℕ) : Bool := if x < 14 then colD x else decide (x % 2 = 0)

theorem cl_bk (lab : ℕ → ℕ) (b n : ℕ) (hn : 26 ≤ n) (hl : ∀ i, lab i < 14) (hb : b < 14)
    (g : Good lab b n) (x y : ℕ) (hx : x < n) (h : y ∈ bk lab b n x) : cl x ≠ cl y := by
  have hD : ∀ x < 14, ∀ y ∈ bkD x, colD x ≠ colD y := by decide
  have hlt := bk_lt lab b n hl hb x y h
  have key : 15 ≤ x → cl x ≠ cl (lab (x - 15)) := by
    intro h15
    have h1 := g.col (x - 15) (by omega)
    have h2 := hl (x - 15)
    unfold cl
    rw [if_neg (by omega), if_pos h2, h1]
    by_cases hp : x % 2 = 0
    · have : ¬ ((x - 15) % 2 = 0) := by omega
      simp [hp, this]
    · have : ((x - 15) % 2 = 0) := by omega
      simp [hp, this]
  have key2 : 15 ≤ x → cl x ≠ cl (x - 1) := by
    intro h15
    unfold cl
    rw [if_neg (by omega), if_neg (by omega)]
    by_cases hp : x % 2 = 0
    · have : ¬ ((x - 1) % 2 = 0) := by omega
      simp [hp, this]
    · have : ((x - 1) % 2 = 0) := by omega
      simp [hp, this]
  unfold bk at h
  split_ifs at h with c1 c2 c3
  · unfold cl
    rw [if_pos c1, if_pos (by omega)]
    exact hD x c1 y h
  · subst c2
    simp at h
    rcases h with rfl | rfl <;> decide
  · simp at h
    rcases h with rfl | rfl | rfl
    · exact key2 (by omega)
    · exact key (by omega)
    · have := key (by omega)
      have e : x - 15 = n - 16 := by omega
      rw [e] at this
      unfold cl at this ⊢
      rw [if_pos (hl _)] at this
      rw [if_pos hb, g.colb]
      exact this
  · simp at h
    rcases h with rfl | rfl
    · exact key2 (by omega)
    · exact key (by omega)

theorem bk_lab (lab : ℕ → ℕ) (b n x y : ℕ) (hx : 15 ≤ x) (h : y ∈ bk lab b n x) :
    y = x - 1 ∨ y = lab (x - 15) ∨ (x + 1 = n ∧ y = b) := by
  unfold bk at h
  split_ifs at h with c1 c2 c3
  · omega
  · omega
  · simp at h; tauto
  · simp at h; tauto

theorem core4 (lab : ℕ → ℕ) (b n : ℕ) (hn : 26 ≤ n) (hl : ∀ i, lab i < 14) (hb : b < 14)
    (g : Good lab b n) (x p q c : ℕ) (hx : x < n) (hp : p ∈ bk lab b n x) (hq : q ∈ bk lab b n x)
    (hpq : p ≠ q) (hc : c < x) (h1 : c ∈ bk lab b n p ∨ p ∈ bk lab b n c)
    (h2 : c ∈ bk lab b n q ∨ q ∈ bk lab b n c) : False := by
  have bs : ∀ z, z < 14 → bk lab b n z = bkD z := by intro z hz; unfold bk; rw [if_pos hz]
  have b14 : bk lab b n 14 = [0, 1] := by unfold bk; simp
  have lt := bk_lt lab b n hl hb
  have DAi : ∀ c L, c < 14 → L < 14 → (c ∈ bk lab b n L ∨ L ∈ bk lab b n c) → DA c L = true := by
    intro c L hc hL h
    rw [bs c hc, bs L hL] at h
    unfold DA; simpa using h
  have DAs : ∀ c L, DA c L = DA L c := by intro c L; unfold DA; rw [Bool.or_comm]
  -- main case: x - 1 and a label
  have main : ∀ L, 15 ≤ x → (L = lab (x - 15) ∨ (x + 1 = n ∧ L = b)) →
      (c ∈ bk lab b n (x - 1) ∨ x - 1 ∈ bk lab b n c) → (c ∈ bk lab b n L ∨ L ∈ bk lab b n c) → False := by
    intro L h15 hL k1 k2
    have hL14 : L < 14 := by rcases hL with rfl | ⟨_, rfl⟩; exact hl _; exact hb
    have k1 : c ∈ bk lab b n (x - 1) := by
      rcases k1 with k | k
      · exact k
      · have := lt _ _ k; omega
    by_cases hx15 : x = 15
    · subst hx15
      have hL : L = 11 := by
        rcases hL with h | ⟨h, _⟩
        · rw [h]; exact g.l0
        · omega
      simp only [show 15 - 1 = 14 from rfl, b14] at k1
      simp at k1
      have := DAi c L (by omega) hL14 k2
      rw [hL] at this
      rcases k1 with rfl | rfl <;> revert this <;> decide
    · rcases bk_lab lab b n (x - 1) c (by omega) k1 with h | h | ⟨h, _⟩
      · have k2 : L ∈ bk lab b n c := by
          rcases k2 with k | k
          · have := lt _ _ k; omega
          · exact k
        by_cases hx16 : x = 16
        · subst hx16
          have hL : L = 2 := by
            rcases hL with h | ⟨h, _⟩
            · rw [h]; exact g.l1
            · omega
          have : c = 14 := by omega
          rw [this, b14, hL] at k2
          simp at k2
        · rcases bk_lab lab b n c L (by omega) k2 with h' | h' | ⟨h', _⟩
          · omega
          · rcases hL with e | ⟨hxn, e⟩
            · have := g.h2 (c - 15) (by omega)
              rw [show c - 15 + 2 = x - 15 by omega] at this
              exact this (h'.symm.trans e)
            · have := g.e2
              rw [show n - 18 = c - 15 by omega] at this
              exact this (h'.symm.trans e)
          · omega
      · have := DAi c L (by rw [h]; exact hl _) hL14 k2
        rw [h] at this
        rcases hL with e | ⟨hxn, e⟩
        · have h3 := g.h1 (x - 1 - 15) (by omega)
          rw [show x - 1 - 15 + 1 = x - 15 by omega, ← e, this] at h3
          cases h3
        · have h3 := g.e1
          rw [show n - 17 = x - 1 - 15 by omega, ← e, this] at h3
          cases h3
      · omega
  -- two labels at the end
  have two : x + 1 = n → (c ∈ bk lab b n (lab (x - 15)) ∨ lab (x - 15) ∈ bk lab b n c) →
      (c ∈ bk lab b n b ∨ b ∈ bk lab b n c) → False := by
    intro hxn k1 k2
    have e : x - 15 = n - 16 := by omega
    rw [e] at k1
    rcases Nat.lt_trichotomy c 14 with hc14 | hc14 | hc14
    · exact g.e4 c hc14 (DAi _ _ hc14 (hl _) k1) (DAi _ _ hc14 hb k2)
    · subst hc14
      rw [b14] at k1 k2
      have k1 : lab (n - 16) ∈ [0, 1] := by
        rcases k1 with k | k
        · have := lt _ _ k; have := hl (n - 16); omega
        · exact k
      have k2 : b ∈ [0, 1] := by
        rcases k2 with k | k
        · have := lt _ _ k; omega
        · exact k
      simp at k1 k2
      have := g.e5
      omega
    · have := hl (n - 16)
      have k1 : lab (n - 16) ∈ bk lab b n c := by
        rcases k1 with k | k
        · have := lt _ _ k; omega
        · exact k
      have k2 : b ∈ bk lab b n c := by
        rcases k2 with k | k
        · have := lt _ _ k; omega
        · exact k
      have h1 := bk_lab lab b n c _ (by omega) k1
      have h2 := bk_lab lab b n c _ (by omega) k2
      have := g.e3
      omega
  by_cases hx14 : x < 14
  · rw [bs x hx14] at hp hq
    have hp1 := bkD_lt _ hx14 _ hp
    have hq1 := bkD_lt _ hx14 _ hq
    have d1 := DAi c p (by omega) (by omega) h1
    have d2 := DAi c q (by omega) (by omega) h2
    have : ∀ x < 14, ∀ p ∈ bkD x, ∀ q ∈ bkD x, p ≠ q → ∀ c < x, DA c p = true → DA c q = true → False := by
      decide
    exact this x hx14 p hp q hq hpq c hc d1 d2
  by_cases hx14' : x = 14
  · subst hx14'
    rw [b14] at hp hq
    have hp1 : p < 14 := by simp at hp; omega
    have hq1 : q < 14 := by simp at hq; omega
    have d1 := DAi c p (by omega) (by omega) h1
    have d2 := DAi c q (by omega) (by omega) h2
    have : ∀ p ∈ [0, 1], ∀ q ∈ [0, 1], p ≠ q → ∀ c < 14, DA c p = true → DA c q = true → False := by
      decide
    exact this p hp q hq hpq c hc d1 d2
  have h15 : 15 ≤ x := by omega
  rcases bk_lab lab b n x p h15 hp with hp' | hp' | ⟨hxn, hp'⟩ <;>
  rcases bk_lab lab b n x q h15 hq with hq' | hq' | ⟨hxn', hq'⟩
  · exact hpq (hp'.trans hq'.symm)
  · rw [hp'] at h1; exact main q h15 (Or.inl hq') h1 h2
  · rw [hp'] at h1; exact main _ h15 (Or.inr ⟨hxn', hq'⟩) h1 h2
  · rw [hq'] at h2; exact main p h15 (Or.inl hp') h2 h1
  · exact hpq (hp'.trans hq'.symm)
  · rw [hp'] at h1; rw [hq'] at h2; exact two hxn' h1 h2
  · rw [hq'] at h2; exact main _ h15 (Or.inr ⟨hxn, hp'⟩) h2 h1
  · rw [hp'] at h1; rw [hq'] at h2; exact two hxn h2 h1
  · exact hpq (hp'.trans hq'.symm)

theorem GG_loc (lab : ℕ → ℕ) (b n : ℕ) (hn : 26 ≤ n) (hl : ∀ i, lab i < 14) (hb : b < 14)
    (g : Good lab b n) : Loc (GG lab b n) := by
  have hadj := GG_adj lab b n hl hb
  have hcl : ∀ x y, (GG lab b n).Adj x y → cl x.val = !cl y.val := by
    intro x y h
    rcases (hadj _ _).1 h with h | h
    · have := cl_bk lab b n hn hl hb g _ _ x.isLt h
      revert this; cases cl x.val <;> cases cl y.val <;> simp
    · have := cl_bk lab b n hn hl hb g _ _ y.isLt h
      revert this; cases cl x.val <;> cases cl y.val <;> simp
  have mx : ∀ a b' c d : Fin n, (GG lab b n).Adj a b' → (GG lab b n).Adj b' c → (GG lab b n).Adj c d →
      (GG lab b n).Adj d a → a ≠ c → b' ≠ d → b'.val ≤ a.val → c.val ≤ a.val → d.val ≤ a.val → False := by
    intro a b' c d h1 h2 h3 h4 hac hbd l1 l2 l3
    have lt := bk_lt lab b n hl hb
    have k1 : b'.val ∈ bk lab b n a.val := by
      rcases (hadj _ _).1 h1 with h | h
      · exact h
      · have := lt _ _ h; omega
    have k4 : d.val ∈ bk lab b n a.val := by
      rcases (hadj _ _).1 h4 with h | h
      · have := lt _ _ h; omega
      · exact h
    have hac' : a.val ≠ c.val := fun h => hac (Fin.ext h)
    exact core4 lab b n hn hl hb g a.val b'.val d.val c.val a.isLt k1 k4 (fun h => hbd (Fin.ext h))
      (by omega) ((hadj _ _).1 h2) ((hadj _ _).1 h3).symm
  refine ⟨?_, ?_, ?_⟩
  · intro a b c h1 h2 h3
    have := hcl _ _ h1; have := hcl _ _ h2; have := hcl _ _ h3
    simp_all
  · intro a b' c d h1 h2 h3 h4 hac hbd
    by_cases ha : b'.val ≤ a.val ∧ c.val ≤ a.val ∧ d.val ≤ a.val
    · exact mx a b' c d h1 h2 h3 h4 hac hbd ha.1 ha.2.1 ha.2.2
    by_cases ha : c.val ≤ b'.val ∧ d.val ≤ b'.val ∧ a.val ≤ b'.val
    · exact mx b' c d a h2 h3 h4 h1 hbd hac.symm ha.1 ha.2.1 ha.2.2
    by_cases ha : d.val ≤ c.val ∧ a.val ≤ c.val ∧ b'.val ≤ c.val
    · exact mx c d a b' h3 h4 h1 h2 hac.symm hbd.symm ha.1 ha.2.1 ha.2.2
    · exact mx d a b' c h4 h1 h2 h3 hbd.symm hac (by omega) (by omega) (by omega)
  · intro a b c d e h1 h2 h3 h4 h5
    have := hcl _ _ h1; have := hcl _ _ h2; have := hcl _ _ h3; have := hcl _ _ h4; have := hcl _ _ h5
    simp_all

def ok : Bool → List ℕ → Bool
  | c, a :: b :: d :: t => (colD a == c) && decide (a < 14) && !(DA a b) && decide (a ≠ d) && ok (!c) (b :: d :: t)
  | c, [a, b] => (colD a == c) && decide (a < 14) && (colD b == !c) && decide (b < 14) && !(DA a b)
  | _, _ => false

def MM (r : List ℕ) : ℕ → List ℕ
  | 0 => 11 :: 2 :: r
  | j + 1 => 11 :: 2 :: 13 :: 6 :: MM r j

theorem ok_spec : ∀ (L : List ℕ) (c : Bool), ok c L = true →
    (∀ i < L.length, colD (L.getD i 0) = (if i % 2 = 0 then c else !c) ∧ L.getD i 0 < 14) ∧
    (∀ i, i + 1 < L.length → DA (L.getD i 0) (L.getD (i + 1) 0) = false) ∧
    (∀ i, i + 2 < L.length → L.getD i 0 ≠ L.getD (i + 2) 0)
  | [], c, h => by simp [ok] at h
  | [a], c, h => by simp [ok] at h
  | [a, b], c, h => by
    simp [ok] at h
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      simp at hi
      interval_cases i <;> simp [h]
    · intro i hi
      simp at hi
      subst hi
      simp [h]
    · intro i hi
      simp at hi
  | a :: b :: d :: t, c, h => by
    rw [ok] at h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    obtain ⟨i1, i2, i3⟩ := ok_spec (b :: d :: t) (!c) h5
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => simp [h1, h2]
      | succ i =>
        have := i1 i (by simpa using hi)
        rw [List.getD_cons_succ]
        refine ⟨?_, this.2⟩
        rw [this.1]
        by_cases hp : i % 2 = 0
        · rw [if_pos hp, if_neg (by omega)]
        · rw [if_neg hp, if_pos (by omega)]; simp
    · intro i hi
      cases i with
      | zero => simpa using h3
      | succ i =>
        have := i2 i (by simpa using hi)
        rw [List.getD_cons_succ, List.getD_cons_succ]
        exact this
    · intro i hi
      cases i with
      | zero => simpa using h4
      | succ i =>
        have := i3 i (by simpa using hi)
        rw [List.getD_cons_succ, show i + 1 + 2 = (i + 2) + 1 by ring, List.getD_cons_succ]
        exact this

theorem MM_len (r : List ℕ) (j : ℕ) : (MM r j).length = 4 * j + 2 + r.length := by
  induction j with
  | zero => simp [MM]; omega
  | succ j ih => simp [MM, ih]; omega

theorem MM_getD (r : List ℕ) (j i : ℕ) : (MM r j).getD (4 * j + i) 0 = (MM r 0).getD i 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 4 * (j + 1) + i = (4 * j + i) + 1 + 1 + 1 + 1 by ring]
    show (11 :: 2 :: 13 :: 6 :: MM r j).getD (4 * j + i + 1 + 1 + 1 + 1) 0 = _
    simp only [List.getD_cons_succ]
    exact ih

theorem MM_head (r : List ℕ) (j : ℕ) : ∃ t, MM r j = 11 :: 2 :: t := by
  cases j <;> exact ⟨_, rfl⟩

theorem MM_ok (r : List ℕ) (h : ok true (MM r 0) = true) (j : ℕ) : ok true (MM r j) = true := by
  induction j with
  | zero => exact h
  | succ j ih =>
    obtain ⟨t, ht⟩ := MM_head r j
    rw [MM, ht]
    rw [ht] at ih
    rw [ok, ok, ok, ok]
    simp only [Bool.not_true, Bool.not_false, ih]
    decide

theorem MM_mem (r : List ℕ) (j d : ℕ) (h : d ∈ MM r 0) : d ∈ MM r j := by
  induction j with
  | zero => exact h
  | succ j ih => rw [MM]; simp [ih]

theorem build (r : List ℕ) (b j : ℕ) (hr : 9 ≤ r.length) (hok : ok true (MM r 0) = true) (hb : b < 14)
    (colb : colD b = colD ((MM r 0).getD (r.length + 1) 0))
    (e1 : DA ((MM r 0).getD (r.length) 0) b = false)
    (e2 : (MM r 0).getD (r.length - 1) 0 ≠ b)
    (e3 : (MM r 0).getD (r.length + 1) 0 ≠ b)
    (e4 : ∀ c < 14, DA c ((MM r 0).getD (r.length + 1) 0) = true → DA c b = true → False)
    (e5 : 2 ≤ (MM r 0).getD (r.length + 1) 0 ∨ 2 ≤ b)
    (cov : ∀ d < 14, d = 0 ∨ d = 1 ∨ d = b ∨ d ∈ MM r 0) (n : ℕ) (hn : n = 17 + r.length + 4 * j) :
    ∃ G : SimpleGraph (Fin n), InducedAdmissible G ∧ 2 * n - 7 ≤ G.edgeSet.ncard := by
  obtain ⟨s1, s2, s3⟩ := ok_spec _ _ (MM_ok r hok j)
  have hlen := MM_len r j
  have hl : ∀ i, (MM r j).getD i 0 < 14 := by
    intro i
    by_cases hi : i < (MM r j).length
    · exact (s1 i hi).2
    · rw [List.getD_eq_default _ _ (by omega)]; norm_num
  have q1 : (MM r j).getD (n - 16) 0 = (MM r 0).getD (r.length + 1) 0 := by
    rw [← MM_getD r j]; congr 1; omega
  have q2 : (MM r j).getD (n - 17) 0 = (MM r 0).getD (r.length) 0 := by
    rw [← MM_getD r j]; congr 1; omega
  have q3 : (MM r j).getD (n - 18) 0 = (MM r 0).getD (r.length - 1) 0 := by
    rw [← MM_getD r j]; congr 1; omega
  have g : Good (fun i => (MM r j).getD i 0) b n := by
    obtain ⟨t, ht⟩ := MM_head r j
    refine ⟨by simp [ht], by simp [ht], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      have := (s1 i (by omega)).1
      rw [this]
      by_cases hp : i % 2 = 0 <;> simp [hp]
    · simp only [q1]; exact colb
    · intro i hi; exact s2 i (by omega)
    · intro i hi; exact s3 i (by omega)
    · simp only [q2]; exact e1
    · simp only [q3]; exact e2
    · simp only [q1]; exact e3
    · simp only [q1]; exact e4
    · simp only [q1]; exact e5
  refine ⟨GG (fun i => (MM r j).getD i 0) b n, ?_, ?_⟩
  · apply GG_adm _ _ _ (by omega) hl hb (girth_of_loc _ (GG_loc _ _ _ (by omega) hl hb g))
    intro d hd
    rcases cov d hd with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · right; right; right
      obtain ⟨i, hi, he⟩ := List.getElem_of_mem (MM_mem r j d h)
      refine ⟨i, by omega, ?_⟩
      rw [List.getD_eq_getElem _ _ hi, he]
  · exact GG_edges _ _ _ (by omega) hl hb g.e3

def lab27 (i : ℕ) : ℕ := [11, 2, 7, 12, 0, 3, 6, 8, 4, 10, 9, 13].getD i 0

def nb27 (x : ℕ) : List ℕ :=
  (List.range 27).filter (fun y => decide (y ∈ bk lab27 5 27 x) || decide (x ∈ bk lab27 5 27 y))

theorem nb_chk3 : ∀ a ∈ List.range 27, ∀ b ∈ nb27 a, ∀ c ∈ nb27 b, a ∈ nb27 c → False := by decide +kernel

theorem nb_chk4 : ∀ a ∈ List.range 27, ∀ b ∈ nb27 a, ∀ c ∈ nb27 b, a ≠ c → ∀ d ∈ nb27 c, b ≠ d →
    a ∈ nb27 d → False := by decide +kernel

theorem nb_chk5 : ∀ a ∈ List.range 27, ∀ b ∈ nb27 a, ∀ c ∈ nb27 b, ∀ d ∈ nb27 c, ∀ e ∈ nb27 d,
    a ∈ nb27 e → False := by decide +kernel

theorem ex27 : ∃ G : SimpleGraph (Fin 27), InducedAdmissible G ∧ 2 * 27 - 7 ≤ G.edgeSet.ncard := by
  have hl : ∀ i, lab27 i < 14 := by
    intro i
    by_cases hi : i < 12
    · interval_cases i <;> decide
    · unfold lab27
      rw [List.getD_eq_default _ _ (by simp; omega)]; norm_num
  have hadj : ∀ x y : Fin 27, (GG lab27 5 27).Adj x y → y.val ∈ nb27 x.val := by
    intro x y h
    have := (GG_adj lab27 5 27 hl (by norm_num) x y).1 h
    unfold nb27
    rw [List.mem_filter]
    exact ⟨List.mem_range.2 y.isLt, by simpa using this⟩
  have hL : Loc (GG lab27 5 27) := by
    refine ⟨?_, ?_, ?_⟩
    · intro a b c h1 h2 h3
      exact nb_chk3 a (List.mem_range.2 a.isLt) b (hadj _ _ h1) c (hadj _ _ h2) (hadj _ _ h3)
    · intro a b c d h1 h2 h3 h4 hac hbd
      exact nb_chk4 a (List.mem_range.2 a.isLt) b (hadj _ _ h1) c (hadj _ _ h2)
        (fun h => hac (Fin.ext h)) d (hadj _ _ h3) (fun h => hbd (Fin.ext h)) (hadj _ _ h4)
    · intro a b c d e h1 h2 h3 h4 h5
      exact nb_chk5 a (List.mem_range.2 a.isLt) b (hadj _ _ h1) c (hadj _ _ h2) d (hadj _ _ h3)
        e (hadj _ _ h4) (hadj _ _ h5)
  refine ⟨GG lab27 5 27, ?_, GG_edges _ _ _ (by norm_num) hl (by norm_num) (by decide)⟩
  apply GG_adm _ _ _ (by norm_num) hl (by norm_num) (girth_of_loc _ hL)
  have : ∀ d < 14, d = 0 ∨ d = 1 ∨ d = 5 ∨ ∃ i < 12, lab27 i = d := by decide
  intro d hd
  rcases this d hd with h | h | h | ⟨i, hi, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨i, by omega, h⟩))

end Prove2MeGirthSix.Proof_induced_extremum

open Prove2MeGirthSix.Proof_induced_extremum

theorem Prove2MeGirthSix.induced_extremum (n : ℕ) (hn : 10 ≤ n) :
    (∀ G : SimpleGraph (Fin n), InducedAdmissible G → G.edgeSet.ncard ≤ 2 * n - 7) ∧
    (26 ≤ n → ∃ G : SimpleGraph (Fin n),
      InducedAdmissible G ∧ G.edgeSet.ncard = 2 * n - 7) := by
  refine ⟨fun G h => upper hn G h, ?_⟩
  intro h26
  suffices h : ∃ G : SimpleGraph (Fin n), InducedAdmissible G ∧ 2 * n - 7 ≤ G.edgeSet.ncard by
    obtain ⟨G, h1, h2⟩ := h
    exact ⟨G, h1, le_antisymm (upper hn G h1) h2⟩
  by_cases h27 : n = 27
  · subst h27; exact ex27
  have h4 : n % 4 = 2 ∨ n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 3 := by omega
  rcases h4 with h | h | h | h
  · exact build [7, 12, 3, 6, 8, 4, 10, 9, 13] 5 ((n - 26) / 4) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) n (by simp; omega)
  · exact build [7, 12, 5, 9, 3, 6, 8, 4, 10, 9, 13] 5 ((n - 28) / 4) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) n (by simp; omega)
  · exact build [5, 12, 7, 4, 8, 6, 13, 4, 10, 9, 3, 0] 12 ((n - 29) / 4) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) n (by simp; omega)
  · exact build [5, 12, 3, 0, 7, 4, 8, 6, 13, 4, 10, 9, 3, 0] 12 ((n - 31) / 4) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) n (by simp; omega)
