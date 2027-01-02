-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request. The same proof was accepted on Prove2Me:
-- https://prove2.me/submissions/a25fd4df-d401-4d3a-b0f0-79fada1fbc38
-- Helper declarations are in the namespace Prove2MePoissonOrders.Proof_finite_order_gaps.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MePoissonOrders

open Filter
open scoped Classical Topology

open Prove2MePoissonOrders

namespace Prove2MePoissonOrders.Proof_finite_order_gaps

lemma hsc {α : Type*} [AddCommMonoid α] [TopologicalSpace α] {f g : ℕ → α} {a : α} (h : ∀ n, f n = g n) : HasSum f a ↔ HasSum g a := by
  rw [funext h]


lemma low_count (γ : ℕ → ℝ) (hγ : StrictMono γ) (h0 : ∀ n, 0 ≤ γ n) (M : ℕ) (h : ℝ) (hh : 0 < h) (N j : ℕ) :
    (∑ r ∈ Finset.range M, ((Finset.univ.filter fun v : Fin (j+1) → Fin N =>
      Function.Injective v ∧ ∀ i : Fin j, γ (v i.succ).val - γ (v 0).val ∈ Set.Ioc (-(r*h)) (M*h - (r+1)*h)).card) ≤
    ∑ z ∈ Finset.Ico (-(M:ℤ)) ⌈γ N / h⌉, (Finset.univ.filter fun n : Fin N => γ n ∈ Set.Ioc (z*h) (z*h+M*h)).card.descFactorial (j+1)) ∧
    (∑ z ∈ Finset.Ico (-(M:ℤ)) ⌈γ N / h⌉, (Finset.univ.filter fun n : Fin N => γ n ∈ Set.Ioc (z*h) (z*h+M*h)).card.descFactorial (j+1) ≤
    ∑ r ∈ Finset.range M, ((Finset.univ.filter fun v : Fin (j+1) → Fin N =>
      Function.Injective v ∧ ∀ i : Fin j, γ (v i.succ).val - γ (v 0).val ∈ Set.Ioc (-((r+1)*h)) (M*h - r*h)).card)) := by
  have key : ∀ z : ℤ, (Finset.univ.filter fun n : Fin N => γ n ∈ Set.Ioc (z*h) (z*h+M*h)).card.descFactorial (j+1)
      = (Finset.univ.filter fun v : Fin (j+1) → Fin N => Function.Injective v ∧ ∀ i, γ (v i) ∈ Set.Ioc (z*h) (z*h+M*h)).card := by
    intro z
    set S := (Finset.univ.filter fun n : Fin N => γ n ∈ Set.Ioc (z*h) (z*h+M*h))
    have h1 : S.card.descFactorial (j+1) = Fintype.card (Fin (j+1) ↪ S) := by
      rw [Fintype.card_embedding_eq]; simp
    rw [h1, ← Finset.card_univ]
    refine Finset.card_bij (fun e _ i => (e i : Fin N)) ?_ ?_ ?_
    · intro e _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun x y hxy => e.injective (Subtype.ext hxy), fun i => (Finset.mem_filter.1 (e i).2).2⟩
    · intro e _ e' _ hee
      ext i; exact congrArg Fin.val (congrFun hee i)
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact ⟨⟨fun i => ⟨v i, by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact hv.2 i⟩, fun x y hxy => hv.1 (congrArg Subtype.val hxy)⟩, Finset.mem_univ _, rfl⟩
  simp_rw [key]
  have hc1 : ∀ x : ℝ, ((⌈x/h⌉:ℝ) - 1) * h < x := fun x => by
    have := Int.ceil_lt_add_one (x/h)
    have h2 : (⌈x/h⌉:ℝ) - 1 < x/h := by linarith
    calc _ < x/h*h := by gcongr
      _ = x := by field_simp
  have hc2 : ∀ x : ℝ, x ≤ (⌈x/h⌉:ℝ) * h := fun x => by
    have := Int.le_ceil (x/h)
    calc x = x/h*h := by field_simp
      _ ≤ _ := by gcongr
  constructor
  · rw [← Finset.card_sigma, ← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn (fun x => ⟨⌈γ (x.2 0) / h⌉ - 1 - x.1, x.2⟩) ?_ ?_
    · rintro ⟨r, v⟩ hx
      simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hx ⊢
      obtain ⟨hr, hv, hi⟩ := hx
      have e1 := hc1 (γ (v 0)); have e2 := hc2 (γ (v 0))
      have hr' : (r:ℝ)+1 ≤ M := by exact_mod_cast hr
      have hpos : 0 ≤ ⌈γ (v 0) / h⌉ := Int.ceil_nonneg (div_nonneg (h0 _) hh.le)
      have hle : ⌈γ (v 0) / h⌉ ≤ ⌈γ N / h⌉ := Int.ceil_le_ceil (by
        have := hγ.monotone (v 0).2.le; gcongr)
      refine ⟨⟨by omega, by omega⟩, hv, fun i => ?_⟩
      push_cast
      refine Fin.cases ?_ (fun i => ?_) i
      · constructor
        · nlinarith [mul_nonneg (Nat.cast_nonneg r : (0:ℝ) ≤ r) hh.le]
        · nlinarith [mul_le_mul_of_nonneg_right hr' hh.le]
      · have := hi i
        obtain ⟨t1, t2⟩ := this
        constructor <;> nlinarith
    · rintro ⟨r, v⟩ _ ⟨r', v'⟩ _ hxy
      simp only [Sigma.mk.injEq] at hxy
      obtain ⟨h1, h2⟩ := hxy
      have h2 := eq_of_heq h2
      subst h2
      have : r = r' := by omega
      subst this; rfl
  · rw [← Finset.card_sigma, ← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn (fun x => ⟨(⌈γ (x.2 0) / h⌉ - 1 - x.1).toNat, x.2⟩) ?_ ?_
    · rintro ⟨z, v⟩ hx
      simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hx ⊢
      obtain ⟨hz, hv, hi⟩ := hx
      have e1 := hc1 (γ (v 0)); have e2 := hc2 (γ (v 0))
      obtain ⟨z1, z2⟩ := hi 0
      have q1 : z < ⌈γ (v 0) / h⌉ := by
        rw [Int.lt_ceil, lt_div_iff₀ hh]; exact z1
      have q2 : ⌈γ (v 0) / h⌉ ≤ z + M := by
        rw [Int.ceil_le, div_le_iff₀ hh]; push_cast; linarith
      obtain ⟨r, hr⟩ : ∃ r : ℕ, ⌈γ (v 0) / h⌉ - 1 - z = r := ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
      rw [hr, Int.toNat_natCast]
      have hr' : (⌈γ (v 0) / h⌉:ℝ) = r + 1 + z := by
        have : ⌈γ (v 0) / h⌉ = r + 1 + z := by omega
        rw [this]; push_cast; ring
      rw [hr'] at e1 e2
      refine ⟨by omega, hv, fun i => ?_⟩
      obtain ⟨t1, t2⟩ := hi i.succ
      constructor <;> nlinarith
    · rintro ⟨z, v⟩ hx ⟨z', v'⟩ hx' hxy
      simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hx hx'
      simp only [Sigma.mk.injEq] at hxy
      obtain ⟨h1, h2⟩ := hxy
      have h2 := eq_of_heq h2
      subst h2
      have q1 : z < ⌈γ (v 0) / h⌉ := by
        rw [Int.lt_ceil, lt_div_iff₀ hh]; exact (hx.2.2 0).1
      have q2 : z' < ⌈γ (v 0) / h⌉ := by
        rw [Int.lt_ceil, lt_div_iff₀ hh]; exact (hx'.2.2 0).1
      have : z = z' := by omega
      subst this; rfl

lemma low_corr_tendsto (γ : ℕ → ℝ) (k : ℕ) (hp : poisson γ k) (j : ℕ) (hj : j < k) (a b : ℝ) (hab : a ≤ b) :
    Tendsto (fun N : ℕ => ((Finset.univ.filter fun v : Fin (j+1) → Fin N =>
      Function.Injective v ∧ ∀ i : Fin j, γ (v i.succ).val - γ (v 0).val ∈ Set.Ioc a b).card : ℝ) / N) atTop (𝓝 ((b-a)^j)) := by
  rcases Nat.eq_zero_or_pos j with rfl | h1
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have : (Finset.univ.filter fun v : Fin (0+1) → Fin N =>
      Function.Injective v ∧ ∀ i : Fin 0, γ (v i.succ).val - γ (v 0).val ∈ Set.Ioc a b) = Finset.univ := by
      ext v; simp [Function.injective_of_subsingleton]
    rw [this]; simp
    rw [div_self]; positivity
  · have := hp.2.2.2 j h1 hj (fun _ => a) (fun _ => b) (fun _ => hab)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
    exact this

/-- the windowed factorial moment -/
noncomputable def lowT (γ : ℕ → ℝ) (M : ℕ) (h : ℝ) (j N : ℕ) : ℝ :=
  ∑ z ∈ Finset.Ico (-(M:ℤ)) ⌈γ N / h⌉, ((Finset.univ.filter fun n : Fin N => γ n ∈ Set.Ioc (z*h) (z*h+M*h)).card.descFactorial j : ℝ)

lemma low_T_succ (γ : ℕ → ℝ) (k : ℕ) (hp : poisson γ k) (M : ℕ) (hM : 0 < M) (h : ℝ) (hh : 0 < h) (j : ℕ) (hj : j < k)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, |h * lowT γ M h (j+1) N / N - (M*h)^(j+1)| ≤ (M*h) * ((M*h+h)^j - (M*h-h)^j) + η := by
  have hM1 : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hMh : h ≤ M*h := by nlinarith
  have L := tendsto_finset_sum (Finset.range M) (fun r _ => low_corr_tendsto γ k hp j hj (-(r*h)) (M*h - (r+1)*h) (by linarith))
  have U := tendsto_finset_sum (Finset.range M) (fun r _ => low_corr_tendsto γ k hp j hj (-((r+1)*h)) (M*h - r*h) (by linarith))
  have L := L.const_mul h
  have U := U.const_mul h
  have eL : h * ∑ r ∈ Finset.range M, ((M*h - ((r:ℝ)+1)*h) - (-(r*h)))^j = (M*h) * (M*h-h)^j := by
    rw [Finset.sum_congr rfl (g := fun _ => (M*h-h)^j) (fun r _ => by congr 1; ring)]; simp; ring
  have eU : h * ∑ r ∈ Finset.range M, ((M*h - (r:ℝ)*h) - (-((r+1)*h)))^j = (M*h) * (M*h+h)^j := by
    rw [Finset.sum_congr rfl (g := fun _ => (M*h+h)^j) (fun r _ => by congr 1; ring)]; simp; ring
  rw [eL] at L; rw [eU] at U
  filter_upwards [L.eventually (lt_mem_nhds (show (M*h) * (M*h-h)^j - η < _ by linarith)), U.eventually (gt_mem_nhds (show _ < (M*h) * (M*h+h)^j + η by linarith))] with N h1 h2
  obtain ⟨c1, c2⟩ := low_count γ hp.1 hp.2.1 M h hh N j
  have c1 := (Nat.cast_le (α := ℝ)).2 c1
  have c2 := (Nat.cast_le (α := ℝ)).2 c2
  push_cast at c1 c2
  rw [← Finset.sum_div, ← mul_div_assoc] at h1 h2
  have e1 : h * lowT γ M h (j+1) N / N > (M*h) * (M*h-h)^j - η := lt_of_lt_of_le h1 (by unfold lowT; gcongr)
  have e2 : h * lowT γ M h (j+1) N / N < (M*h) * (M*h+h)^j + η := lt_of_le_of_lt (by unfold lowT; gcongr) h2
  have p1 : (M*h-h)^j ≤ (M*h)^j := pow_le_pow_left₀ (by linarith) (by linarith) j
  have p2 : (M*h)^j ≤ (M*h+h)^j := pow_le_pow_left₀ (by linarith) (by linarith) j
  have hpos : 0 < M*h := by linarith
  have p1 := mul_le_mul_of_nonneg_left p1 hpos.le
  have p2 := mul_le_mul_of_nonneg_left p2 hpos.le
  rw [pow_succ', abs_le]
  constructor <;> nlinarith

lemma low_T_zero (γ : ℕ → ℝ) (k : ℕ) (hp : poisson γ k) (M : ℕ) (h : ℝ) (hh : 0 < h) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, |h * lowT γ M h 0 N / N - 1| ≤ η := by
  have hd := hp.2.2.1
  have t1 : Tendsto (fun N : ℕ => ((N:ℝ)+1)/N) atTop (𝓝 1) := by
    have : Tendsto (fun N : ℕ => 1 + 1/(N:ℝ)) atTop (𝓝 (1+0)) := tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have : (N:ℝ) ≠ 0 := by positivity
    field_simp
  have t2 : Tendsto (fun N : ℕ => γ N / N) atTop (𝓝 1) := by
    have := hd.mul t1
    rw [one_mul] at this
    refine this.congr fun N => ?_
    have : (N:ℝ)+1 ≠ 0 := by positivity
    field_simp
  have t3 : Tendsto (fun N : ℕ => h*(M+1)/(N:ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have t4 := t2.add t3
  rw [add_zero] at t4
  filter_upwards [t4.eventually (gt_mem_nhds (show (1:ℝ) < 1+η by linarith)), t2.eventually (lt_mem_nhds (show 1-η < (1:ℝ) by linarith)), eventually_gt_atTop 0] with N h1 h2 hN
  have hN' : (0:ℝ) < N := by positivity
  have hc : 0 ≤ ⌈γ N / h⌉ := Int.ceil_nonneg (div_nonneg (hp.2.1 _) hh.le)
  have e : lowT γ M h 0 N = ⌈γ N / h⌉ + M := by
    unfold lowT; simp
    have : ((⌈γ N / h⌉ + (M:ℤ)).toNat : ℤ) = ⌈γ N / h⌉ + M := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  rw [e]
  have a1 := Int.ceil_lt_add_one (γ N / h)
  have a2 := Int.le_ceil (γ N / h)
  have a3 : h * (γ N / h) = γ N := by field_simp
  have b1 : γ N ≤ h * (⌈γ N / h⌉ + M) := by
    have := mul_le_mul_of_nonneg_left a2 hh.le
    have : 0 ≤ h * M := by positivity
    nlinarith
  have b2 : h * (⌈γ N / h⌉ + M) ≤ γ N + h*(M+1) := by nlinarith
  have b1 := div_le_div_of_nonneg_right b1 hN'.le
  have b2 := div_le_div_of_nonneg_right b2 hN'.le
  rw [add_div] at b2
  rw [abs_le]; constructor <;> linarith

lemma low_empty (γ : ℕ → ℝ) (hγ : StrictMono γ) (h0 : ∀ n, 0 ≤ γ n) (M : ℕ) (h : ℝ) (hh : 0 < h) (N0 : ℕ)
    (hg : ∀ n, N0 ≤ n → γ (n+1) - γ n ≤ M*h) (N : ℕ) (hN : N0 < N) :
    ((Finset.Ico (-(M:ℤ)) ⌈γ N / h⌉).filter fun z : ℤ => (Finset.univ.filter fun n : Fin N => γ n ∈ Set.Ioc (z*h) (z*h+M*h)).card = 0).card
      ≤ (⌈γ N0 / h⌉ + M).toNat + M := by
  have : ((Finset.Ico (-(M:ℤ)) ⌈γ N / h⌉).filter fun z : ℤ => (Finset.univ.filter fun n : Fin N => γ n ∈ Set.Ioc (z*h) (z*h+M*h)).card = 0) ⊆ Finset.Ico (-(M:ℤ)) ⌈γ N0 / h⌉ ∪ Finset.Ico (⌈γ N / h⌉ - M) ⌈γ N / h⌉ := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.card_eq_zero, Finset.mem_union] at hz ⊢
    obtain ⟨⟨z1, z2⟩, hz⟩ := hz
    by_contra hcon
    have q1 : ⌈γ N0 / h⌉ ≤ z := by omega
    have q2 : z < ⌈γ N / h⌉ - M := by omega
    rw [Int.ceil_le, div_le_iff₀ hh] at q1
    have q3 : (z:ℝ)*h + M*h < γ N := by
      have : z + M < ⌈γ N / h⌉ := by omega
      rw [Int.lt_ceil, lt_div_iff₀ hh] at this
      push_cast at this; linarith
    have hMh : 0 ≤ (M:ℝ)*h := by positivity
    have hex : ∃ n, (z:ℝ)*h < γ n := ⟨N, by linarith⟩
    classical
    set n := Nat.find hex with hn
    have n1 : (z:ℝ)*h < γ n := Nat.find_spec hex
    have n2 : N0 < n := by
      by_contra hh2
      have := hγ.monotone (not_lt.1 hh2); linarith
    obtain ⟨m, hm⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
    have n3 : γ m ≤ (z:ℝ)*h := not_lt.1 (Nat.find_min hex (by omega))
    have n4 := hg m (by omega)
    rw [hm] at n1
    have n5 : γ (m+1) ≤ z*h+M*h := by linarith
    have n6 : m+1 < N := by
      by_contra hh2
      have := hγ.monotone (not_lt.1 hh2); linarith
    have : (⟨m+1, n6⟩ : Fin N) ∈ (∅ : Finset (Fin N)) := by
      rw [← hz]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨n1, n5⟩
    simp at this
  refine (Finset.card_le_card this).trans ((Finset.card_union_le _ _).trans ?_)
  simp

lemma low_moment (γ : ℕ → ℝ) (k : ℕ) (hp : poisson γ k) (a : ℝ) (ha : 0 < a) (N0 : ℕ)
    (hg : ∀ n, N0 ≤ n → γ (n+1) - γ n ≤ a) (c : ℕ → ℝ)
    (hc : ∀ n : ℕ, 1 ≤ n → 0 ≤ ∑ j ∈ Finset.range (k+1), c j * (n.descFactorial j : ℝ)) :
    0 ≤ ∑ j ∈ Finset.range (k+1), c j * a^j := by
  -- error function
  let e : ℕ → ℝ → ℝ := fun j h => match j with
    | 0 => 0
    | (j+1) => a * ((a+h)^j - (a-h)^j)
  have main : ∀ M : ℕ, 0 < M → ∀ η : ℝ, 0 < η →
      -(∑ j ∈ Finset.range (k+1), |c j| * (e j (a/M) + η)) - η ≤ ∑ j ∈ Finset.range (k+1), c j * a^j := by
    intro M hM η hη
    have hM' : (0:ℝ) < M := by positivity
    set h := a/M with hh
    have hhp : 0 < h := by positivity
    have hMh : M*h = a := by rw [hh]; field_simp
    have ev : ∀ j ∈ Finset.range (k+1), ∀ᶠ N : ℕ in atTop, |h * lowT γ M h j N / N - a^j| ≤ e j h + η := by
      intro j hj
      rcases j with _ | j
      · simpa [e] using low_T_zero γ k hp M h hhp η hη
      · have := low_T_succ γ k hp M hM h hhp j (by have := Finset.mem_range.1 hj; omega) η hη
        rw [hMh] at this; exact this
    have ev := (Filter.eventually_all_finset _).2 ev
    set B : ℝ := h * (|c 0| * ((⌈γ N0 / h⌉ + M).toNat + M : ℕ)) with hB
    have t3 : Tendsto (fun N : ℕ => B/(N:ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
    obtain ⟨N, h1, h2, h3⟩ := (ev.and ((t3.eventually (gt_mem_nhds hη)).and (eventually_gt_atTop N0))).exists
    have hN : (0:ℝ) < N := by have : 0 < N := by omega
                              positivity
    have low : -(|c 0| * ((⌈γ N0 / h⌉ + M).toNat + M : ℕ)) ≤ ∑ j ∈ Finset.range (k+1), c j * lowT γ M h j N := by
      have : ∑ j ∈ Finset.range (k+1), c j * lowT γ M h j N = ∑ z ∈ Finset.Ico (-(M:ℤ)) ⌈γ N / h⌉, ∑ j ∈ Finset.range (k+1), c j * ((Finset.univ.filter fun n : Fin N => γ n ∈ Set.Ioc (z*h) (z*h+M*h)).card.descFactorial j : ℝ) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => by unfold lowT; rw [Finset.mul_sum]
      rw [this, ← Finset.sum_filter_add_sum_filter_not _ (fun z : ℤ => (Finset.univ.filter fun n : Fin N => γ n ∈ Set.Ioc (z*h) (z*h+M*h)).card = 0)]
      have s2 : 0 ≤ ∑ z ∈ (Finset.Ico (-(M:ℤ)) ⌈γ N / h⌉).filter (fun z : ℤ => ¬ (Finset.univ.filter fun n : Fin N => γ n ∈ Set.Ioc (z*h) (z*h+M*h)).card = 0), ∑ j ∈ Finset.range (k+1), c j * ((Finset.univ.filter fun n : Fin N => γ n ∈ Set.Ioc (z*h) (z*h+M*h)).card.descFactorial j : ℝ) :=
        Finset.sum_nonneg fun z hz => hc _ (Nat.one_le_iff_ne_zero.2 (Finset.mem_filter.1 hz).2)
      have s1 : ∑ z ∈ (Finset.Ico (-(M:ℤ)) ⌈γ N / h⌉).filter (fun z : ℤ => (Finset.univ.filter fun n : Fin N => γ n ∈ Set.Ioc (z*h) (z*h+M*h)).card = 0), ∑ j ∈ Finset.range (k+1), c j * ((Finset.univ.filter fun n : Fin N => γ n ∈ Set.Ioc (z*h) (z*h+M*h)).card.descFactorial j : ℝ) = ∑ z ∈ (Finset.Ico (-(M:ℤ)) ⌈γ N / h⌉).filter (fun z : ℤ => (Finset.univ.filter fun n : Fin N => γ n ∈ Set.Ioc (z*h) (z*h+M*h)).card = 0), c 0 := by
        refine Finset.sum_congr rfl fun z hz => ?_
        rw [(Finset.mem_filter.1 hz).2, Finset.sum_range_succ']
        simp
      rw [s1, Finset.sum_const, nsmul_eq_mul]
      have ce := low_empty γ hp.1 hp.2.1 M h hhp N0 (by rw [hMh]; exact hg) N h3
      have ce := (Nat.cast_le (α := ℝ)).2 ce
      have := mul_le_mul_of_nonneg_left ce (abs_nonneg (c 0))
      have := mul_le_mul_of_nonneg_left (neg_abs_le (c 0)) (Nat.cast_nonneg (α := ℝ) ((Finset.Ico (-(M:ℤ)) ⌈γ N / h⌉).filter (fun z : ℤ => (Finset.univ.filter fun n : Fin N => γ n ∈ Set.Ioc (z*h) (z*h+M*h)).card = 0)).card)
      linarith
    have low2 : -(B/N) ≤ ∑ j ∈ Finset.range (k+1), c j * (h * lowT γ M h j N / N) := by
      have := mul_le_mul_of_nonneg_left low (show 0 ≤ h/N by positivity)
      calc -(B/N) = h/N * -(|c 0| * ((⌈γ N0 / h⌉ + M).toNat + M : ℕ)) := by rw [hB]; ring
        _ ≤ _ := this
        _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have up : ∑ j ∈ Finset.range (k+1), c j * (h * lowT γ M h j N / N) ≤ ∑ j ∈ Finset.range (k+1), (c j * a^j + |c j| * (e j h + η)) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have b := h1 j hj
      have b2 := mul_le_mul_of_nonneg_left b (abs_nonneg (c j))
      rw [← abs_mul] at b2
      have := (le_abs_self _).trans b2
      linarith
    rw [Finset.sum_add_distrib] at up
    linarith
  have lim : Tendsto (fun M : ℕ => -(∑ j ∈ Finset.range (k+1), |c j| * (e j (a/M) + 1/(M:ℝ))) - 1/(M:ℝ)) atTop (𝓝 (-(∑ j ∈ Finset.range (k+1), |c j| * (0 + 0)) - 0)) := by
    have t0 : Tendsto (fun M : ℕ => 1/(M:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
    have ta : Tendsto (fun M : ℕ => a/(M:ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
    refine Tendsto.sub (Tendsto.neg (tendsto_finset_sum _ fun j _ => Tendsto.const_mul _ (Tendsto.add ?_ t0))) t0
    rcases j with _ | j
    · exact tendsto_const_nhds
    · have : Tendsto (fun M : ℕ => a * ((a+a/(M:ℝ))^j - (a-a/(M:ℝ))^j)) atTop (𝓝 (a * ((a+0)^j - (a-0)^j))) :=
        (((ta.const_add a).pow j).sub ((ta.const_sub a).pow j)).const_mul a
      simpa using this
  have := le_of_tendsto lim (by
    filter_upwards [eventually_gt_atTop 0] with M hM
    exact main M hM _ (by positivity))
  simpa using this


noncomputable def chC (a : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | (j+1), n => n * chC a j (n-1) - a * chC a j n

lemma chC_succ (a : ℝ) (j n : ℕ) : chC a j (n+1) = chC a j n + j * chC a (j-1) n := by
  induction j generalizing n with
  | zero => simp [chC]
  | succ j ih =>
    simp only [chC, Nat.add_sub_cancel]
    rcases n with _ | n
    · rw [ih 0]
      rcases j with _ | j
      · simp [chC]; ring
      · simp only [chC, Nat.add_sub_cancel]; push_cast; ring
    · simp only [Nat.add_sub_cancel]
      rw [ih (n+1)]
      rcases j with _ | j
      · simp [chC]; ring
      · have := ih n
        simp only [chC, Nat.add_sub_cancel] at this ⊢; push_cast at this ⊢
        linear_combination ((n:ℝ)+1) * this

lemma chC_poly (a : ℝ) (j : ℕ) : ∃ P : Polynomial ℝ, P.natDegree ≤ j ∧ ∀ n : ℕ, P.eval (n:ℝ) = chC a j n := by
  induction j with
  | zero => exact ⟨1, by simp, by simp [chC]⟩
  | succ j ih =>
    obtain ⟨P, hP, h⟩ := ih
    refine ⟨Polynomial.X * P.comp (Polynomial.X - Polynomial.C 1) - Polynomial.C a * P, ?_, ?_⟩
    · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine Polynomial.natDegree_mul_le.trans ?_
        rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X]; omega
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (by omega)
    · intro n
      rcases n with _ | n
      · have := h 0
        simp [chC] at this ⊢; left; exact this
      · have h1 := h n
        have h2 := h (n+1)
        simp [chC] at h1 h2 ⊢
        rw [h1, h2]

lemma desc_expand (d : ℕ) (P : Polynomial ℝ) (hP : P.natDegree ≤ d) :
    ∃ c : ℕ → ℝ, ∀ n : ℕ, P.eval (n:ℝ) = ∑ j ∈ Finset.range (d+1), c j * (n.descFactorial j : ℝ) := by
  induction d generalizing P with
  | zero =>
    refine ⟨fun _ => P.coeff 0, fun n => ?_⟩
    rw [Polynomial.eq_C_of_natDegree_le_zero hP]; simp
  | succ d ih =>
    have hm := monic_descPochhammer ℝ (d+1)
    have hd := descPochhammer_natDegree (R := ℝ) (d+1)
    obtain ⟨c, hc⟩ := ih (P - Polynomial.C (P.coeff (d+1)) * descPochhammer ℝ (d+1)) (by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rcases (Nat.succ_le_of_lt hN).eq_or_lt with h | h
      · have h' : N = d+1 := by omega
        subst h'
        have : (descPochhammer ℝ (d+1)).coeff (d+1) = 1 := by
          have := hm.coeff_natDegree; rwa [hd] at this
        simp [this]
      · have h2 : (descPochhammer ℝ (d+1)).coeff N = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hd]; omega)
        have h3 : P.coeff N = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, h2, h3]; simp)
    refine ⟨fun j => if j = d+1 then P.coeff (d+1) else c j, fun n => ?_⟩
    rw [Finset.sum_range_succ]
    have := hc n
    rw [Finset.sum_congr rfl (g := fun j => c j * (n.descFactorial j : ℝ)) (by
      intro j hj; have := Finset.mem_range.1 hj; dsimp only; rw [if_neg (by omega)]), ← this]
    simp [descPochhammer_eval_eq_descFactorial]

lemma hasSum_desc (a : ℝ) (j : ℕ) : HasSum (fun n : ℕ => a^n / n.factorial * (n.descFactorial j : ℝ)) (a^j * Real.exp a) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) a).mul_left (a^j)
  rw [← Real.exp_eq_exp_ℝ] at h
  rw [← hasSum_nat_add_iff' j]
  have h0 : ∑ i ∈ Finset.range j, a^i / i.factorial * (i.descFactorial j : ℝ) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [Nat.descFactorial_of_lt (Finset.mem_range.1 hi)]; simp
  rw [h0, sub_zero]
  refine (hsc fun n => ?_).mpr h
  have := Nat.factorial_mul_descFactorial (show j ≤ n+j by omega)
  rw [Nat.add_sub_cancel] at this
  rw [← this]; push_cast
  have h1 : (n.factorial:ℝ) ≠ 0 := by positivity
  have h2 : ((n+j).descFactorial j:ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.2 (by omega)).ne'
  field_simp; ring

lemma hasSum_poly (a : ℝ) (d : ℕ) (c : ℕ → ℝ) : HasSum (fun n : ℕ => a^n / n.factorial * ∑ j ∈ Finset.range d, c j * (n.descFactorial j : ℝ)) (Real.exp a * ∑ j ∈ Finset.range d, c j * a^j) := by
  have := hasSum_sum (s := Finset.range d) (fun j _ => (hasSum_desc a j).mul_left (c j))
  have e1 : (fun n : ℕ => a^n / n.factorial * ∑ j ∈ Finset.range d, c j * (n.descFactorial j : ℝ)) = fun n : ℕ => ∑ j ∈ Finset.range d, c j * (a^n / n.factorial * (n.descFactorial j : ℝ)) := by
    funext n; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have e2 : Real.exp a * ∑ j ∈ Finset.range d, c j * a^j = ∑ j ∈ Finset.range d, c j * (a^j * Real.exp a) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e1, e2]; exact this

lemma summable_poly (a : ℝ) (P : Polynomial ℝ) : Summable (fun n : ℕ => a^n / n.factorial * P.eval (n:ℝ)) := by
  obtain ⟨c, hc⟩ := desc_expand _ P le_rfl
  simp_rw [hc]; exact (hasSum_poly a _ c).summable

noncomputable def chI (a : ℝ) (f : ℕ → ℝ) : ℝ := ∑' n : ℕ, a^n / n.factorial * f n

lemma chI_shift (a : ℝ) (f : ℕ → ℝ) (hf : Summable fun n : ℕ => a^n / n.factorial * f n) :
    chI a (fun n => n * f (n-1)) = a * chI a f := by
  have e : ∀ n : ℕ, a^(n+1) / (n+1).factorial * (((n+1:ℕ):ℝ) * f (n+1-1)) = a * (a^n / n.factorial * f n) := by
    intro n
    rw [Nat.factorial_succ, Nat.add_sub_cancel]; push_cast
    have : (n.factorial:ℝ) ≠ 0 := by positivity
    field_simp; try ring
  have h : HasSum (fun n : ℕ => a^n / n.factorial * ((n:ℝ) * f (n-1))) (a * chI a f) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, mul_zero, sub_zero]
    simp_rw [e]
    exact hf.hasSum.mul_left a
  exact h.tsum_eq

def PolyLike (f : ℕ → ℝ) : Prop := ∃ P : Polynomial ℝ, ∀ n : ℕ, P.eval (n:ℝ) = f n

lemma PolyLike.summable {f : ℕ → ℝ} (h : PolyLike f) (a : ℝ) : Summable (fun n : ℕ => a^n / n.factorial * f n) := by
  obtain ⟨P, hP⟩ := h
  simpa [hP] using summable_poly a P

lemma PolyLike.mul {f g : ℕ → ℝ} (h : PolyLike f) (h' : PolyLike g) : PolyLike (fun n => f n * g n) := by
  obtain ⟨P, hP⟩ := h; obtain ⟨Q, hQ⟩ := h'
  exact ⟨P*Q, fun n => by simp [hP, hQ]⟩

lemma chC_pl (a : ℝ) (j : ℕ) : PolyLike (chC a j) := by
  obtain ⟨P, _, h⟩ := chC_poly a j; exact ⟨P, h⟩

lemma chC_pl' (a : ℝ) (j : ℕ) : PolyLike (fun n => chC a j (n+1)) := by
  obtain ⟨P, _, h⟩ := chC_poly a j
  exact ⟨P.comp (Polynomial.X + 1), fun n => by have := h (n+1); simp at this ⊢; exact this⟩

lemma chC_step (a : ℝ) (j i : ℕ) : chI a (fun n => chC a (j+1) n * chC a i n) = a * i * chI a (fun n => chC a j n * chC a (i-1) n) := by
  have h1 := chI_shift a (fun n => chC a j n * chC a i (n+1)) (((chC_pl a j).mul (chC_pl' a i)).summable a)
  have s1 := ((chC_pl a j).mul (chC_pl' a i)).summable a
  have s2 := ((chC_pl a j).mul (chC_pl a i)).summable a
  have s3 := ((chC_pl a j).mul (chC_pl a (i-1))).summable a
  have e1 : (fun n : ℕ => (n:ℝ) * (chC a j (n-1) * chC a i (n-1+1))) = fun n : ℕ => (chC a (j+1) n * chC a i n) + a * (chC a j n * chC a i n) := by
    funext n
    rcases n with _ | n
    · simp [chC]; ring
    · simp [chC]; ring
  have s4 := ((chC_pl a (j+1)).mul (chC_pl a i)).summable a
  have e2 : chI a (fun n : ℕ => (chC a (j+1) n * chC a i n) + a * (chC a j n * chC a i n)) = chI a (fun n : ℕ => (chC a (j+1) n * chC a i n)) + a * chI a (fun n => chC a j n * chC a i n) := by
    unfold chI
    rw [← tsum_mul_left, ← Summable.tsum_add s4 (s2.mul_left a)]
    exact tsum_congr fun n => by ring
  have e3 : chI a (fun n => chC a j n * chC a i (n+1)) = chI a (fun n => chC a j n * chC a i n) + i * chI a (fun n => chC a j n * chC a (i-1) n) := by
    unfold chI
    rw [← tsum_mul_left, ← Summable.tsum_add s2 (s3.mul_left (i:ℝ))]
    exact tsum_congr fun n => by
      show a^n / n.factorial * (chC a j n * chC a i (n+1)) = _
      rw [chC_succ]; ring
  rw [e1, e2, e3] at h1
  linear_combination h1

lemma chC_orth (a : ℝ) (i j : ℕ) : chI a (fun n => chC a i n * chC a j n) = if i = j then i.factorial * a^i * Real.exp a else 0 := by
  induction i generalizing j with
  | zero =>
    rcases j with _ | j
    · have := (hasSum_desc a 0).tsum_eq
      simpa [chI, chC] using this
    · have := chC_step a j 0
      simp only [Nat.cast_zero, mul_zero, zero_mul] at this
      rw [if_neg (by omega), ← this]
      congr 1; funext n; ring
  | succ i ih =>
    rw [chC_step, ih]
    rcases j with _ | j
    · simp
    · by_cases h : i = j
      · subst h; simp [Nat.factorial_succ]; ring
      · rw [if_neg (by simpa using h), if_neg (by omega)]; simp

lemma ch_norm (a : ℝ) (m : ℕ) (c : ℕ → ℝ) : HasSum (fun n : ℕ => a^n / n.factorial * (∑ j ∈ Finset.range m, c j * chC a j n)^2)
    (Real.exp a * ∑ j ∈ Finset.range m, (c j)^2 * (j.factorial * a^j)) := by
  have h : ∀ i j, HasSum (fun n : ℕ => a^n / n.factorial * (chC a i n * chC a j n)) (if i = j then i.factorial * a^i * Real.exp a else 0) := by
    intro i j
    rw [← chC_orth]; exact (((chC_pl a i).mul (chC_pl a j)).summable a).hasSum
  have := hasSum_sum (s := Finset.range m) (fun i _ => hasSum_sum (s := Finset.range m) (fun j _ => (h i j).mul_left (c i * c j)))
  have e1 : (fun n : ℕ => a^n / n.factorial * (∑ j ∈ Finset.range m, c j * chC a j n)^2) = fun n : ℕ => ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, c i * c j * (a^n / n.factorial * (chC a i n * chC a j n)) := by
    funext n; rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have e2 : (Real.exp a * ∑ j ∈ Finset.range m, (c j)^2 * (j.factorial * a^j)) = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, c i * c j * (if i = j then i.factorial * a^i * Real.exp a else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, if_pos hi]; ring
  rw [e1, e2]; exact this

lemma ch_ident (a : ℝ) (m : ℕ) : a * (∑ j ∈ Finset.range m, a^j / j.factorial + (a-m)^2 * a^m / m.factorial) - ∑ j ∈ Finset.range (m+1), (a-j)^2 * a^j / j.factorial = a^(m+1) * (a-m) * (a-m-1) / m.factorial := by
  induction m with
  | zero => simp; ring
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun j : ℕ => (a-j)^2 * a^j / j.factorial)]
    have h1 : (m.factorial:ℝ) ≠ 0 := by positivity
    have h2 : ((m:ℝ)+1) ≠ 0 := by positivity
    have : ∑ j ∈ Finset.range (m+1), (a-j)^2 * a^j / j.factorial = a * (∑ j ∈ Finset.range m, a^j / j.factorial + (a-m)^2 * a^m / m.factorial) - a^(m+1) * (a-m) * (a-m-1) / m.factorial := by linarith
    rw [this, Nat.factorial_succ]; push_cast
    field_simp; ring

lemma ch_neg (m k : ℕ) (hk : 2*m+1 ≤ k) (a : ℝ) (h1 : (m:ℝ) < a) (h2 : a < m+1) : ∃ c : ℕ → ℝ,
    (∀ n : ℕ, 1 ≤ n → 0 ≤ ∑ j ∈ Finset.range (k+1), c j * (n.descFactorial j : ℝ)) ∧
    ∑ j ∈ Finset.range (k+1), c j * a^j < 0 := by
  have ha : 0 < a := lt_of_le_of_lt (Nat.cast_nonneg m) h1
  let c : ℕ → ℝ := fun j => (-1)^j * (a-j) / j.factorial
  let d : ℕ → ℝ := fun j => if j < m then (-1)^j / j.factorial else c j
  let g : ℕ → ℝ := fun n => ∑ j ∈ Finset.range (m+1), c j * chC a j n
  have gs : ∀ n, g (n+1) = ∑ j ∈ Finset.range (m+1), d j * chC a j n := by
    intro n
    have : ∀ M, ∑ j ∈ Finset.range (M+1), c j * chC a j (n+1) = ∑ j ∈ Finset.range M, (-1)^j / (j.factorial:ℝ) * chC a j n + c M * chC a M n := by
      intro M
      induction M with
      | zero => simp [chC]
      | succ M ih =>
        rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, chC_succ, Nat.add_sub_cancel]
        have : c M + (M+1) * c (M+1) = (-1)^M / (M.factorial:ℝ) := by
          simp only [c]; rw [Nat.factorial_succ]; push_cast
          have h1 : (M.factorial:ℝ) ≠ 0 := by positivity
          have h2 : ((M:ℝ)+1) ≠ 0 := by positivity
          field_simp; ring
        rw [← this]; push_cast; ring
    rw [show g (n+1) = _ from this m, Finset.sum_range_succ (fun j => d j * chC a j n)]
    congr 1
    · exact Finset.sum_congr rfl fun j hj => by simp only [d]; rw [if_pos (Finset.mem_range.1 hj)]
    · simp [d]
  have hP : ∃ P : Polynomial ℝ, P.natDegree ≤ m ∧ ∀ n : ℕ, P.eval (n:ℝ) = g n := by
    choose Q hQ1 hQ2 using chC_poly a
    refine ⟨∑ j ∈ Finset.range (m+1), Polynomial.C (c j) * Q j, ?_, fun n => ?_⟩
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
      have := Finset.mem_range.1 hj
      exact (Polynomial.natDegree_C_mul_le _ _).trans ((hQ1 j).trans (by omega))
    · simp [Polynomial.eval_finset_sum, hQ2, g]
  obtain ⟨P, hPd, hP⟩ := hP
  obtain ⟨e, he⟩ := desc_expand k ((Polynomial.X - Polynomial.C 1) * P^2) (by
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_X_sub_C]
    have := Polynomial.natDegree_pow_le (p := P) (n := 2)
    omega)
  have he' : ∀ n : ℕ, ∑ j ∈ Finset.range (k+1), e j * (n.descFactorial j : ℝ) = ((n:ℝ)-1) * (g n)^2 := by
    intro n; rw [← he n]; simp [hP]
  refine ⟨e, fun n hn => ?_, ?_⟩
  · rw [he']
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    exact mul_nonneg (by linarith) (sq_nonneg _)
  · have S := hasSum_poly a (k+1) e
    simp_rw [he'] at S
    have N1 := ch_norm a (m+1) c
    have N2 := ch_norm a (m+1) d
    have Sh := chI_shift a (fun n => (g (n+1))^2) (by simp_rw [gs]; exact N2.summable)
    have q1 : chI a (fun n => (g (n+1))^2) = Real.exp a * ∑ j ∈ Finset.range (m+1), (d j)^2 * (j.factorial * a^j) := by
      unfold chI; simp_rw [gs]; exact N2.tsum_eq
    have s1 : HasSum (fun n : ℕ => a^n / n.factorial * ((n:ℝ) * (g n)^2)) (Real.exp a * ∑ j ∈ Finset.range (k+1), e j * a^j + Real.exp a * ∑ j ∈ Finset.range (m+1), (c j)^2 * (j.factorial * a^j)) := by
      have := S.add N1
      refine (hsc fun n => ?_).mpr this
      show _ = _ + a^n / n.factorial * (g n)^2
      ring
    have q2 : chI a (fun n => (n:ℝ) * (g (n-1+1))^2) = Real.exp a * ∑ j ∈ Finset.range (k+1), e j * a^j + Real.exp a * ∑ j ∈ Finset.range (m+1), (c j)^2 * (j.factorial * a^j) := by
      rw [← s1.tsum_eq]; unfold chI
      refine tsum_congr fun n => ?_
      rcases n with _ | n <;> simp
    rw [q2, q1] at Sh
    have ex := Real.exp_pos a
    have F : ∑ j ∈ Finset.range (k+1), e j * a^j = a * ∑ j ∈ Finset.range (m+1), (d j)^2 * (j.factorial * a^j) - ∑ j ∈ Finset.range (m+1), (c j)^2 * (j.factorial * a^j) := by
      have : Real.exp a * (∑ j ∈ Finset.range (k+1), e j * a^j) = Real.exp a * (a * ∑ j ∈ Finset.range (m+1), (d j)^2 * (j.factorial * a^j) - ∑ j ∈ Finset.range (m+1), (c j)^2 * (j.factorial * a^j)) := by linear_combination Sh
      exact mul_left_cancel₀ ex.ne' this
    have c1 : ∑ j ∈ Finset.range (m+1), (c j)^2 * (j.factorial * a^j) = ∑ j ∈ Finset.range (m+1), (a-j)^2 * a^j / j.factorial := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : (j.factorial:ℝ) ≠ 0 := by positivity
      have h3 : ((-1:ℝ)^j)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
      simp only [c]; rw [div_pow, mul_pow, h3]; field_simp
    have c2 : ∑ j ∈ Finset.range (m+1), (d j)^2 * (j.factorial * a^j) = ∑ j ∈ Finset.range m, a^j / j.factorial + (a-m)^2 * a^m / m.factorial := by
      rw [Finset.sum_range_succ]
      have h3 : ∀ j : ℕ, ((-1:ℝ)^j)^2 = 1 := fun j => by rw [← pow_mul, mul_comm, pow_mul]; simp
      congr 1
      · refine Finset.sum_congr rfl fun j hj => ?_
        have h1 : (j.factorial:ℝ) ≠ 0 := by positivity
        simp only [d]; rw [if_pos (Finset.mem_range.1 hj), div_pow, h3]; field_simp
      · have h1 : (m.factorial:ℝ) ≠ 0 := by positivity
        simp only [d, c, lt_irrefl, if_false]; rw [div_pow, mul_pow, h3]; field_simp
    rw [F, c1, c2, ch_ident]
    have : (0:ℝ) < m.factorial := by positivity
    apply div_neg_of_neg_of_pos _ this
    apply mul_neg_of_pos_of_neg _ (by linarith)
    exact mul_pos (by positivity) (by linarith)

lemma lower_bound (k : ℕ) (hk : 2 ≤ k) (γ : ℕ → ℝ) (hp : poisson γ k) (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ (↑((k+1)/2) : ℝ) - ε < γ (n+1) - γ n := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨m, hm⟩ : ∃ m, (k+1)/2 = m+1 := ⟨(k+1)/2 - 1, by omega⟩
  rw [hm] at hcon; push_cast at hcon
  obtain ⟨c, c1, c2⟩ := ch_neg m k (by omega) (m+1 - min ε (1/2)) (by have := min_le_right ε (1/2); linarith) (by
    have : 0 < min ε (1/2) := lt_min hε (by norm_num)
    linarith)
  have := low_moment γ k hp (m+1 - min ε (1/2)) (by
    have := min_le_right ε (1/2); have : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith) N (fun n hn => by
      have := hcon n hn; have := min_le_left ε (1/2); linarith) c c1
  linarith


noncomputable def uu (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)

lemma uu_norm (θ : ℝ) : ‖uu θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

lemma uu_cont : Continuous uu := by unfold uu; fun_prop

lemma uu_ne (θ : ℝ) : uu θ ≠ 0 := Complex.exp_ne_zero _

lemma uu_int (m n : ℕ) : ∫ θ in (0:ℝ)..(2*Real.pi), uu θ ^ m * (uu θ)⁻¹ ^ n = if m = n then (2*Real.pi : ℂ) else 0 := by
  split_ifs with h
  · subst h
    have : ∀ θ : ℝ, uu θ ^ m * (uu θ)⁻¹ ^ m = 1 := fun θ => by
      rw [← mul_pow, mul_inv_cancel₀ (uu_ne θ), one_pow]
    simp only [this]; simp
  · have e : ∀ θ : ℝ, uu θ ^ m * (uu θ)⁻¹ ^ n = Complex.exp ((((m:ℂ)-n) * Complex.I) * θ) := fun θ => by
      unfold uu
      rw [← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1; ring
    simp_rw [e]
    have hne : (((m:ℂ)-n) * Complex.I) ≠ 0 := by
      refine mul_ne_zero (sub_ne_zero.2 ?_) Complex.I_ne_zero
      exact_mod_cast h
    rw [integral_exp_mul_complex hne]
    have : Complex.exp ((((m:ℂ)-n) * Complex.I) * ((2*Real.pi:ℝ):ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]
      exact ⟨(m:ℤ)-n, by push_cast; ring⟩
    rw [this]; simp

lemma ser_int (c : ℕ → ℂ) (hc : Summable fun m => ‖c m‖) (G : ℝ → ℂ) (hG : Continuous G) (B : ℝ) (hB : ∀ θ, ‖G θ‖ ≤ B) :
    HasSum (fun m => c m * ∫ θ in (0:ℝ)..(2*Real.pi), uu θ ^ m * G θ) (∫ θ in (0:ℝ)..(2*Real.pi), (∑' m, c m * uu θ ^ m) * G θ) := by
  have h : HasSum (fun m => ∫ θ in (0:ℝ)..(2*Real.pi), c m * (uu θ ^ m * G θ)) (∫ θ in (0:ℝ)..(2*Real.pi), (∑' m, c m * uu θ ^ m) * G θ) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun m _ => ‖c m‖ * B) ?_ ?_ ?_ ?_ ?_
    · intro m
      exact (continuous_const.mul ((uu_cont.pow m).mul hG)).aestronglyMeasurable
    · intro m
      refine Filter.Eventually.of_forall fun t _ => ?_
      rw [norm_mul, norm_mul, norm_pow, uu_norm, one_pow, one_mul]
      exact mul_le_mul_of_nonneg_left (hB t) (norm_nonneg _)
    · exact Filter.Eventually.of_forall fun t _ => hc.mul_right B
    · exact intervalIntegrable_const
    · refine Filter.Eventually.of_forall fun t _ => ?_
      have : Summable fun m => c m * uu t ^ m := by
        refine Summable.of_norm (hc.congr fun m => ?_)
        rw [norm_mul, norm_pow, uu_norm, one_pow, mul_one]
      have := this.hasSum.mul_right (G t)
      simpa [mul_assoc] using this
  simpa [intervalIntegral.integral_const_mul] using h

lemma ser_neg (c : ℕ → ℂ) (hc : Summable fun m => ‖c m‖) (n : ℕ) :
    ∫ θ in (0:ℝ)..(2*Real.pi), (∑' m, c m * uu θ ^ m) * (uu θ)⁻¹ ^ n = 2*Real.pi * c n := by
  have h := ser_int c hc (fun θ => (uu θ)⁻¹ ^ n) ((uu_cont.inv₀ uu_ne).pow n) 1 (fun θ => by simp [uu_norm])
  simp_rw [uu_int] at h
  refine h.unique ?_
  have := hasSum_ite_eq n (2*Real.pi * c n)
  refine (hsc fun m => ?_).mpr this
  split_ifs with h
  · subst h; ring
  · simp

lemma ser_pos (c : ℕ → ℂ) (hc : Summable fun m => ‖c m‖) (n : ℕ) (hn : 0 < n) :
    ∫ θ in (0:ℝ)..(2*Real.pi), (∑' m, c m * uu θ ^ m) * (uu θ) ^ n = 0 := by
  have h := ser_int c hc (fun θ => (uu θ) ^ n) (uu_cont.pow n) 1 (fun θ => by simp [uu_norm])
  refine h.unique ?_
  have e : ∀ m, ∫ θ in (0:ℝ)..(2*Real.pi), uu θ ^ m * uu θ ^ n = 0 := by
    intro m
    have := uu_int (m+n) 0
    rw [if_neg (by omega)] at this
    rw [← this]; congr 1; funext θ; rw [pow_add]; simp
  simp_rw [e]; simp

lemma ser_cont (c : ℕ → ℂ) (hc : Summable fun m => ‖c m‖) : Continuous fun θ => ∑' m, c m * uu θ ^ m := by
  refine continuous_tsum (fun m => continuous_const.mul (uu_cont.pow m)) hc fun m θ => ?_
  rw [norm_mul, norm_pow, uu_norm, one_pow, mul_one]

lemma parseval (c : ℕ → ℂ) (hc : Summable fun m => ‖c m‖) :
    HasSum (fun m => 2*Real.pi * ‖c m‖^2) (∫ θ in (0:ℝ)..(2*Real.pi), ‖∑' m, c m * uu θ ^ m‖^2) := by
  set F : ℝ → ℂ := fun θ => ∑' m, c m * uu θ ^ m with hF
  have hFc : Continuous F := ser_cont c hc
  have hb : ∀ θ, ‖(starRingEnd ℂ) (F θ)‖ ≤ ∑' m, ‖c m‖ := by
    intro θ
    rw [RCLike.norm_conj]
    refine tsum_of_norm_bounded hc.hasSum fun m => ?_
    rw [norm_mul, norm_pow, uu_norm, one_pow, mul_one]
  have h := ser_int c hc (fun θ => (starRingEnd ℂ) (F θ)) (Complex.continuous_conj.comp hFc) _ hb
  have e : ∀ m, ∫ θ in (0:ℝ)..(2*Real.pi), uu θ ^ m * (starRingEnd ℂ) (F θ) = 2*Real.pi * (starRingEnd ℂ) (c m) := by
    intro m
    have h1 := congrArg (starRingEnd ℂ) (ser_neg c hc m)
    rw [← intervalIntegral.intervalIntegral_conj] at h1
    have e2 : ∀ θ, (starRingEnd ℂ) ((∑' m, c m * uu θ ^ m) * (uu θ)⁻¹ ^ m) = uu θ ^ m * (starRingEnd ℂ) (F θ) := by
      intro θ
      rw [map_mul, map_pow, map_inv₀, mul_comm]
      congr 2
      have : (starRingEnd ℂ) (uu θ) = (uu θ)⁻¹ := by
        rw [Complex.inv_def, Complex.normSq_eq_norm_sq, uu_norm]; simp
      rw [this, inv_inv]
    simp_rw [e2] at h1
    rw [h1]; simp only [map_mul, Complex.conj_ofReal]
    rw [show (starRingEnd ℂ) 2 = 2 by exact_mod_cast Complex.conj_ofReal 2]
  simp_rw [e] at h
  have h2 : (∫ θ in (0:ℝ)..(2*Real.pi), F θ * (starRingEnd ℂ) (F θ)) = ((∫ θ in (0:ℝ)..(2*Real.pi), ‖F θ‖^2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    congr 1; funext θ; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h2] at h
  have h3 : ∀ m, c m * (2*Real.pi * (starRingEnd ℂ) (c m)) = ((2*Real.pi * ‖c m‖^2 : ℝ) : ℂ) := by
    intro m
    have := Complex.mul_conj (c m)
    rw [Complex.normSq_eq_norm_sq] at this
    push_cast at this ⊢
    linear_combination (2*Real.pi : ℂ) * this
  simp_rw [h3] at h
  exact_mod_cast h

/-- coefficients of the test density -/
noncomputable def pc (M n : ℕ) : ℝ := (1/(2*M)) * (n * (-1)^(n+1) * ((2*M).choose (M+n) / (2*M).choose M))

noncomputable def psi (M : ℕ) (θ : ℝ) : ℝ := 1 + ∑ n ∈ Finset.range M, pc M (n+1) * (2 * Real.cos ((n+1 : ℕ) * θ))

lemma psi_cont (M : ℕ) : Continuous (psi M) := by unfold psi; fun_prop

lemma cos_uu (n : ℕ) (θ : ℝ) : ((2 * Real.cos (n * θ) : ℝ) : ℂ) = uu θ ^ n + (uu θ)⁻¹ ^ n := by
  unfold uu
  rw [← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  push_cast
  rw [Complex.two_cos]
  congr 2 <;> ring

lemma psi_int (M : ℕ) (c : ℕ → ℂ) (hc : Summable fun m => ‖c m‖) :
    ∫ θ in (0:ℝ)..(2*Real.pi), psi M θ * (∑' m, c m * uu θ ^ m).re = 2*Real.pi * ((c 0).re + ∑ n ∈ Finset.range M, pc M (n+1) * (c (n+1)).re) := by
  set F : ℝ → ℂ := fun θ => ∑' m, c m * uu θ ^ m with hF
  have hFc : Continuous F := ser_cont c hc
  have h1 : ∀ θ, ((psi M θ : ℝ):ℂ) * F θ = F θ * (uu θ)⁻¹ ^ 0 + ∑ n ∈ Finset.range M, (pc M (n+1) : ℂ) * (F θ * uu θ ^ (n+1) + F θ * (uu θ)⁻¹ ^ (n+1)) := by
    intro θ
    unfold psi
    rw [Complex.ofReal_add, Complex.ofReal_sum, add_mul, Finset.sum_mul]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun n _ => ?_
      rw [Complex.ofReal_mul, cos_uu]; ring
  have ci : ∀ n, Continuous fun θ => F θ * (uu θ)⁻¹ ^ n := fun n => hFc.mul ((uu_cont.inv₀ uu_ne).pow n)
  have cp : ∀ n, Continuous fun θ => F θ * (uu θ) ^ n := fun n => hFc.mul (uu_cont.pow n)
  have h2 : ∫ θ in (0:ℝ)..(2*Real.pi), ((psi M θ : ℝ):ℂ) * F θ = 2*Real.pi * (c 0 + ∑ n ∈ Finset.range M, (pc M (n+1) : ℂ) * c (n+1)) := by
    simp_rw [h1]
    rw [intervalIntegral.integral_add ((ci 0).intervalIntegrable _ _) (by
      apply Continuous.intervalIntegrable
      exact continuous_finset_sum _ fun n _ => continuous_const.mul ((cp _).add (ci _))),
      intervalIntegral.integral_finset_sum (fun n _ => by
        apply Continuous.intervalIntegrable
        exact continuous_const.mul ((cp _).add (ci _))), ser_neg c hc 0, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add ((cp _).intervalIntegrable _ _) ((ci _).intervalIntegrable _ _), ser_neg c hc, ser_pos c hc _ (by omega)]
    ring
  have h3 := congrArg Complex.re h2
  have h4 : (∫ θ in (0:ℝ)..(2*Real.pi), ((psi M θ : ℝ):ℂ) * F θ).re = ∫ θ in (0:ℝ)..(2*Real.pi), psi M θ * (F θ).re := by
    have := Complex.reCLM.intervalIntegral_comp_comm (((Complex.continuous_ofReal.comp (psi_cont M)).mul hFc).intervalIntegrable (μ := MeasureTheory.volume) 0 (2*Real.pi))
    refine Eq.trans this.symm ?_
    congr 1; funext θ; simp
  rw [h4] at h3
  rw [h3]
  have : (2*Real.pi:ℂ) = ((2*Real.pi:ℝ):ℂ) := by push_cast; ring
  rw [this, Complex.re_ofReal_mul]
  simp

lemma binom_tel (M L : ℕ) : 2 * ∑ n ∈ Finset.range L, ((n+1:ℕ):ℝ) * ((2*M).choose (M+(n+1)) : ℝ) = (M+1) * (2*M).choose (M+1) - (M+L+1) * (2*M).choose (M+L+1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    rcases Nat.lt_or_ge (2*M) (M+(L+1)) with h | h
    · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (show 2*M < M+(L+1)+1 by omega), Nat.choose_eq_zero_of_lt (show 2*M < M+L+1 by omega)]; simp
    · have := Nat.choose_succ_right_eq (2*M) (M+(L+1))
      have h2 := congrArg (Nat.cast (R := ℝ)) this
      push_cast [Nat.cast_sub h] at h2
      rw [show M+L+1 = M+(L+1) by ring]
      push_cast
      linear_combination h2

lemma choose_mid (M : ℕ) : ((M:ℝ)+1) * (2*M).choose (M+1) = M * (2*M).choose M := by
  have := Nat.choose_succ_right_eq (2*M) M
  have h2 := congrArg (Nat.cast (R := ℝ)) this
  rw [show 2*M - M = M by omega] at h2
  push_cast at h2; linarith

lemma psi_bd (M : ℕ) (hM : 0 < M) (θ : ℝ) : 1/2 ≤ psi M θ ∧ psi M θ ≤ 3/2 := by
  have hM' : (0:ℝ) < M := by positivity
  have hC : (0:ℝ) < (2*M).choose M := by exact_mod_cast Nat.choose_pos (by omega)
  have : |∑ n ∈ Finset.range M, pc M (n+1) * (2 * Real.cos ((n+1 : ℕ) * θ))| ≤ 1/2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ n ∈ Finset.range M, |pc M (n+1) * (2 * Real.cos ((n+1 : ℕ) * θ))| ≤ (1/(M*(2*M).choose M)) * (((n+1:ℕ):ℝ) * ((2*M).choose (M+(n+1)) : ℝ)) := by
      intro n _
      unfold pc
      have := Real.abs_cos_le_one ((n+1 : ℕ) * θ)
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num), abs_of_nonneg (show (0:ℝ) ≤ 1/(2*M) by positivity), abs_of_nonneg (show (0:ℝ) ≤ ((n+1:ℕ):ℝ) by positivity), abs_of_nonneg (show (0:ℝ) ≤ ((2*M).choose (M+(n+1)) : ℝ) / (2*M).choose M by positivity)]
      calc _ ≤ 1 / (2 * (M:ℝ)) * (((n + 1 : ℕ):ℝ) * (((2 * M).choose (M + (n + 1)):ℝ) / ((2 * M).choose M))) * (2 * 1) := by gcongr
        _ = _ := by field_simp
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    have t := binom_tel M M
    rw [Nat.choose_eq_zero_of_lt (show 2*M < M+M+1 by omega), choose_mid] at t
    have : ∑ n ∈ Finset.range M, ((n+1:ℕ):ℝ) * ((2*M).choose (M+(n+1)) : ℝ) = M * (2*M).choose M / 2 := by
      push_cast at t ⊢; linarith
    rw [this]; apply le_of_eq; field_simp
  have := abs_le.1 this
  unfold psi; constructor <;> linarith

lemma pc_one (M : ℕ) (hM : 0 < M) : pc M 1 = 1/(2*(M+1)) := by
  have hM' : (0:ℝ) < M := by positivity
  have hC : (0:ℝ) < (2*M).choose M := by exact_mod_cast Nat.choose_pos (by omega)
  have : ((2*M).choose (M+1) : ℝ) = M * (2*M).choose M / (M+1) := by
    rw [eq_div_iff (by positivity)]; linarith [choose_mid M]
  unfold pc; rw [this]; field_simp; norm_num

lemma disc_pos (M : ℕ) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    0 ≤ (((2*M).choose M : ℂ) + 2 * ∑ n ∈ Finset.range M, ((2*M).choose (M+(n+1)) : ℂ) * w^(n+1)).re := by
  set H : ℂ → ℂ := fun w => ((2*M).choose M : ℂ) + 2 * ∑ n ∈ Finset.range M, ((2*M).choose (M+(n+1)) : ℂ) * w^(n+1) with hH
  have circ : ∀ w : ℂ, ‖w‖ = 1 → 0 ≤ (H w).re := by
    intro w hw
    have hwc : w * (starRingEnd ℂ) w = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]; simp
    have e1 : ((1+w)^(2*M) * ((starRingEnd ℂ) w)^M) = (((Complex.normSq (1+w))^M : ℝ) : ℂ) := by
      rw [pow_mul, ← mul_pow, Complex.ofReal_pow, ← Complex.mul_conj]
      congr 1
      rw [map_add, map_one]; linear_combination (1+w) * hwc
    have e2 : ((1+w)^(2*M) * ((starRingEnd ℂ) w)^M).re = (H w).re := by
      rw [add_comm 1 w, add_pow, show 2*M+1 = M + (M+1) by ring, Finset.sum_range_add, Finset.sum_range_succ' (n := M), add_mul, add_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_range_reflect]
      have hp : ∀ a : ℕ, w^a * ((starRingEnd ℂ) w)^a = 1 := fun a => by rw [← mul_pow, hwc, one_pow]
      have t1 : ∀ n ∈ Finset.range M, w^(M-1-n) * 1^(2*M-(M-1-n)) * ((2*M).choose (M-1-n) : ℂ) * ((starRingEnd ℂ) w)^M = ((2*M).choose (M+(n+1)) : ℂ) * ((starRingEnd ℂ) w)^(n+1) := by
        intro n hn
        have hn := Finset.mem_range.1 hn
        have : (2*M).choose (M-1-n) = (2*M).choose (M+(n+1)) := by
          exact Nat.choose_symm_of_eq_add (by omega)
        rw [this]
        have h3 : ((starRingEnd ℂ) w)^M = ((starRingEnd ℂ) w)^(M-1-n) * ((starRingEnd ℂ) w)^(n+1) := by rw [← pow_add]; congr 1; omega
        rw [h3, one_pow]
        linear_combination ((2*M).choose (M+(n+1)) : ℂ) * ((starRingEnd ℂ) w)^(n+1) * hp (M-1-n)
      have t2 : ∀ n ∈ Finset.range M, w^(M+(n+1)) * 1^(2*M-(M+(n+1))) * ((2*M).choose (M+(n+1)) : ℂ) * ((starRingEnd ℂ) w)^M = ((2*M).choose (M+(n+1)) : ℂ) * w^(n+1) := by
        intro n hn
        rw [one_pow, pow_add]
        linear_combination ((2*M).choose (M+(n+1)) : ℂ) * w^(n+1) * hp M
      have t3 : w^(M+0) * 1^(2*M-(M+0)) * ((2*M).choose (M+0) : ℂ) * ((starRingEnd ℂ) w)^M = ((2*M).choose M : ℂ) := by
        rw [one_pow, add_zero]
        linear_combination ((2*M).choose M : ℂ) * hp M
      have t1' := Finset.sum_congr rfl t1
      have t2' := Finset.sum_congr rfl t2
      have goal2 : ((∑ n ∈ Finset.range M, ((2*M).choose (M+(n+1)) : ℂ) * ((starRingEnd ℂ) w)^(n+1)) + ((∑ n ∈ Finset.range M, ((2*M).choose (M+(n+1)) : ℂ) * w^(n+1)) + ((2*M).choose M : ℂ))).re = (H w).re := by
        have c1 : (∑ n ∈ Finset.range M, ((2*M).choose (M+(n+1)) : ℂ) * ((starRingEnd ℂ) w)^(n+1)) = (starRingEnd ℂ) (∑ n ∈ Finset.range M, ((2*M).choose (M+(n+1)) : ℂ) * w^(n+1)) := by
          rw [map_sum]; exact Finset.sum_congr rfl fun n _ => by simp
        rw [c1, hH]
        simp only [Complex.add_re, Complex.conj_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]; ring
      rw [← goal2, ← t1', ← t2', ← t3]
    rw [← e2, e1, Complex.ofReal_re]
    exact pow_nonneg (Complex.normSq_nonneg _) _
  have hd : Differentiable ℂ fun w => Complex.exp (-(H w)) := by
    simp only [hH]; fun_prop
  have := Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun w => Complex.exp (-(H w))) (U := Metric.ball (0:ℂ) 1) (C := 1) Metric.isBounded_ball hd.diffContOnCl (by
    intro z hz
    rw [frontier_ball (0:ℂ) one_ne_zero, mem_sphere_zero_iff_norm] at hz
    rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.neg_re]
    linarith [circ z hz]) (z := w) (by rw [closure_ball (0:ℂ) one_ne_zero]; simpa using hw)
  rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.neg_re] at this
  linarith


lemma psi_total (M : ℕ) : ∫ θ in (0:ℝ)..(2*Real.pi), psi M θ = 2*Real.pi := by
  have := psi_int M (fun m => if m = 0 then 1 else 0) (summable_of_ne_finset_zero (s := {0}) (fun m hm => by simp at hm; simp [hm]))
  have e : ∀ θ, (∑' m : ℕ, (if m = 0 then (1:ℂ) else 0) * uu θ ^ m) = 1 := fun θ => by
    rw [tsum_eq_single 0 (fun m hm => by simp [hm])]; simp
  simp_rw [e] at this
  simpa using this

lemma root_lt (M : ℕ) (hM : 0 < M) (v : ℂ) (hv : ‖v‖ < 1) :
    -(2*Real.pi/(4*M)) ≤ ∫ θ in (0:ℝ)..(2*Real.pi), psi M θ * Real.log ‖1 - uu θ * v‖ := by
  have hM' : (0:ℝ) < M := by positivity
  have hC : (0:ℝ) < (2*M).choose M := by exact_mod_cast Nat.choose_pos (by omega)
  have hs : Summable fun m : ℕ => ‖-(v^m / m)‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) (summable_geometric_of_lt_one (norm_nonneg v) hv)
    rw [norm_neg, norm_div, norm_pow, Complex.norm_natCast]
    rcases Nat.eq_zero_or_pos m with rfl | h
    · simp
    · exact div_le_self (by positivity) (by exact_mod_cast h)
  have h := psi_int M _ hs
  have e : ∀ θ, (∑' m : ℕ, -(v^m / m) * uu θ ^ m).re = Real.log ‖1 - uu θ * v‖ := by
    intro θ
    rw [← Complex.log_re]
    congr 1
    have := (Complex.hasSum_taylorSeries_neg_log (z := uu θ * v) (by rw [norm_mul, uu_norm, one_mul]; exact hv)).neg
    rw [neg_neg] at this
    rw [← this.tsum_eq]
    exact tsum_congr fun m => by rw [mul_pow]; ring
  simp_rw [e] at h
  rw [h]
  have d := disc_pos M (-v) (by rw [norm_neg]; exact hv.le)
  have d2 : 0 ≤ ((2*M).choose M : ℝ) + 2 * ∑ n ∈ Finset.range M, ((2*M).choose (M+(n+1)) : ℝ) * ((-v)^(n+1)).re := by
    convert d using 1
    rw [Complex.add_re, Complex.natCast_re, show (2:ℂ) = ((2:ℝ):ℂ) by norm_num, Complex.re_ofReal_mul, Complex.re_sum]
    congr 2
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]
  have e3 : ∑ n ∈ Finset.range M, pc M (n+1) * (-(v^(n+1) / ((n+1:ℕ):ℂ))).re = (1/(2*M*(2*M).choose M)) * ∑ n ∈ Finset.range M, ((2*M).choose (M+(n+1)) : ℝ) * ((-v)^(n+1)).re := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have h1 : (v^(n+1) / ((n+1:ℕ):ℂ)).re = (v^(n+1)).re / ((n+1:ℕ):ℝ) := by
      rw [← Complex.ofReal_natCast, Complex.div_ofReal_re]
    have h2 : ((-v)^(n+1)).re = (-1)^(n+1) * (v^(n+1)).re := by
      rw [neg_pow, show ((-1:ℂ))^(n+1) = (((-1:ℝ)^(n+1) : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
    rw [Complex.neg_re, h1, h2]
    unfold pc
    have : ((n+1:ℕ):ℝ) ≠ 0 := by positivity
    rw [pow_succ (-1:ℝ) (n+1)]
    field_simp
  rw [e3]
  have : -(1/(4*(M:ℝ))) ≤ (1/(2*M*(2*M).choose M)) * ∑ n ∈ Finset.range M, ((2*M).choose (M+(n+1)) : ℝ) * ((-v)^(n+1)).re := by
    have : -(((2*M).choose M : ℝ)/2) ≤ ∑ n ∈ Finset.range M, ((2*M).choose (M+(n+1)) : ℝ) * ((-v)^(n+1)).re := by linarith
    calc -(1/(4*(M:ℝ))) = (1/(2*M*(2*M).choose M)) * -(((2*M).choose M : ℝ)/2) := by field_simp; norm_num
      _ ≤ _ := by gcongr
  have := mul_le_mul_of_nonneg_left this (show 0 ≤ 2*Real.pi by positivity)
  simp only [pow_zero, Nat.cast_zero, div_zero, neg_zero, Complex.zero_re, zero_add]
  calc _ = 2*Real.pi * -(1/(4*(M:ℝ))) := by ring
    _ ≤ _ := this

lemma root_ne (v : ℂ) (hv : ‖v‖ ≠ 1) (θ : ℝ) : 1 - uu θ * v ≠ 0 := by
  intro h
  apply hv
  have : uu θ * v = 1 := (sub_eq_zero.1 h).symm
  have := congrArg norm this
  rwa [norm_mul, uu_norm, one_mul, norm_one] at this

lemma root_cont (v : ℂ) (hv : ‖v‖ ≠ 1) : Continuous fun θ => Real.log ‖1 - uu θ * v‖ :=
  (continuous_const.sub (uu_cont.mul continuous_const)).norm.log fun θ => norm_ne_zero_iff.2 (root_ne v hv θ)

lemma root_all (M : ℕ) (hM : 0 < M) (v : ℂ) (hv : ‖v‖ ≠ 1) :
    -(2*Real.pi/(4*M)) ≤ ∫ θ in (0:ℝ)..(2*Real.pi), psi M θ * Real.log ‖1 - uu θ * v‖ := by
  rcases lt_or_gt_of_ne hv with h | h
  · exact root_lt M hM v h
  · have hv0 : v ≠ 0 := by rintro rfl; simp at h; linarith
    set w := (starRingEnd ℂ) v⁻¹ with hw
    have hwn : ‖w‖ < 1 := by rw [hw, RCLike.norm_conj, norm_inv]; exact inv_lt_one_of_one_lt₀ h
    have e : ∀ θ, Real.log ‖1 - uu θ * v‖ = Real.log ‖v‖ + Real.log ‖1 - uu θ * w‖ := by
      intro θ
      rw [← Real.log_mul (norm_ne_zero_iff.2 hv0) (norm_ne_zero_iff.2 (root_ne w hwn.ne θ))]
      congr 1
      have c : (starRingEnd ℂ) (uu θ) = (uu θ)⁻¹ := by
        rw [Complex.inv_def, Complex.normSq_eq_norm_sq, uu_norm]; simp
      have : 1 - uu θ * v = -(uu θ * v) * (starRingEnd ℂ) (1 - uu θ * w) := by
        rw [map_sub, map_mul, map_one, hw, Complex.conj_conj, c]
        have := uu_ne θ
        field_simp; ring
      rw [this, norm_mul, norm_neg, norm_mul, uu_norm, one_mul, RCLike.norm_conj]
    simp_rw [e, mul_add]
    have a1 : Continuous fun θ => psi M θ * Real.log ‖v‖ := (psi_cont M).mul continuous_const
    have a2 : Continuous fun θ => psi M θ * Real.log ‖1 - uu θ * w‖ := (psi_cont M).mul (root_cont w hwn.ne)
    rw [intervalIntegral.integral_add (a1.intervalIntegrable _ _) (a2.intervalIntegrable _ _), intervalIntegral.integral_mul_const, psi_total]
    have := root_lt M hM w hwn
    have : 0 ≤ 2*Real.pi * Real.log ‖v‖ := mul_nonneg (by positivity) (Real.log_nonneg h.le)
    linarith

lemma roots_sum (M : ℕ) (hM : 0 < M) (l : ℝ) (vs : Multiset ℂ) (hv : ∀ v ∈ vs, ‖v‖ ≠ 1) :
    (∀ θ, (vs.map fun v => 1 - uu θ * v).prod ≠ 0) ∧
    (Continuous fun θ => Real.log ‖Complex.exp (l * uu θ) * (vs.map fun v => 1 - uu θ * v).prod‖) ∧
    2*Real.pi * (l/(2*(M+1)) - vs.card/(4*M)) ≤ ∫ θ in (0:ℝ)..(2*Real.pi), psi M θ * Real.log ‖Complex.exp (l * uu θ) * (vs.map fun v => 1 - uu θ * v).prod‖ := by
  induction vs using Multiset.induction_on with
  | empty =>
    refine ⟨by simp, ?_, ?_⟩
    · simp only [Multiset.map_zero, Multiset.prod_zero, mul_one, Complex.norm_exp, Real.log_exp]
      exact Complex.continuous_re.comp (continuous_const.mul uu_cont)
    · simp only [Multiset.map_zero, Multiset.prod_zero, mul_one, Complex.norm_exp, Real.log_exp]
      have := psi_int M (fun m => if m = 1 then (l:ℂ) else 0) (summable_of_ne_finset_zero (s := {1}) (fun m hm => by simp at hm; simp [hm]))
      have e : ∀ θ, (∑' m : ℕ, (if m = 1 then (l:ℂ) else 0) * uu θ ^ m) = l * uu θ := fun θ => by
        rw [tsum_eq_single 1 (fun m hm => by simp [hm])]; simp
      simp_rw [e] at this
      rw [this]
      obtain ⟨M', rfl⟩ : ∃ M', M = M'+1 := ⟨M-1, by omega⟩
      rw [Finset.sum_range_succ', Finset.sum_eq_zero (fun n _ => by simp), pc_one _ hM]
      simp
      apply le_of_eq; field_simp
  | cons v vs ih =>
    obtain ⟨i1, i2, i3⟩ := ih fun w hw => hv w (Multiset.mem_cons_of_mem hw)
    have hv1 := hv v (Multiset.mem_cons_self v vs)
    have e : ∀ θ, Real.log ‖Complex.exp (l * uu θ) * ((v ::ₘ vs).map fun v => 1 - uu θ * v).prod‖ = Real.log ‖1 - uu θ * v‖ + Real.log ‖Complex.exp (l * uu θ) * (vs.map fun v => 1 - uu θ * v).prod‖ := by
      intro θ
      rw [Multiset.map_cons, Multiset.prod_cons, ← Real.log_mul (norm_ne_zero_iff.2 (root_ne v hv1 θ)) (norm_ne_zero_iff.2 (mul_ne_zero (Complex.exp_ne_zero _) (i1 θ))), ← norm_mul]
      congr 2; ring
    refine ⟨fun θ => ?_, ?_, ?_⟩
    · rw [Multiset.map_cons, Multiset.prod_cons]; exact mul_ne_zero (root_ne v hv1 θ) (i1 θ)
    · simp_rw [e]; exact (root_cont v hv1).add i2
    · simp_rw [e, mul_add (psi M _)]
      have a1 : Continuous fun θ => psi M θ * Real.log ‖1 - uu θ * v‖ := (psi_cont M).mul (root_cont v hv1)
      have a2 : Continuous fun θ => psi M θ * Real.log ‖Complex.exp (l * uu θ) * (vs.map fun v => 1 - uu θ * v).prod‖ := (psi_cont M).mul i2
      rw [intervalIntegral.integral_add (a1.intervalIntegrable _ _) (a2.intervalIntegrable _ _)]
      have := root_all M hM v hv1
      rw [Multiset.card_cons]; push_cast
      calc _ = -(2*Real.pi/(4*M)) + 2*Real.pi * (l/(2*(M+1)) - vs.card/(4*M)) := by ring
        _ ≤ _ := add_le_add this i3

lemma circ_main (M : ℕ) (hM : 0 < M) (l : ℝ) (vs : Multiset ℂ) (hv : ∀ v ∈ vs, ‖v‖ ≠ 1) (J : ℝ)
    (hJ : ∫ θ in (0:ℝ)..(2*Real.pi), ‖Complex.exp (l * uu θ) * (vs.map fun v => 1 - uu θ * v).prod‖^2 = 2*Real.pi*J) (hJ0 : 0 < J) :
    l/(M+1) - vs.card/(2*M) ≤ Real.log (3/2*J) := by
  obtain ⟨i1, i2, i3⟩ := roots_sum M hM l vs hv
  set Φ : ℝ → ℂ := fun θ => Complex.exp (l * uu θ) * (vs.map fun v => 1 - uu θ * v).prod with hΦ
  have hne : ∀ θ, Φ θ ≠ 0 := fun θ => mul_ne_zero (Complex.exp_ne_zero _) (i1 θ)
  have hc2 : Continuous fun θ => ‖Φ θ‖^2 := by
    have : (fun θ => ‖Φ θ‖^2) = fun θ => Real.exp (2 * Real.log ‖Φ θ‖) := by
      funext θ
      rw [two_mul, Real.exp_add, Real.exp_log (norm_pos_iff.2 (hne θ)), sq]
    rw [this]; exact Real.continuous_exp.comp (continuous_const.mul i2)
  set c := 3/2*J with hc
  have hc0 : 0 < c := by positivity
  have pt : ∀ θ, psi M θ * Real.log ‖Φ θ‖ ≤ (1/2) * ((3/2)/c * ‖Φ θ‖^2 + (Real.log c - 1) * psi M θ) := by
    intro θ
    obtain ⟨p1, p2⟩ := psi_bd M hM θ
    have hx : 0 < ‖Φ θ‖^2 := by have := norm_pos_iff.2 (hne θ); positivity
    have h1 := Real.log_le_sub_one_of_pos (show 0 < ‖Φ θ‖^2/c by positivity)
    rw [Real.log_div hx.ne' hc0.ne', Real.log_pow] at h1
    push_cast at h1
    have h2 : 2 * Real.log ‖Φ θ‖ ≤ ‖Φ θ‖^2/c + (Real.log c - 1) := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ psi M θ by linarith)
    have h4 : psi M θ * (‖Φ θ‖^2/c) ≤ 3/2 * (‖Φ θ‖^2/c) := mul_le_mul_of_nonneg_right p2 (by positivity)
    have h5 : (3/2)/c * ‖Φ θ‖^2 = 3/2 * (‖Φ θ‖^2/c) := by ring
    rw [h5]; nlinarith
  have a1 : Continuous fun θ => psi M θ * Real.log ‖Φ θ‖ := (psi_cont M).mul i2
  have a2 : Continuous fun θ => (3/2)/c * ‖Φ θ‖^2 := continuous_const.mul hc2
  have a3 : Continuous fun θ => (Real.log c - 1) * psi M θ := continuous_const.mul (psi_cont M)
  have a4 : Continuous fun θ => (1/2) * ((3/2)/c * ‖Φ θ‖^2 + (Real.log c - 1) * psi M θ) := continuous_const.mul (a2.add a3)
  have mono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (a := 0) (b := 2*Real.pi) (by positivity) (a1.intervalIntegrable _ _)
    (a4.intervalIntegrable _ _) (fun θ _ => pt θ)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (a2.intervalIntegrable _ _) (a3.intervalIntegrable _ _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, psi_total, hJ] at mono
  have e1 : (1/2) * ((3/2)/c * (2*Real.pi*J) + (Real.log c - 1) * (2*Real.pi)) = 2*Real.pi * (Real.log c / 2) := by
    rw [hc]; field_simp; ring
  rw [e1] at mono
  have := le_of_mul_le_mul_left (i3.trans mono) (by positivity)
  calc l/(M+1) - vs.card/(2*M) = 2 * (l/(2*(M+1)) - vs.card/(4*M)) := by field_simp; ring
    _ ≤ _ := by linarith

lemma hasSum_descC (a : ℂ) (j : ℕ) : HasSum (fun n : ℕ => a^n / n.factorial * (n.descFactorial j : ℂ)) (a^j * Complex.exp a) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) a).mul_left (a^j)
  rw [← Complex.exp_eq_exp_ℂ] at h
  rw [← hasSum_nat_add_iff' j]
  have h0 : ∑ i ∈ Finset.range j, a^i / i.factorial * (i.descFactorial j : ℂ) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [Nat.descFactorial_of_lt (Finset.mem_range.1 hi)]; simp
  rw [h0, sub_zero]
  refine (hsc fun n => ?_).mpr h
  have := Nat.factorial_mul_descFactorial (show j ≤ n+j by omega)
  rw [Nat.add_sub_cancel] at this
  rw [← this]; push_cast
  have h1 : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h2 : ((n+j).descFactorial j:ℂ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.2 (by omega)).ne'
  field_simp; ring

lemma root_fact (Q : Polynomial ℂ) (h0 : Q.eval 0 = 1) (z : ℂ) : Q.eval z = (Q.roots.map fun ρ => 1 - z * ρ⁻¹).prod := by
  have hQ : Q ≠ 0 := by rintro rfl; simp at h0
  have hs := IsAlgClosed.splits Q
  have e : ∀ z, Q.eval z = Q.leadingCoeff * (Q.roots.map fun ρ => z - ρ).prod := by
    intro z
    conv_lhs => rw [hs.eq_prod_roots]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map]
    simp
  have e0 := e 0
  rw [h0] at e0
  have e2 : (Q.roots.map fun ρ => z - ρ).prod = (Q.roots.map fun ρ => (0:ℂ) - ρ).prod * (Q.roots.map fun ρ => 1 - z * ρ⁻¹).prod := by
    rw [← Multiset.prod_map_mul]
    congr 1
    refine Multiset.map_congr rfl fun ρ hρ => ?_
    have : ρ ≠ 0 := by
      rintro rfl
      have := (Polynomial.mem_roots hQ).1 hρ
      rw [Polynomial.IsRoot, h0] at this; exact one_ne_zero this
    field_simp; ring
  rw [e z, e2, ← mul_assoc, ← e0, one_mul]

lemma growth (d : ℕ) (P : Polynomial ℝ) (hP : P.natDegree ≤ d) (h0 : P.eval 0 = 1) : ∃ Z : Finset ℝ, ∀ l : ℝ, 0 < l → l ∉ Z → ∀ M : ℕ, 0 < M →
    (Summable fun m : ℕ => (l^m / m.factorial * P.eval (m:ℝ))^2) ∧
    l/(M+1) - d/(2*M) ≤ Real.log (3/2 * ∑' m : ℕ, (l^m / m.factorial * P.eval (m:ℝ))^2) := by
  obtain ⟨c, hc⟩ := desc_expand d P hP
  let Q : Polynomial ℂ := ∑ j ∈ Finset.range (d+1), Polynomial.C ((c j : ℝ) : ℂ) * Polynomial.X^j
  have hQe : ∀ z, Q.eval z = ∑ j ∈ Finset.range (d+1), (c j : ℂ) * z^j := by
    intro z; simp [Q, Polynomial.eval_finset_sum]
  have hQ0 : Q.eval 0 = 1 := by
    have := hc 0
    rw [Finset.sum_range_succ'] at this
    simp [h0] at this
    rw [hQe, Finset.sum_range_succ']
    simp [← this]
  have hQd : Q.roots.card ≤ d := by
    refine (Polynomial.card_roots' Q).trans ?_
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    have := Finset.mem_range.1 hj
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  refine ⟨Q.roots.toFinset.image norm, fun l hl hlZ M hM => ?_⟩
  set b : ℕ → ℝ := fun m => l^m / m.factorial * P.eval (m:ℝ) with hb
  have hbs : Summable fun m => ‖((b m : ℝ):ℂ)‖ := by
    simp_rw [Complex.norm_real]
    exact (summable_poly l P).norm
  have hser : ∀ θ, ∑' m, ((b m : ℝ):ℂ) * uu θ ^ m = Complex.exp (l * uu θ) * ((Q.roots.map fun ρ => (l:ℂ) * ρ⁻¹).map fun v => 1 - uu θ * v).prod := by
    intro θ
    have h1 := hasSum_sum (s := Finset.range (d+1)) (fun j _ => (hasSum_descC (l * uu θ) j).mul_left (c j : ℂ))
    have h2 : (Multiset.map (fun v => 1 - uu θ * v) (Q.roots.map fun ρ => (l:ℂ) * ρ⁻¹)).prod = Q.eval (l * uu θ) := by
      rw [root_fact Q hQ0, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun ρ _ => ?_
      simp only [Function.comp]; ring
    rw [h2, hQe, Finset.mul_sum]
    refine HasSum.tsum_eq ?_
    have e : ∑ j ∈ Finset.range (d+1), Complex.exp (l * uu θ) * ((c j : ℂ) * (l * uu θ)^j) = ∑ j ∈ Finset.range (d+1), (c j : ℂ) * ((l * uu θ)^j * Complex.exp (l * uu θ)) :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [e]
    refine (hsc fun m => ?_).mpr h1
    simp only [hb]; rw [hc m]; push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by rw [mul_pow]; ring
  have par := parseval _ hbs
  simp_rw [hser, Complex.norm_real, Real.norm_eq_abs, sq_abs] at par
  have hsum : Summable fun m => (b m)^2 := by
    refine (par.summable.mul_left (1/(2*Real.pi))).congr fun m => ?_
    have := Real.pi_pos
    field_simp
  refine ⟨hsum, ?_⟩
  have hJ0 : 0 < ∑' m, (b m)^2 := by
    refine lt_of_lt_of_le one_pos ?_
    have := hsum.le_tsum 0 (fun _ _ => sq_nonneg _)
    simpa [hb, h0] using this
  have := circ_main M hM l (Q.roots.map fun ρ => (l:ℂ) * ρ⁻¹) (by
    intro v hv
    obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.1 hv
    intro h
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl] at h
    apply hlZ
    rw [Finset.mem_image]
    refine ⟨ρ, Multiset.mem_toFinset.2 hρ, ?_⟩
    have : ‖ρ‖ ≠ 0 := by intro h2; rw [h2] at h; simp at h
    field_simp at h; exact h.symm) (∑' m, (b m)^2) (by
      rw [← par.tsum_eq, tsum_mul_left]) hJ0
  refine le_trans ?_ this
  rw [Multiset.card_map]
  have : (Q.roots.card : ℝ) ≤ d := by exact_mod_cast hQd
  gcongr


noncomputable def fphi (s t : ℕ) : ℝ := if s = t then 1 else |(s:ℝ) - t|

lemma fphi_pos (s t : ℕ) : 0 < fphi s t := by
  unfold fphi; split_ifs with h
  · exact one_pos
  · exact abs_pos.2 (sub_ne_zero.2 (by exact_mod_cast h))

noncomputable def fW (w : ℕ → ℝ) (S : Finset ℕ) : ℝ := (∏ s ∈ S, w s)^2 * ∏ s ∈ S, ∏ t ∈ S, fphi s t

lemma fW_pos (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (S : Finset ℕ) : 0 < fW w S :=
  mul_pos (pow_pos (Finset.prod_pos fun s _ => hw s) 2) (Finset.prod_pos fun s _ => Finset.prod_pos fun t _ => fphi_pos s t)

lemma fW_insert (w : ℕ → ℝ) (T : Finset ℕ) (m : ℕ) (hm : m ∉ T) : fW w (insert m T) = fW w T * (w m * ∏ t ∈ T, |(m:ℝ) - t|)^2 := by
  unfold fW
  have e1 : ∏ t ∈ T, fphi m t = ∏ t ∈ T, |(m:ℝ) - t| := Finset.prod_congr rfl fun t ht => by
    unfold fphi; rw [if_neg (by rintro rfl; exact hm ht)]
  have e2 : ∏ t ∈ T, fphi t m = ∏ t ∈ T, |(m:ℝ) - t| := Finset.prod_congr rfl fun t ht => by
    unfold fphi; rw [if_neg (by rintro rfl; exact hm ht), abs_sub_comm]
  have e3 : fphi m m = 1 := by simp [fphi]
  rw [Finset.prod_insert hm, Finset.prod_insert hm, Finset.prod_insert hm, Finset.prod_congr rfl (fun s _ => Finset.prod_insert (f := fphi s) hm), Finset.prod_mul_distrib, e1, e2, e3]
  ring

lemma fek (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (N K : ℕ) (hN : K ≤ N) : ∃ S : Finset ℕ, S.card = K ∧ (∀ s ∈ S, s ≤ N) ∧
    ∀ s ∈ S, ∀ m, m ∉ S → m ≤ N → w m * ∏ t ∈ S.erase s, |(m:ℝ) - t| ≤ w s * ∏ t ∈ S.erase s, |(s:ℝ) - t| := by
  have hne : ((Finset.range (N+1)).powersetCard K).Nonempty := by
    rw [Finset.powersetCard_nonempty]; simp; omega
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image _ (fW w) hne
  rw [Finset.mem_powersetCard] at hS
  refine ⟨S, hS.2, fun s hs => by have := Finset.mem_range.1 (hS.1 hs); omega, fun s hs m hm hmN => ?_⟩
  have hm' : m ∉ S.erase s := fun h => hm (Finset.mem_of_mem_erase h)
  have hs' : s ∉ S.erase s := Finset.notMem_erase s S
  have h1 := hmax (insert m (S.erase s)) (by
    rw [Finset.mem_powersetCard]
    constructor
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact Finset.mem_range.2 (by omega)
      · exact hS.1 (Finset.mem_of_mem_erase hx)
    · rw [Finset.card_insert_of_notMem hm', Finset.card_erase_of_mem hs]
      have : 0 < S.card := Finset.card_pos.2 ⟨s, hs⟩
      omega)
  conv_rhs at h1 => rw [← Finset.insert_erase hs]
  rw [fW_insert w _ m hm', fW_insert w _ s hs'] at h1
  have h2 := le_of_mul_le_mul_left h1 (fW_pos w hw _)
  exact le_of_sq_le_sq h2 (mul_nonneg (hw s).le (Finset.prod_nonneg fun _ _ => abs_nonneg _))

lemma arith_pick (K : ℕ) (hK : 2 ≤ K) (lam : ℝ) (hlam : lam = K/2 + 200 * Real.sqrt (K * Real.log K)) :
    2 ≤ lam ∧ ∃ M : ℕ, 0 < M ∧ ∀ l : ℝ, lam - 1 ≤ l → Real.log (3/2 * (1 + 2 * (20*K)^2 * lam)) < l/(M+1) - K/(2*M) := by
  have hK' : (2:ℝ) ≤ K := by exact_mod_cast hK
  set L := Real.log K with hL
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hK'
  have hl2 := Real.log_two_gt_d9
  have hLK : L ≤ K := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  set x := Real.sqrt (K * L) with hx
  have hxx : x^2 = K * L := Real.sq_sqrt (by positivity)
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hx1 : 1 ≤ x := by
    by_contra h; push_neg at h
    nlinarith
  have hxL : L ≤ x := by
    by_contra h; push_neg at h
    nlinarith
  have hxK : x ≤ K := by
    by_contra h; push_neg at h
    nlinarith
  refine ⟨by rw [hlam]; linarith, ?_⟩
  set D := lam - 1 - K/2 with hD
  have hD1 : 199 * x ≤ D := by rw [hD, hlam]; linarith
  have hD0 : 0 < D := by linarith
  have hKD : 0 < K/D := by positivity
  refine ⟨⌈K/D⌉₊, Nat.ceil_pos.2 hKD, fun l hl => ?_⟩
  set M := ⌈K/D⌉₊ with hM
  have m1 : K/D ≤ M := Nat.le_ceil _
  have m2 : (M:ℝ) < K/D + 1 := Nat.ceil_lt_add_one hKD.le
  have m0 : (0:ℝ) < M := lt_of_lt_of_le hKD m1
  have m3 : (K:ℝ) ≤ M * D := by rwa [div_le_iff₀ hD0] at m1
  have m4 : M * D < K + D := by
    have := mul_lt_mul_of_pos_right m2 hD0
    rwa [add_mul, div_mul_cancel₀ _ hD0.ne', one_mul] at this
  have s1 : D/(2*(M+1)) ≤ l/(M+1) - K/(2*M) := by
    rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    have : D + K/2 ≤ l := by rw [hD]; linarith
    have h1 : M * D ≤ l * (2*M) - (M+1) * K := by nlinarith
    have : D * ((M+1) * (2*M)) = (M*D) * (2*(M+1)) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have s2 : 199/6 * L ≤ D/(2*(M+1)) := by
    rw [le_div_iff₀ (by positivity)]
    have hL0 : 0 ≤ L := by linarith
    have : 199/6 * L * (2 * (M+1)) * D ≤ D * D := by
      have e : 199/6 * L * (2 * (M+1)) * D ≤ 199/3 * L * (K + 2*D) := by
        have h1 : 199/6 * L * (2 * (M+1)) * D = 199/3 * L * (M*D + D) := by ring
        rw [h1]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      rcases le_total D K with h | h
      · have : 199/3 * L * (K+2*D) ≤ 199 * (K*L) := by
          calc _ ≤ 199/3 * L * (3*K) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = _ := by ring
        have : 199 * (K*L) ≤ D*D := by
          rw [← hxx]
          calc _ ≤ (199*x)*(199*x) := by nlinarith [sq_nonneg x]
            _ ≤ D*D := mul_le_mul hD1 hD1 (by positivity) hD0.le
        linarith
      · have : 199/3 * L * (K+2*D) ≤ 199 * L * D := by
          calc _ ≤ 199/3 * L * (3*D) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = _ := by ring
        have : 199 * L * D ≤ D * D := mul_le_mul_of_nonneg_right (by linarith) hD0.le
        linarith
    exact le_of_mul_le_mul_right this hD0
  have s3 : Real.log (3/2 * (1 + 2 * (20*K)^2 * lam)) ≤ 19 * Real.log 2 + 3 * L := by
    have hl : lam ≤ 201 * K := by rw [hlam]; linarith
    have : 3/2 * (1 + 2 * (20*(K:ℝ))^2 * lam) ≤ 2^19 * K^3 := by
      have h1 : (K:ℝ)^2 * lam ≤ K^2 * (201*K) := by gcongr
      have h2 : (1:ℝ) ≤ K^3 := one_le_pow₀ (by linarith)
      nlinarith
    have pos : 0 < 3/2 * (1 + 2 * (20*(K:ℝ))^2 * lam) := by
      have : 0 ≤ lam := by rw [hlam]; positivity
      positivity
    refine (Real.log_le_log pos this).trans (le_of_eq ?_)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; norm_num
    exact hL.symm
  linarith

lemma interp (K : ℕ) (hK : 2 ≤ K) (lam : ℝ) (hlam : lam = K/2 + 200 * Real.sqrt (K * Real.log K)) :
    ∃ S : Finset ℕ, S.card = K ∧ 0 ∉ S ∧ ∀ s ∈ S, ∏ t ∈ S.erase s, ((t:ℝ) / |(s:ℝ) - t|) ≤ lam^s / (s.factorial * (20*K)) := by
  obtain ⟨hlam2, M, hM, hpick⟩ := arith_pick K hK lam hlam
  have hK' : (2:ℝ) ≤ K := by exact_mod_cast hK
  set A : ℝ := 20*K with hA
  have hA1 : 1 ≤ A := by rw [hA]; linarith
  let w : ℕ → ℝ := fun n => if n = 0 then 1 else lam^n / (n.factorial * A)
  have hw : ∀ n, 0 < w n := fun n => by
    simp only [w]; split_ifs
    · exact one_pos
    · positivity
  obtain ⟨N, hNK, hN⟩ : ∃ N, K ≤ N ∧ ∀ m : ℕ, N ≤ m → lam^m / m.factorial * (m:ℝ)^K ≤ 1 := by
    have h1 := (summable_poly lam (Polynomial.X^K)).tendsto_atTop_zero
    have h2 := h1.eventually (ge_mem_nhds one_pos)
    obtain ⟨N, hN⟩ := eventually_atTop.1 h2
    exact ⟨max N K, le_max_right _ _, fun m hm => by simpa using hN m ((le_max_left _ _).trans hm)⟩
  obtain ⟨S, hSc, hSN, hS⟩ := fek w hw N K hNK
  refine ⟨S, hSc, ?_⟩
  by_cases h0 : 0 ∈ S
  swap
  · refine ⟨h0, fun s hs => ?_⟩
    have := hS s hs 0 h0 (Nat.zero_le _)
    have hs0 : s ≠ 0 := by rintro rfl; exact h0 hs
    simp only [w, if_true, if_neg hs0, one_mul, Nat.cast_zero, zero_sub, abs_neg, Nat.abs_cast] at this
    rw [Finset.prod_div_distrib, div_le_iff₀]
    · exact this
    · refine Finset.prod_pos fun t ht => abs_pos.2 (sub_ne_zero.2 ?_)
      exact_mod_cast (Finset.ne_of_mem_erase ht).symm
  · exfalso
    set T := S.erase 0 with hT
    have hTc : T.card = K - 1 := by rw [hT, Finset.card_erase_of_mem h0, hSc]
    have hT1 : ∀ t ∈ T, 1 ≤ t := fun t ht => Nat.one_le_iff_ne_zero.2 (Finset.ne_of_mem_erase ht)
    let P : Polynomial ℝ := ∏ t ∈ T, (1 - Polynomial.C ((t:ℝ)⁻¹) * Polynomial.X)
    have hPe : ∀ y, P.eval y = ∏ t ∈ T, (1 - (t:ℝ)⁻¹ * y) := fun y => by simp [P, Polynomial.eval_prod]
    have hPd : P.natDegree ≤ K := by
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ 1 fun t _ => ?_).trans (by rw [hTc]; simp)
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    have hP0 : P.eval 0 = 1 := by rw [hPe]; simp
    have hbd : ∀ m : ℕ, 1 ≤ m → lam^m / m.factorial * |P.eval (m:ℝ)| ≤ A := by
      intro m hm
      have hab : |P.eval (m:ℝ)| = ∏ t ∈ T, (|(m:ℝ) - t| / t) := by
        rw [hPe, Finset.abs_prod]
        refine Finset.prod_congr rfl fun t ht => ?_
        have : (0:ℝ) < t := by exact_mod_cast hT1 t ht
        rw [show 1 - (t:ℝ)⁻¹ * m = -((m - t)/t) by field_simp; ring, abs_neg, abs_div, abs_of_pos this]
      by_cases hmS : m ∈ S
      · have : |P.eval (m:ℝ)| = 0 := by
          rw [hab]; exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨by omega, hmS⟩) (by simp)
        rw [this, mul_zero]; linarith
      rcases Nat.lt_or_ge N m with h | h
      · have : |P.eval (m:ℝ)| ≤ (m:ℝ)^K := by
          rw [hab]
          have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
          calc _ ≤ ∏ t ∈ T, (m:ℝ) := by
                refine Finset.prod_le_prod (fun t _ => by positivity) fun t ht => ?_
                have t1 : (1:ℝ) ≤ t := by exact_mod_cast hT1 t ht
                have t2 : (t:ℝ) ≤ m := by
                  exact_mod_cast (hSN t (Finset.mem_of_mem_erase ht)).trans h.le
                rw [abs_of_nonneg (by linarith), div_le_iff₀ (by linarith)]; nlinarith
            _ = (m:ℝ)^(K-1) := by rw [Finset.prod_const, hTc]
            _ ≤ _ := pow_le_pow_right₀ m1 (by omega)
        calc _ ≤ lam^m / m.factorial * (m:ℝ)^K := by gcongr
          _ ≤ 1 := hN m h.le
          _ ≤ A := hA1
      · have := hS 0 h0 m hmS h
        simp only [w, if_true, if_neg (show m ≠ 0 by omega), one_mul, Nat.cast_zero, zero_sub, abs_neg, Nat.abs_cast] at this
        rw [hab, Finset.prod_div_distrib]
        have pT : 0 < ∏ t ∈ T, (t:ℝ) := Finset.prod_pos fun t ht => by exact_mod_cast hT1 t ht
        rw [← mul_div_assoc, div_le_iff₀ pT]
        have hf : (0:ℝ) < m.factorial := by positivity
        have e : lam^m / m.factorial * ∏ t ∈ T, |(m:ℝ) - t| = A * (lam^m / (m.factorial * A) * ∏ t ∈ T, |(m:ℝ) - t|) := by
          field_simp
        rw [e]; exact mul_le_mul_of_nonneg_left this (by linarith)
    obtain ⟨Z, hZ⟩ := growth K P hPd hP0
    obtain ⟨l, ⟨hl1, hl2⟩, hlZ⟩ : ∃ l ∈ Set.Ioo (lam-1) (lam-1/2), l ∉ Z := by
      have : (Set.Ioo (lam-1) (lam-1/2) \ (Z : Set ℝ)).Infinite := (Set.Ioo_infinite (by linarith)).diff Z.finite_toSet
      obtain ⟨l, hl, hl'⟩ := this.nonempty
      exact ⟨l, hl, by simpa using hl'⟩
    have hl0 : 0 < l := by linarith
    obtain ⟨g1, g2⟩ := hZ l hl0 hlZ M hM
    have hr : l/lam < 1 := by rw [div_lt_one (by linarith)]; linarith
    have hr0 : 0 ≤ l/lam := by positivity
    have hgeo := (summable_geometric_of_lt_one hr0 hr).mul_left (A^2)
    have tail : ∑' m : ℕ, (l^m / m.factorial * P.eval (m:ℝ))^2 ≤ 1 + 2 * A^2 * lam := by
      have h1 : ∀ m : ℕ, (l^m / m.factorial * P.eval (m:ℝ))^2 ≤ (if m = 0 then 1 else 0) + A^2 * (l/lam)^m := by
        intro m
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp [hP0]; positivity
        · rw [if_neg (by omega), zero_add]
          have b := hbd m hm
          have e : (l^m / m.factorial * P.eval (m:ℝ))^2 = (lam^m / m.factorial * |P.eval (m:ℝ)|)^2 * ((l/lam)^m)^2 := by
            rw [mul_pow, mul_pow, sq_abs, div_pow l lam]
            have : lam ≠ 0 := by linarith
            field_simp
          rw [e]
          have r1 : (l/lam)^m ≤ 1 := pow_le_one₀ hr0 hr.le
          have r0 : 0 ≤ (l/lam)^m := by positivity
          have b2 : (lam^m / m.factorial * |P.eval (m:ℝ)|)^2 ≤ A^2 := pow_le_pow_left₀ (by positivity) b 2
          have r2 : ((l/lam)^m)^2 ≤ (l/lam)^m := by nlinarith
          exact mul_le_mul b2 r2 (by positivity) (by positivity)
      have hs2 : Summable fun m : ℕ => (if m = 0 then (1:ℝ) else 0) := summable_of_ne_finset_zero (s := {0}) (fun m hm => by simp at hm; simp [hm])
      refine (g1.tsum_le_tsum h1 (hs2.add hgeo)).trans ?_
      rw [hs2.tsum_add hgeo, tsum_ite_eq, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr]
      have : (1 - l/lam)⁻¹ ≤ 2*lam := by
        rw [inv_le_comm₀ (by linarith) (by linarith)]
        have : 1 - l/lam = (lam - l)/lam := by field_simp
        rw [this, mul_inv, inv_eq_one_div, inv_eq_one_div, div_mul_div_comm, div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      have := mul_le_mul_of_nonneg_left this (sq_nonneg A)
      linarith
    have pos : 0 < ∑' m : ℕ, (l^m / m.factorial * P.eval (m:ℝ))^2 := by
      refine lt_of_lt_of_le one_pos ?_
      have := g1.le_tsum 0 (fun _ _ => sq_nonneg _)
      simpa [hP0] using this
    have f1 := hpick l hl1.le
    have f2 : Real.log (3/2 * ∑' m : ℕ, (l^m / m.factorial * P.eval (m:ℝ))^2) ≤ Real.log (3/2 * (1 + 2 * A^2 * lam)) :=
      Real.log_le_log (by positivity) (by linarith)
    linarith


lemma sum_sup (R A : Finset ℕ) (hA : A ⊆ R) (G : ℕ → ℚ) : ∑ y ∈ R.powerset.filter (fun y => A ⊆ y), G y.card = ∑ m ∈ Finset.range (R.card - A.card + 1), ((R.card - A.card).choose m : ℚ) * G (A.card + m) := by
  rw [← Finset.card_sdiff_of_subset hA]
  have := Finset.sum_powerset_apply_card (fun m => G (A.card + m)) (x := R \ A)
  simp only [nsmul_eq_mul] at this
  rw [← this]
  symm
  refine Finset.sum_bij' (fun x _ => A ∪ x) (fun y _ => y \ A) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_powerset] at hx
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.union_subset hA (hx.trans Finset.sdiff_subset), Finset.subset_union_left⟩
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_powerset] at hy ⊢
    exact Finset.sdiff_subset_sdiff hy.1 le_rfl
  · intro x hx
    rw [Finset.mem_powerset] at hx
    ext z; have := @hx z
    simp only [Finset.mem_sdiff, Finset.mem_union] at this ⊢; tauto
  · intro y hy
    simp only [Finset.mem_filter] at hy
    exact Finset.union_sdiff_of_subset hy.2
  · intro x hx
    rw [Finset.mem_powerset] at hx
    rw [Finset.card_union_of_disjoint]
    exact (Finset.subset_sdiff.1 hx).2.symm

def ff (c : ℕ → ℚ) (r u : ℕ) : ℕ → Finset ℕ → ℚ
  | 0, _ => 1
  | (i+1), y => ff c r u i y + c (y ∩ Finset.Ico (i*u) (i*u+r*u)).card * ff c r u i (y \ Finset.Ico (i*u) (i*u+r*u))

def adm (r u i : ℕ) (y : Finset ℕ) : Prop := ∀ i' < i, (y ∩ Finset.Ico (i'*u) (i'*u+r*u)).Nonempty

lemma ff_local (c : ℕ → ℚ) (r u : ℕ) (hr : 1 ≤ r) (j : ℕ) : ∀ y y' : Finset ℕ, (∀ x < j*u+(r-1)*u, (x ∈ y ↔ x ∈ y')) → ff c r u j y = ff c r u j y' := by
  induction j with
  | zero => intros; rfl
  | succ j ih =>
    intro y y' h
    obtain ⟨r', rfl⟩ : ∃ r', r = r'+1 := ⟨r-1, by omega⟩
    have hb : (j+1)*u + (r'+1-1)*u = j*u+(r'+1)*u := by rw [Nat.add_sub_cancel]; ring
    rw [hb] at h
    have h1 : y ∩ Finset.Ico (j*u) (j*u+(r'+1)*u) = y' ∩ Finset.Ico (j*u) (j*u+(r'+1)*u) := by
      ext x; simp only [Finset.mem_inter, Finset.mem_Ico]
      constructor <;> rintro ⟨a, b⟩ <;> refine ⟨?_, b⟩
      · exact (h x b.2).1 a
      · exact (h x b.2).2 a
    have hlt : ∀ x, x < j*u+(r'+1-1)*u → x < j*u+(r'+1)*u := fun x hx => lt_of_lt_of_le hx (by rw [Nat.add_sub_cancel]; gcongr; omega)
    simp only [ff]
    rw [h1, ih y y' (fun x hx => h x (hlt x hx)), ih (y \ Finset.Ico (j*u) (j*u+(r'+1)*u)) (y' \ Finset.Ico (j*u) (j*u+(r'+1)*u)) (fun x hx => by
      simp only [Finset.mem_sdiff]; rw [h x (hlt x hx)])]

lemma ff_pos (c : ℕ → ℚ) (r u : ℕ) (hr : 1 ≤ r) (h0 : c 0 = -1) (hc : ∀ n, 1 ≤ n → |c n| ≤ 1/(10*r)) (i : ℕ) :
    (∀ y, ¬ adm r u i y → ff c r u i y = 0) ∧ (∀ y, adm r u i y → 0 < ff c r u i y) ∧
    (∀ i' < i, ∀ y, adm r u (i'+1) y → (1-1/(4*r)) * ff c r u i' y ≤ ff c r u (i'+1) y ∧ ff c r u (i'+1) y ≤ (1+1/(4*r)) * ff c r u i' y) := by
  have hr' : (1:ℚ) ≤ r := by exact_mod_cast hr
  set s : ℚ := 1/(4*r) with hs
  have hs0 : 0 < s := by positivity
  have hrs : r * s = 1/4 := by rw [hs]; field_simp
  have hs1 : s ≤ 1/4 := by nlinarith
  induction i with
  | zero =>
    refine ⟨fun y hy => absurd (fun i' hi' => absurd hi' (by omega)) hy, fun y _ => by simp [ff], fun i' hi' => absurd hi' (by omega)⟩
  | succ i ih =>
    obtain ⟨z, pos, rat⟩ := ih
    have mono : ∀ (y : Finset ℕ) a b, a ≤ b → adm r u b y → adm r u a y := fun y a b hab h i' hi' => h i' (by omega)
    have step : ∀ y, adm r u (i+1) y → (1-s) * ff c r u i y ≤ ff c r u (i+1) y ∧ ff c r u (i+1) y ≤ (1+s) * ff c r u i y := by
      intro y hy
      set I := Finset.Ico (i*u) (i*u+r*u) with hI
      have hyi := mono y i (i+1) (by omega) hy
      have py := pos y hyi
      have key : |c (y ∩ I).card * ff c r u i (y \ I)| ≤ s * ff c r u i y := by
        by_cases hz : adm r u i (y \ I)
        swap
        · rw [z _ hz, mul_zero, abs_zero]; positivity
        have it : ∀ y, adm r u i y → ∀ d ≤ i, (1-s)^d * ff c r u (i-d) y ≤ ff c r u i y ∧ ff c r u i y ≤ (1+s)^d * ff c r u (i-d) y := by
          intro y hy d
          induction d with
          | zero => intro _; simp
          | succ d ihd =>
            intro hd
            obtain ⟨a1, a2⟩ := ihd (by omega)
            obtain ⟨b1, b2⟩ := rat (i-(d+1)) (by omega) y (mono y _ i (by omega) hy)
            rw [show i-(d+1)+1 = i-d by omega] at b1 b2
            have c1 : 0 ≤ (1-s)^d := pow_nonneg (by linarith) d
            have c2 : 0 ≤ (1+s)^d := pow_nonneg (by linarith) d
            constructor
            · calc _ = (1-s)^d * ((1-s) * ff c r u (i-(d+1)) y) := by ring
                _ ≤ (1-s)^d * ff c r u (i-d) y := by gcongr
                _ ≤ _ := a1
            · calc _ ≤ _ := a2
                _ ≤ (1+s)^d * ((1+s) * ff c r u (i-(d+1)) y) := by gcongr
                _ = _ := by ring
        obtain ⟨d, hd1, hd2, hd3⟩ : ∃ d, d ≤ i ∧ d ≤ r-1 ∧ (i - d = 0 ∨ i-d+(r-1) = i) := by
          rcases le_total i (r-1) with h | h
          · exact ⟨i, le_rfl, h, Or.inl (by omega)⟩
          · exact ⟨r-1, h, le_rfl, Or.inr (by omega)⟩
        have loc : ff c r u (i-d) (y \ I) = ff c r u (i-d) y := by
          rcases hd3 with h | h
          · rw [h]; rfl
          · refine ff_local c r u hr _ _ _ fun x hx => ?_
            rw [← add_mul, h] at hx
            simp only [hI, Finset.mem_sdiff, Finset.mem_Ico]
            constructor
            · exact fun h => h.1
            · exact fun h => ⟨h, by omega⟩
        have u1 := (it _ hz d hd1).2
        have u2 := (it _ hyi d hd1).1
        rw [loc] at u1
        have p0 : 0 < ff c r u (i-d) y := by
          rcases (it _ hyi d hd1) with ⟨_, h⟩
          have : 0 < (1+s)^d * ff c r u (i-d) y := lt_of_lt_of_le py h
          exact pos_of_mul_pos_right this (pow_nonneg (by linarith) d)
        have dr : (d:ℚ) * s ≤ 1/4 := by
          have : (d:ℚ) ≤ r := by exact_mod_cast (show d ≤ r by omega)
          nlinarith
        have be : 3/4 ≤ (1-s)^d := by
          have := one_add_mul_le_pow (show (-2:ℚ) ≤ -s by linarith) d
          rw [show 1 + -s = 1 - s by ring] at this; linarith
        have be2 : (1+s)^d ≤ 4/3 := by
          have h1 : (1+s)^d * (1-s)^d ≤ 1 := by
            rw [← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith)
          have h2 : 0 ≤ (1+s)^d := pow_nonneg (by linarith) d
          nlinarith
        have w1 : ff c r u i (y \ I) ≤ 16/9 * ff c r u i y := by nlinarith
        have w0 := pos _ hz
        have hc' := hc (y ∩ I).card (Finset.card_pos.2 (hy i (by omega)))
        rw [abs_mul, abs_of_pos w0]
        have e : 1/(10*(r:ℚ)) = 2/5*s := by rw [hs]; field_simp; norm_num
        rw [e] at hc'
        calc _ ≤ 2/5*s * (16/9 * ff c r u i y) := by gcongr
          _ ≤ _ := by nlinarith [mul_pos hs0 py]
      have := abs_le.1 key
      simp only [ff]
      constructor <;> linarith
    refine ⟨fun y hy => ?_, fun y hy => ?_, fun i' hi' y hy => ?_⟩
    · simp only [ff]
      by_cases h1 : adm r u i y
      · have h2 : y ∩ Finset.Ico (i*u) (i*u+r*u) = ∅ := by
          by_contra h
          apply hy
          intro i' hi'
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with h3 | h3
          · exact h1 i' h3
          · subst h3; exact Finset.nonempty_iff_ne_empty.2 h
        have h3 : y \ Finset.Ico (i*u) (i*u+r*u) = y := Finset.sdiff_eq_self_iff_disjoint.2 (Finset.disjoint_iff_inter_eq_empty.2 h2)
        rw [h2, h3, Finset.card_empty, h0]; ring
      · have h2 : ¬ adm r u i (y \ Finset.Ico (i*u) (i*u+r*u)) := fun h => h1 fun i' hi' => (h i' hi').mono (Finset.inter_subset_inter_right Finset.sdiff_subset)
        rw [z _ h1, z _ h2]; ring
    · have h1 := pos y (mono y i (i+1) (by omega) hy)
      have := (step y hy).1
      have : 0 < (1-s) * ff c r u i y := mul_pos (by linarith) h1
      linarith
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with h3 | h3
      · exact rat i' h3 y hy
      · subst h3; exact step y hy

lemma sum_split (R I A : Finset ℕ) (hI : I ⊆ R) (hA : A ⊆ R) (g h : Finset ℕ → ℚ) :
    ∑ y ∈ R.powerset.filter (fun y => A ⊆ y), g (y ∩ I) * h (y \ I) =
      (∑ x ∈ I.powerset.filter (fun y => A ∩ I ⊆ y), g x) * ∑ z ∈ (R \ I).powerset.filter (fun y => A \ I ⊆ y), h z := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij' (fun y _ => (y ∩ I, y \ I)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_product] at hy ⊢
    exact ⟨⟨Finset.inter_subset_right, Finset.inter_subset_inter_right hy.2⟩, Finset.sdiff_subset_sdiff hy.1 le_rfl, Finset.sdiff_subset_sdiff hy.2 le_rfl⟩
  · rintro ⟨x, z⟩ hp
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_product] at hp ⊢
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hp
    refine ⟨Finset.union_subset (a1.trans hI) (a3.trans Finset.sdiff_subset), fun t ht => ?_⟩
    by_cases h : t ∈ I
    · exact Finset.mem_union_left _ (a2 (Finset.mem_inter.2 ⟨ht, h⟩))
    · exact Finset.mem_union_right _ (a4 (Finset.mem_sdiff.2 ⟨ht, h⟩))
  · intro y hy
    ext t; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  · rintro ⟨x, z⟩ hp
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_product] at hp
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hp
    ext t
    · have := @a1 t; have := @a3 t
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at *; tauto
    · have := @a1 t; have := @a3 t
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at *; tauto
  · intro y hy; rfl

lemma ff_moment (c : ℕ → ℚ) (p : ℚ) (r u k N : ℕ)
    (han : ∀ a ≤ k, a ≤ r*u → ∑ m ∈ Finset.range (r*u - a + 1), ((r*u-a).choose m : ℚ) * (p^(a+m) * (1-p)^(r*u-(a+m)) * c (a+m)) = 0)
    (i : ℕ) (hi : ∀ i' < i, i'*u+r*u ≤ N) (A : Finset ℕ) (hA : A ⊆ Finset.range N) (hAk : A.card ≤ k) :
    ∑ y ∈ (Finset.range N).powerset.filter (fun y => A ⊆ y), p^y.card * (1-p)^(N-y.card) * ff c r u i y = p^A.card := by
  induction i with
  | zero =>
    simp only [ff, mul_one]
    have := sum_sup (Finset.range N) A hA (fun n => p^n * (1-p)^(N-n))
    rw [this, Finset.card_range]
    have hAN : A.card ≤ N := by simpa using Finset.card_le_card hA
    have b := add_pow p (1-p) (N-A.card)
    rw [show p + (1-p) = 1 by ring, one_pow] at b
    have b2 : p^A.card = p^A.card * ∑ m ∈ Finset.range (N - A.card + 1), p ^ m * (1 - p) ^ (N - A.card - m) * ↑((N - A.card).choose m) := by
      rw [← b, mul_one]
    rw [b2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Nat.sub_sub, pow_add]; ring
  | succ i ih =>
    have ih := ih fun i' hi' => hi i' (by omega)
    simp only [ff, mul_add]
    rw [Finset.sum_add_distrib, ih, add_eq_left]
    set I := Finset.Ico (i*u) (i*u+r*u) with hI
    have hIR : I ⊆ Finset.range N := fun x hx => by
      have := hi i (by omega); have := (Finset.mem_Ico.1 hx).2
      exact Finset.mem_range.2 (by omega)
    have hIc : I.card = r*u := by simp [hI]
    have hrN : r*u ≤ N := by have := hi i (by omega); omega
    have s := sum_split (Finset.range N) I A hIR hA (fun x => p^x.card * (1-p)^(r*u-x.card) * c x.card)
      (fun z => p^z.card * (1-p)^(N-r*u-z.card) * ff c r u i z)
    have e : ∑ x ∈ I.powerset.filter (fun y => A ∩ I ⊆ y), p^x.card * (1-p)^(r*u-x.card) * c x.card = 0 := by
      have := sum_sup I (A ∩ I) Finset.inter_subset_right (fun n => p^n * (1-p)^(r*u-n) * c n)
      rw [this, hIc]
      exact han _ ((Finset.card_le_card Finset.inter_subset_left).trans hAk) (by rw [← hIc]; exact Finset.card_le_card Finset.inter_subset_right)
    rw [e, zero_mul] at s
    rw [← s]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hyR := Finset.mem_powerset.1 (Finset.mem_filter.1 hy).1
    have c1 : (y ∩ I).card + (y \ I).card = y.card := Finset.card_inter_add_card_sdiff y I
    have c2 : (y ∩ I).card ≤ r*u := by rw [← hIc]; exact Finset.card_le_card Finset.inter_subset_right
    have c3 : (y \ I).card ≤ N - r*u := by
      have := Finset.card_le_card (Finset.sdiff_subset_sdiff hyR (le_refl I))
      rwa [Finset.card_sdiff_of_subset hIR, Finset.card_range, hIc] at this
    have e2 : N - y.card = (r*u-(y ∩ I).card) + (N-r*u-(y \ I).card) := by omega
    rw [e2, ← c1, pow_add, pow_add]; ring

lemma lag (S : Finset ℕ) (k : ℕ) (hS : S.card = k+1) (a : ℕ) (ha : a ≤ k) :
    ∑ s ∈ S, (∏ t ∈ S.erase s, ((t:ℚ)/((t:ℚ)-s))) * (s.descFactorial a : ℚ) = if a = 0 then 1 else 0 := by
  have hinj : Set.InjOn (fun n : ℕ => (n:ℚ)) S := fun x _ y _ h => by simpa using h
  have h := Lagrange.eq_interpolate (s := S) (v := fun n : ℕ => (n:ℚ)) (f := descPochhammer ℚ a) hinj (by
    rw [hS]
    refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
    rw [descPochhammer_natDegree]; exact_mod_cast (by omega))
  have h2 := congrArg (Polynomial.eval 0) h
  rw [Lagrange.interpolate_apply, Polynomial.eval_finset_sum] at h2
  have e0 : Polynomial.eval 0 (descPochhammer ℚ a) = if a = 0 then 1 else 0 := by
    have := descPochhammer_eval_eq_descFactorial ℚ 0 a
    rw [Nat.cast_zero] at this; rw [this]
    rcases a with _ | a <;> simp
  rw [← e0, h2]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, descPochhammer_eval_eq_descFactorial, mul_comm]
  congr 1
  rw [Lagrange.basis, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun t ht => ?_
  have : (t:ℚ) - s ≠ 0 := sub_ne_zero.2 (by exact_mod_cast Finset.ne_of_mem_erase ht)
  have h3 : (s:ℚ) - t ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (Finset.ne_of_mem_erase ht).symm)
  simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
  field_simp; ring

noncomputable def cc (S : Finset ℕ) (p : ℚ) (M n : ℕ) : ℚ :=
  if n = 0 then -1 else if n ∈ S then (∏ t ∈ S.erase n, ((t:ℚ)/((t:ℚ)-n))) * ((1-p)/p)^n / (M.choose n) else 0

lemma cc_an (S : Finset ℕ) (k : ℕ) (hS : S.card = k+1) (h0 : 0 ∉ S) (p : ℚ) (hp : 0 < p) (hp1 : p < 1) (M : ℕ) (hM : ∀ s ∈ S, s ≤ M)
    (a : ℕ) (ha : a ≤ k) (haM : a ≤ M) :
    ∑ m ∈ Finset.range (M - a + 1), ((M-a).choose m : ℚ) * (p^(a+m) * (1-p)^(M-(a+m)) * cc S p M (a+m)) = 0 := by
  let B : ℕ → ℚ := fun n => if n = 0 then -1 else if n ∈ S then (∏ t ∈ S.erase n, ((t:ℚ)/((t:ℚ)-n))) else 0
  have hMa : (0:ℚ) < M.descFactorial a := by exact_mod_cast Nat.descFactorial_pos.2 haM
  have e : ∀ m ∈ Finset.range (M-a+1), ((M-a).choose m : ℚ) * (p^(a+m) * (1-p)^(M-(a+m)) * cc S p M (a+m)) = (1-p)^M / M.descFactorial a * (B (a+m) * ((a+m).descFactorial a : ℚ)) := by
    intro m hm
    have hm' : a+m ≤ M := by have := Finset.mem_range.1 hm; omega
    have hch : (0:ℚ) < M.choose (a+m) := by exact_mod_cast Nat.choose_pos hm'
    have q1 : cc S p M (a+m) = B (a+m) * ((1-p)/p)^(a+m) / (M.choose (a+m)) := by
      simp only [cc, B]; split_ifs with h1 h2
      · rw [h1]; simp
      · rfl
      · simp
    have q2 : p^(a+m) * (1-p)^(M-(a+m)) * ((1-p)/p)^(a+m) = (1-p)^M := by
      rw [div_pow]
      have : (1-p)^M = (1-p)^(M-(a+m)) * (1-p)^(a+m) := by rw [← pow_add]; congr 1; omega
      rw [this]; field_simp
    have q3 : ((M-a).choose m : ℚ) * M.descFactorial a = M.choose (a+m) * (a+m).descFactorial a := by
      have := Nat.choose_mul (n := M) (k := a+m) (s := a) (Nat.le_add_right a m)
      rw [Nat.add_sub_cancel_left] at this
      have h1 := Nat.descFactorial_eq_factorial_mul_choose M a
      have h2 := Nat.descFactorial_eq_factorial_mul_choose (a+m) a
      rw [h1, h2]
      have := congrArg (Nat.cast (R := ℚ)) this
      push_cast at this ⊢
      linear_combination -(a.factorial:ℚ) * this
    rw [q1, div_mul_eq_mul_div, eq_div_iff hMa.ne']
    calc _ = (((M-a).choose m : ℚ) * M.descFactorial a) * (p^(a+m) * (1-p)^(M-(a+m)) * ((1-p)/p)^(a+m)) * B (a+m) / (M.choose (a+m)) := by ring
      _ = _ := by rw [q2, q3]; field_simp
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
  have : ∑ m ∈ Finset.range (M-a+1), (B (a+m) * ((a+m).descFactorial a : ℚ)) = ∑ n ∈ Finset.range (M+1), B n * (n.descFactorial a : ℚ) := by
    rw [show M+1 = a + (M-a+1) by omega, Finset.sum_range_add (fun n => B n * (n.descFactorial a : ℚ)) a (M-a+1), Finset.sum_eq_zero (s := Finset.range a), zero_add]
    intro n hn
    rw [Nat.descFactorial_of_lt (Finset.mem_range.1 hn)]; simp
  rw [this, Finset.sum_range_succ']
  have h2 : ∑ n ∈ Finset.range M, B (n+1) * ((n+1).descFactorial a : ℚ) = ∑ s ∈ S, (∏ t ∈ S.erase s, ((t:ℚ)/((t:ℚ)-s))) * (s.descFactorial a : ℚ) := by
    have hsub : S ⊆ Finset.range (M+1) := fun s hs => Finset.mem_range.2 (by have := hM s hs; omega)
    have : ∑ n ∈ Finset.range (M+1), (if n ∈ S then (∏ t ∈ S.erase n, ((t:ℚ)/((t:ℚ)-n))) * (n.descFactorial a : ℚ) else 0) = ∑ s ∈ S, (∏ t ∈ S.erase s, ((t:ℚ)/((t:ℚ)-s))) * (s.descFactorial a : ℚ) := by
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hsub]
    rw [← this, Finset.sum_range_succ', if_neg h0, add_zero]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [B, if_neg (Nat.succ_ne_zero n)]
    split_ifs <;> simp
  rw [h2, lag S k hS a ha]
  rcases a with _ | a <;> simp [B]

lemma words (k : ℕ) (hk : 1 ≤ k) (d1 d2 : ℕ) (h1 : 0 < d1) (h2 : 0 < d2)
    (hd : ((k+1:ℕ):ℝ)/2 + 200 * Real.sqrt ((k+1:ℕ) * Real.log (k+1:ℕ)) < (k+1:ℕ) * ((d1:ℝ)/d2)) :
    ∃ t0 : ℕ, 0 < t0 ∧ ∀ t ≥ t0, ∀ B : ℕ, k + 1 ≤ B → ∃ F : Finset ℕ → ℚ, (∀ y, 0 ≤ F y) ∧
      (∀ y, F y ≠ 0 → ∀ i, i + (k+1) ≤ B → (y ∩ Finset.Ico (i*(d1*t)) (i*(d1*t)+(k+1)*(d1*t))).Nonempty) ∧
      (∀ A ⊆ Finset.range (B*(d1*t)), A.card ≤ k → ∑ y ∈ (Finset.range (B*(d1*t))).powerset.filter (fun y => A ⊆ y), F y = (1/((d2*t:ℕ):ℚ))^A.card) := by
  set K := k+1 with hK
  set lam := ((K:ℕ):ℝ)/2 + 200 * Real.sqrt (K * Real.log K) with hlam
  obtain ⟨S, hSc, hS0, hS⟩ := interp K (by omega) lam hlam
  obtain ⟨hl2, _⟩ := arith_pick K (by omega) lam hlam
  set G := (K:ℝ) * ((d1:ℝ)/d2) with hG
  set m0 := S.sup id with hm0
  have hsm : ∀ s ∈ S, s ≤ m0 := fun s hs => Finset.le_sup (f := id) hs
  obtain ⟨t0, ht0⟩ := exists_nat_gt ((m0:ℝ)/(G-lam))
  refine ⟨t0+m0+2, by omega, fun t ht B hB => ?_⟩
  have hGl : 0 < G - lam := by linarith
  have htR : (m0:ℝ)/(G-lam) < t := ht0.trans_le (by exact_mod_cast (by omega))
  rw [div_lt_iff₀ hGl] at htR
  have htp : 0 < t := by omega
  set u := d1*t with hu
  set q := d2*t with hq
  have hup : 0 < u := by positivity
  have hq2 : 2 ≤ q := by rw [hq]; nlinarith
  set p : ℚ := 1/(q:ℚ) with hp
  have hqQ : (2:ℚ) ≤ q := by exact_mod_cast hq2
  have hp0 : 0 < p := by positivity
  have hp1 : p < 1 := by rw [hp, div_lt_one (by positivity)]; linarith
  have hSM : ∀ s ∈ S, s ≤ K*u := fun s hs => by
    have := hsm s hs
    have : t ≤ d1*t := Nat.le_mul_of_pos_left t h1
    have : u ≤ K*u := Nat.le_mul_of_pos_left u (by omega)
    omega
  have hcb : ∀ n, 1 ≤ n → |cc S p (K*u) n| ≤ 1/(10*(K:ℚ)) := by
    intro n hn
    unfold cc
    rw [if_neg (by omega)]
    split_ifs with hnS
    swap
    · rw [abs_zero]; positivity
    have hch : (0:ℚ) < (K*u).choose n := by exact_mod_cast Nat.choose_pos (hSM n hnS)
    rw [abs_div, abs_of_pos hch, div_le_iff₀ hch, abs_mul]
    have hpp : 0 < (1-p)/p := div_pos (by linarith) hp0
    rw [abs_of_pos (pow_pos hpp n)]
    have hb := hS n hnS
    have goalR : ((|∏ t ∈ S.erase n, ((t:ℚ)/((t:ℚ)-n))| * ((1-p)/p)^n : ℚ) : ℝ) ≤ ((1/(10*(K:ℚ)) * (K*u).choose n : ℚ) : ℝ) := by
      have hKR : (0:ℝ) < K := by positivity
      have e1 : ((|∏ t ∈ S.erase n, ((t:ℚ)/((t:ℚ)-n))| : ℚ) : ℝ) = ∏ t ∈ S.erase n, ((t:ℝ) / |(n:ℝ) - t|) := by
        rw [Finset.abs_prod]; push_cast
        refine Finset.prod_congr rfl fun t _ => ?_
        rw [abs_div, Nat.abs_cast, abs_sub_comm]
      have hqR : (2:ℝ) ≤ q := by exact_mod_cast hq2
      have e2 : (((1-p)/p : ℚ) : ℝ) = q - 1 := by
        rw [hp]; push_cast; field_simp
      push_cast at e1 e2 ⊢
      rw [e1, e2]
      have hnf : (0:ℝ) < n.factorial := by positivity
      have hdesc : (lam * (q-1))^n ≤ (n.factorial:ℝ) * (K*u).choose n := by
        have h1 := Nat.pow_sub_le_descFactorial (K*u) n
        have h2 : (((K*u+1-n)^n : ℕ) : ℝ) ≤ ((K*u).descFactorial n : ℝ) := by exact_mod_cast h1
        rw [Nat.descFactorial_eq_factorial_mul_choose] at h2
        push_cast at h2
        refine le_trans ?_ h2
        have hnM := hSM n hnS
        rw [Nat.cast_sub (by omega)]
        push_cast
        refine pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) ?_ n
        have hnm : (n:ℝ) ≤ m0 := by exact_mod_cast hsm n hnS
        have hKu : (K:ℝ) * u = G * q := by
          rw [hG, hu, hq]; push_cast; field_simp
        rw [hKu]
        have hqt : (t:ℝ) ≤ q := by rw [hq]; exact_mod_cast Nat.le_mul_of_pos_left t (show 0 < d2 by assumption)
        nlinarith [mul_le_mul_of_nonneg_right hqt hGl.le]
      calc _ ≤ lam^n / (n.factorial * (20*K)) * ((q:ℝ)-1)^n := mul_le_mul_of_nonneg_right hb (pow_nonneg (by linarith) n)
        _ = (lam * (q-1))^n / (n.factorial * (20*K)) := by rw [mul_pow]; ring
        _ ≤ (n.factorial:ℝ) * (K*u).choose n / (n.factorial * (20*K)) := by gcongr
        _ = 1/(20*K) * (K*u).choose n := by field_simp
        _ ≤ _ := by gcongr; norm_num
    exact_mod_cast goalR
  obtain ⟨z, pos, _⟩ := ff_pos (cc S p (K*u)) K u (by omega) (by simp [cc]) hcb (B-K+1)
  have nn : ∀ y, 0 ≤ ff (cc S p (K*u)) K u (B-K+1) y := fun y => by
    by_cases h : adm K u (B-K+1) y
    · exact (pos y h).le
    · rw [z y h]
  have hp1' : 0 < 1 - p := by linarith
  refine ⟨fun y => p^y.card * (1-p)^(B*u-y.card) * ff (cc S p (K*u)) K u (B-K+1) y, fun y => mul_nonneg (by positivity) (nn y), fun y hy i hi => ?_, fun A hA hAk => ?_⟩
  · by_contra h
    apply hy
    dsimp only
    rw [z y (fun ha => h (ha i (by omega))), mul_zero]
  · exact ff_moment (cc S p (K*u)) p K u k (B*u) (fun a ha haM => cc_an S k hSc hS0 p hp0 hp1 (K*u) hSM a ha haM) (B-K+1) (fun i' hi' => by
      rw [← add_mul]; exact Nat.mul_le_mul_right u (by omega)) A hA hAk


noncomputable def tS {j : ℕ} (a b : Fin j → ℝ) (E : Finset ℝ) : Finset (Fin (j+1) → ℝ) :=
  (Fintype.piFinset fun _ => E).filter fun v => Function.Injective v ∧ ∀ i : Fin j, v i.succ - v 0 ∈ Set.Ioc (a i) (b i)

lemma mem_tS {j : ℕ} (a b : Fin j → ℝ) (E : Finset ℝ) (v : Fin (j+1) → ℝ) :
    v ∈ tS a b E ↔ (∀ i, v i ∈ E) ∧ Function.Injective v ∧ ∀ i : Fin j, v i.succ - v 0 ∈ Set.Ioc (a i) (b i) := by
  unfold tS; rw [Finset.mem_filter, Fintype.mem_piFinset]

lemma tS_mono {j : ℕ} (a b : Fin j → ℝ) {E E' : Finset ℝ} (h : E ⊆ E') : tS a b E ⊆ tS a b E' := fun v hv => by
  rw [mem_tS] at hv ⊢; exact ⟨fun i => h (hv.1 i), hv.2⟩

lemma tS_trans {j : ℕ} (a b : Fin j → ℝ) (E : Finset ℝ) (s : ℝ) : (tS a b (E.image fun x => s + x)).card = (tS a b E).card := by
  symm
  refine Finset.card_bij (fun v _ i => s + v i) ?_ ?_ ?_
  · intro v hv
    rw [mem_tS] at hv ⊢
    refine ⟨fun i => Finset.mem_image_of_mem _ (hv.1 i), fun x y h => hv.2.1 (add_left_cancel h), fun i => ?_⟩
    have := hv.2.2 i
    rwa [add_sub_add_left_eq_sub]
  · intro v _ v' _ h
    funext i; exact add_left_cancel (congrFun h i)
  · intro v hv
    rw [mem_tS] at hv
    refine ⟨fun i => v i - s, ?_, by funext i; simp⟩
    rw [mem_tS]
    refine ⟨fun i => ?_, fun x y h => hv.2.1 (sub_left_injective h), fun i => ?_⟩
    · obtain ⟨x, hx, h⟩ := Finset.mem_image.1 (hv.1 i)
      rw [← h]; simpa using hx
    · have := hv.2.2 i
      rwa [sub_sub_sub_cancel_right]

lemma tS_join {j : ℕ} (a b : Fin j → ℝ) (E1 E2 : Finset ℝ) (c D : ℝ) (P : ℕ) (hD : 0 ≤ D) (ha : ∀ i, -D ≤ a i) (hb : ∀ i, b i ≤ D)
    (h1 : ∀ x ∈ E1, x < c) (h2 : ∀ x ∈ E2, c ≤ x) (hP : ((E1 ∪ E2).filter fun x => |x - c| ≤ 2*D).card ≤ P) :
    (tS a b E1).card + (tS a b E2).card ≤ (tS a b (E1 ∪ E2)).card ∧
    (tS a b (E1 ∪ E2)).card ≤ (tS a b E1).card + (tS a b E2).card + P^(j+1) := by
  constructor
  · rw [← Finset.card_union_of_disjoint]
    · exact Finset.card_le_card (Finset.union_subset (tS_mono a b Finset.subset_union_left) (tS_mono a b Finset.subset_union_right))
    · rw [Finset.disjoint_left]
      intro v hv hv'
      rw [mem_tS] at hv hv'
      have := h1 _ (hv.1 0); have := h2 _ (hv'.1 0); linarith
  · have hsub : tS a b (E1 ∪ E2) ⊆ tS a b E1 ∪ tS a b E2 ∪ Fintype.piFinset (fun _ : Fin (j+1) => (E1 ∪ E2).filter fun x => |x - c| ≤ 2*D) := by
      intro v hv
      rw [mem_tS] at hv
      obtain ⟨m, inj, t⟩ := hv
      by_cases c1 : ∀ i, v i ∈ E1
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ ((mem_tS _ _ _ _).2 ⟨c1, inj, t⟩))
      by_cases c2 : ∀ i, v i ∈ E2
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ ((mem_tS _ _ _ _).2 ⟨c2, inj, t⟩))
      refine Finset.mem_union_right _ (Fintype.mem_piFinset.2 fun i => Finset.mem_filter.2 ⟨m i, ?_⟩)
      push_neg at c1 c2
      obtain ⟨i1, hi1⟩ := c1
      obtain ⟨i2, hi2⟩ := c2
      have b1 := h2 _ ((Finset.mem_union.1 (m i1)).resolve_left hi1)
      have b2 := h1 _ ((Finset.mem_union.1 (m i2)).resolve_right hi2)
      have near : ∀ i, |v i - v 0| ≤ D := by
        intro i
        refine Fin.cases (by simpa using hD) (fun i => ?_) i
        have := t i; have := ha i; have := hb i
        rw [abs_le]; constructor <;> [linarith [(t i).1]; linarith [(t i).2]]
      have n0 := abs_le.1 (near i); have n1 := abs_le.1 (near i1); have n2 := abs_le.1 (near i2)
      rw [abs_le]; constructor <;> linarith
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    refine add_le_add (Finset.card_union_le _ _) ?_
    rw [Fintype.card_piFinset]; simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact Nat.pow_le_pow_left hP _

def RSep (E : Finset ℝ) (q : ℝ) : Prop := ∀ x ∈ E, ∀ y ∈ E, x < y → x + 1/q ≤ y

lemma sep_count (E : Finset ℝ) (q : ℝ) (hq : 0 < q) (hE : RSep E q) (c D : ℝ) (hD : 0 ≤ D) :
    (E.filter fun x => |x - c| ≤ 2*D).card ≤ ⌊4*D*q⌋₊ + 1 := by
  rw [← Finset.card_range (⌊4*D*q⌋₊ + 1)]
  refine Finset.card_le_card_of_injOn (fun x => ⌊(x - c + 2*D)*q⌋₊) ?_ ?_
  · intro x hx
    have := abs_le.1 (Finset.mem_filter.1 hx).2
    simp only [Finset.coe_range, Set.mem_Iio, Nat.lt_succ_iff]
    apply Nat.floor_le_floor
    apply mul_le_mul_of_nonneg_right _ hq.le; linarith
  · have key : ∀ x ∈ E.filter (fun x => |x - c| ≤ 2*D), ∀ y ∈ E.filter (fun x => |x - c| ≤ 2*D), x < y → ⌊(x - c + 2*D)*q⌋₊ ≠ ⌊(y - c + 2*D)*q⌋₊ := by
      intro x hx y hy hxy h
      have h1 := hE x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1 hxy
      have hx2 := abs_le.1 (Finset.mem_filter.1 hx).2
      have hy2 := abs_le.1 (Finset.mem_filter.1 hy).2
      have f1 := Nat.floor_le (show 0 ≤ (x - c + 2*D)*q from mul_nonneg (by linarith) hq.le)
      have f2 := Nat.lt_floor_add_one ((y - c + 2*D)*q)
      rw [← h] at f2
      have : (x + 1/q)*q ≤ y*q := mul_le_mul_of_nonneg_right h1 hq.le
      rw [add_mul, one_div, inv_mul_cancel₀ hq.ne'] at this
      nlinarith
    intro x hx y hy h
    rcases lt_trichotomy x y with h1 | h1 | h1
    · exact absurd h (key x hx y hy h1)
    · exact h1
    · exact absurd h.symm (key y hy x hx h1)

/-- a block of length `l`, separation `1/q`, gap bound `g` -/
structure BCfg (Y : Finset ℝ) (l q g : ℝ) : Prop where
  zero : (0:ℝ) ∈ Y
  bd : ∀ x ∈ Y, 0 ≤ x ∧ x + 1/q ≤ l
  sep : RSep Y q
  gap : ∀ x, 0 ≤ x → x < l → l ≤ x + g ∨ ∃ y ∈ Y, x < y ∧ y ≤ x + g

lemma cfg_join (Y1 Y2 : Finset ℝ) (l1 l2 q1 q g : ℝ) (hq1 : 0 < q1) (hq : q1 ≤ q) (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2)
    (h1 : (∀ x ∈ Y1, 0 ≤ x ∧ x + 1/q1 ≤ l1) ∧ RSep Y1 q1 ∧ ∀ x, 0 ≤ x → x < l1 → l1 ≤ x + g ∨ ∃ y ∈ Y1, x < y ∧ y ≤ x + g) (h2 : BCfg Y2 l2 q g) :
    (∀ x ∈ Y1 ∪ Y2.image (fun x => l1 + x), 0 ≤ x ∧ x + 1/q ≤ l1 + l2) ∧ RSep (Y1 ∪ Y2.image (fun x => l1 + x)) q ∧
    ∀ x, 0 ≤ x → x < l1 + l2 → l1 + l2 ≤ x + g ∨ ∃ y ∈ Y1 ∪ Y2.image (fun x => l1 + x), x < y ∧ y ≤ x + g := by
  obtain ⟨b1, s1, g1⟩ := h1
  have hqi : 1/q ≤ 1/q1 := one_div_le_one_div_of_le hq1 hq
  have hq0 : 0 < 1/q := one_div_pos.2 (by linarith)
  refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_, fun x hx0 hx => ?_⟩
  · rcases Finset.mem_union.1 hx with h | h
    · have := b1 x h; exact ⟨this.1, by linarith⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      have := h2.bd z hz; exact ⟨by linarith, by linarith⟩
  · rcases Finset.mem_union.1 hx with h | h <;> rcases Finset.mem_union.1 hy with h' | h'
    · have := s1 x h y h' hxy; linarith
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h'
      have := h2.bd z hz; have := b1 x h; linarith
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      have := h2.bd z hz; have := b1 y h'; linarith
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 h'
      have := h2.sep z hz w hw (by linarith); linarith
  · rcases lt_or_ge x l1 with h | h
    · rcases g1 x hx0 h with h3 | ⟨y, hy, h3⟩
      · exact Or.inr ⟨l1, Finset.mem_union_right _ (Finset.mem_image.2 ⟨0, h2.zero, by simp⟩), h, h3⟩
      · exact Or.inr ⟨y, Finset.mem_union_left _ hy, h3⟩
    · rcases h2.gap (x - l1) (by linarith) (by linarith) with h3 | ⟨y, hy, h3, h4⟩
      · left; linarith
      · exact Or.inr ⟨l1 + y, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy), by linarith, by linarith⟩

noncomputable def gS (l : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, l i
noncomputable def gE (Y : ℕ → Finset ℝ) (l : ℕ → ℝ) : ℕ → Finset ℝ
  | 0 => ∅
  | (n+1) => gE Y l n ∪ (Y n).image fun x => gS l n + x

lemma gE_inv (Y : ℕ → Finset ℝ) (l q : ℕ → ℝ) (g : ℝ) (hl : ∀ n, 1 ≤ l n) (hq1 : ∀ n, 1 ≤ q n) (hqm : Monotone q) (hc : ∀ n, BCfg (Y n) (l n) (q n) g) (n : ℕ) :
    0 ≤ gS l n ∧ (∀ x ∈ gE Y l n, 0 ≤ x ∧ x + 1/q n ≤ gS l n) ∧ RSep (gE Y l n) (q n) ∧ ∀ x, 0 ≤ x → x < gS l n → gS l n ≤ x + g ∨ ∃ y ∈ gE Y l n, x < y ∧ y ≤ x + g := by
  induction n with
  | zero => refine ⟨by simp [gS], by simp [gE], fun x hx => by simp [gE] at hx, fun x h h' => by simp [gS] at h'; linarith⟩
  | succ n ih =>
    have e : gS l (n+1) = gS l n + l n := Finset.sum_range_succ _ _
    have h := cfg_join _ _ _ _ _ _ g (by linarith [hq1 n]) le_rfl ih.1 (by linarith [hl n]) ih.2 (hc n)
    have hqi : 1/q (n+1) ≤ 1/q n := one_div_le_one_div_of_le (by linarith [hq1 n]) (hqm (Nat.le_succ n))
    rw [e]
    refine ⟨by linarith [ih.1, hl n], fun x hx => ?_, fun x hx y hy hxy => ?_, h.2.2⟩
    · have := h.1 x hx; exact ⟨this.1, by linarith⟩
    · have := h.2.1 x hx y hy hxy; linarith

lemma glue_lim (Y : ℕ → Finset ℝ) (l q : ℕ → ℝ) (g : ℝ) (k : ℕ) (hl : ∀ n, 1 ≤ l n) (hq1 : ∀ n, 1 ≤ q n) (hqm : Monotone q) (hc : ∀ n, BCfg (Y n) (l n) (q n) g)
    (hql : Tendsto (fun n => q n ^ k / l n) atTop (𝓝 0)) (j : ℕ) (hj : j < k) (a b : Fin j → ℝ) (v : ℝ)
    (hT : Tendsto (fun n => ((tS a b (Y n)).card : ℝ) / l n) atTop (𝓝 v)) :
    Tendsto (fun n => ((tS a b (gE Y l n)).card : ℝ) / gS l n) atTop (𝓝 v) := by
  obtain ⟨D, hD, haD, hbD⟩ : ∃ D : ℝ, 0 ≤ D ∧ (∀ i, -D ≤ a i) ∧ ∀ i, b i ≤ D := by
    refine ⟨∑ i, (|a i| + |b i|), Finset.sum_nonneg fun _ _ => by positivity, fun i => ?_, fun i => ?_⟩
    · have := Finset.single_le_sum (f := fun i => |a i| + |b i|) (fun _ _ => by positivity) (Finset.mem_univ i)
      have := neg_abs_le (a i); have := abs_nonneg (b i); linarith
    · have := Finset.single_le_sum (f := fun i => |a i| + |b i|) (fun _ _ => by positivity) (Finset.mem_univ i)
      have := le_abs_self (b i); have := abs_nonneg (a i); linarith
  let u : ℕ → ℝ := fun n => ((tS a b (gE Y l (n+1))).card : ℝ) - (tS a b (gE Y l n)).card - v * l n
  have hlpos : ∀ n, 0 < l n := fun n => by linarith [hl n]
  have hu : Asymptotics.IsLittleO atTop u l := by
    rw [Asymptotics.isLittleO_iff_tendsto (fun n h => absurd h (hlpos n).ne')]
    have lo : Tendsto (fun n => ((tS a b (Y n)).card : ℝ) / l n - v) atTop (𝓝 0) := by simpa using hT.sub_const v
    have hi : Tendsto (fun n => (((tS a b (Y n)).card : ℝ) / l n - v) + (4*D+1)^(j+1) * (q n ^ k / l n)) atTop (𝓝 0) := by simpa using lo.add (hql.const_mul ((4*D+1)^(j+1)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi (fun n => ?_) (fun n => ?_)
    all_goals
      have inv := gE_inv Y l q g hl hq1 hqm hc n
      have cj := cfg_join _ _ _ _ _ _ g (by linarith [hq1 n]) le_rfl inv.1 (hlpos n).le inv.2 (hc n)
      have hq0 : 0 < q n := by linarith [hq1 n]
      have J := tS_join a b (gE Y l n) ((Y n).image fun x => gS l n + x) (gS l n) D _ hD haD hbD (fun x hx => by
        have := inv.2.1 x hx; have : 0 < 1/q n := by positivity
        linarith) (fun x hx => by
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
          have := (hc n).bd z hz; linarith) (sep_count _ (q n) hq0 cj.2.1 (gS l n) D hD)
      rw [tS_trans] at J
      obtain ⟨J1, J2⟩ := J
      have J1 := (Nat.cast_le (α := ℝ)).2 J1
      have J2 := (Nat.cast_le (α := ℝ)).2 J2
      push_cast at J1 J2
      have e : gE Y l (n+1) = gE Y l n ∪ (Y n).image fun x => gS l n + x := rfl
      have hl0 := hlpos n
    · rw [div_sub' hl0.ne']
      apply div_le_div_of_nonneg_right _ hl0.le
      simp only [u]; rw [e]; linarith
    · have f : ((⌊4*D*q n⌋₊:ℝ) + 1)^(j+1) ≤ (4*D+1)^(j+1) * q n ^ k := by
        have f1 := Nat.floor_le (show 0 ≤ 4*D*q n by positivity)
        calc _ ≤ ((4*D+1) * q n)^(j+1) := pow_le_pow_left₀ (by positivity) (by nlinarith [hq1 n]) _
          _ = (4*D+1)^(j+1) * q n ^ (j+1) := mul_pow _ _ _
          _ ≤ _ := by gcongr; exact hq1 n; omega
      have : (((tS a b (Y n)).card : ℝ) / l n - v) + (4*D+1)^(j+1) * (q n ^ k / l n) = ((tS a b (Y n)).card - v * l n + (4*D+1)^(j+1) * q n ^ k) / l n := by
        field_simp
      rw [this]
      apply div_le_div_of_nonneg_right _ hl0.le
      simp only [u]; rw [e]; linarith
  have hSn : ∀ n : ℕ, (n:ℝ) ≤ gS l n := fun n => by
    have := Finset.card_nsmul_le_sum (Finset.range n) l 1 (fun i _ => hl i)
    simpa [gS] using this
  have hSt : Tendsto (gS l) atTop atTop := tendsto_atTop_mono hSn tendsto_natCast_atTop_atTop
  have hs := hu.sum_range (fun n => (hlpos n).le) hSt
  have hsum : ∀ n, ∑ i ∈ Finset.range n, u i = (tS a b (gE Y l n)).card - v * gS l n := by
    intro n
    induction n with
    | zero => simp [gS, gE, tS]
    | succ n ih => rw [Finset.sum_range_succ, ih]; simp only [u, gS]; rw [Finset.sum_range_succ]; ring
  have h3 := hs.tendsto_div_nhds_zero
  have h4 := h3.add_const v
  rw [zero_add] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : 0 < gS l n := lt_of_lt_of_le (by exact_mod_cast hn) (hSn n)
  rw [hsum]
  show _ / gS l n + v = _
  field_simp; ring

lemma gE_mono (Y : ℕ → Finset ℝ) (l : ℕ → ℝ) : Monotone (gE Y l) := monotone_nat_of_le_succ fun n => Finset.subset_union_left

lemma gE_low (Y : ℕ → Finset ℝ) (l q : ℕ → ℝ) (g : ℝ) (hl : ∀ n, 1 ≤ l n) (hq1 : ∀ n, 1 ≤ q n) (hqm : Monotone q) (hc : ∀ n, BCfg (Y n) (l n) (q n) g) (n m : ℕ) (hnm : n ≤ m) (x : ℝ) (hx : x ∈ gE Y l m) (hxn : x < gS l n) : x ∈ gE Y l n := by
  induction m, hnm using Nat.le_induction with
  | base => exact hx
  | succ m hm ih =>
    rcases Finset.mem_union.1 hx with h | h
    · exact ih h
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      have := (hc m).bd z hz
      have : gS l n ≤ gS l m := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) (fun i _ _ => by linarith [hl i])
      linarith

lemma glue (Y : ℕ → Finset ℝ) (l q : ℕ → ℝ) (g : ℝ) (k : ℕ) (hk : 0 < k) (hl : ∀ n, 1 ≤ l n) (hq1 : ∀ n, 1 ≤ q n) (hqm : Monotone q) (hc : ∀ n, BCfg (Y n) (l n) (q n) g)
    (hql : Tendsto (fun n => q n ^ k / l n) atTop (𝓝 0)) (hlS : Tendsto (fun n => l n / gS l n) atTop (𝓝 0))
    (hT : ∀ j < k, ∀ a b : Fin j → ℝ, (∀ i, a i ≤ b i) → Tendsto (fun n => ((tS a b (Y n)).card : ℝ) / l n) atTop (𝓝 (∏ i, (b i - a i)))) :
    ∃ γ : ℕ → ℝ, poisson γ k ∧ ∀ n, γ (n+1) - γ n ≤ g := by
  have inv := gE_inv Y l q g hl hq1 hqm hc
  have low := gE_low Y l q g hl hq1 hqm hc
  have mono := gE_mono Y l
  have hSn : ∀ n : ℕ, (n:ℝ) ≤ gS l n := fun n => by
    have := Finset.card_nsmul_le_sum (Finset.range n) l 1 (fun i _ => hl i)
    simpa [gS] using this
  have hSt : Tendsto (gS l) atTop atTop := tendsto_atTop_mono hSn tendsto_natCast_atTop_atTop
  have hSm : Monotone (gS l) := monotone_nat_of_le_succ fun n => by
    have e : gS l (n+1) = gS l n + l n := Finset.sum_range_succ _ _
    linarith [hl n]
  let I : Set ℝ := {x | ∃ n, x ∈ gE Y l n}
  have I0 : (0:ℝ) ∈ I := ⟨1, Finset.mem_union_right _ (Finset.mem_image.2 ⟨0, (hc 0).zero, by simp [gS]⟩)⟩
  have next : ∀ x : I, ∃ y : I, x.1 < y.1 ∧ y.1 ≤ x.1 + g ∧ ∀ z ∈ I, x.1 < z → y.1 ≤ z := by
    rintro ⟨x, n0, hx⟩
    have hx0 := ((inv n0).2.1 x hx).1
    obtain ⟨n, hn⟩ := (hSt.eventually (eventually_gt_atTop (x + g))).exists
    obtain ⟨n', hn'⟩ := (hSt.eventually (eventually_gt_atTop x)).exists
    obtain ⟨y0, hy0, hy1, hy2⟩ : ∃ y ∈ gE Y l (max n n'), x < y ∧ y ≤ x + g := by
      have h1 := hSm (le_max_left n n'); have h2 := hSm (le_max_right n n')
      rcases (inv (max n n')).2.2.2 x hx0 (by linarith) with h | h
      · linarith
      · exact h
    have hne : ((gE Y l (max n n')).filter fun z => x < z).Nonempty := ⟨y0, Finset.mem_filter.2 ⟨hy0, hy1⟩⟩
    have hm := Finset.min'_mem _ hne
    refine ⟨⟨Finset.min' _ hne, _, (Finset.mem_filter.1 hm).1⟩, (Finset.mem_filter.1 hm).2, (Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hy0, hy1⟩)).trans hy2, ?_⟩
    rintro z ⟨m, hz⟩ hxz
    by_contra hcon
    push_neg at hcon
    have hzlt : z < gS l (max n n') := by
      have := ((inv (max n n')).2.1 _ (Finset.mem_filter.1 hm).1).2
      have : 0 < 1/q (max n n') := one_div_pos.2 (by linarith [hq1 (max n n')])
      dsimp only at hcon; linarith
    have hz' : z ∈ gE Y l (max n n') := low _ (max m (max n n')) (le_max_right _ _) z (mono (le_max_left _ _) hz) hzlt
    exact absurd (Finset.min'_le _ z (Finset.mem_filter.2 ⟨hz', hxz⟩)) (not_le.2 hcon)
  choose nx nx1 nx2 nx3 using next
  let G : ℕ → I := fun n => Nat.rec ⟨0, I0⟩ (fun _ x => nx x) n
  let γ : ℕ → ℝ := fun n => (G n).1
  have γs : StrictMono γ := strictMono_nat_of_lt_succ fun n => nx1 (G n)
  have γ0 : ∀ n, 0 ≤ γ n := fun n => by
    obtain ⟨m, hm⟩ := (G n).2; exact ((inv m).2.1 _ hm).1
  have γn : ∀ n, ∀ z ∈ I, γ n < z → γ (n+1) ≤ z := fun n => nx3 (G n)
  have surj : ∀ N, ∀ z ∈ I, z < γ N → ∃ i < N, γ i = z := by
    intro N
    induction N with
    | zero =>
      rintro z ⟨m, hz⟩ h
      have := ((inv m).2.1 _ hz).1
      have : γ 0 = 0 := rfl
      linarith
    | succ N ih =>
      intro z hz h
      rcases lt_trichotomy z (γ N) with h1 | h1 | h1
      · obtain ⟨i, hi, e⟩ := ih z hz h1; exact ⟨i, by omega, e⟩
      · exact ⟨N, by omega, h1.symm⟩
      · have := γn N z hz h1; linarith
  -- counting
  have cnt : ∀ (j : ℕ) (a b : Fin j → ℝ) (N : ℕ), (Finset.univ.filter fun v : Fin (j+1) → Fin N =>
      Function.Injective v ∧ ∀ i : Fin j, γ (v i.succ).val - γ (v 0).val ∈ Set.Ioc (a i) (b i)).card = (tS a b (Finset.univ.image fun i : Fin N => γ i)).card := by
    intro j a b N
    have γinj : Function.Injective fun i : Fin N => γ i := fun x y h => Fin.ext (γs.injective h)
    refine Finset.card_bij (fun v _ i => γ (v i)) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rw [mem_tS]
      exact ⟨fun i => Finset.mem_image_of_mem _ (Finset.mem_univ _), γinj.comp hv.1, hv.2⟩
    · intro v _ v' _ h
      funext i; exact γinj (congrFun h i)
    · intro v hv
      rw [mem_tS] at hv
      have : ∀ i, ∃ t : Fin N, γ t = v i := fun i => by
        obtain ⟨t, _, h⟩ := Finset.mem_image.1 (hv.1 i); exact ⟨t, h⟩
      choose w hw using this
      refine ⟨w, ?_, funext hw⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun x y h => hv.2.1 (by rw [← hw, ← hw, h]), fun i => ?_⟩
      rw [hw, hw]; exact hv.2.2 i
  have γtop : Tendsto γ atTop atTop := by
    refine tendsto_atTop_atTop_of_monotone γs.monotone fun R => ?_
    by_contra hcon
    push_neg at hcon
    obtain ⟨n, hn⟩ := (hSt.eventually (eventually_gt_atTop R)).exists
    have hsub : ∀ i, γ i ∈ gE Y l n := fun i => by
      obtain ⟨m, hm⟩ := (G i).2
      exact low n (max n m) (le_max_left _ _) _ (mono (le_max_right _ _) hm) ((hcon i).trans hn)
    exact Set.infinite_range_of_injective γs.injective ((gE Y l n).finite_toSet.subset (by rintro _ ⟨i, rfl⟩; exact hsub i))
  have idx : ∀ N, ∃ n, gS l n ≤ γ N ∧ γ N < gS l (n+1) := by
    intro N
    have hex : ∃ n, γ N < gS l n := (hSt.eventually (eventually_gt_atTop (γ N))).exists
    have h0 : Nat.find hex ≠ 0 := by
      intro h
      have := Nat.find_spec hex
      rw [h] at this
      have e : gS l 0 = 0 := by simp [gS]
      linarith [γ0 N]
    refine ⟨Nat.find hex - 1, not_lt.1 (Nat.find_min hex (by omega)), ?_⟩
    rw [Nat.sub_add_cancel (by omega)]; exact Nat.find_spec hex
  choose ix ix1 ix2 using idx
  have ixt : Tendsto ix atTop atTop := by
    rw [tendsto_atTop]
    intro m
    filter_upwards [γtop.eventually (eventually_gt_atTop (gS l m))] with N hN
    by_contra h
    have := hSm (show ix N + 1 ≤ m by omega)
    linarith [ix2 N]
  have ratio : Tendsto (fun n => gS l (n+1) / gS l n) atTop (𝓝 1) := by
    have := hlS.const_add 1
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : 0 < gS l n := lt_of_lt_of_le (by exact_mod_cast hn) (hSn n)
    have e : gS l (n+1) = gS l n + l n := Finset.sum_range_succ _ _
    rw [e]; field_simp
  have main : ∀ j < k, ∀ a b : Fin j → ℝ, (∀ i, a i ≤ b i) → Tendsto (fun N => ((tS a b (Finset.univ.image fun i : Fin N => γ i)).card : ℝ) / γ N) atTop (𝓝 (∏ i, (b i - a i))) := by
    intro j hj a b hab
    have L := glue_lim Y l q g k hl hq1 hqm hc hql j hj a b _ (hT j hj a b hab)
    have lo : Tendsto (fun n => ((tS a b (gE Y l n)).card : ℝ) / gS l n / (gS l (n+1) / gS l n)) atTop (𝓝 (∏ i, (b i - a i))) := by
      have := L.div ratio one_ne_zero
      rw [div_one] at this; exact this
    have hi : Tendsto (fun n => ((tS a b (gE Y l (n+1))).card : ℝ) / gS l (n+1) * (gS l (n+1) / gS l n)) atTop (𝓝 (∏ i, (b i - a i))) := by
      simpa using (L.comp (tendsto_add_atTop_nat 1)).mul ratio
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (lo.comp ixt) (hi.comp ixt) ?_ ?_
    all_goals
      filter_upwards [ixt.eventually (eventually_gt_atTop 0)] with N hN
      have p1 : 0 < gS l (ix N) := lt_of_lt_of_le (by exact_mod_cast hN) (hSn _)
      have p2 := ix1 N
      have p3 := ix2 N
      have pγ : 0 < γ N := by linarith
      have pS : 0 < gS l (ix N + 1) := by linarith
      simp only [Function.comp]
    · have s1 : gE Y l (ix N) ⊆ Finset.univ.image fun i : Fin N => γ i := by
        intro x hx
        have := (inv (ix N)).2.1 x hx
        have hq0 : 0 < 1/q (ix N) := one_div_pos.2 (by linarith [hq1 (ix N)])
        obtain ⟨i, hi, e⟩ := surj N x ⟨_, hx⟩ (by linarith)
        exact Finset.mem_image.2 ⟨⟨i, hi⟩, Finset.mem_univ _, e⟩
      have c1 := (Nat.cast_le (α := ℝ)).2 (Finset.card_le_card (tS_mono a b s1))
      have : ((tS a b (gE Y l (ix N))).card : ℝ) / gS l (ix N) / (gS l (ix N+1) / gS l (ix N)) = ((tS a b (gE Y l (ix N))).card : ℝ) / gS l (ix N+1) := by
        field_simp
      rw [this]; gcongr
    · have s1 : (Finset.univ.image fun i : Fin N => γ i) ⊆ gE Y l (ix N + 1) := by
        intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨m, hm⟩ := (G i).2
        exact low _ (max (ix N + 1) m) (le_max_left _ _) _ (mono (le_max_right _ _) hm) ((γs i.2).trans p3)
      have c1 := (Nat.cast_le (α := ℝ)).2 (Finset.card_le_card (tS_mono a b s1))
      have : ((tS a b (gE Y l (ix N+1))).card : ℝ) / gS l (ix N+1) * (gS l (ix N+1) / gS l (ix N)) = ((tS a b (gE Y l (ix N+1))).card : ℝ) / gS l (ix N) := by
        field_simp
      rw [this]; gcongr
  have dens : Tendsto (fun N : ℕ => (N:ℝ) / γ N) atTop (𝓝 1) := by
    have := main 0 hk (fun _ => 0) (fun _ => 0) (fun _ => le_rfl)
    simp only [Finset.univ_eq_empty, Finset.prod_empty] at this
    refine this.congr fun N => ?_
    rw [← cnt]
    congr 2
    haveI : Subsingleton (Fin (0+1)) := inferInstanceAs (Subsingleton (Fin 1))
    rw [Finset.filter_true_of_mem (fun v _ => ⟨Function.injective_of_subsingleton v, fun i => i.elim0⟩)]
    simp
  have dens' : Tendsto (fun N : ℕ => γ N / (N:ℝ)) atTop (𝓝 1) := by
    simpa using dens.inv₀ one_ne_zero
  refine ⟨γ, ⟨γs, γ0, ?_, ?_⟩, fun n => by have := nx2 (G n); show (nx (G n)).1 - (G n).1 ≤ g; linarith⟩
  · have := dens'.mul (tendsto_natCast_div_add_atTop (1:ℝ))
    rw [one_mul] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have : (N:ℝ) ≠ 0 := by positivity
    field_simp
  · intro j _ hj a b hab
    have := (main j hj a b hab).mul dens'
    rw [mul_one] at this
    refine this.congr' ?_
    filter_upwards [γtop.eventually (eventually_gt_atTop 0)] with N hN
    unfold corr
    rw [cnt]; field_simp


noncomputable def vV {j : ℕ} (a b : Fin j → ℝ) (N q : ℕ) : Finset (Fin (j+1) → ℕ) :=
  (Fintype.piFinset fun _ => Finset.range N).filter fun v => Function.Injective v ∧ ∀ i : Fin j, (v i.succ : ℝ)/q - (v 0 : ℝ)/q ∈ Set.Ioc (a i) (b i)

lemma word_T {j : ℕ} (a b : Fin j → ℝ) (N q : ℕ) (hq : 0 < q) (y : Finset ℕ) (hy : y ⊆ Finset.range N) :
    (tS a b (y.image fun x : ℕ => (x:ℝ)/q)).card = ((vV a b N q).filter fun v => Finset.univ.image v ⊆ y).card := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hinj : Function.Injective fun x : ℕ => (x:ℝ)/q := fun x x' h => by
    have := (div_left_inj' hq'.ne').1 h; exact_mod_cast this
  symm
  refine Finset.card_bij (fun v _ i => (v i : ℝ)/q) ?_ ?_ ?_
  · intro v hv
    simp only [vV, Finset.mem_filter] at hv
    rw [mem_tS]
    exact ⟨fun i => Finset.mem_image_of_mem _ (hv.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))), hinj.comp hv.1.2.1, hv.1.2.2⟩
  · intro v _ v' _ h
    funext i; exact hinj (congrFun h i)
  · intro v hv
    rw [mem_tS] at hv
    have : ∀ i, ∃ x ∈ y, (x:ℝ)/q = v i := fun i => Finset.mem_image.1 (hv.1 i)
    choose w hw1 hw2 using this
    refine ⟨w, ?_, funext hw2⟩
    simp only [vV, Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨⟨fun i => hy (hw1 i), fun x x' h => hv.2.1 (by rw [← hw2, ← hw2, h]), fun i => by rw [hw2, hw2]; exact hv.2.2 i⟩, ?_⟩
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
    exact hw1 i

lemma word_sum {j k : ℕ} (hj : j < k) (a b : Fin j → ℝ) (N q : ℕ) (hq : 0 < q) (F : Finset ℕ → ℚ)
    (hF : ∀ A ⊆ Finset.range N, A.card ≤ k → ∑ y ∈ (Finset.range N).powerset.filter (fun y => A ⊆ y), F y = (1/(q:ℚ))^A.card) :
    ∑ y ∈ (Finset.range N).powerset, F y * ((tS a b (y.image fun x : ℕ => (x:ℝ)/q)).card : ℚ) = (vV a b N q).card * (1/(q:ℚ))^(j+1) := by
  have h1 : ∀ y ∈ (Finset.range N).powerset, F y * ((tS a b (y.image fun x : ℕ => (x:ℝ)/q)).card : ℚ) = ∑ v ∈ vV a b N q, if Finset.univ.image v ⊆ y then F y else 0 := by
    intro y hy
    rw [word_T a b N q hq y (Finset.mem_powerset.1 hy), ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun v hv => ?_
  simp only [vV, Finset.mem_filter, Fintype.mem_piFinset] at hv
  have hc : (Finset.univ.image v).card = j+1 := by
    rw [Finset.card_image_of_injective _ hv.2.1]; simp
  rw [← Finset.sum_filter, hF _ (fun x hx => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx; exact hv.1 i) (by rw [hc]; omega), hc]

lemma inj_count : ∀ (j : ℕ) (D : Fin j → Finset ℤ) (X : Finset ℤ),
    ∏ i, ((D i).card - (X.card + j)) ≤ ((Fintype.piFinset D).filter fun f => Function.Injective f ∧ ∀ i, f i ∉ X).card := by
  intro j
  induction j with
  | zero =>
    intro D X
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    refine Finset.card_pos.2 ⟨fun i => i.elim0, ?_⟩
    simp only [Finset.mem_filter, Fintype.mem_piFinset]
    exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ j ih =>
    intro D X
    have h1 : (((D 0) \ X).sigma fun d => (Fintype.piFinset (fun i : Fin j => D i.succ)).filter fun f => Function.Injective f ∧ ∀ i, f i ∉ insert d X).card ≤ ((Fintype.piFinset D).filter fun f => Function.Injective f ∧ ∀ i, f i ∉ X).card := by
      refine Finset.card_le_card_of_injOn (fun p => (Fin.cons p.1 p.2 : Fin (j+1) → ℤ)) ?_ ?_
      · rintro ⟨d, f⟩ hp
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_sdiff, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_insert, not_or] at hp ⊢
        obtain ⟨⟨d1, d2⟩, f1, f2, f3⟩ := hp
        refine ⟨fun i => ?_, ?_, fun i => ?_⟩
        · refine Fin.cases ?_ (fun i => ?_) i
          · simpa using d1
          · simpa using f1 i
        · rw [Fin.cons_injective_iff]
          exact ⟨by rintro ⟨i, hi⟩; exact (f3 i).1 hi, f2⟩
        · refine Fin.cases ?_ (fun i => ?_) i
          · simpa using d2
          · simpa using (f3 i).2
      · rintro ⟨d, f⟩ _ ⟨d', f'⟩ _ h
        have h0 := congrFun h 0
        simp only [Fin.cons_zero] at h0
        subst h0
        have : f = f' := by
          funext i; have := congrFun h i.succ; simpa using this
        subst this; rfl
    refine le_trans ?_ h1
    rw [Finset.card_sigma, Fin.prod_univ_succ]
    have h2 : ∀ d ∈ (D 0) \ X, ∏ i : Fin j, ((D i.succ).card - (X.card + (j+1))) ≤ ((Fintype.piFinset (fun i : Fin j => D i.succ)).filter fun f => Function.Injective f ∧ ∀ i, f i ∉ insert d X).card := by
      intro d hd
      have := ih (fun i => D i.succ) (insert d X)
      rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hd).2] at this
      refine le_trans (le_of_eq ?_) this
      refine Finset.prod_congr rfl fun i _ => ?_
      congr 1; ring
    have h3 := Finset.card_nsmul_le_sum _ _ _ h2
    refine le_trans ?_ h3
    rw [smul_eq_mul]
    refine Nat.mul_le_mul_right _ ?_
    have := Finset.le_card_sdiff X (D 0)
    omega

lemma V_bd {j : ℕ} (a b : Fin j → ℝ) (N q e : ℕ) (hq : 0 < q) (he : ∀ i, -(e:ℝ) ≤ a i * q ∧ b i * q ≤ e) :
    (vV a b N q).card ≤ N * ∏ i, (⌊b i * q⌋ - ⌊a i * q⌋).toNat ∧
    (N - 2*e) * ∏ i, ((⌊b i * q⌋ - ⌊a i * q⌋).toNat - (j+1)) ≤ (vV a b N q).card := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have test : ∀ (x y : ℕ) (i : Fin j), ((x:ℝ)/q - (y:ℝ)/q ∈ Set.Ioc (a i) (b i)) ↔ ((x:ℤ) - y ∈ Finset.Ioc ⌊a i * q⌋ ⌊b i * q⌋) := by
    intro x y i
    rw [← sub_div, Set.mem_Ioc, Finset.mem_Ioc, lt_div_iff₀ hq', div_le_iff₀ hq', Int.floor_lt, Int.le_floor]
    push_cast; rfl
  constructor
  · have : (Finset.range N ×ˢ Fintype.piFinset fun i : Fin j => Finset.Ioc ⌊a i * q⌋ ⌊b i * q⌋).card = N * ∏ i, (⌊b i * q⌋ - ⌊a i * q⌋).toNat := by
      rw [Finset.card_product, Fintype.card_piFinset]; simp
    rw [← this]
    refine Finset.card_le_card_of_injOn (fun v => (v 0, fun i => (v i.succ : ℤ) - v 0)) ?_ ?_
    · intro v hv
      simp only [vV, Finset.coe_filter, Set.mem_setOf_eq, Fintype.mem_piFinset] at hv
      simp only [Finset.mem_coe, Finset.mem_product, Fintype.mem_piFinset]
      exact ⟨hv.1 0, fun i => (test _ _ i).1 (hv.2.2 i)⟩
    · intro v _ v' _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h0, h1⟩ := h
      funext i
      refine Fin.cases h0 (fun i => ?_) i
      have := congrFun h1 i
      omega
  · have h1 := inj_count j (fun i => Finset.Ioc ⌊a i * q⌋ ⌊b i * q⌋) {0}
    simp only [Int.card_Ioc, Finset.card_singleton] at h1
    have h2 := Nat.mul_le_mul_left (N - 2*e) h1
    rw [show ∀ j, 1 + j = j + 1 from fun j => by ring] at h2
    refine h2.trans ?_
    have : (Finset.Ico e (N-e)).card = N - 2*e := by rw [Nat.card_Ico]; omega
    rw [← this, ← Finset.card_product]
    have hr : ∀ i : Fin j, ∀ z ∈ Finset.Ioc ⌊a i * q⌋ ⌊b i * q⌋, -(e:ℤ) ≤ z ∧ z ≤ e := by
      intro i z hz
      rw [Finset.mem_Ioc, Int.floor_lt, Int.le_floor] at hz
      have := he i
      constructor
      · have : (-(e:ℝ)) ≤ z := by linarith
        exact_mod_cast this
      · have : (z:ℝ) ≤ e := by linarith
        exact_mod_cast this
    refine Finset.card_le_card_of_injOn (fun p => (Fin.cons p.1 (fun i => ((p.1:ℤ) + p.2 i).toNat) : Fin (j+1) → ℕ)) ?_ ?_
    · rintro ⟨x, f⟩ hp
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Ico, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton] at hp
      obtain ⟨⟨x1, x2⟩, f1, f2, f3⟩ := hp
      have hz : ∀ i, (((x:ℤ) + f i).toNat : ℤ) = x + f i := fun i => Int.toNat_of_nonneg (by have := hr i _ (f1 i); omega)
      simp only [vV, Finset.coe_filter, Set.mem_setOf_eq, Fintype.mem_piFinset]
      refine ⟨fun i => ?_, ?_, fun i => ?_⟩
      · refine Fin.cases ?_ (fun i => ?_) i
        · simp only [Fin.cons_zero, Finset.mem_range]; omega
        · simp only [Fin.cons_succ, Finset.mem_range]
          have := hr i _ (f1 i); have := hz i; omega
      · rw [Fin.cons_injective_iff]
        constructor
        · rintro ⟨i, hi⟩
          have := hz i; have := f3 i
          dsimp only at hi; omega
        · intro i i' h
          have := hz i; have := hz i'
          dsimp only at h
          exact f2 (by omega)
      · simp only [Fin.cons_succ, Fin.cons_zero]
        rw [test, hz i]
        have := f1 i
        rwa [add_sub_cancel_left]
    · rintro ⟨x, f⟩ hp ⟨x', f'⟩ hp' h
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Ico, Finset.mem_filter, Fintype.mem_piFinset] at hp hp'
      have h0 := congrFun h 0
      simp only [Fin.cons_zero] at h0
      subst h0
      have : f = f' := by
        funext i
        have := congrFun h i.succ
        simp only [Fin.cons_succ] at this
        have := hr i _ (hp.2.1 i); have := hr i _ (hp'.2.1 i)
        omega
      subst this; rfl

lemma V_lim {j : ℕ} (a b : Fin j → ℝ) (hab : ∀ i, a i ≤ b i) (N q : ℕ → ℕ) (hq : ∀ n, 0 < q n) (hN : ∀ n, 0 < N n)
    (hqt : Tendsto (fun n => (q n : ℝ)) atTop atTop) (hqN : Tendsto (fun n => (q n : ℝ) / N n) atTop (𝓝 0)) :
    Tendsto (fun n => ((vV a b (N n) (q n)).card : ℝ) / (q n ^ j * N n)) atTop (𝓝 (∏ i, (b i - a i))) := by
  obtain ⟨D, hD⟩ : ∃ D : ℕ, ∀ i, |a i| + |b i| ≤ D := by
    obtain ⟨D, hD⟩ := exists_nat_ge (∑ i, (|a i| + |b i|))
    exact ⟨D, fun i => (Finset.single_le_sum (f := fun i => |a i| + |b i|) (fun _ _ => by positivity) (Finset.mem_univ i)).trans hD⟩
  have bd := fun n => V_bd a b (N n) (q n) (D * q n) (hq n) (fun i => by
    have h1 := hD i
    have hq' : (0:ℝ) < q n := by exact_mod_cast hq n
    have := neg_abs_le (a i); have := abs_nonneg (b i); have := le_abs_self (b i); have := abs_nonneg (a i)
    push_cast
    constructor
    · rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (by linarith) hq'.le
    · exact mul_le_mul_of_nonneg_right (by linarith) hq'.le)
  have qinv : Tendsto (fun n => 1/(q n : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hqt
  have m1 : ∀ i n, ((⌊b i * q n⌋ - ⌊a i * q n⌋).toNat : ℝ) ≤ (b i - a i) * q n + 1 := by
    intro i n
    have hq' : (0:ℝ) < q n := by exact_mod_cast hq n
    have h1 : ⌊a i * q n⌋ ≤ ⌊b i * q n⌋ := Int.floor_le_floor (mul_le_mul_of_nonneg_right (hab i) hq'.le)
    have h2 : (((⌊b i * q n⌋ - ⌊a i * q n⌋).toNat : ℤ) : ℝ) = ⌊b i * q n⌋ - ⌊a i * q n⌋ := by
      rw [Int.toNat_of_nonneg (by omega)]; push_cast; ring
    have := Int.floor_le (b i * q n); have := Int.lt_floor_add_one (a i * q n)
    rw [Int.cast_natCast] at h2
    rw [h2]; nlinarith
  have m2 : ∀ i n, (b i - a i) * q n - (j+2) ≤ (((⌊b i * q n⌋ - ⌊a i * q n⌋).toNat - (j+1) : ℕ) : ℝ) := by
    intro i n
    have hq' : (0:ℝ) < q n := by exact_mod_cast hq n
    have h1 : ⌊a i * q n⌋ ≤ ⌊b i * q n⌋ := Int.floor_le_floor (mul_le_mul_of_nonneg_right (hab i) hq'.le)
    have h2 : (((⌊b i * q n⌋ - ⌊a i * q n⌋).toNat : ℤ) : ℝ) = ⌊b i * q n⌋ - ⌊a i * q n⌋ := by
      rw [Int.toNat_of_nonneg (by omega)]; push_cast; ring
    have := Int.floor_le (a i * q n); have := Int.lt_floor_add_one (b i * q n)
    rw [Int.cast_natCast] at h2
    have h3 : (((⌊b i * q n⌋ - ⌊a i * q n⌋).toNat : ℕ) : ℝ) ≤ (((⌊b i * q n⌋ - ⌊a i * q n⌋).toNat - (j+1) : ℕ) : ℝ) + (j+1) := by
      exact_mod_cast (by omega)
    rw [h2] at h3; nlinarith
  have up : Tendsto (fun n => ∏ i, ((b i - a i) + 1/(q n:ℝ))) atTop (𝓝 (∏ i, (b i - a i))) := by
    refine tendsto_finset_prod _ fun i _ => ?_
    simpa using qinv.const_add (b i - a i)
  have lo : Tendsto (fun n => (1 - 2*D*((q n:ℝ)/N n)) ⊔ 0) atTop (𝓝 1) := by
    have h := (hqN.const_mul (2*(D:ℝ))).const_sub 1
    have := h.max (tendsto_const_nhds (x := (0:ℝ)))
    simpa using this
  have lo2 : Tendsto (fun n => ∏ i, (((b i - a i) - (j+2)*(1/(q n:ℝ))) ⊔ 0)) atTop (𝓝 (∏ i, (b i - a i))) := by
    refine tendsto_finset_prod _ fun i _ => ?_
    have h := (qinv.const_mul ((j:ℝ)+2)).const_sub (b i - a i)
    have := h.max (tendsto_const_nhds (x := (0:ℝ)))
    rw [mul_zero, sub_zero, max_eq_left (sub_nonneg.2 (hab i))] at this
    exact this
  have lo3 := lo.mul lo2
  rw [one_mul] at lo3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le lo3 up (fun n => ?_) (fun n => ?_)
  · have hq' : (0:ℝ) < q n := by exact_mod_cast hq n
    have hN' : (0:ℝ) < N n := by exact_mod_cast hN n
    have b2 := (Nat.cast_le (α := ℝ)).2 (bd n).2
    dsimp only
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ b2
    rw [Nat.cast_mul, Nat.cast_prod]
    have e1 : ((1 - 2*D*((q n:ℝ)/N n)) ⊔ 0) * N n ≤ ((N n - 2*(D * q n) : ℕ) : ℝ) := by
      rw [max_mul_of_nonneg _ _ hN'.le, zero_mul]
      refine max_le ?_ (Nat.cast_nonneg _)
      have h3 : ((N n : ℕ) : ℝ) ≤ ((N n - 2*(D * q n) : ℕ) : ℝ) + ((2*(D * q n) : ℕ):ℝ) := by exact_mod_cast (by omega)
      push_cast at h3
      have : (1 - 2*D*((q n:ℝ)/N n)) * N n = N n - 2*(D*q n) := by field_simp
      rw [this]; linarith
    have e2 : (∏ i, (((b i - a i) - (j+2)*(1/(q n:ℝ))) ⊔ 0)) * q n ^ j ≤ ∏ i, (((⌊b i * q n⌋ - ⌊a i * q n⌋).toNat - (j+1) : ℕ) : ℝ) := by
      have : (q n : ℝ)^j = ∏ i : Fin j, (q n : ℝ) := by simp
      rw [this, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod (fun i _ => mul_nonneg (le_max_right _ _) hq'.le) fun i _ => ?_
      rw [max_mul_of_nonneg _ _ hq'.le, zero_mul]
      refine max_le ?_ (Nat.cast_nonneg _)
      refine le_trans (le_of_eq ?_) (m2 i n)
      field_simp
    calc _ = (((1 - 2*D*((q n:ℝ)/N n)) ⊔ 0) * N n) * ((∏ i, (((b i - a i) - (j+2)*(1/(q n:ℝ))) ⊔ 0)) * q n ^ j) := by ring
      _ ≤ _ := mul_le_mul e1 e2 (mul_nonneg (Finset.prod_nonneg fun _ _ => le_max_right _ _) (by positivity)) (Nat.cast_nonneg _)
  · have hq' : (0:ℝ) < q n := by exact_mod_cast hq n
    have hN' : (0:ℝ) < N n := by exact_mod_cast hN n
    have b1 := (Nat.cast_le (α := ℝ)).2 (bd n).1
    dsimp only
    rw [div_le_iff₀ (by positivity)]
    refine b1.trans ?_
    rw [Nat.cast_mul, Nat.cast_prod]
    have : (q n : ℝ)^j = ∏ i : Fin j, (q n : ℝ) := by simp
    rw [← mul_assoc, this, ← Finset.prod_mul_distrib, mul_comm]
    refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun i _ => ?_) hN'.le
    refine (m1 i n).trans (le_of_eq ?_)
    field_simp

/-- one word with an extra point at its left end -/
noncomputable def wd (q : ℕ) (y : Finset ℕ) : Finset ℝ := {0} ∪ (y.image fun x : ℕ => (x:ℝ)/q).image fun x => 1/(q:ℝ) + x

lemma wd_cfg (K B u q : ℕ) (hq : 0 < q) (hu : 0 < u) (hK : 0 < K) (hB : K ≤ B) (y : Finset ℕ) (hy : y ⊆ Finset.range (B*u))
    (hr : ∀ i, i + K ≤ B → (y ∩ Finset.Ico (i*u) (i*u+K*u)).Nonempty) :
    BCfg (wd q y) (((B*u+1 : ℕ) : ℝ)/q) q ((K+1)*((u:ℝ)/q)) := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hmem : ∀ x, x ∈ wd q y ↔ x = 0 ∨ ∃ n ∈ y, x = ((n+1 : ℕ):ℝ)/q := by
    intro x
    simp only [wd, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, exists_exists_and_eq_and]
    constructor
    · rintro (h | ⟨n, hn, h⟩)
      · exact Or.inl h
      · right; exact ⟨n, hn, by rw [← h]; push_cast; ring⟩
    · rintro (h | ⟨n, hn, h⟩)
      · exact Or.inl h
      · right; exact ⟨n, hn, by rw [h]; push_cast; ring⟩
  have hmem2 : ∀ x ∈ wd q y, ∃ n : ℕ, n ≤ B*u ∧ x = (n:ℝ)/q := by
    intro x hx
    rcases (hmem x).1 hx with rfl | ⟨n, hn, rfl⟩
    · exact ⟨0, by omega, by simp⟩
    · exact ⟨n+1, by have := Finset.mem_range.1 (hy hn); omega, rfl⟩
  refine ⟨(hmem 0).2 (Or.inl rfl), fun x hx => ?_, fun x hx z hz hxz => ?_, fun x hx0 hx => ?_⟩
  · obtain ⟨n, hn, rfl⟩ := hmem2 x hx
    refine ⟨by positivity, ?_⟩
    rw [← add_div]
    have : (n:ℝ) + 1 ≤ ((B*u+1:ℕ):ℝ) := by exact_mod_cast (by omega)
    gcongr
  · obtain ⟨n, hn, rfl⟩ := hmem2 x hx
    obtain ⟨m, hm, rfl⟩ := hmem2 z hz
    rw [← add_div]
    rw [div_lt_div_iff_of_pos_right hq'] at hxz
    have : n < m := by exact_mod_cast hxz
    have : (n:ℝ) + 1 ≤ m := by exact_mod_cast this
    gcongr
  · have hex : ∃ i : ℕ, x * q < 1 + i*u := by
      obtain ⟨i, hi⟩ := exists_nat_gt (x*q)
      refine ⟨i, ?_⟩
      have : (i:ℝ) ≤ i*u := by exact_mod_cast Nat.le_mul_of_pos_right i hu
      linarith
    set i := Nat.find hex with hi
    have i1 : x * q < 1 + i*u := Nat.find_spec hex
    have i2 : 1 + (i:ℝ)*u ≤ x*q + u := by
      rcases Nat.eq_zero_or_pos i with h | h
      · rw [h]
        have : (1:ℝ) ≤ u := by exact_mod_cast hu
        have : 0 ≤ x * q := by positivity
        push_cast; linarith
      · have := not_lt.1 (Nat.find_min hex (show i - 1 < Nat.find hex by omega))
        rw [Nat.cast_sub h] at this; push_cast at this; linarith
    have eg : x + (K+1)*((u:ℝ)/q) = (x*q + (K+1)*u)/q := by field_simp
    rw [eg]
    by_cases hc : i + K ≤ B
    · right
      obtain ⟨n, hn⟩ := hr i hc
      rw [Finset.mem_inter, Finset.mem_Ico] at hn
      refine ⟨((n+1:ℕ):ℝ)/q, (hmem _).2 (Or.inr ⟨n, hn.1, rfl⟩), ?_, ?_⟩
      · rw [lt_div_iff₀ hq']
        have : ((i*u:ℕ):ℝ) ≤ n := by exact_mod_cast hn.2.1
        push_cast at this ⊢; linarith
      · have : ((n+1:ℕ):ℝ) ≤ ((i*u+K*u:ℕ):ℝ) := by exact_mod_cast hn.2.2
        push_cast at this
        apply div_le_div_of_nonneg_right _ hq'.le
        push_cast; nlinarith
    · left
      apply div_le_div_of_nonneg_right _ hq'.le
      have : ((B*u:ℕ):ℝ) ≤ ((i*u+K*u:ℕ):ℝ) := by
        rw [← add_mul]; exact_mod_cast Nat.mul_le_mul_right u (by omega)
      push_cast at this ⊢; nlinarith

lemma wd_T {j : ℕ} (a b : Fin j → ℝ) (D : ℝ) (hD : 0 ≤ D) (ha : ∀ i, -D ≤ a i) (hb : ∀ i, b i ≤ D) (q : ℕ) (hq : 0 < q) (y : Finset ℕ) (l g : ℝ)
    (hc : BCfg (wd q y) l q g) :
    (tS a b (y.image fun x : ℕ => (x:ℝ)/q)).card ≤ (tS a b (wd q y)).card ∧
    (tS a b (wd q y)).card ≤ (tS a b (y.image fun x : ℕ => (x:ℝ)/q)).card + 2 * (⌊4*D*q⌋₊+1)^(j+1) := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have J := tS_join a b {0} ((y.image fun x : ℕ => (x:ℝ)/q).image fun x => 1/(q:ℝ) + x) (1/q) D _ hD ha hb (fun x hx => by
    rw [Finset.mem_singleton.1 hx]; positivity) (fun x hx => by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.1 hz
    have : 0 ≤ (n:ℝ)/q := by positivity
    linarith) (sep_count _ q hq' hc.sep (1/q) D hD)
  rw [tS_trans] at J
  have h1 : (tS a b {0}).card ≤ 1 := by
    refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
    rw [Fintype.card_piFinset]; simp
  have h2 : 1 ≤ (⌊4*D*q⌋₊+1)^(j+1) := Nat.one_le_pow _ _ (by omega)
  unfold wd
  constructor <;> omega

lemma list_join (q : ℕ) (hq : 0 < q) (l g : ℝ) (hl : 0 < l) (L : List (Finset ℕ)) (hL : ∀ y ∈ L, BCfg (wd q y) l q g) (hne : L ≠ []) :
    ∃ Y : Finset ℝ, BCfg Y (L.length * l) q g ∧ ∀ (j : ℕ) (a b : Fin j → ℝ) (D : ℝ), 0 ≤ D → (∀ i, -D ≤ a i) → (∀ i, b i ≤ D) →
      (L.map fun y => (tS a b (y.image fun x : ℕ => (x:ℝ)/q)).card).sum ≤ (tS a b Y).card ∧
      (tS a b Y).card ≤ (L.map fun y => (tS a b (y.image fun x : ℕ => (x:ℝ)/q)).card).sum + L.length * (3 * (⌊4*D*q⌋₊+1)^(j+1)) := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  induction L with
  | nil => exact absurd rfl hne
  | cons y L ih =>
    have cy := hL y List.mem_cons_self
    by_cases hLe : L = []
    · subst hLe
      refine ⟨wd q y, by simpa using cy, fun j a b D hD ha hb => ?_⟩
      have := wd_T a b D hD ha hb q hq y l g cy
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]
      constructor <;> omega
    · obtain ⟨Y, hY, hT⟩ := ih (fun z hz => hL z (List.mem_cons_of_mem y hz)) hLe
      have cj := cfg_join (wd q y) Y l (L.length * l) q q g hq' le_rfl hl.le (by positivity) ⟨cy.bd, cy.sep, cy.gap⟩ hY
      refine ⟨wd q y ∪ Y.image (fun x => l + x), ⟨Finset.mem_union_left _ cy.zero, ?_, cj.2.1, ?_⟩, fun j a b D hD ha hb => ?_⟩
      · have := cj.1; rw [List.length_cons]; push_cast
        rwa [show ((L.length:ℝ)+1)*l = l + L.length*l by ring]
      · have := cj.2.2; rw [List.length_cons]; push_cast
        rwa [show ((L.length:ℝ)+1)*l = l + L.length*l by ring]
      · have h1 := wd_T a b D hD ha hb q hq y l g cy
        have h2 := hT j a b D hD ha hb
        have J := tS_join a b (wd q y) (Y.image fun x => l + x) l D _ hD ha hb (fun x hx => by
          have := cy.bd x hx; have : 0 < 1/(q:ℝ) := by positivity
          linarith) (fun x hx => by
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
          have := hY.bd z hz; linarith) (sep_count _ q hq' cj.2.1 l D hD)
        rw [tS_trans] at J
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        constructor
        · omega
        · have : (L.length+1) * (3 * (⌊4*D*q⌋₊+1)^(j+1)) = L.length * (3 * (⌊4*D*q⌋₊+1)^(j+1)) + 3 * (⌊4*D*q⌋₊+1)^(j+1) := by ring
          omega


lemma flat_sum (n : Finset ℕ → ℕ) (G : Finset ℕ → ℕ) (l : List (Finset ℕ)) :
    ((l.flatMap fun y => List.replicate (n y) y).map G).sum = (l.map fun y => n y * G y).sum := by
  induction l with
  | nil => simp
  | cons y l ih => simp [List.flatMap_cons, ih]

lemma weights_list (P : Finset (Finset ℕ)) (F : Finset ℕ → ℚ) (h0 : ∀ y, 0 ≤ F y) (h1 : ∑ y ∈ P, F y = 1) :
    ∃ L : List (Finset ℕ), L ≠ [] ∧ (∀ y ∈ L, y ∈ P ∧ F y ≠ 0) ∧ ∀ G : Finset ℕ → ℕ, (((L.map G).sum : ℕ) : ℚ) = L.length * ∑ y ∈ P, F y * G y := by
  set D : ℕ := ∏ y ∈ P, (F y).den with hD
  have hD0 : 0 < D := Finset.prod_pos fun y _ => (F y).den_pos
  let n : Finset ℕ → ℕ := fun y => (F y * D).num.toNat
  have hn : ∀ y ∈ P, (n y : ℚ) = F y * D := by
    intro y hy
    obtain ⟨m, hm⟩ : (F y).den ∣ D := Finset.dvd_prod_of_mem (fun y => (F y).den) hy
    have e : F y * D = (((F y).num * m : ℤ) : ℚ) := by
      rw [hm]; push_cast; rw [← mul_assoc, Rat.mul_den_eq_num]
    have e2 : (F y * D).num = (F y).num * m := by rw [e, Rat.num_intCast]
    have pos : 0 ≤ (F y).num * m := mul_nonneg (Rat.num_nonneg.2 (h0 y)) (Int.natCast_nonneg m)
    have : ((n y : ℤ) : ℚ) = F y * D := by
      simp only [n]; rw [e2, Int.toNat_of_nonneg pos, e]
    exact_mod_cast this
  let L := P.toList.flatMap fun y => List.replicate (n y) y
  have hs : ∀ G : Finset ℕ → ℕ, (((L.map G).sum : ℕ) : ℚ) = D * ∑ y ∈ P, F y * G y := by
    intro G
    rw [flat_sum, Finset.sum_map_toList, Finset.mul_sum]
    push_cast
    exact Finset.sum_congr rfl fun y hy => by rw [hn y hy]; ring
  have hlen : (L.length : ℚ) = D := by
    have := hs fun _ => 1
    simp only [Nat.cast_one, mul_one, h1] at this
    rw [← this]; simp
  refine ⟨L, ?_, ?_, fun G => by rw [hs, hlen]⟩
  · intro h
    have h2 : (0:ℚ) < D := by exact_mod_cast hD0
    rw [h, List.length_nil, Nat.cast_zero] at hlen; linarith
  · intro y hy
    obtain ⟨z, hz, hy2⟩ := List.mem_flatMap.1 hy
    obtain ⟨h3, rfl⟩ := List.mem_replicate.1 hy2
    have hz := Finset.mem_toList.1 hz
    refine ⟨hz, fun h => h3 ?_⟩
    have := hn y hz
    rw [h, zero_mul] at this; exact_mod_cast this

lemma stage_one (k d1 d2 t : ℕ) (B : ℕ) (hk : 1 ≤ k) (h1 : 0 < d1) (h2 : 0 < d2) (ht : 0 < t) (hB : k + 1 ≤ B) (F : Finset ℕ → ℚ) (F0 : ∀ y, 0 ≤ F y)
      (F1 : ∀ y, F y ≠ 0 → ∀ i, i + (k+1) ≤ B → (y ∩ Finset.Ico (i*(d1*t)) (i*(d1*t)+(k+1)*(d1*t))).Nonempty)
      (F2 : ∀ A ⊆ Finset.range (B*(d1*t)), A.card ≤ k → ∑ y ∈ (Finset.range (B*(d1*t))).powerset.filter (fun y => A ⊆ y), F y = (1/((d2*t:ℕ):ℚ))^A.card) :
    ∃ (Y : Finset ℝ) (len : ℕ), 0 < len ∧ BCfg Y (len * (((B*(d1*t)+1:ℕ):ℝ)/(d2*t:ℕ))) (d2*t:ℕ) ((((k+1:ℕ):ℝ)+1)*((d1:ℝ)/d2)) ∧
      ∀ (j : ℕ), j < k → ∀ (a b : Fin j → ℝ) (D : ℝ), 0 ≤ D → (∀ i, -D ≤ a i) → (∀ i, b i ≤ D) →
      len * ((vV a b (B*(d1*t)) (d2*t)).card / ((d2*t:ℕ):ℝ)^(j+1)) ≤ (tS a b Y).card ∧
      ((tS a b Y).card : ℝ) ≤ len * ((vV a b (B*(d1*t)) (d2*t)).card / ((d2*t:ℕ):ℝ)^(j+1)) + len * (3 * (⌊4*D*(d2*t:ℕ)⌋₊+1)^(j+1)) := by
  set q := d2*t with hq
  set u := d1*t with hu
  have hq0 : 0 < q := by positivity
  have hu0 : 0 < u := by positivity
  have hq' : (0:ℝ) < q := by exact_mod_cast hq0
  have hs := F2 ∅ (Finset.empty_subset _) (by simp)
  simp only [Finset.empty_subset, Finset.filter_true, Finset.card_empty, pow_zero] at hs
  obtain ⟨L, L1, L2, L3⟩ := weights_list _ F F0 hs
  have eg : (((k+1:ℕ):ℝ)+1)*((d1:ℝ)/d2) = (((k+1:ℕ):ℝ)+1)*((u:ℝ)/q) := by
    rw [hu, hq]; push_cast
    have : (t:ℝ) ≠ 0 := by positivity
    have : (d2:ℝ) ≠ 0 := by positivity
    field_simp
  obtain ⟨Y, Y1, Y2⟩ := list_join q hq0 (((B*u+1:ℕ):ℝ)/q) ((((k+1:ℕ):ℝ)+1)*((u:ℝ)/q)) (by positivity) L (fun y hy =>
    wd_cfg (k+1) B u q hq0 hu0 (by omega) hB y (Finset.mem_powerset.1 (L2 y hy).1) (F1 y (L2 y hy).2)) L1
  refine ⟨Y, L.length, List.length_pos_iff.2 L1, by rw [eg]; exact Y1, fun j hj a b D hD ha hb => ?_⟩
  obtain ⟨b1, b2⟩ := Y2 j a b D hD ha hb
  have e := L3 fun y => (tS a b (y.image fun x : ℕ => (x:ℝ)/q)).card
  rw [word_sum hj a b (B*u) q hq0 F F2] at e
  have e' : (((L.map fun y => (tS a b (y.image fun x : ℕ => (x:ℝ)/q)).card).sum : ℕ) : ℝ) = L.length * ((vV a b (B*u) q).card / (q:ℝ)^(j+1)) := by
    have cv : ∀ s : ℕ, (s:ℚ) = L.length * ((vV a b (B*u) q).card * (1/(q:ℚ))^(j+1)) → (s:ℝ) = L.length * ((vV a b (B*u) q).card / (q:ℝ)^(j+1)) := by
      intro s e
      have := congrArg (Rat.cast (K := ℝ)) e
      push_cast at this
      rw [this, one_div, inv_pow, div_eq_mul_inv]
    exact cv _ e
  have b1 := (Nat.cast_le (α := ℝ)).2 b1
  have b2 := (Nat.cast_le (α := ℝ)).2 b2
  rw [Nat.cast_add, e'] at b2
  rw [e'] at b1
  refine ⟨b1, b2.trans (le_of_eq ?_)⟩
  push_cast; ring

lemma stage (k d1 d2 : ℕ) (hk : 1 ≤ k) (h1 : 0 < d1) (h2 : 0 < d2)
    (hd : ((k+1:ℕ):ℝ)/2 + 200 * Real.sqrt ((k+1:ℕ) * Real.log (k+1:ℕ)) < (k+1:ℕ) * ((d1:ℝ)/d2)) :
    ∃ (Y : ℕ → Finset ℝ) (l q : ℕ → ℝ), (∀ n, 1 ≤ l n) ∧ (∀ n, 1 ≤ q n) ∧ Monotone q ∧ (∀ n, BCfg (Y n) (l n) (q n) ((((k+1:ℕ):ℝ)+1)*((d1:ℝ)/d2))) ∧
      Tendsto (fun n => q n ^ k / l n) atTop (𝓝 0) ∧
      ∀ j < k, ∀ a b : Fin j → ℝ, (∀ i, a i ≤ b i) → Tendsto (fun n => ((tS a b (Y n)).card : ℝ) / l n) atTop (𝓝 (∏ i, (b i - a i))) := by
  obtain ⟨t0, ht0, hw⟩ := words k hk d1 d2 h1 h2 hd
  let Q : ℕ → ℕ := fun n => d2*(t0+n)
  let B : ℕ → ℕ := fun n => (k+1) + Q n ^ (k+2)
  let N : ℕ → ℕ := fun n => B n * (d1*(t0+n))
  have per : ∀ n, ∃ (Y : Finset ℝ) (len : ℕ), 0 < len ∧ BCfg Y (len * (((N n+1:ℕ):ℝ)/(Q n))) (Q n) ((((k+1:ℕ):ℝ)+1)*((d1:ℝ)/d2)) ∧
      ∀ (j : ℕ), j < k → ∀ (a b : Fin j → ℝ) (D : ℝ), 0 ≤ D → (∀ i, -D ≤ a i) → (∀ i, b i ≤ D) →
      len * ((vV a b (N n) (Q n)).card / ((Q n:ℕ):ℝ)^(j+1)) ≤ (tS a b Y).card ∧
      ((tS a b Y).card : ℝ) ≤ len * ((vV a b (N n) (Q n)).card / ((Q n:ℕ):ℝ)^(j+1)) + len * (3 * (⌊4*D*(Q n:ℕ)⌋₊+1)^(j+1)) := by
    intro n
    obtain ⟨F, F0, F1, F2⟩ := hw (t0+n) (by omega) (B n) (by simp only [B]; omega)
    exact stage_one k d1 d2 (t0+n) (B n) hk h1 h2 (by omega) (by simp only [B]; omega) F F0 F1 F2
  choose Y len hlen hY hT using per
  have Q1 : ∀ n, 1 ≤ Q n := fun n => Nat.mul_pos h2 (by omega)
  have Q1' : ∀ n, (1:ℝ) ≤ Q n := fun n => by exact_mod_cast Q1 n
  have Qn : ∀ n, n ≤ Q n := fun n => (show n ≤ t0+n by omega).trans (Nat.le_mul_of_pos_left _ h2)
  have Qt : Tendsto (fun n => (Q n : ℝ)) atTop atTop := tendsto_atTop_mono (fun n => by exact_mod_cast Qn n) tendsto_natCast_atTop_atTop
  have NQ : ∀ n, Q n ^ (k+2) ≤ N n := fun n => by
    have : B n ≤ N n := Nat.le_mul_of_pos_right _ (Nat.mul_pos h1 (by omega))
    have : Q n ^ (k+2) ≤ B n := by simp only [B]; omega
    omega
  have NQ' : ∀ n, (Q n:ℝ) ^ (k+2) ≤ N n := fun n => by exact_mod_cast NQ n
  have N0 : ∀ n, 0 < N n := fun n => lt_of_lt_of_le (pow_pos (Q1 n) _) (NQ n)
  have qinv : Tendsto (fun n => 1/(Q n : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop Qt
  -- Q^(k+1)/N ≤ 1/Q
  have QN : ∀ n, ∀ i ≤ k+1, (Q n:ℝ)^i / N n ≤ 1/Q n := by
    intro n i hi
    have q0 : (0:ℝ) < Q n := by linarith [Q1' n]
    have n0 : (0:ℝ) < N n := by exact_mod_cast N0 n
    rw [div_le_div_iff₀ n0 q0, one_mul, ← pow_succ]
    exact (pow_le_pow_right₀ (Q1' n) (by omega)).trans (NQ' n)
  have ll : ∀ n, (N n:ℝ)/Q n ≤ len n * (((N n+1:ℕ):ℝ)/(Q n)) := by
    intro n
    have q0 : (0:ℝ) < Q n := by linarith [Q1' n]
    have : (1:ℝ) ≤ len n := by exact_mod_cast hlen n
    calc (N n:ℝ)/Q n ≤ ((N n+1:ℕ):ℝ)/(Q n) := by gcongr; omega
      _ ≤ _ := le_mul_of_one_le_left (by positivity) this
  have l1 : ∀ n, 1 ≤ len n * (((N n+1:ℕ):ℝ)/(Q n)) := by
    intro n
    refine le_trans ?_ (ll n)
    have q0 : (0:ℝ) < Q n := by linarith [Q1' n]
    rw [le_div_iff₀ q0, one_mul]
    refine le_trans ?_ (NQ' n)
    calc (Q n:ℝ) = (Q n:ℝ)^1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (Q1' n) (by omega)
  refine ⟨Y, fun n => len n * (((N n+1:ℕ):ℝ)/(Q n)), fun n => Q n, l1, Q1', fun m n hmn => ?_, hY, ?_, fun j hj a b hab => ?_⟩
  · have : Q m ≤ Q n := Nat.mul_le_mul_left _ (by omega)
    show (Q m:ℝ) ≤ Q n
    exact_mod_cast this
  · refine squeeze_zero (fun n => by positivity) (fun n => ?_) qinv
    have q0 : (0:ℝ) < Q n := by linarith [Q1' n]
    have n0 : (0:ℝ) < N n := by exact_mod_cast N0 n
    calc (Q n:ℝ)^k / (len n * (((N n+1:ℕ):ℝ)/(Q n))) ≤ (Q n:ℝ)^k / ((N n:ℝ)/Q n) := by
          have := ll n; gcongr
      _ = (Q n:ℝ)^(k+1) / N n := by rw [pow_succ]; field_simp
      _ ≤ _ := QN n (k+1) le_rfl
  · obtain ⟨D, hD, haD, hbD⟩ : ∃ D : ℝ, 0 ≤ D ∧ (∀ i, -D ≤ a i) ∧ ∀ i, b i ≤ D := by
      refine ⟨∑ i, (|a i| + |b i|), Finset.sum_nonneg fun _ _ => by positivity, fun i => ?_, fun i => ?_⟩
      · have := Finset.single_le_sum (f := fun i => |a i| + |b i|) (fun _ _ => by positivity) (Finset.mem_univ i)
        have := neg_abs_le (a i); have := abs_nonneg (b i); linarith
      · have := Finset.single_le_sum (f := fun i => |a i| + |b i|) (fun _ _ => by positivity) (Finset.mem_univ i)
        have := le_abs_self (b i); have := abs_nonneg (a i); linarith
    have V := V_lim a b hab N Q Q1 N0 Qt (squeeze_zero (fun n => by positivity) (fun n => by simpa using QN n 1 (by omega)) qinv)
    have Nt : Tendsto N atTop atTop := tendsto_atTop_mono (fun n => (Qn n).trans ((Nat.le_self_pow (by omega) _).trans (NQ n))) tendsto_id
    have r1 : Tendsto (fun n => (N n:ℝ)/((N n:ℝ)+1)) atTop (𝓝 1) := (tendsto_natCast_div_add_atTop (1:ℝ)).comp Nt
    have lo := V.mul r1
    rw [mul_one] at lo
    have hi := lo.add (qinv.const_mul (3*(4*D+1)^(j+1)))
    rw [mul_zero, add_zero] at hi
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi (fun n => ?_) (fun n => ?_)
    all_goals
      have q0 : (0:ℝ) < Q n := by linarith [Q1' n]
      have n0 : (0:ℝ) < N n := by exact_mod_cast N0 n
      have len0 : (0:ℝ) < len n := by exact_mod_cast hlen n
      obtain ⟨T1, T2⟩ := hT n j hj a b D hD haD hbD
      have eq1 : ((vV a b (N n) (Q n)).card : ℝ) / ((Q n:ℝ)^j * N n) * ((N n:ℝ)/((N n:ℝ)+1)) * (len n * (((N n+1:ℕ):ℝ)/(Q n))) = len n * ((vV a b (N n) (Q n)).card / ((Q n:ℕ):ℝ)^(j+1)) := by
        rw [pow_succ]; push_cast; field_simp
      have ln0 : 0 < len n * (((N n+1:ℕ):ℝ)/(Q n)) := by positivity
      dsimp only
    · rw [le_div_iff₀ ln0, eq1]; exact T1
    · rw [div_le_iff₀ ln0, add_mul, eq1]
      refine T2.trans (add_le_add le_rfl ?_)
      have f1 := Nat.floor_le (show 0 ≤ 4*D*(Q n:ℝ) by positivity)
      have f2 : ((⌊4*D*(Q n:ℝ)⌋₊:ℝ)+1)^(j+1) ≤ (4*D+1)^(j+1) * (Q n:ℝ)^(j+1) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by nlinarith [Q1' n]) _
      have f3 : (Q n:ℝ)^(j+1) ≤ 1/(Q n:ℝ) * (((N n+1:ℕ):ℝ)/(Q n)) := by
        have e : 1/(Q n:ℝ) * (((N n+1:ℕ):ℝ)/(Q n)) = ((N n+1:ℕ):ℝ)/(Q n:ℝ)^2 := by field_simp
        rw [e, le_div_iff₀ (by positivity), ← pow_add]
        calc (Q n:ℝ)^(j+1+2) ≤ (Q n:ℝ)^(k+2) := pow_le_pow_right₀ (Q1' n) (by omega)
          _ ≤ N n := NQ' n
          _ ≤ _ := by push_cast; linarith
      calc (len n:ℝ) * (3 * ((⌊4*D*(Q n:ℝ)⌋₊:ℝ)+1)^(j+1)) ≤ len n * (3 * ((4*D+1)^(j+1) * (1/(Q n:ℝ) * (((N n+1:ℕ):ℝ)/(Q n))))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (f2.trans (mul_le_mul_of_nonneg_left f3 (by positivity))) (by norm_num)) len0.le
        _ = _ := by ring

lemma slow (l : ℕ → ℝ) (hl : ∀ n, 1 ≤ l n) : ∃ φ : ℕ → ℕ, Monotone φ ∧ Tendsto φ atTop atTop ∧
    Tendsto (fun n => l (φ n) / gS (fun i => l (φ i)) n) atTop (𝓝 0) := by
  let Pr : ℕ → ℕ → Prop := fun n m => ∀ m' ≤ m, l m' * m' ≤ n
  let φ : ℕ → ℕ := fun n => Nat.findGreatest (Pr n) n
  have hP : ∀ n, Pr n (φ n) := fun n => Nat.findGreatest_spec (P := Pr n) (m := 0) (Nat.zero_le _) (fun m' hm' => by
    have : m' = 0 := by omega
    subst this; simp)
  have hm : Monotone φ := fun n n' h => by
    refine Nat.le_findGreatest ((Nat.findGreatest_le n).trans h) fun m' hm' => (hP n m' hm').trans (by exact_mod_cast h)
  have ht : Tendsto φ atTop atTop := by
    refine tendsto_atTop_atTop_of_monotone hm fun m => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (∑ m' ∈ Finset.range (m+1), l m' * m')
    refine ⟨max n m, Nat.le_findGreatest (le_max_right _ _) fun m' hm' => ?_⟩
    have h1 : l m' * m' ≤ ∑ m' ∈ Finset.range (m+1), l m' * m' :=
      Finset.single_le_sum (f := fun m' : ℕ => l m' * m') (fun i _ => mul_nonneg (by linarith [hl i]) (Nat.cast_nonneg i)) (Finset.mem_range.2 (by omega))
    exact (h1.trans hn).trans (by exact_mod_cast le_max_left n m)
  refine ⟨φ, hm, ht, ?_⟩
  have hSn : ∀ n : ℕ, (n:ℝ) ≤ gS (fun i => l (φ i)) n := fun n => by
    have := Finset.card_nsmul_le_sum (Finset.range n) (fun i => l (φ i)) 1 (fun i _ => hl _)
    simpa [gS] using this
  have h0 : Tendsto (fun n => 1/(φ n : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ht)
  refine squeeze_zero' ?_ ?_ h0
  · filter_upwards with n
    have := hSn n; have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    exact div_nonneg (by linarith [hl (φ n)]) (by linarith)
  · filter_upwards [ht.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with n h1 h2
    have h1' : (0:ℝ) < φ n := by exact_mod_cast h1
    have h2' : (0:ℝ) < n := by exact_mod_cast h2
    rw [div_le_div_iff₀ (by linarith [hSn n]) h1', one_mul]
    exact (hP n _ le_rfl).trans (hSn n)

lemma upper_bound : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 2 ≤ k →
      (∃ γ : ℕ → ℝ, poisson γ k ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        γ (n+1) - γ n ≤ (k : ℝ)/2 + C * Real.sqrt (k * Real.log k)) := by
  refine ⟨1000, by norm_num, fun k hk => ?_⟩
  set lam := ((k+1:ℕ):ℝ)/2 + 200 * Real.sqrt ((k+1:ℕ) * Real.log (k+1:ℕ)) with hlam
  have hK : (0:ℝ) < ((k+1:ℕ):ℝ) := by positivity
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hlam0 : 0 < lam := by positivity
  obtain ⟨δ, hδ1, hδ2⟩ := exists_rat_btwn (show lam/((k+1:ℕ):ℝ) < (lam+1)/((k+1:ℕ):ℝ) by gcongr; linarith)
  have hδ0 : 0 < δ := by
    have : (0:ℝ) < δ := lt_trans (by positivity) hδ1
    exact_mod_cast this
  have hδe : (δ:ℝ) = ((δ.num.toNat:ℕ):ℝ)/(δ.den:ℝ) := by
    have h1 : ((δ.num.toNat:ℕ):ℤ) = δ.num := Int.toNat_of_nonneg (Rat.num_nonneg.2 hδ0.le)
    have h2 : (δ:ℝ) = (δ.num:ℝ)/(δ.den:ℝ) := Rat.cast_def δ
    rw [h2, ← h1]; push_cast; rfl
  obtain ⟨Y, l, q, l1, q1, qm, hY, hql, hT⟩ := stage k δ.num.toNat δ.den (by omega) (by have := Rat.num_pos.2 hδ0; omega) δ.den_pos (by
    rw [← hδe]; rw [div_lt_iff₀ hK] at hδ1; linarith)
  obtain ⟨φ, φm, φt, hφ⟩ := slow l l1
  obtain ⟨γ, hγ, hgap⟩ := glue (fun n => Y (φ n)) (fun n => l (φ n)) (fun n => q (φ n)) _ k (by omega) (fun n => l1 _) (fun n => q1 _) (qm.comp φm)
    (fun n => hY _) (hql.comp φt) hφ (fun j hj a b hab => (hT j hj a b hab).comp φt)
  refine ⟨γ, hγ, 0, fun n _ => (hgap n).trans ?_⟩
  rw [← hδe]
  have hl2 := Real.log_two_gt_d9
  have hlk : Real.log 2 ≤ Real.log k := Real.log_le_log (by norm_num) hk'
  set x := Real.sqrt (k * Real.log k) with hx
  have hxx : x^2 = k * Real.log k := Real.sq_sqrt (by have : 0 ≤ Real.log k := by linarith
                                                      positivity)
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hx1 : 1 ≤ x := by
    by_contra h; push_neg at h
    nlinarith
  have hs : Real.sqrt ((k+1:ℕ) * Real.log (k+1:ℕ)) ≤ 2*x := by
    rw [Real.sqrt_le_left (by linarith)]
    have h1 : Real.log ((k+1:ℕ):ℝ) ≤ 2 * Real.log k := by
      have : 2 * Real.log k = Real.log ((k:ℝ)^2) := by rw [Real.log_pow]; norm_num
      rw [this]; apply Real.log_le_log hK; push_cast; nlinarith
    have h2 : ((k+1:ℕ):ℝ) ≤ 2*k := by push_cast; linarith
    have h3 : 0 ≤ Real.log ((k+1:ℕ):ℝ) := Real.log_nonneg (by push_cast; linarith)
    calc _ ≤ (2*(k:ℝ)) * (2 * Real.log k) := mul_le_mul h2 h1 h3 (by linarith)
      _ = 4 * x^2 := by rw [hxx]; ring
      _ = _ := by ring
  have hKs : Real.sqrt ((k+1:ℕ) * Real.log (k+1:ℕ)) ≤ ((k+1:ℕ):ℝ) := by
    rw [Real.sqrt_le_left hK.le, sq]
    exact mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos hK).trans (by linarith)) hK.le
  rw [lt_div_iff₀ hK] at hδ2
  have hδ3 : (δ:ℝ) ≤ 202 := by
    have h1 : (1:ℝ) ≤ ((k+1:ℕ):ℝ) := by push_cast; linarith
    have : (δ:ℝ) * ((k+1:ℕ):ℝ) ≤ 202 * ((k+1:ℕ):ℝ) := by linarith
    exact le_of_mul_le_mul_right this hK
  have e : (((k+1:ℕ):ℝ)+1) * (δ:ℝ) = δ * ((k+1:ℕ):ℝ) + δ := by ring
  rw [e]
  have : lam ≤ k/2 + 1/2 + 200*(2*x) := by rw [hlam]; push_cast at hs ⊢; linarith
  linarith

end Prove2MePoissonOrders.Proof_finite_order_gaps

open Prove2MePoissonOrders.Proof_finite_order_gaps

theorem Prove2MePoissonOrders.finite_order_gaps :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 2 ≤ k →
      (∃ γ : ℕ → ℝ, poisson γ k ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        γ (n+1) - γ n ≤ (k : ℝ)/2 + C * Real.sqrt (k * Real.log k)) ∧
      (∀ γ : ℕ → ℝ, poisson γ k → ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n : ℕ,
        N ≤ n ∧ (↑((k+1)/2) : ℝ) - ε < γ (n+1) - γ n) := by
  obtain ⟨C, hC, h⟩ := upper_bound
  exact ⟨C, hC, fun k hk => ⟨h k hk, fun γ hp ε hε N => lower_bound k hk γ hp ε hε N⟩⟩
