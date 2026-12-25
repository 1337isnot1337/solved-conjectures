-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeFerroniHigashitaniInteriorEhrhart.Proof_unbounded_ratio.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeFerroniHigashitaniInteriorEhrhart

open Prove2MeFerroniHigashitaniInteriorEhrhart

open scoped BigOperators

namespace Prove2MeFerroniHigashitaniInteriorEhrhart.Proof_unbounded_ratio

abbrev TT (m : ℕ) := Fin 5 × Fin 3 × Fin m
abbrev Idx (m : ℕ) := Fin 5 ⊕ TT m
abbrev JJ (m : ℕ) := Unit ⊕ Fin 5 ⊕ TT m ⊕ TT m

def wt (A : Type) [CommRing A] (c : Fin 3) : A := if c = 0 then 1 else 2

def ss {A : Type} [CommRing A] {m d : ℕ} (e : Idx m ≃ Fin d) (k : A) (x : Fin d → A) : A :=
  k - ∑ i : Fin 5, x (e (Sum.inl i))

def FF {A : Type} [CommRing A] {m d : ℕ} (e : Idx m ≃ Fin d) (k : A) (x : Fin d → A) : JJ m → A
  | Sum.inl _ => ss e k x
  | Sum.inr (Sum.inl i) => ss e k x + 6 * x (e (Sum.inl i))
  | Sum.inr (Sum.inr (Sum.inl t)) => ss e k x + 6 * x (e (Sum.inr t))
  | Sum.inr (Sum.inr (Sum.inr t)) =>
      ss e k x + 6 * wt A t.2.1 * x (e (Sum.inl t.1)) - 6 * x (e (Sum.inr t))

lemma ss_add {A : Type} [CommRing A] {m d : ℕ} (e : Idx m ≃ Fin d) (k k' : A) (x x' : Fin d → A) :
    ss e (k + k') (x + x') = ss e k x + ss e k' x' := by
  simp only [ss, Pi.add_apply, Finset.sum_add_distrib]; ring

lemma ss_smul {A : Type} [CommRing A] {m d : ℕ} (e : Idx m ≃ Fin d) (c k : A) (x : Fin d → A) :
    ss e (c * k) (c • x) = c * ss e k x := by
  simp only [ss, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring

lemma FF_add {A : Type} [CommRing A] {m d : ℕ} (e : Idx m ≃ Fin d) (k k' : A) (x x' : Fin d → A)
    (j : JJ m) : FF e (k + k') (x + x') j = FF e k x j + FF e k' x' j := by
  rcases j with _ | _ | _ | _ <;> simp only [FF, ss_add, Pi.add_apply] <;> ring

lemma FF_smul {A : Type} [CommRing A] {m d : ℕ} (e : Idx m ≃ Fin d) (c k : A) (x : Fin d → A)
    (j : JJ m) : FF e (c * k) (c • x) j = c * FF e k x j := by
  rcases j with _ | _ | _ | _ <;> simp only [FF, ss_smul, Pi.smul_apply, smul_eq_mul] <;> ring

lemma FF_zero {A : Type} [CommRing A] {m d : ℕ} (e : Idx m ≃ Fin d) (k : A)
    (j : JJ m) : FF e k 0 j = k := by
  rcases j with _ | _ | _ | _ <;> simp [FF, ss]

lemma FF_cast {m d : ℕ} (e : Idx m ≃ Fin d) (k : ℤ) (x : Fin d → ℤ)
    (j : JJ m) : FF e (k : ℝ) (castPoint x) j = ((FF e k x j : ℤ) : ℝ) := by
  have h : ∀ c, ((wt ℤ c : ℤ) : ℝ) = wt ℝ c := by intro c; unfold wt; split_ifs <;> simp
  rcases j with _ | _ | _ | _ <;> simp [FF, ss, castPoint, h]

lemma FF_cont {m d : ℕ} (e : Idx m ≃ Fin d) (k : ℝ) (j : JJ m) :
    Continuous (fun x : Fin d → ℝ => FF e k x j) := by
  rcases j with _ | _ | _ | _ <;> simp only [FF, ss] <;> fun_prop

def KK {m d : ℕ} (e : Idx m ≃ Fin d) (k : ℝ) : Set (Fin d → ℝ) := {x | ∀ j, 0 ≤ FF e k x j}

lemma KK_closed {m d : ℕ} (e : Idx m ≃ Fin d) (k : ℝ) : IsClosed (KK e k) := by
  have : KK e k = ⋂ j, {x | 0 ≤ FF e k x j} := by ext; simp [KK]
  rw [this]
  exact isClosed_iInter fun j => isClosed_le continuous_const (FF_cont e k j)

lemma KK_convex {m d : ℕ} (e : Idx m ≃ Fin d) (k : ℝ) : Convex ℝ (KK e k) := by
  intro x hx y hy a b ha hb hab j
  have h : k = a * k + b * k := by rw [← add_mul, hab, one_mul]
  rw [h, FF_add, FF_smul, FF_smul]
  exact add_nonneg (mul_nonneg ha (hx j)) (mul_nonneg hb (hy j))

lemma KK_interior {m d : ℕ} (e : Idx m ≃ Fin d) (k : ℝ) (hk : 0 < k) :
    interior (KK e k) = {x | ∀ j, 0 < FF e k x j} := by
  apply Set.Subset.antisymm
  · intro x hx j
    have h0 : 0 ≤ FF e k x j := interior_subset hx j
    rcases h0.lt_or_eq with h | h
    · exact h
    exfalso
    have hc : Continuous (fun t : ℝ => t • x) := by fun_prop
    have hn : (fun t : ℝ => t • x) ⁻¹' interior (KK e k) ∈ nhds (1 : ℝ) :=
      (isOpen_interior.preimage hc).mem_nhds (by simpa using hx)
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hn
    have h1 : (1 + ε / 2) ∈ Metric.ball (1 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq]
      rw [abs_lt]; constructor <;> linarith
    have h2 := interior_subset (hb h1) j
    have h3 := FF_add e ((1 + ε / 2) * k) (-(ε / 2) * k) ((1 + ε / 2) • x) (0 : Fin d → ℝ) j
    rw [FF_smul, FF_zero, add_zero, ← h] at h3
    have h4 : (1 + ε / 2) * k + -(ε / 2) * k = k := by ring
    rw [h4] at h3
    simp only at h2
    nlinarith
  · apply interior_maximal
    · intro x hx j; exact (hx j).le
    · have : {x | ∀ j, 0 < FF e k x j} = ⋂ j, {x | 0 < FF e k x j} := by ext; simp
      rw [this]
      exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (FF_cont e k j)

lemma KK_dilate {m d : ℕ} (e : Idx m ≃ Fin d) (k : ℕ) (hk : 0 < k) (r : ℝ) :
    dilate (KK e r) k = KK e (k * r) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩ j
    simp only [FF_smul]
    exact mul_nonneg hk'.le (hy j)
  · intro hx
    refine ⟨(k : ℝ)⁻¹ • x, ?_, ?_⟩
    · intro j
      have : r = (k : ℝ)⁻¹ * (k * r) := by field_simp
      rw [this, FF_smul]
      exact mul_nonneg (by positivity) (hx j)
    · simp [smul_smul, hk'.ne']

lemma cast_mem_KK {m d : ℕ} (e : Idx m ≃ Fin d) (k : ℤ) (x : Fin d → ℤ) :
    castPoint x ∈ KK e k ↔ ∀ j, 0 ≤ FF e k x j := by
  simp only [KK, Set.mem_setOf_eq, FF_cast]
  exact forall_congr' fun j => Int.cast_nonneg_iff

/-- integer bounds -/
lemma FF_bound {m d : ℕ} (e : Idx m ≃ Fin d) (k : ℤ) (x : Fin d → ℤ)
    (h : ∀ j, 0 ≤ FF e k x j) : x ∈ Finset.Icc (fun _ => -(3 * k)) (fun _ : Fin d => 3 * k) := by
  have h0 := h (Sum.inl ())
  have h1 := fun i => h (Sum.inr (Sum.inl i))
  have h2 := fun i => h (Sum.inr (Sum.inr (Sum.inl i)))
  have h3 := fun i => h (Sum.inr (Sum.inr (Sum.inr i)))
  simp only [FF] at h0 h1 h2 h3
  have hs : ss e k x = k - ∑ i : Fin 5, x (e (Sum.inl i)) := rfl
  rw [Fin.sum_univ_five] at hs
  have a0 := h1 0
  have a1 := h1 1
  have a2 := h1 2
  have a3 := h1 3
  have a4 := h1 4
  have hb : ∀ i : Fin 5, -k ≤ x (e (Sum.inl i)) ∧ x (e (Sum.inl i)) ≤ k := by
    intro i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
  have key : ∀ n : Fin d, -(3 * k) ≤ x n ∧ x n ≤ 3 * k := by
    intro n
    obtain ⟨i, rfl⟩ := e.surjective n
    rcases i with i | t
    · have := hb i; omega
    · have b1 := hb t.1
      have b2 := h2 t
      have b3 := h3 t
      unfold wt at b3
      split_ifs at b3 <;> omega
  rw [Finset.mem_Icc]
  exact ⟨fun n => (key n).1, fun n => (key n).2⟩

lemma peel {m d : ℕ} (e : Idx m ≃ Fin d) (k : ℕ) (x : Fin d → ℤ)
    (h : ∀ j, 0 ≤ FF e ((k : ℤ) + 1) x j) :
    ∃ z : Fin d → ℤ, (∀ j, 0 ≤ FF e 1 z j) ∧ ∀ j, 0 ≤ FF e (k : ℤ) (x - z) j := by
  suffices hh : ∃ z : Fin d → ℤ, ∀ j, 0 ≤ FF e 1 z j ∧ FF e 1 z j ≤ FF e ((k : ℤ) + 1) x j by
    obtain ⟨z, hz⟩ := hh
    refine ⟨z, fun j => (hz j).1, fun j => ?_⟩
    have h1 := FF_add e (k : ℤ) 1 (x - z) z j
    rw [sub_add_cancel] at h1
    have := (hz j).2
    omega
  have h0 := h (Sum.inl ())
  have h1 := fun i => h (Sum.inr (Sum.inl i))
  have h2 := fun i => h (Sum.inr (Sum.inr (Sum.inl i)))
  have h3 := fun i => h (Sum.inr (Sum.inr (Sum.inr i)))
  simp only [FF] at h0 h1 h2 h3
  have hs : ss e ((k : ℤ) + 1) x = (k : ℤ) + 1 - ∑ i : Fin 5, x (e (Sum.inl i)) := rfl
  by_cases h6 : ss e ((k : ℤ) + 1) x % 6 = 0
  swap
  · refine ⟨0, fun j => ?_⟩
    rw [FF_zero]
    refine ⟨by norm_num, ?_⟩
    rcases j with _ | i | t | t <;> simp only [FF]
    · omega
    · have := h1 i; omega
    · have := h2 t; omega
    · have := h3 t; unfold wt at this ⊢; split_ifs at this ⊢ <;> omega
  obtain ⟨σ, hσ⟩ : ∃ σ, ss e ((k : ℤ) + 1) x = 6 * σ :=
    ⟨ss e ((k : ℤ) + 1) x / 6, by omega⟩
  rw [hσ] at h0 h1 h2 h3 hs
  -- general constructor
  have mk : ∀ (β : Fin 5 → ℤ) (a : TT m → ℤ), ∃ z : Fin d → ℤ,
      (∀ i, z (e (Sum.inl i)) = β i) ∧ (∀ t, z (e (Sum.inr t)) = a t) := fun β a =>
    ⟨fun n => Sum.elim β a (e.symm n), by simp, by simp⟩
  by_cases hσ1 : 1 ≤ σ
  · obtain ⟨z, zb, za⟩ := mk (fun _ => -1)
      (fun t => min (σ + x (e (Sum.inr t))) (2 - wt ℤ t.2.1) - 1)
    have zs : ss e 1 z = 6 := by simp [ss, zb]
    refine ⟨z, fun j => ?_⟩
    rcases j with _ | i | t | t <;> simp only [FF, zs, hσ, zb, za]
    · omega
    · have := h1 i; omega
    · have := h2 t; unfold wt; split_ifs <;> omega
    · have := h3 t; have := h2 t; have := h1 t.1
      unfold wt at *; split_ifs at * <;> omega
  · have hσ0 : σ = 0 := by omega
    subst hσ0
    have hj : ∃ j, 1 ≤ x (e (Sum.inl j)) := by
      by_contra hcon
      push Not at hcon
      have : ∑ i : Fin 5, x (e (Sum.inl i)) ≤ 0 := Finset.sum_nonpos fun i _ => by
        have := hcon i; omega
      omega
    obtain ⟨j, hj⟩ := hj
    obtain ⟨z, zb, za⟩ := mk (fun i => if i = j then 1 else 0)
      (fun t => min (x (e (Sum.inr t))) (wt ℤ t.2.1 * if t.1 = j then 1 else 0))
    have zs : ss e 1 z = 0 := by simp [ss, zb]
    refine ⟨z, fun j' => ?_⟩
    rcases j' with _ | i | t | t <;> simp only [FF, zs, hσ, zb, za]
    · omega
    · have := h1 i
      split_ifs with hij
      · subst hij; omega
      · omega
    · have := h2 t; unfold wt; split_ifs <;> omega
    · have h3' := h3 t; have h2' := h2 t; have h1' := h1 t.1
      by_cases hij : t.1 = j
      · rw [← hij] at hj
        unfold wt at *; simp only [hij, if_true] at *; split_ifs at * <;> omega
      · unfold wt at *; simp only [hij, if_false] at *; split_ifs at * <;> omega

lemma KK_IDP {m d : ℕ} (e : Idx m ≃ Fin d) (k : ℕ) (x : Fin d → ℤ)
    (h : ∀ j, 0 ≤ FF e ((k : ℤ) * 2) x j) :
    ∃ z : Fin k → Fin d → ℤ, (∀ i, ∀ j, 0 ≤ FF e 2 (z i) j) ∧ ∑ i, z i = x := by
  induction k generalizing x with
  | zero =>
    refine ⟨fun i => i.elim0, fun i => i.elim0, ?_⟩
    have := FF_bound e _ x h
    rw [Finset.mem_Icc] at this
    ext n
    have h1 := this.1 n
    have h2 := this.2 n
    simp at h1 h2 ⊢
    omega
  | succ k ih =>
    obtain ⟨z1, h1, h1'⟩ := peel e (k * 2 + 1) x (by
      intro j; have := h j; push_cast at this ⊢; convert this using 2; ring)
    obtain ⟨z2, h2, h2'⟩ := peel e (k * 2) (x - z1) (by
      intro j; have := h1' j; push_cast at this ⊢; exact this)
    obtain ⟨z, hz, hs⟩ := ih (x - z1 - z2) (by
      intro j; have := h2' j; push_cast at this ⊢; exact this)
    refine ⟨Fin.cons (z1 + z2) z, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · intro j
        have := FF_add e 1 1 z1 z2 j
        have h12 : (1 : ℤ) + 1 = 2 := rfl
        rw [h12] at this
        simp only [Fin.cons_zero, this]
        exact add_nonneg (h1 j) (h2 j)
      · intro i; simpa using hz i
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hs]
      abel

lemma polytope_eq {d : ℕ} (Q : Set (Fin d → ℝ)) (hc : IsClosed Q) (hv : Convex ℝ Q)
    (hi : (interior Q).Nonempty) (hidp : IDP Q) (V : Finset (Fin d → ℤ))
    (hV : ∀ x, x ∈ V ↔ castPoint x ∈ Q) : polytope V = Q := by
  apply Set.Subset.antisymm
  · apply convexHull_min _ hv
    rintro _ ⟨x, hx, rfl⟩
    exact (hV x).1 hx
  have hcl : IsClosed (polytope V) :=
    ((V.finite_toSet.image castPoint).isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hd : DenseRange (fun q : Fin d → ℚ => fun i => ((q i : ℚ) : ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  have h1 : Q ⊆ closure (interior Q) := by
    rw [hv.closure_interior_eq_closure_of_nonempty_interior hi]; exact subset_closure
  refine h1.trans (closure_minimal ?_ hcl)
  refine (hd.open_subset_closure_inter isOpen_interior).trans (closure_minimal ?_ hcl)
  rintro _ ⟨hq, q, rfl⟩
  have hq := interior_subset hq
  set N : ℕ := ∏ i, (q i).den with hN
  have hN0 : 0 < N := Finset.prod_pos fun i _ => (q i).den_pos
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN0
  have hx : ∀ i, ∃ y : ℤ, (y : ℚ) = N * q i := by
    intro i
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ i)
    refine ⟨c * (q i).num, ?_⟩
    have h2 := Rat.den_mul_eq_num (q i)
    rw [hN, hc]
    push_cast
    rw [← h2]; ring
  choose y hy using hx
  have hy' : castPoint y = (N : ℝ) • (fun i => ((q i : ℚ) : ℝ)) := by
    ext i
    have := hy i
    simp only [castPoint, Pi.smul_apply, smul_eq_mul]
    exact_mod_cast congrArg (fun r : ℚ => (r : ℝ)) this
  obtain ⟨z, hz, hs⟩ := hidp N y hN0 ⟨_, hq, hy'.symm⟩
  have : (fun i => ((q i : ℚ) : ℝ)) = ∑ i : Fin N, (N : ℝ)⁻¹ • castPoint (z i) := by
    rw [← Finset.smul_sum]
    have h3 : ∑ i, castPoint (z i) = castPoint y := by
      rw [← hs]; ext n; simp [castPoint]
    rw [h3, hy', smul_smul, inv_mul_cancel₀ hNR.ne', one_smul]
  change (fun i => ((q i : ℚ) : ℝ)) ∈ polytope V
  rw [this]
  refine (convex_convexHull ℝ _).sum_mem (fun _ _ => by positivity) ?_ ?_
  · simp [hNR.ne']
  · intro i _
    exact subset_convexHull ℝ _ ⟨z i, (hV _).2 (hz i), rfl⟩

/-- box counting -/
noncomputable def bx {m d : ℕ} (e : Idx m ≃ Fin d) (β : Fin 5 → ℤ) (lo hi : Fin 5 → Fin 3 → ℤ) :
    Finset (Fin d → ℤ) :=
  Fintype.piFinset fun n => match e.symm n with
    | Sum.inl i => {β i}
    | Sum.inr t => Finset.Icc (lo t.1 t.2.1) (hi t.1 t.2.1)

lemma mem_bx {m d : ℕ} (e : Idx m ≃ Fin d) (β : Fin 5 → ℤ) (lo hi : Fin 5 → Fin 3 → ℤ)
    (x : Fin d → ℤ) : x ∈ bx e β lo hi ↔ (∀ i, x (e (Sum.inl i)) = β i) ∧
      ∀ t : TT m, lo t.1 t.2.1 ≤ x (e (Sum.inr t)) ∧ x (e (Sum.inr t)) ≤ hi t.1 t.2.1 := by
  unfold bx
  rw [Fintype.mem_piFinset, ← e.forall_congr_right]
  simp only [Equiv.symm_apply_apply, Sum.forall, Finset.mem_singleton, Finset.mem_Icc]

lemma card_bx {m d : ℕ} (e : Idx m ≃ Fin d) (β : Fin 5 → ℤ) (lo hi : Fin 5 → Fin 3 → ℤ) :
    (bx e β lo hi).card = (∏ i, ∏ c, (hi i c + 1 - lo i c).toNat) ^ m := by
  unfold bx
  rw [Fintype.card_piFinset, ← e.prod_comp]
  simp only [Equiv.symm_apply_apply, Fintype.prod_sum_type, Finset.card_singleton,
    Finset.prod_const_one, one_mul, Int.card_Icc, Fintype.prod_prod_type, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Finset.prod_pow]

def SZ {m d : ℕ} (e : Idx m ≃ Fin d) (k : ℤ) : Set (Fin d → ℤ) := {x | ∀ j, 0 < FF e k x j}

lemma SZ_fin {m d : ℕ} (e : Idx m ≃ Fin d) (k : ℤ) : (SZ e k).Finite :=
  (Finset.finite_toSet (Finset.Icc (fun _ => -(3 * k)) (fun _ : Fin d => 3 * k))).subset
    fun x hx => FF_bound e k x fun j => (hx j).le

lemma count_eq {m d : ℕ} (e : Idx m ≃ Fin d) (k : ℕ) (hk : 0 < k) :
    interiorCount (KK e 2) k = (SZ e ((k : ℤ) * 2)).ncard := by
  unfold interiorCount
  rw [KK_dilate e k hk, KK_interior e _ (by positivity)]
  congr 1
  ext x
  have : ((k : ℝ) * 2) = (((k : ℤ) * 2 : ℤ) : ℝ) := by push_cast; rfl
  simp only [SZ, Set.mem_setOf_eq, this, FF_cast, Int.cast_pos]

lemma count1 {m d : ℕ} (e : Idx m ≃ Fin d) : 32 ^ m ≤ (SZ e 2).ncard := by
  have hsub : (↑(bx e (fun _ => -1) (fun _ _ => -1) (fun _ c => if c = 0 then 0 else -1)) : Set (Fin d → ℤ))
      ⊆ SZ e 2 := by
    intro x hx
    rw [Finset.mem_coe, mem_bx] at hx
    obtain ⟨hb, ha⟩ := hx
    have hs : ss e 2 x = 7 := by simp [ss, hb]
    intro j
    rcases j with _ | i | t | t <;> simp only [FF, hs, hb]
    · norm_num
    · norm_num
    · have := ha t; omega
    · have := ha t; unfold wt; split_ifs at * <;> omega
  have := Set.ncard_le_ncard hsub (SZ_fin e _)
  rw [Set.ncard_coe_finset, card_bx] at this
  convert this using 2
  simp [Fin.prod_univ_succ]

lemma count3 {m d : ℕ} (e : Idx m ≃ Fin d) : 1889568 ^ m ≤ (SZ e 6).ncard := by
  have hsub : (↑(bx e (fun _ => 1) (fun _ _ => 0) (fun _ c => if c = 0 then 1 else 2)) : Set (Fin d → ℤ))
      ⊆ SZ e 6 := by
    intro x hx
    rw [Finset.mem_coe, mem_bx] at hx
    obtain ⟨hb, ha⟩ := hx
    have hs : ss e 6 x = 1 := by simp [ss, hb]
    intro j
    rcases j with _ | i | t | t <;> simp only [FF, hs, hb]
    · norm_num
    · norm_num
    · have := ha t; omega
    · have := ha t; unfold wt; split_ifs at * <;> omega
  have := Set.ncard_le_ncard hsub (SZ_fin e _)
  rw [Set.ncard_coe_finset, card_bx] at this
  convert this using 2
  simp [Fin.prod_univ_succ]

def wf (s n : ℕ) : ℕ := (s + n + 1) * ((2 * n + 1) * (2 * n + 1))

lemma weight_dec : ∀ s < 4, ∀ a < 4 - s, ∀ b < 4 - s - a, ∀ c < 4 - s - a - b,
    ∀ d < 4 - s - a - b - c, ∀ f < 4 - s - a - b - c - d,
    wf s a * wf s b * wf s c * wf s d * wf s f ≤ 5832 := by
  decide +kernel

lemma weight_bound (s a b c d f : ℕ) (h : s + (a + b + c + d + f) ≤ 3) :
    (s + a + 1) * ((2 * a + 1) * (2 * a + 1)) * ((s + b + 1) * ((2 * b + 1) * (2 * b + 1))) *
    ((s + c + 1) * ((2 * c + 1) * (2 * c + 1))) * ((s + d + 1) * ((2 * d + 1) * (2 * d + 1))) *
    ((s + f + 1) * ((2 * f + 1) * (2 * f + 1))) ≤ 5832 :=
  weight_dec s (by omega) a (by omega) b (by omega) c (by omega) d (by omega) f (by omega)

set_option maxHeartbeats 2000000 in
lemma count2 {m d : ℕ} (e : Idx m ≃ Fin d) : (SZ e 4).ncard ≤ 16807 * 5832 ^ m := by
  classical
  let B : Finset (Fin 5 → ℤ) := (Fintype.piFinset fun _ => Finset.Icc (-3) 3).filter
    fun β => 0 < 4 - ∑ i, β i ∧ ∀ i, 0 < 4 - ∑ i, β i + 6 * β i
  let S : (Fin 5 → ℤ) → ℤ := fun β => (4 - ∑ i, β i - 1) / 6
  let U := B.biUnion fun β => bx e β (fun _ _ => -(S β)) (fun i c => S β + wt ℤ c * β i)
  have hsub : SZ e 4 ⊆ ↑U := by
    intro x hx
    have h0 := hx (Sum.inl ())
    have h1 := fun i => hx (Sum.inr (Sum.inl i))
    have h2 := fun i => hx (Sum.inr (Sum.inr (Sum.inl i)))
    have h3 := fun i => hx (Sum.inr (Sum.inr (Sum.inr i)))
    simp only [FF] at h0 h1 h2 h3
    have hs : ss e 4 x = 4 - ∑ i : Fin 5, x (e (Sum.inl i)) := rfl
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨fun i => x (e (Sum.inl i)), ?_, ?_⟩
    · rw [Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨?_, by rw [← hs]; exact h0, by rw [← hs]; exact h1⟩
      rw [Fin.sum_univ_five] at hs
      have a0 := h1 0
      have a1 := h1 1
      have a2 := h1 2
      have a3 := h1 3
      have a4 := h1 4
      intro i
      rw [Finset.mem_Icc]
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
    · rw [mem_bx]
      refine ⟨fun _ => rfl, fun t => ?_⟩
      have h2' := h2 t
      have h3' := h3 t
      simp only [S]
      rw [← hs]
      unfold wt at *
      split_ifs at * <;> omega
  have hle := Set.ncard_le_ncard hsub (Finset.finite_toSet U)
  rw [Set.ncard_coe_finset] at hle
  have hB : B.card ≤ 16807 := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Fintype.card_piFinset]; simp
  have hU : U.card ≤ B.card * 5832 ^ m := by
    apply Finset.card_biUnion_le_card_mul
    intro β
    rw [Finset.mem_filter]
    rintro ⟨-, hb0, hb⟩
    rw [card_bx]
    apply Nat.pow_le_pow_left
    obtain ⟨σ, hσ⟩ : ∃ σ : ℕ, S β = σ := ⟨(S β).toNat, by simp only [S]; omega⟩
    have hσ' : (4 - ∑ i, β i - 1) / 6 = (σ : ℤ) := hσ
    have hn : ∀ i, ∃ n : ℕ, β i = n - σ := fun i =>
      ⟨(β i + σ).toNat, by have := hb i; omega⟩
    choose n hn using hn
    have hsum : σ + (n 0 + n 1 + n 2 + n 3 + n 4) ≤ 3 := by
      rw [Fin.sum_univ_five] at hσ' hb0
      simp only [hn] at hσ' hb0
      omega
    have hprod : ∀ i, ∏ c : Fin 3, (S β + wt ℤ c * β i + 1 - -(S β)).toNat
        = (σ + n i + 1) * ((2 * n i + 1) * (2 * n i + 1)) := by
      intro i
      rw [Fin.prod_univ_three, hσ, hn i, mul_assoc]
      congr 1
      · simp only [wt, if_true]; omega
      · congr 1 <;> (simp only [wt]; norm_num; omega)
    simp only [hprod]
    rw [Fin.prod_univ_five]
    exact weight_bound σ (n 0) (n 1) (n 2) (n 3) (n 4) hsum
  exact hle.trans (hU.trans (Nat.mul_le_mul_right _ hB))

end Prove2MeFerroniHigashitaniInteriorEhrhart.Proof_unbounded_ratio

open Prove2MeFerroniHigashitaniInteriorEhrhart.Proof_unbounded_ratio

theorem Prove2MeFerroniHigashitaniInteriorEhrhart.unbounded_ratio (R : ℝ) (_hR : 0<R) :
    ∃ d : ℕ, ∃ V : Finset (Fin d → ℤ),
      (interior (polytope V)).Nonempty ∧ IDP (polytope V) ∧
      0 < interiorCount (polytope V) 2 ∧
      R < (interiorCount (polytope V) 1 : ℝ)*interiorCount (polytope V) 3 /
        ((interiorCount (polytope V) 2 : ℝ)^2) := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (R * 16807 ^ 2) (by norm_num : (1 : ℝ) < 16 / 9)
  let e : Idx m ≃ Fin (Fintype.card (Idx m)) := Fintype.equivFin _
  have c2 : castPoint (d := Fintype.card (Idx m)) 0 = 0 := by ext; simp [castPoint]
  have hfin : {x : Fin (Fintype.card (Idx m)) → ℤ | castPoint x ∈ KK e 2}.Finite :=
    (Finset.finite_toSet (Finset.Icc (fun _ => -(3 * 2)) (fun _ => 3 * 2))).subset
      fun x hx => FF_bound e 2 x ((cast_mem_KK e 2 x).1 (by simpa using hx))
  have hint : (interior (KK e 2)).Nonempty := by
    rw [KK_interior e 2 (by norm_num)]
    exact ⟨0, fun j => by rw [FF_zero]; norm_num⟩
  have hidp : IDP (KK e 2) := by
    intro k x hk hx
    rw [KK_dilate e k hk] at hx
    have h1 : ((k : ℝ) * 2) = (((k : ℤ) * 2 : ℤ) : ℝ) := by push_cast; rfl
    rw [h1, cast_mem_KK] at hx
    obtain ⟨z, hz, hs⟩ := KK_IDP e k x hx
    refine ⟨z, fun i => ?_, hs⟩
    have := (cast_mem_KK e 2 (z i)).2 (hz i)
    simpa using this
  have hP : polytope hfin.toFinset = KK e 2 :=
    polytope_eq _ (KK_closed e 2) (KK_convex e 2) hint hidp _ (by simp)
  refine ⟨_, hfin.toFinset, ?_⟩
  rw [hP]
  have e1 := count_eq e 1 (by norm_num)
  have e2 := count_eq e 2 (by norm_num)
  have e3 := count_eq e 3 (by norm_num)
  norm_num at e1 e2 e3
  have hpos : 0 < (SZ e 4).ncard := by
    rw [Set.ncard_pos (SZ_fin e 4)]
    exact ⟨0, fun j => by rw [FF_zero]; norm_num⟩
  refine ⟨hint, hidp, by rw [e2]; exact hpos, ?_⟩
  rw [e1, e2, e3]
  have q1 : (32 : ℝ) ^ m ≤ (SZ e 2).ncard := by exact_mod_cast count1 e
  have q3 : (1889568 : ℝ) ^ m ≤ (SZ e 6).ncard := by exact_mod_cast count3 e
  have q2 : ((SZ e 4).ncard : ℝ) ≤ 16807 * 5832 ^ m := by exact_mod_cast count2 e
  have hpos' : (0 : ℝ) < (SZ e 4).ncard := by exact_mod_cast hpos
  rw [lt_div_iff₀ (by positivity)]
  calc R * ((SZ e 4).ncard : ℝ) ^ 2 ≤ R * (16807 * 5832 ^ m) ^ 2 := by gcongr
    _ = (R * 16807 ^ 2) * (5832 ^ 2) ^ m := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm m 2]; ring
    _ < (16 / 9) ^ m * (5832 ^ 2) ^ m := by gcongr
    _ = 32 ^ m * 1889568 ^ m := by rw [← mul_pow, ← mul_pow]; norm_num
    _ ≤ _ := by gcongr
