-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeIntervalDifferences.Proof_sharp_order.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeIntervalDifferences

open Filter

open Prove2MeIntervalDifferences

namespace Prove2MeIntervalDifferences.Proof_sharp_order

def dif (A : Finset ℕ) : Finset ℕ :=
  ((A ×ˢ A).filter (fun q => q.2 < q.1)).image (fun q => q.1 - q.2)

lemma mem_dif {A : Finset ℕ} {d : ℕ} : d ∈ dif A ↔ ∃ x ∈ A, ∃ y ∈ A, y < x ∧ x - y = d := by
  simp only [dif, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨a, h1, b, h2, h3, h4⟩
  · rintro ⟨a, h1, b, h2, h3, h4⟩; exact ⟨a, b, ⟨⟨h1, h2⟩, h3⟩, h4⟩

def Few (S : Set (Finset ℕ)) (x : ℝ) : Prop :=
  ∃ T : Finset (Finset ℕ), (∀ s ∈ S, s ∈ T) ∧ (T.card : ℝ) ≤ x

lemma Few.mono {S S' : Set (Finset ℕ)} {x x' : ℝ} (h : Few S x) (hS : ∀ s ∈ S', s ∈ S)
    (hx : x ≤ x') : Few S' x' := by
  obtain ⟨T, h1, h2⟩ := h
  exact ⟨T, fun s hs => h1 s (hS s hs), h2.trans hx⟩

lemma Few.union {S S1 S2 : Set (Finset ℕ)} {x y : ℝ} (h1 : Few S1 x) (h2 : Few S2 y)
    (hS : ∀ s ∈ S, s ∈ S1 ∨ s ∈ S2) : Few S (x + y) := by
  classical
  obtain ⟨T1, a1, b1⟩ := h1
  obtain ⟨T2, a2, b2⟩ := h2
  refine ⟨T1 ∪ T2, fun s hs => ?_, ?_⟩
  · rcases hS s hs with h | h
    · exact Finset.mem_union_left _ (a1 s h)
    · exact Finset.mem_union_right _ (a2 s h)
  · have : ((T1 ∪ T2).card : ℝ) ≤ T1.card + T2.card := by exact_mod_cast Finset.card_union_le _ _
    linarith

lemma Few.biUnion {ι : Type*} (I : Finset ι) (S : Set (Finset ℕ)) (F : ι → Set (Finset ℕ))
    (x : ι → ℝ) (h : ∀ i ∈ I, Few (F i) (x i)) (hS : ∀ s ∈ S, ∃ i ∈ I, s ∈ F i) :
    Few S (∑ i ∈ I, x i) := by
  classical
  choose! T h1 h2 using h
  refine ⟨I.biUnion T, fun s hs => ?_, ?_⟩
  · obtain ⟨i, hi, h⟩ := hS s hs
    exact Finset.mem_biUnion.2 ⟨i, hi, h1 i hi s h⟩
  · calc ((I.biUnion T).card : ℝ) ≤ ∑ i ∈ I, ((T i).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ _ := Finset.sum_le_sum h2

lemma Few.const {ι : Type*} (I : Finset ι) (S : Set (Finset ℕ)) (F : ι → Set (Finset ℕ))
    (x : ℝ) (h : ∀ i ∈ I, Few (F i) x) (hS : ∀ s ∈ S, ∃ i ∈ I, s ∈ F i) :
    Few S (I.card * x) := by
  have := Few.biUnion I S F (fun _ => x) h hS
  simpa using this

lemma few_weight (S : Set (Finset ℕ)) (R : Finset ℕ) (g : Finset ℕ → Finset ℕ)
    (w : Finset ℕ → ℝ) (hw : ∀ U, 0 ≤ w U) (h : ∀ s ∈ S, ∃ U ⊆ R, 1 ≤ w U ∧ g U = s) :
    Few S (∑ U ∈ R.powerset, w U) := by
  classical
  refine ⟨(R.powerset.filter (fun U => 1 ≤ w U)).image g, fun s hs => ?_, ?_⟩
  · obtain ⟨U, h1, h2, h3⟩ := h s hs
    exact Finset.mem_image.2 ⟨U, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 h1, h2⟩, h3⟩
  · calc _ ≤ ((R.powerset.filter (fun U => 1 ≤ w U)).card : ℝ) := by
          exact_mod_cast Finset.card_image_le
      _ = ∑ U ∈ R.powerset.filter (fun U => 1 ≤ w U), (1:ℝ) := by simp
      _ ≤ ∑ U ∈ R.powerset.filter (fun U => 1 ≤ w U), w U :=
          Finset.sum_le_sum (fun U hU => (Finset.mem_filter.1 hU).2)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun U _ _ => hw U)

lemma few_pow (S : Set (Finset ℕ)) (R : Finset ℕ) (g : Finset ℕ → Finset ℕ)
    (h : ∀ s ∈ S, ∃ U ⊆ R, g U = s) : Few S (2 ^ R.card) := by
  have := few_weight S R g (fun _ => 1) (fun _ => zero_le_one) (by
    intro s hs; obtain ⟨U, h1, h2⟩ := h s hs; exact ⟨U, h1, le_refl _, h2⟩)
  simpa using this

lemma sum_pair (J : Finset ℕ) (u v : ℕ → ℕ) (φ : Prop → Prop → ℝ) :
    ∀ R : Finset ℕ, (∀ d ∈ J, u d ∈ R ∧ v d ∈ R) → Set.InjOn u J → Set.InjOn v J →
    (∀ d ∈ J, ∀ e ∈ J, u d ≠ v e) →
    ∑ S ∈ R.powerset, ∏ d ∈ J, φ (u d ∈ S) (v d ∈ S)
      = 2 ^ R.card * ((φ True True + φ True False + φ False True + φ False False) / 4) ^ J.card := by
  classical
  induction J using Finset.induction_on with
  | empty => intro R _ _ _ _; simp
  | insert d J hd ih =>
    intro R hR hu hv huv
    have h1 : u d ∈ R := (hR d (Finset.mem_insert_self _ _)).1
    have h2 : v d ∈ R := (hR d (Finset.mem_insert_self _ _)).2
    have h12 : u d ≠ v d := huv d (Finset.mem_insert_self _ _) d (Finset.mem_insert_self _ _)
    obtain ⟨R', hR', h3, h4⟩ : ∃ R', R = insert (u d) (insert (v d) R') ∧ u d ∉ insert (v d) R' ∧ v d ∉ R' := by
      refine ⟨(R.erase (u d)).erase (v d), ?_, ?_, ?_⟩
      · ext z; simp only [Finset.mem_insert, Finset.mem_erase]
        by_cases a : z = u d <;> by_cases b : z = v d <;> simp_all
      · simp [h12]
      · simp
    have hud : ∀ e ∈ J, u e ≠ u d := fun e he h => hd (by
      have := hu (by simp [he]) (by simp) h; exact this ▸ he)
    have hvd : ∀ e ∈ J, v e ≠ v d := fun e he h => hd (by
      have := hv (by simp [he]) (by simp) h; exact this ▸ he)
    have huv1 : ∀ e ∈ J, u e ≠ v d := fun e he => huv e (by simp [he]) d (by simp)
    have huv2 : ∀ e ∈ J, v e ≠ u d := fun e he h => huv d (by simp) e (by simp [he]) h.symm
    have ih' := ih R' (by
        intro e he
        have := hR e (by simp [he])
        rw [hR'] at this
        simp only [Finset.mem_insert] at this
        have a1 := hud e he; have a2 := hvd e he; have a3 := huv1 e he; have a4 := huv2 e he
        tauto) (hu.mono (by simp)) (hv.mono (by simp))
        (fun a ha b hb => huv a (by simp [ha]) b (by simp [hb]))
    have key : ∀ S ∈ R'.powerset, ∀ T ⊆ ({u d, v d} : Finset ℕ),
        ∏ e ∈ insert d J, φ (u e ∈ T ∪ S) (v e ∈ T ∪ S) =
          φ (u d ∈ T) (v d ∈ T) * ∏ e ∈ J, φ (u e ∈ S) (v e ∈ S) := by
      intro S hS T hT
      have hS' := Finset.mem_powerset.1 hS
      rw [Finset.prod_insert hd]
      have b1 : u d ∉ S := fun h => h3 (Finset.mem_insert_of_mem (hS' h))
      have b2 : v d ∉ S := fun h => h4 (hS' h)
      congr 1
      · simp [b1, b2]
      · refine Finset.prod_congr rfl (fun e he => ?_)
        have a1 := hud e he; have a2 := hvd e he; have a3 := huv1 e he; have a4 := huv2 e he
        have c1 : u e ∉ T := fun h => by have := hT h; simp at this; tauto
        have c2 : v e ∉ T := fun h => by have := hT h; simp at this; tauto
        simp [c1, c2]
    rw [hR', Finset.sum_powerset_insert h3, Finset.sum_powerset_insert h4, Finset.sum_powerset_insert h4,
      Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h4, Finset.card_insert_of_notMem hd]
    have e1 := fun S hS => key S hS ∅ (by simp)
    have e2 := fun S hS => key S hS {v d} (by simp)
    have e3 := fun S hS => key S hS {u d} (by simp)
    have e4 := fun S hS => key S hS {u d, v d} (by simp)
    simp only [Finset.empty_union, Finset.singleton_union, Finset.insert_union] at e1 e2 e3 e4
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3, Finset.sum_congr rfl e4]
    simp only [← Finset.mul_sum, ih']
    simp [h12, h12.symm]
    ring

lemma sum_single (φ : Prop → ℝ) (J : Finset ℕ) :
    ∀ R : Finset ℕ, J ⊆ R →
    ∑ S ∈ R.powerset, ∏ d ∈ J, φ (d ∈ S)
      = 2 ^ R.card * ((φ True + φ False) / 2) ^ J.card := by
  classical
  induction J using Finset.induction_on with
  | empty => intro R _; simp
  | insert d J hd ih =>
    intro R hR
    have h1 : d ∈ R := hR (Finset.mem_insert_self _ _)
    have h3 : d ∉ R.erase d := by simp
    have ih' := ih (R.erase d) (by
      intro e he; refine Finset.mem_erase.2 ⟨?_, hR (by simp [he])⟩
      rintro rfl; exact hd he)
    have key : ∀ S ∈ (R.erase d).powerset, ∏ e ∈ insert d J, φ (e ∈ S) = φ False * ∏ e ∈ J, φ (e ∈ S) := by
      intro S hS
      have : d ∉ S := fun h => h3 (Finset.mem_powerset.1 hS h)
      rw [Finset.prod_insert hd]; simp [this]
    have key2 : ∀ S ∈ (R.erase d).powerset, ∏ e ∈ insert d J, φ (e ∈ insert d S) = φ True * ∏ e ∈ J, φ (e ∈ S) := by
      intro S hS
      rw [Finset.prod_insert hd]
      congr 1
      · simp
      · refine Finset.prod_congr rfl (fun e he => ?_)
        have : e ≠ d := by rintro rfl; exact hd he
        simp [this]
    conv_lhs => rw [← Finset.insert_erase h1]
    rw [Finset.sum_powerset_insert h3, Finset.sum_congr rfl key, Finset.sum_congr rfl key2,
      ← Finset.mul_sum, ← Finset.mul_sum, ih', Finset.card_insert_of_notMem hd]
    have : R.card = (R.erase d).card + 1 := by rw [Finset.card_erase_add_one h1]
    rw [this]; ring

lemma gc {α β : Type*} [DecidableEq α] [DecidableEq β] (N : α → Finset β) (V : Finset β)
    (hN : ∀ a, N a ⊆ V) (d : ℕ) (T : Finset α) :
    ∃ W ⊆ T, W.card * d ≤ V.card ∧ ∀ t ∈ T, (N t \ W.biUnion N).card < d ∨ d = 0 := by
  classical
  have hne : (T.powerset.filter (fun W => W.card * d ≤ (W.biUnion N).card)).Nonempty :=
    ⟨∅, by simp⟩
  obtain ⟨W, hW, hmax⟩ := Finset.exists_max_image _ Finset.card hne
  simp only [Finset.mem_filter, Finset.mem_powerset] at hW hmax
  refine ⟨W, hW.1, hW.2.trans (Finset.card_le_card (Finset.biUnion_subset.2 fun a _ => hN a)), ?_⟩
  intro t ht
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have htW : t ∉ W := by
    intro h
    have : N t \ W.biUnion N = ∅ := Finset.sdiff_eq_empty_iff_subset.2 (Finset.subset_biUnion_of_mem N h)
    rw [this] at h1; simp at h1; exact h2 h1
  have := hmax (insert t W) ⟨Finset.insert_subset ht hW.1, by
    rw [Finset.card_insert_of_notMem htW, Finset.biUnion_insert, ← Finset.sdiff_union_self_eq_union,
      Finset.card_union_of_disjoint Finset.sdiff_disjoint]
    nlinarith [hW.2]⟩
  rw [Finset.card_insert_of_notMem htW] at this
  omega

lemma disj_sel (I : Finset ℕ) (u v : ℕ → ℕ) (hu : Set.InjOn u I) (hv : Set.InjOn v I)
    (huv : ∀ d ∈ I, u d ≠ v d) :
    ∃ J ⊆ I, I.card ≤ 3 * J.card ∧ ∀ d ∈ J, ∀ e ∈ J, u d ≠ v e := by
  classical
  have hne : (I.powerset.filter (fun J => ∀ d ∈ J, ∀ e ∈ J, u d ≠ v e)).Nonempty :=
    ⟨∅, by simp⟩
  obtain ⟨J, hJ, hmax⟩ := Finset.exists_max_image _ Finset.card hne
  simp only [Finset.mem_filter, Finset.mem_powerset] at hJ hmax
  refine ⟨J, hJ.1, ?_, hJ.2⟩
  have hsub : I ⊆ J ∪ (I.filter (fun i => u i ∈ J.image v) ∪ I.filter (fun i => v i ∈ J.image u)) := by
    intro i hi
    by_contra hcon
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, not_or, not_and, not_exists] at hcon
    obtain ⟨h1, h2, h3⟩ := hcon
    have := hmax (insert i J) ⟨Finset.insert_subset hi hJ.1, by
      intro d hd e he h
      rcases Finset.mem_insert.1 hd with h5 | hd <;> rcases Finset.mem_insert.1 he with h6 | he
      · exact huv i hi (by rw [h5, h6] at h; exact h)
      · exact h2 hi e he (by rw [h5] at h; exact h.symm)
      · exact h3 hi d hd (by rw [h6] at h; exact h)
      · exact hJ.2 d hd e he h⟩
    rw [Finset.card_insert_of_notMem h1] at this
    omega
  have c1 : (I.filter (fun i => u i ∈ J.image v)).card ≤ J.card := by
    refine le_trans (Finset.card_le_card_of_injOn u (t := J.image v) ?_ ?_) Finset.card_image_le
    · intro i hi; exact (Finset.mem_filter.1 hi).2
    · exact hu.mono (by intro i hi; exact (Finset.mem_filter.1 hi).1)
  have c2 : (I.filter (fun i => v i ∈ J.image u)).card ≤ J.card := by
    refine le_trans (Finset.card_le_card_of_injOn v (t := J.image u) ?_ ?_) Finset.card_image_le
    · intro i hi; exact (Finset.mem_filter.1 hi).2
    · exact hv.mono (by intro i hi; exact (Finset.mem_filter.1 hi).1)
  have := Finset.card_le_card hsub
  have h3 := Finset.card_union_le J (I.filter (fun i => u i ∈ J.image v) ∪ I.filter (fun i => v i ∈ J.image u))
  have h4 := Finset.card_union_le (I.filter (fun i => u i ∈ J.image v)) (I.filter (fun i => v i ∈ J.image u))
  omega

lemma walk {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (f : G → ℕ) (S : Finset G) (τ : ℕ)
    (h0 : f 0 = 0) (hS : ∀ s ∈ S, ∀ g, f (s + g) ≤ f g + τ ∧ f (-s + g) ≤ f g + τ)
    (hS' : ∀ s ∈ S, ∀ g, f g ≤ f (s + g) + τ)
    (L : ℕ) (hL : Fintype.card G < L * S.card) :
    ∀ h ∈ AddSubgroup.closure (S : Set G), f h ≤ 3 * L * τ := by
  classical
  by_cases hlev : ∃ l < L, ∀ g, ¬ (3 * l * τ < f g ∧ f g ≤ 3 * l * τ + τ)
  · obtain ⟨l, hl, hg⟩ := hlev
    intro h hh
    have : f h ≤ 3 * l * τ := by
      induction hh using AddSubgroup.closure_induction_left with
      | zero => rw [h0]; exact Nat.zero_le _
      | add_left x hx y hy ih =>
        have h1 := (hS x hx y).1; have h2 := hg (x + y); by_contra h3
        exact h2 ⟨by omega, by omega⟩
      | neg_add_cancel x hx y hy ih =>
        have h1 := (hS x hx y).2; have h2 := hg (-x + y); by_contra h3
        exact h2 ⟨by omega, by omega⟩
    refine this.trans ?_
    gcongr
  · exfalso
    push Not at hlev
    choose! g hg1 hg2 using hlev
    have hinj : Set.InjOn (fun q : ℕ × G => q.2 + g q.1) ((Finset.range L ×ˢ S : Finset (ℕ × G)) : Set (ℕ × G)) := by
      rintro ⟨a, s⟩ ha ⟨b, t⟩ hb hab
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at ha hb hab
      have key : ∀ a b : ℕ, a < L → b < L → ∀ s ∈ S, ∀ t ∈ S, s + g a = t + g b → a < b → False := by
        intro a b ha hb s hs t ht hab hlt
        have a1 := hg2 a ha; have a2 := hg1 b hb
        have a3 := (hS s hs (g a)).1; have a4 := hS' t ht (g b)
        rw [hab] at a3
        have : 3 * (a + 1) * τ ≤ 3 * b * τ := by gcongr; omega
        nlinarith
      have hab' : a = b := by
        rcases lt_trichotomy a b with h | h | h
        · exact (key a b ha.1 hb.1 s ha.2 t hb.2 hab h).elim
        · exact h
        · exact (key b a hb.1 ha.1 t hb.2 s ha.2 hab.symm h).elim
      subst hab'
      simpa using hab
    have := Finset.card_le_card_of_injOn (t := (Finset.univ : Finset G)) _ (fun _ _ => Finset.mem_univ _) hinj
    rw [Finset.card_product, Finset.card_range, Finset.card_univ] at this
    omega

def NF (n : ℕ) (A : Finset ℕ) : Prop := (∀ a ∈ A, a ≤ n) ∧ 0 ∈ A ∧ n ∈ A

lemma few_miss (n d k : ℕ) (R E0 I : Finset ℕ) (hd : 0 < d) (hI : ∀ i ∈ I, i ∈ R ∧ i + d ∈ R)
    (hk : 3 * k ≤ I.card) :
    Few {D | ∃ A, NF n A ∧ dif A = D ∧ A \ R = E0 ∧ d ∉ dif A} (2 ^ R.card * (3/4) ^ k) := by
  classical
  obtain ⟨J, hJ, hJc, hJd⟩ := disj_sel I (fun i => i) (fun i => i + d) (fun a _ b _ h => h)
    (fun a _ b _ h => by simpa using h) (fun a _ => by simp; omega)
  have f1 := few_weight {D | ∃ A, NF n A ∧ dif A = D ∧ A \ R = E0 ∧ d ∉ dif A} R (fun U => dif (E0 ∪ U))
      (fun U => ∏ i ∈ J, (fun p q : Prop => if p ∧ q then (0:ℝ) else 1) (i ∈ U) (i + d ∈ U))
      (fun U => Finset.prod_nonneg (fun d _ => by dsimp only; split_ifs <;> positivity)) (by
        rintro D ⟨A, hA, hD, hE, hc⟩
        refine ⟨A ∩ R, Finset.inter_subset_right, ?_, ?_⟩
        · refine le_of_eq (Finset.prod_eq_one (fun i hi => ?_)).symm
          dsimp only
          rw [if_neg]
          rintro ⟨h1, h2⟩
          exact hc (mem_dif.2 ⟨i + d, (Finset.mem_inter.1 h2).1, i, (Finset.mem_inter.1 h1).1, by omega, by omega⟩)
        · rw [← hD, ← hE]; congr 1
          ext z; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto)
  rw [sum_pair J (fun i => i) (fun i => i + d) (fun p q : Prop => if p ∧ q then (0:ℝ) else 1) R
    (fun i hi => hI i (hJ hi)) (fun a _ b _ h => h) (fun a _ b _ h => by simpa using h) hJd] at f1
  refine f1.mono (fun _ h => h) (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have : (3/4:ℝ)^J.card ≤ (3/4)^k := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  refine le_trans (le_of_eq ?_) this
  congr 1
  norm_num

lemma card_par (m : ℕ) : ((Finset.range m).filter (fun a => a % 2 = 0)).card = (m+1)/2 ∧
    ((Finset.range m).filter (fun a => a % 2 = 1)).card = m/2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · rw [if_pos h, if_neg (by omega), Finset.card_insert_of_notMem (by simp), ih.1, ih.2]; omega
    · rw [if_neg (by omega), if_pos h, Finset.card_insert_of_notMem (by simp), ih.1, ih.2]; omega

lemma card_par' (m p : ℕ) (hp : p < 2) : ((Finset.range m).filter (fun a => a % 2 = p)).card ≤ (m+1)/2 ∧
    m/2 ≤ ((Finset.range m).filter (fun a => a % 2 = p)).card := by
  have := card_par m
  interval_cases p <;> omega

lemma pw6 (m : ℕ) : (3/4:ℝ)^(m/6) ≤ 5/4 * (24/25)^m := by
  have h : m = 6 * (m/6) + m % 6 := by omega
  have h2 : m % 6 ≤ 5 := by omega
  have h3 : ((24:ℝ)/25)^m = ((24/25)^6)^(m/6) * (24/25)^(m%6) := by
    rw [← pow_mul, ← pow_add, ← h]
  have h4 : ((24:ℝ)/25)^5 ≤ (24/25)^(m%6) := pow_le_pow_of_le_one (by norm_num) (by norm_num) h2
  have h5 : (3/4:ℝ)^(m/6) ≤ ((24/25)^6)^(m/6) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h6 : (0:ℝ) < (3/4:ℝ)^(m/6) := by positivity
  have h7 : (4/5:ℝ) ≤ (24/25)^(m%6) := le_trans (by norm_num) h4
  rw [h3]
  nlinarith [mul_le_mul h5 h7 (by norm_num) (by positivity)]

lemma pw2 (q : ℕ) : (24/25:ℝ)^(q/2) ≤ 50/49 * (49/50)^q := by
  have h : q = 2 * (q/2) + q % 2 := by omega
  have h2 : q % 2 ≤ 1 := by omega
  have h3 : ((49:ℝ)/50)^q = ((49/50)^2)^(q/2) * (49/50)^(q%2) := by
    rw [← pow_mul, ← pow_add, ← h]
  have h4 : ((49:ℝ)/50)^1 ≤ (49/50)^(q%2) := pow_le_pow_of_le_one (by norm_num) (by norm_num) h2
  have h5 : (24/25:ℝ)^(q/2) ≤ ((49/50)^2)^(q/2) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h7 : (49/50:ℝ) ≤ (49/50)^(q%2) := le_trans (by norm_num) h4
  rw [h3]
  nlinarith [mul_le_mul h5 h7 (by norm_num) (by positivity)]

lemma geom_tail (r : ℝ) (h0 : 0 < r) (h1 : r < 1) (a b : ℕ) :
    ∑ m ∈ Finset.Ico a b, r ^ m ≤ r ^ a / (1 - r) := by
  have h2 : 0 < 1 - r := by linarith
  rcases le_total a b with h | h
  · rw [geom_sum_Ico' (by linarith) h]
    have : 0 < r ^ b := by positivity
    gcongr
    linarith
  · rw [Finset.Ico_eq_empty (by omega)]; simp; positivity

lemma par_fix (n x p : ℕ) (hx : x ≤ n) (hp : p < 2) (hxp : x % 2 ≠ p) :
    Few {D | ∃ A, NF n A ∧ dif A = D ∧ x ∈ A ∧ ∀ a ∈ A, a ≠ x → a % 2 = p}
      (200 * (2:ℝ) ^ ((n:ℝ)/2) * (49/50) ^ (min x (n-x))) := by
  classical
  set q := min x (n-x) with hq
  set R := (Finset.range (n+1)).filter (fun a => a % 2 = p) with hR
  have hRc : 2 * R.card ≤ n + 2 := by
    have h : R.card ≤ (n+1+1)/2 := (card_par' (n+1) p hp).1
    omega
  have hR2 : (2:ℝ)^R.card ≤ 2 * (2:ℝ) ^ ((n:ℝ)/2) := by
    rw [← Real.rpow_natCast]
    calc _ ≤ (2:ℝ) ^ (1 + (n:ℝ)/2) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have : 2 * (R.card:ℝ) ≤ n + 2 := by exact_mod_cast hRc
          linarith
      _ = _ := by rw [Real.rpow_add (by norm_num)]; norm_num
  have hE : ∀ A, NF n A → x ∈ A → (∀ a ∈ A, a ≠ x → a % 2 = p) → A \ R = {x} := by
    intro A hA hxA h
    ext z
    simp only [hR, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra h3
      exact h2 ⟨by have := hA.1 z h1; omega, h z h1 h3⟩
    · rintro rfl
      exact ⟨hxA, fun h => hxp h.2⟩
  have f1 := Few.biUnion ((Finset.Ico (q/2) n)) {D | ∃ A, NF n A ∧ dif A = D ∧ A \ R = {x} ∧
      ∃ m ∈ Finset.Ico (q/2) n, (n - m) % 2 = 0 ∧ n - m ∉ dif A}
    (fun m => {D | (n-m) % 2 = 0 ∧ ∃ A, NF n A ∧ dif A = D ∧ A \ R = {x} ∧ n - m ∉ dif A})
    (fun m => 2 ^ R.card * (3/4) ^ (m/6)) (by
      intro m hm
      have hm := Finset.mem_Ico.1 hm
      by_cases hpar : (n-m) % 2 = 0
      · refine (few_miss n (n-m) (m/6) R {x} ((Finset.range (m+1)).filter (fun a => a % 2 = p)) (by omega) ?_ ?_).mono
          (fun s hs => hs.2) le_rfl
        · intro i hi
          simp only [hR, Finset.mem_filter, Finset.mem_range] at hi ⊢
          omega
        · have := (card_par' (m+1) p hp).2; omega
      · exact ⟨∅, fun s hs => (hpar hs.1).elim, by simp; positivity⟩) (by
      rintro s ⟨A, h1, h2, h3, m, hm, h4, h5⟩
      exact ⟨m, hm, h4, A, h1, h2, h3, h5⟩)
  have b1 : ∑ m ∈ Finset.Ico (q/2) n, (2:ℝ) ^ R.card * (3/4) ^ (m/6) ≤ 80 * (2:ℝ) ^ ((n:ℝ)/2) * (49/50) ^ q := by
    rw [← Finset.mul_sum]
    have s1 : ∑ m ∈ Finset.Ico (q/2) n, (3/4:ℝ) ^ (m/6) ≤ 5/4 * ((24/25)^(q/2) / (1 - 24/25)) := by
      refine (Finset.sum_le_sum (fun m _ => pw6 m)).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (geom_tail _ (by norm_num) (by norm_num) _ _) (by norm_num)
    have s2 := pw2 q
    have s3 : ∑ m ∈ Finset.Ico (q/2) n, (3/4:ℝ) ^ (m/6) ≤ 40 * (49/50)^q := by
      have : (0:ℝ) < (49/50)^q := by positivity
      have e : (24/25:ℝ)^(q/2) / (1 - 24/25) = 25 * (24/25:ℝ)^(q/2) := by ring
      rw [e] at s1
      linarith
    calc _ ≤ (2 * (2:ℝ) ^ ((n:ℝ)/2)) * (40 * (49/50)^q) :=
          mul_le_mul hR2 s3 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = _ := by ring
  set Z := (Finset.range (n+1)).filter (fun a => a % 2 = 0) with hZ
  set R1 := ((Finset.range (q/2)).filter (fun a => a % 2 = n % 2)).image (fun a => n - a) with hR1
  set R2 := (Finset.range (n-q+1)).filter (fun a => a % 2 = 1) with hR2'
  have f2 := few_pow {D | ∃ A, NF n A ∧ dif A = D ∧ x ∈ A ∧ (∀ a ∈ A, a ≠ x → a % 2 = p) ∧
      ∀ m ∈ Finset.Ico (q/2) n, (n - m) % 2 = 0 → n - m ∈ dif A} (R1 ∪ R2)
      (fun U => U ∪ (Finset.Ico (q/2) n).image (fun m => n - m) |>.filter (fun d => d ∈ U ∨ d % 2 = 0)) (by
    rintro D ⟨A, hA, rfl, hxA, hpar, hall⟩
    refine ⟨dif A ∩ (R1 ∪ R2), Finset.inter_subset_right, ?_⟩
    ext d
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_inter, Finset.mem_image, hR1, hR2',
      Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨h | ⟨m, hm, rfl⟩, h2 | h2⟩
      · exact h.1
      · exact h.1
      · exact h2.1
      · exact hall m (Finset.mem_Ico.2 hm) h2
    · intro hd
      obtain ⟨a, ha, b, hb, hab, habd⟩ := mem_dif.1 hd
      have ha1 := hA.1 a ha
      rcases Nat.mod_two_eq_zero_or_one d with h | h
      · by_cases h3 : n - d < q/2
        · have : d ∈ dif A ∧ ((∃ a, (a < q/2 ∧ a % 2 = n % 2) ∧ n - a = d) ∨ d < n - q + 1 ∧ d % 2 = 1) :=
            ⟨hd, Or.inl ⟨n - d, ⟨h3, by omega⟩, by omega⟩⟩
          exact ⟨Or.inl this, Or.inl this⟩
        · exact ⟨Or.inr ⟨n - d, ⟨by omega, by omega⟩, by omega⟩, Or.inr h⟩
      · have : d ∈ dif A ∧ ((∃ a, (a < q/2 ∧ a % 2 = n % 2) ∧ n - a = d) ∨ d < n - q + 1 ∧ d % 2 = 1) := by
          refine ⟨hd, Or.inr ⟨?_, h⟩⟩
          have h1 := hpar a ha; have h2 := hpar b hb
          by_cases e1 : a = x
          · omega
          · by_cases e2 : b = x
            · omega
            · have := h1 e1; have := h2 e2; omega
        exact ⟨Or.inl this, Or.inl this⟩)
  have b2 : (2:ℝ)^(R1 ∪ R2).card ≤ 100 * (2:ℝ) ^ ((n:ℝ)/2) * (49/50) ^ q := by
    have c1 : R1.card ≤ (q/2+1)/2 := Finset.card_image_le.trans (card_par' _ _ (by omega)).1
    have c2 : R2.card ≤ (n-q+1+1)/2 := (card_par' _ _ (by omega)).1
    have c3 := Finset.card_union_le R1 R2
    have c4 : 4 * (R1 ∪ R2).card + q ≤ 2 * n + 8 := by omega
    have c5 : 4 * ((R1 ∪ R2).card:ℝ) + q ≤ 2 * n + 8 := by exact_mod_cast c4
    rw [← Real.rpow_natCast]
    calc _ ≤ (2:ℝ) ^ ((n:ℝ)/2 + 2 + (-1/4) * q) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 4 * (2:ℝ) ^ ((n:ℝ)/2) * ((2:ℝ)^(-1/4:ℝ))^q := by
          rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_mul (by norm_num), Real.rpow_natCast]
          norm_num; ring
      _ ≤ 4 * (2:ℝ) ^ ((n:ℝ)/2) * (49/50)^q := by
          gcongr
          have : (2:ℝ)^(-1/4:ℝ) = ((1/2:ℝ))^(1/4:ℝ) := by
            rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; norm_num
          rw [this]
          have h2 : (1/2:ℝ) ≤ (49/50:ℝ)^(4:ℕ) := by norm_num
          calc _ ≤ ((49/50:ℝ)^(4:ℕ))^(1/4:ℝ) := Real.rpow_le_rpow (by norm_num) h2 (by norm_num)
            _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ _ := by gcongr; norm_num
  refine (Few.union f1 f2 (S := {D | ∃ A, NF n A ∧ dif A = D ∧ x ∈ A ∧ ∀ a ∈ A, a ≠ x → a % 2 = p}) ?_).mono
    (fun _ h => h) ?_
  · rintro D ⟨A, hA, hD, hxA, h⟩
    by_cases hall : ∀ m ∈ Finset.Ico (q/2) n, (n - m) % 2 = 0 → n - m ∈ dif A
    · exact Or.inr ⟨A, hA, hD, hxA, h, hall⟩
    · push Not at hall
      obtain ⟨m, hm, h1, h2⟩ := hall
      exact Or.inl ⟨A, hA, hD, hE A hA hxA h, m, hm, h1, h2⟩
  · have : (0:ℝ) < (2:ℝ) ^ ((n:ℝ)/2) * (49/50) ^ q := by positivity
    calc _ ≤ _ := add_le_add b1 b2
      _ ≤ _ := by nlinarith

lemma par_count (n : ℕ) : Few {D | ∃ A, NF n A ∧ dif A = D ∧ ∃ x p, ∀ a ∈ A, a ≠ x → a % 2 = p}
    (50000 * (2:ℝ) ^ ((n:ℝ)/2)) := by
  classical
  have h2pos : (0:ℝ) < (2:ℝ) ^ ((n:ℝ)/2) := by positivity
  have f1 := Few.const (Finset.range 2) {D | ∃ A, NF n A ∧ dif A = D ∧ ∃ p < 2, ∀ a ∈ A, a % 2 = p}
    (fun p => {D | ∃ A, NF n A ∧ dif A = D ∧ ∀ a ∈ A, a % 2 = p}) (2 * (2:ℝ) ^ ((n:ℝ)/2)) (by
      intro p hp
      have hp := Finset.mem_range.1 hp
      refine (few_pow _ ((Finset.range (n+1)).filter (fun a => a % 2 = p)) dif ?_).mono (fun _ h => h) ?_
      · rintro s ⟨A, h1, h2, h3⟩
        refine ⟨A, fun a ha => ?_, h2⟩
        have := h1.1 a ha
        exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), h3 a ha⟩
      · rw [← Real.rpow_natCast]
        calc _ ≤ (2:ℝ) ^ (1 + (n:ℝ)/2) := by
              refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
              have h := (card_par' (n+1) p hp).1
              have : 2 * (((Finset.range (n+1)).filter (fun a => a % 2 = p)).card:ℝ) ≤ n + 2 := by exact_mod_cast (by omega)
              linarith
          _ = _ := by rw [Real.rpow_add (by norm_num)]; norm_num) (by
      rintro s ⟨A, h1, h2, p, hp, h3⟩
      exact ⟨p, Finset.mem_range.2 hp, A, h1, h2, h3⟩)
  have f2 := Few.biUnion ((Finset.range 2) ×ˢ (Finset.range (n+1)))
    {D | ∃ A, NF n A ∧ dif A = D ∧ ∃ p < 2, ∃ x ≤ n, x % 2 ≠ p ∧ x ∈ A ∧ ∀ a ∈ A, a ≠ x → a % 2 = p}
    (fun q => {D | q.2 % 2 ≠ q.1 ∧ ∃ A, NF n A ∧ dif A = D ∧ q.2 ∈ A ∧ ∀ a ∈ A, a ≠ q.2 → a % 2 = q.1})
    (fun q => 200 * (2:ℝ) ^ ((n:ℝ)/2) * ((49/50) ^ q.2 + (49/50) ^ (n - q.2))) (by
      rintro ⟨p, x⟩ hq
      simp only [Finset.mem_product, Finset.mem_range] at hq
      by_cases hxp : x % 2 ≠ p
      · refine (par_fix n x p (by omega) hq.1 hxp).mono (fun s hs => hs.2) ?_
        dsimp only
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases min_choice x (n-x) with h | h <;> rw [h]
        · have : (0:ℝ) < (49/50)^(n-x) := by positivity
          linarith
        · have : (0:ℝ) < (49/50)^x := by positivity
          linarith
      · exact ⟨∅, fun s hs => (hxp hs.1).elim, by simp; positivity⟩) (by
      rintro s ⟨A, h1, h2, p, hp, x, hx, h3, h4, h5⟩
      exact ⟨(p, x), by simp; omega, h3, A, h1, h2, h4, h5⟩)
  refine (Few.union f1 f2 (S := {D | ∃ A, NF n A ∧ dif A = D ∧ ∃ x p, ∀ a ∈ A, a ≠ x → a % 2 = p}) ?_).mono
    (fun _ h => h) ?_
  · rintro s ⟨A, hA, hD, x, p, h⟩
    by_cases hx : x ∈ A
    · by_cases hall : ∀ a ∈ A, a % 2 = x % 2
      · exact Or.inl ⟨A, hA, hD, x % 2, by omega, hall⟩
      · push Not at hall
        obtain ⟨a, ha, hax⟩ := hall
        have h1 := h a ha (by rintro rfl; exact hax rfl)
        exact Or.inr ⟨A, hA, hD, p, by omega, x, hA.1 x hx, by omega, hx, h⟩
    · have h0 := h 0 hA.2.1 (by rintro rfl; exact hx hA.2.1)
      exact Or.inl ⟨A, hA, hD, p, by omega, fun a ha => h a ha (by rintro rfl; exact hx ha)⟩
  · rw [← Finset.mul_sum, Finset.sum_product]
    have s1 : ∑ x ∈ Finset.range (n+1), ((49/50:ℝ) ^ x + (49/50) ^ (n - x)) ≤ 100 := by
      have g := geom_tail (49/50) (by norm_num) (by norm_num) 0 (n+1)
      rw [← Finset.range_eq_Ico] at g
      have e : ∑ x ∈ Finset.range (n+1), (49/50:ℝ) ^ (n - x) = ∑ x ∈ Finset.range (n+1), (49/50:ℝ) ^ x := by
        have := Finset.sum_range_reflect (fun x => (49/50:ℝ)^x) (n+1)
        simpa using this
      rw [Finset.sum_add_distrib, e]
      norm_num at g ⊢
      linarith
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, nsmul_eq_mul]
    push_cast
    nlinarith

lemma wb (ε : ℝ) (hε : 0 < ε) : ∃ d : ℕ, 0 < d ∧ ∀ (X : Finset ℕ) (L : ℕ),
    ((X.powerset.filter (fun W => W.card * d ≤ L)).card : ℝ) ≤ (2:ℝ) ^ (ε * (X.card + L)) := by
  classical
  have h1 : (1:ℝ) < (2:ℝ)^ε := Real.one_lt_rpow (by norm_num) hε
  obtain ⟨y, hy0, hy1, hy2⟩ : ∃ y : ℝ, 0 < y ∧ y ≤ 1 ∧ 1 + y ≤ (2:ℝ)^ε :=
    ⟨min 1 ((2:ℝ)^ε - 1), lt_min one_pos (by linarith), min_le_left _ _, by
      have := min_le_right 1 ((2:ℝ)^ε - 1); linarith⟩
  obtain ⟨d, hd⟩ := pow_unbounded_of_one_lt (y⁻¹) h1
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · have := (one_le_inv₀ hy0).2 hy1
      simp at hd; linarith
    · exact h
  refine ⟨d, hd0, fun X L => ?_⟩
  have s := sum_single (fun p : Prop => if p then y else 1) X X (Finset.Subset.refl _)
  replace s := s.trans (show _ = (1+y)^X.card by rw [← mul_pow]; congr 1; simp; ring)
  have s' : ∑ S ∈ X.powerset, ∏ i ∈ X, (if i ∈ S then y else 1) = (1+y)^X.card := by convert s
  have s2 : ∀ S ∈ X.powerset.filter (fun W => W.card * d ≤ L), (2:ℝ)^(-(ε * L)) ≤ ∏ i ∈ X, (if i ∈ S then y else 1) := by
    intro S hS
    obtain ⟨hS1, hS2⟩ := Finset.mem_filter.1 hS
    have hS1 := Finset.mem_powerset.1 hS1
    have : ∏ i ∈ X, (if i ∈ S then y else 1) = y ^ S.card := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      congr 2
      ext z; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hS1 h, h⟩⟩
    rw [this]
    have h3 : (((2:ℝ)^ε)^d)⁻¹ ≤ y := by
      rw [inv_le_comm₀ (by positivity) hy0]; exact hd.le
    calc (2:ℝ)^(-(ε * L)) ≤ (2:ℝ)^(-(ε * (S.card * d : ℕ))) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have : ((S.card * d : ℕ):ℝ) ≤ L := by exact_mod_cast hS2
          nlinarith
      _ = ((((2:ℝ)^ε)^d)⁻¹)^S.card := by
          rw [Real.rpow_neg (by norm_num), Real.rpow_mul (by norm_num), Real.rpow_natCast, inv_pow, ← pow_mul, mul_comm d]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h3 _
  have s3 := Finset.card_nsmul_le_sum _ _ _ s2
  rw [nsmul_eq_mul] at s3
  have s4 := s3.trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun S _ _ => Finset.prod_nonneg (fun i _ => by split_ifs <;> linarith))).trans s'.le)
  have h5 : (1+y)^X.card ≤ (2:ℝ)^(ε * X.card) := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
    exact pow_le_pow_left₀ (by linarith) hy2 _
  have h6 : (0:ℝ) < (2:ℝ)^(ε * L) := by positivity
  have h7 : (2:ℝ)^(-(ε * L)) * (2:ℝ)^(ε * L) = 1 := by
    rw [← Real.rpow_add (by norm_num)]; simp
  rw [mul_add, Real.rpow_add (by norm_num)]
  calc _ = ((X.powerset.filter (fun W => W.card * d ≤ L)).card : ℝ) * (2:ℝ)^(-(ε * L)) * (2:ℝ)^(ε * L) := by
        rw [mul_assoc, h7, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right (s4.trans h5) h6.le

def Nn (F V : Finset ℕ) (d : ℕ) : Finset ℕ := (F.image (fun f => d + f)) ∩ V

def IntS (n b M c dd : ℕ) (F W : Finset ℕ) : Set (Finset ℕ) :=
  {D | ∃ A, NF n A ∧ dif A = D ∧ (∀ a ∈ A, a ≠ 0 → b ≤ a) ∧ A ∩ Finset.Icc b c = F ∧
    (∀ d, 1 ≤ d → d < M → d ∈ dif A) ∧ (∀ d ∈ W, d ∉ dif A) ∧
    ∀ d ∈ Finset.Icc M (n-c), d ∉ dif A →
      (Nn F (Finset.Icc (M+b) n) d \ W.biUnion (Nn F (Finset.Icc (M+b) n))).card < dd}

lemma int_disj {n b M c : ℕ} {F W V A : Finset ℕ} (hM : 1 ≤ M) (hW : W ⊆ Finset.Icc M (n-c))
    (hF : A ∩ Finset.Icc b c = F) (hWd : ∀ d ∈ W, d ∉ dif A) :
    ∀ x ∈ A, x ∉ W.biUnion (Nn F V) := by
  intro x hx hcon
  obtain ⟨w, hw, hxw⟩ := Finset.mem_biUnion.1 hcon
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 (Finset.mem_inter.1 hxw).1
  rw [← hF] at hf
  have := Finset.mem_Icc.1 (hW hw)
  exact hWd w hw (mem_dif.2 ⟨w + f, hx, f, (Finset.mem_inter.1 hf).1, by omega, by omega⟩)

lemma int_A (n b M c dd : ℕ) (F W : Finset ℕ) (hM : 1 ≤ M) (hW : W ⊆ Finset.Icc M (n-c))
    (hb : 1 ≤ b) (hcn : c < M + b) (hc2 : c ≤ n) :
    Few (IntS n b M c dd F W) (2 ^ (n - c - (W.biUnion (Nn F (Finset.Icc (M+b) n))).card)) := by
  classical
  set C := W.biUnion (Nn F (Finset.Icc (M+b) n)) with hC
  have hCV : C ⊆ Finset.Ioc c n := by
    intro x hx
    obtain ⟨w, hw, hxw⟩ := Finset.mem_biUnion.1 hx
    have := Finset.mem_Icc.1 (Finset.mem_inter.1 hxw).2
    exact Finset.mem_Ioc.2 ⟨by omega, this.2⟩
  have hcard : (Finset.Ioc c n \ C).card = n - c - C.card := by
    rw [Finset.card_sdiff_of_subset hCV]; simp
  rw [← hcard]
  refine few_pow _ _ (fun U => dif (insert 0 (F ∪ U))) ?_
  rintro D ⟨A, hA, hD, hmin, hF, _, hWd, _⟩
  refine ⟨A ∩ (Finset.Ioc c n \ C), Finset.inter_subset_right, ?_⟩
  rw [← hD]; congr 1
  have hdis := int_disj (V := Finset.Icc (M+b) n) hM hW hF hWd
  ext z
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_Ioc, ← hF, Finset.mem_Icc]
  constructor
  · rintro (rfl | h | h)
    · exact hA.2.1
    · exact h.1
    · exact h.1
  · intro hz
    by_cases h0 : z = 0
    · exact Or.inl h0
    · have h1 := hmin z hz h0
      have h2 := hA.1 z hz
      by_cases h3 : z ≤ c
      · exact Or.inr (Or.inl ⟨hz, h1, h3⟩)
      · exact Or.inr (Or.inr ⟨hz, ⟨by omega, h2⟩, hdis z hz⟩)

lemma int_Y (n b M c dd : ℕ) (F W : Finset ℕ) (hF : F ⊆ Finset.Icc b c) (hc2 : c ≤ n) (κ : ℕ)
    (hFc : F.card = κ * dd) (hdd : 0 < dd) (hκ : 1 ≤ κ) :
    κ * ((Finset.Icc M (n-c)).filter (fun d => (Nn F (Finset.Icc (M+b) n) d \ W.biUnion (Nn F (Finset.Icc (M+b) n))).card < dd)).card
      ≤ κ * (W.biUnion (Nn F (Finset.Icc (M+b) n))).card + ((Finset.Icc M (n-c)).filter (fun d => (Nn F (Finset.Icc (M+b) n) d \ W.biUnion (Nn F (Finset.Icc (M+b) n))).card < dd)).card := by
  classical
  set V := Finset.Icc (M+b) n with hV
  set C := W.biUnion (Nn F V) with hC
  set Y := (Finset.Icc M (n-c)).filter (fun d => (Nn F V d \ C).card < dd) with hY
  have h1 : ∀ d ∈ Y, κ * dd ≤ dd + (C.filter (fun x => x ∈ Nn F V d)).card := by
    intro d hd
    obtain ⟨hd1, hd2⟩ := Finset.mem_filter.1 hd
    have hd1 := Finset.mem_Icc.1 hd1
    have e : (Nn F V d).card = κ * dd := by
      rw [← hFc, Nn, Finset.inter_eq_left.2, Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
      intro x hx
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hx
      have := Finset.mem_Icc.1 (hF hf)
      exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
    have e2 := Finset.card_sdiff_add_card_inter (Nn F V d) C
    have e3 : Nn F V d ∩ C = C.filter (fun x => x ∈ Nn F V d) := by
      ext z; simp only [Finset.mem_inter, Finset.mem_filter]; tauto
    rw [e3] at e2
    omega
  have h2 := Finset.sum_le_sum h1
  rw [Finset.sum_const, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, smul_eq_mul] at h2
  have h3 : ∑ d ∈ Y, (C.filter (fun x => x ∈ Nn F V d)).card ≤ C.card * (κ * dd) := by
    have : ∑ d ∈ Y, (C.filter (fun x => x ∈ Nn F V d)).card = ∑ x ∈ C, (Y.filter (fun d => x ∈ Nn F V d)).card := by
      simp only [Finset.card_filter]; exact Finset.sum_comm
    rw [this]
    have := Finset.sum_le_card_nsmul C (fun x => (Y.filter (fun d => x ∈ Nn F V d)).card) (κ * dd) (by
      intro x hx
      rw [← hFc]
      have : Y.filter (fun d => x ∈ Nn F V d) ⊆ F.image (fun f => x - f) := by
        intro d hd
        obtain ⟨f, hf, h⟩ := Finset.mem_image.1 (Finset.mem_inter.1 (Finset.mem_filter.1 hd).2).1
        exact Finset.mem_image.2 ⟨f, hf, by
          have h : d + f = x := h
          show x - f = d
          omega⟩
      exact (Finset.card_le_card this).trans Finset.card_image_le)
    simpa using this
  have h4 : dd * (κ * Y.card) ≤ dd * (κ * C.card + Y.card) := by nlinarith
  exact Nat.le_of_mul_le_mul_left h4 hdd

lemma int_D (n b M c dd : ℕ) (F W : Finset ℕ) (hM : 1 ≤ M) (hW : W ⊆ Finset.Icc M (n-c))
    (hb : 1 ≤ b) (hbc : b ≤ c) (hc2 : c ≤ n) (hbF : b ∈ F) (hc3 : c < 2 * b) (h4 : n < M + 2 * b)
    (h5 : M + c ≤ n) (k : ℕ) (hk : k + (W.biUnion (Nn F (Finset.Icc (M+b) n))).card ≤ c - b ∨ k = 0) :
    Few (IntS n b M c dd F W) (2 ^ (((Finset.Icc M (n-c)).filter (fun d => (Nn F (Finset.Icc (M+b) n) d \ W.biUnion (Nn F (Finset.Icc (M+b) n))).card < dd)).card
      + (c - (W.biUnion (Nn F (Finset.Icc (M+b) n))).card)) * (3/4) ^ k) := by
  classical
  set V := Finset.Icc (M+b) n with hV
  set C := W.biUnion (Nn F V) with hC
  set Y := (Finset.Icc M (n-c)).filter (fun d => (Nn F V d \ C).card < dd) with hY
  have hCV : C ⊆ V := by
    intro x hx
    obtain ⟨w, hw, hxw⟩ := Finset.mem_biUnion.1 hx
    exact (Finset.mem_inter.1 hxw).2
  have hVt : V ⊆ Finset.Ioc (n-c) n := by
    intro x hx
    have := Finset.mem_Icc.1 hx
    exact Finset.mem_Ioc.2 ⟨by omega, this.2⟩
  have hcard : (Finset.Ioc (n-c) n \ C).card = c - C.card := by
    rw [Finset.card_sdiff_of_subset (hCV.trans hVt)]; simp; omega
  have hYd : Disjoint Y (Finset.Ioc (n-c) n \ C) := by
    rw [Finset.disjoint_left]
    intro x hx hx2
    have a1 := Finset.mem_Icc.1 (Finset.mem_filter.1 hx).1
    have a2 := Finset.mem_Ioc.1 (Finset.mem_sdiff.1 hx2).1
    omega
  set J := (Finset.Ioc (n-c) (n-b)).filter (fun i => i + b ∉ C) with hJ
  have hJc : k ≤ J.card := by
    have e := Finset.card_filter_add_card_filter_not (s := Finset.Ioc (n-c) (n-b)) (fun i => i + b ∈ C)
    have e2 : ((Finset.Ioc (n-c) (n-b)).filter (fun i => i + b ∈ C)).card ≤ C.card :=
      Finset.card_le_card_of_injOn (fun i => i + b) (fun i hi => (Finset.mem_filter.1 hi).2)
        (fun a _ b _ h => by simpa using h)
    have e3 : ((Finset.Ioc (n-c) (n-b)).filter (fun i => ¬ (i + b ∈ C))).card = J.card := rfl
    rw [e3, Nat.card_Ioc] at e
    omega
  set G := Y ∪ (Finset.Ioc (n-c) n \ C) with hG
  have hGc : G.card = Y.card + (c - C.card) := by rw [hG, Finset.card_union_of_disjoint hYd, hcard]
  have f1 := few_weight (IntS n b M c dd F W) G
    (fun U => (Finset.Icc 1 (n-c)).filter (fun d => d ∉ U) ∪ U.filter (fun d => n - c < d))
    (fun U => ∏ i ∈ J, (fun p q : Prop => if q ∧ ¬ p then (0:ℝ) else 1) (i ∈ U) (i + b ∈ U))
    (fun U => Finset.prod_nonneg (fun d _ => by dsimp only; split_ifs <;> positivity)) (by
      rintro D ⟨A, hA, hD, hmin, hF, hlow, hWd, hY'⟩
      have hdis := int_disj (V := V) hM hW hF hWd
      have hbA : b ∈ A := by rw [← hF] at hbF; exact (Finset.mem_inter.1 hbF).1
      have htop : ∀ d ∈ dif A, n - b < d → d ∈ A := by
        intro d hd hdb
        obtain ⟨x, hx, y, hy, h1, h2⟩ := mem_dif.1 hd
        by_cases hy0 : y = 0
        · have : x = d := by omega
          exact this ▸ hx
        · have := hmin y hy hy0; have := hA.1 x hx; omega
      have hdn : ∀ d ∈ dif A, 1 ≤ d ∧ d ≤ n := by
        intro d hd
        obtain ⟨x, hx, y, hy, h1, h2⟩ := mem_dif.1 hd
        have := hA.1 x hx; omega
      have hdC : ∀ d ∈ dif A, d ∉ C := by
        intro d hd hdC
        have := Finset.mem_Icc.1 (hCV hdC)
        exact hdis d (htop d hd (by omega)) hdC
      refine ⟨(Finset.Icc M (n-c)).filter (fun d => d ∉ dif A) ∪ (dif A).filter (fun d => n - c < d), ?_, ?_, ?_⟩
      · intro d hd
        rcases Finset.mem_union.1 hd with h | h
        · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
          exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h1, hY' d h1 h2⟩)
        · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
          exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨Finset.mem_Ioc.2 ⟨h2, (hdn d h1).2⟩, hdC d h1⟩)
      · refine le_of_eq (Finset.prod_eq_one (fun i hi => ?_)).symm
        have hi1 := Finset.mem_Ioc.1 (Finset.mem_filter.1 hi).1
        dsimp only
        rw [if_neg]
        rintro ⟨h1, h2⟩
        apply h2
        have h3 : i + b ∈ dif A := by
          rcases Finset.mem_union.1 h1 with h | h
          · have := Finset.mem_Icc.1 (Finset.mem_filter.1 h).1; omega
          · exact (Finset.mem_filter.1 h).1
        have h4 := htop _ h3 (by omega)
        exact Finset.mem_union_right _ (Finset.mem_filter.2
          ⟨mem_dif.2 ⟨i + b, h4, b, hbA, by omega, by omega⟩, hi1.1⟩)
      · rw [← hD]
        ext d
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨⟨h1, h2⟩, h3⟩ | h1, h4⟩)
          · by_contra h
            by_cases h6 : d < M
            · exact h (hlow d h1 h6)
            · exact h3 (Or.inl ⟨⟨by omega, h2⟩, h⟩)
          · omega
          · exact h1.1
        · intro hd
          have := hdn d hd
          by_cases h6 : n - c < d
          · exact Or.inr ⟨Or.inr ⟨hd, h6⟩, h6⟩
          · refine Or.inl ⟨⟨this.1, by omega⟩, ?_⟩
            rintro (h | h)
            · exact h.2 hd
            · exact h6 h.2)
  rw [sum_pair J (fun i => i) (fun i => i + b) (fun p q : Prop => if q ∧ ¬ p then (0:ℝ) else 1) G (by
      intro i hi
      obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
      have hi1 := Finset.mem_Ioc.1 hi1
      refine ⟨Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨Finset.mem_Ioc.2 ⟨hi1.1, by omega⟩, fun h => ?_⟩),
        Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨Finset.mem_Ioc.2 ⟨by omega, by omega⟩, hi2⟩)⟩
      have := Finset.mem_Icc.1 (hCV h); omega)
    (fun a _ b _ h => h) (fun a _ b _ h => by simpa using h) (by
      intro d hd e he
      have h1 := Finset.mem_Ioc.1 (Finset.mem_filter.1 hd).1
      have h2 := Finset.mem_Ioc.1 (Finset.mem_filter.1 he).1
      show d ≠ e + b
      omega), hGc] at f1
  refine f1.mono (fun _ h => h) (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have : (3/4:ℝ)^J.card ≤ (3/4)^k := pow_le_pow_of_le_one (by norm_num) (by norm_num) hJc
  refine le_trans (le_of_eq ?_) this
  congr 1
  norm_num

lemma exists_kth (B : Finset ℕ) (K : ℕ) (hK : 1 ≤ K) (h : K ≤ B.card) :
    ∃ c ∈ B, (B.filter (fun x => x ≤ c)).card = K := by
  classical
  have hex : ∃ c, K ≤ (B.filter (fun x => x ≤ c)).card := by
    refine ⟨B.sup id, ?_⟩
    rw [show B.filter (fun x => x ≤ B.sup id) = B from Finset.filter_true_of_mem (fun x hx => Finset.le_sup (f := id) hx)]
    exact h
  obtain ⟨c, h1, h2⟩ : ∃ c, K ≤ (B.filter (fun x => x ≤ c)).card ∧ ∀ m < c, ¬ K ≤ (B.filter (fun x => x ≤ m)).card :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have h3 : B.filter (fun x => x ≤ c) ⊆ insert c (B.filter (fun x => x < c)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_insert] at hx ⊢
    rcases eq_or_lt_of_le hx.2 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨hx.1, h⟩
  have h4 : (B.filter (fun x => x < c)).card < K := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · rw [h0]; simp; omega
    · have := h2 (c-1) (by omega)
      have e : B.filter (fun x => x < c) = B.filter (fun x => x ≤ c - 1) :=
        Finset.filter_congr (fun x _ => by omega)
      rw [e]; omega
  have h5 := (Finset.card_le_card h3).trans (Finset.card_insert_le _ _)
  refine ⟨c, ?_, by omega⟩
  by_contra hcB
  have : B.filter (fun x => x ≤ c) = B.filter (fun x => x < c) :=
    Finset.filter_congr (fun x hx => ⟨fun h => lt_of_le_of_ne h (by rintro rfl; exact hcB hx), le_of_lt⟩)
  rw [this] at h1
  omega

lemma pw3 (m : ℕ) : (3/4:ℝ)^(m/3) ≤ 5/4 * (91/100)^m := by
  have h : m = 3 * (m/3) + m % 3 := by omega
  have h2 : m % 3 ≤ 2 := by omega
  have h3 : ((91:ℝ)/100)^m = ((91/100)^3)^(m/3) * (91/100)^(m%3) := by
    rw [← pow_mul, ← pow_add, ← h]
  have h4 : ((91:ℝ)/100)^2 ≤ (91/100)^(m%3) := pow_le_pow_of_le_one (by norm_num) (by norm_num) h2
  have h5 : (3/4:ℝ)^(m/3) ≤ ((91/100)^3)^(m/3) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h7 : (4/5:ℝ) ≤ (91/100)^(m%3) := le_trans (by norm_num) h4
  rw [h3]
  nlinarith [mul_le_mul h5 h7 (by norm_num) (by positivity)]

lemma pow_rp (k : ℕ) (x : ℝ) (h : (k:ℝ) ≤ x) : (2:ℝ)^k ≤ (2:ℝ)^x := by
  rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h

lemma int_i (n p : ℕ) (hp : 2 ≤ p) (hpn : 50 * p ≤ n) :
    Few {D | ∃ A, NF n A ∧ dif A = D ∧ (∀ a ∈ A, a ≠ 0 → n/2 - p ≤ a) ∧
      ∃ d, 1 ≤ d ∧ d < n/2 - 15*p ∧ d ∉ dif A} (60 * (2:ℝ)^((n:ℝ)/2 - p/100)) := by
  classical
  set b := n/2 - p with hb
  have f1 := Few.biUnion (Finset.Ico (16*p) n) {D | ∃ A, NF n A ∧ dif A = D ∧ (∀ a ∈ A, a ≠ 0 → b ≤ a) ∧
      ∃ d, 1 ≤ d ∧ d < n/2 - 15*p ∧ d ∉ dif A}
    (fun m => {D | 1 ≤ n - b - m ∧ ∃ A, NF n A ∧ dif A = D ∧ A \ Finset.Icc b n = {0} ∧ n - b - m ∉ dif A})
    (fun m => 2 ^ (Finset.Icc b n).card * (3/4)^(m/3)) (by
      intro m _
      by_cases h : 1 ≤ n - b - m
      · refine (few_miss n (n-b-m) (m/3) (Finset.Icc b n) {0} (Finset.Icc b (n - (n-b-m))) (by omega) ?_ ?_).mono
          (fun s hs => hs.2) le_rfl
        · intro i hi
          simp only [Finset.mem_Icc] at hi ⊢; omega
        · simp only [Nat.card_Icc]; omega
      · exact ⟨∅, fun s hs => (h hs.1).elim, by simp; positivity⟩) (by
      rintro s ⟨A, h1, h2, h3, d, hd1, hd2, hd3⟩
      have e : n - b - (n - b - d) = d := by omega
      refine ⟨n - b - d, Finset.mem_Ico.2 ⟨by omega, by omega⟩, by omega, A, h1, h2, ?_, by rw [e]; exact hd3⟩
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨h4, h5⟩
        by_contra h6
        exact h5 ⟨h3 z h4 h6, h1.1 z h4⟩
      · rintro rfl
        exact ⟨h1.2.1, by omega⟩)
  refine f1.mono (fun _ h => h) ?_
  rw [← Finset.mul_sum]
  have s1 : ∑ m ∈ Finset.Ico (16*p) n, (3/4:ℝ) ^ (m/3) ≤ 14 * (1/4)^p := by
    refine (Finset.sum_le_sum (fun m _ => pw3 m)).trans ?_
    rw [← Finset.mul_sum]
    have g := geom_tail (91/100) (by norm_num) (by norm_num) (16*p) n
    have g2 : (91/100:ℝ)^(16*p) ≤ (1/4)^p := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have g3 : (91/100:ℝ)^(16*p) / (1 - 91/100) = 100/9 * (91/100:ℝ)^(16*p) := by ring
    rw [g3] at g
    have : (0:ℝ) < (1/4)^p := by positivity
    linarith
  have s2 : (2:ℝ)^(Finset.Icc b n).card ≤ (2:ℝ)^((n:ℝ)/2 + p + 2) := by
    apply pow_rp
    have : 2 * (Finset.Icc b n).card ≤ n + 2 * p + 4 := by simp only [Nat.card_Icc]; omega
    have : 2 * ((Finset.Icc b n).card:ℝ) ≤ n + 2 * p + 4 := by exact_mod_cast this
    linarith
  have s3 : (1/4:ℝ)^p = (2:ℝ)^(-2 * (p:ℝ)) := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]; norm_num
  have hp0 : (0:ℝ) ≤ p := by positivity
  calc _ ≤ (2:ℝ)^((n:ℝ)/2 + p + 2) * (14 * (1/4)^p) :=
        mul_le_mul s2 s1 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    _ = 56 * (2:ℝ)^((n:ℝ)/2 - p) := by
        rw [s3]
        have : (2:ℝ)^((n:ℝ)/2 - p) = (2:ℝ)^((n:ℝ)/2 + p + 2) * (2:ℝ)^(-2 * (p:ℝ)) * (2:ℝ)^(-2:ℝ) := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; congr 1; ring
        rw [this]
        have : (2:ℝ)^(-2:ℝ) = 1/4 := by rw [Real.rpow_neg (by norm_num)]; norm_num
        rw [this]; ring
    _ ≤ 60 * (2:ℝ)^((n:ℝ)/2 - p/100) := by
        gcongr
        · norm_num
        · norm_num
        · linarith

lemma int_ii (n p s d1 K : ℕ) (hs : s = p/20) (hd1 : 0 < d1) (hK : K * d1 ≤ p) (hpn : 50 * p ≤ n) (hp : 2 ≤ p)
    (hwb : ∀ (X : Finset ℕ) (L : ℕ),
      ((X.powerset.filter (fun W => W.card * d1 ≤ L)).card : ℝ) ≤ (2:ℝ) ^ ((1/5000:ℝ) * (X.card + L))) :
    Few {D | ∃ A, NF n A ∧ dif A = D ∧ (∀ a ∈ A, a ≠ 0 → n/2 - p ≤ a) ∧
      (A ∩ Finset.Ico (n/2-p) (n/2+s)).card < K} (8 * (2:ℝ)^((n:ℝ)/2 - p/100)) := by
  classical
  set b := n/2 - p with hb
  have f := Few.const ((Finset.Ico b (n/2+s)).powerset.filter (fun W => W.card * d1 ≤ p))
    {D | ∃ A, NF n A ∧ dif A = D ∧ (∀ a ∈ A, a ≠ 0 → b ≤ a) ∧ (A ∩ Finset.Ico b (n/2+s)).card < K}
    (fun G => {D | ∃ A, NF n A ∧ dif A = D ∧ (∀ a ∈ A, a ≠ 0 → b ≤ a) ∧ A ∩ Finset.Ico b (n/2+s) = G})
    (2 ^ (Finset.Icc (n/2+s) n).card) (by
      intro G _
      refine few_pow _ _ (fun U => dif (insert 0 (G ∪ U))) ?_
      rintro D ⟨A, hA, hD, hmin, hG⟩
      refine ⟨A ∩ Finset.Icc (n/2+s) n, Finset.inter_subset_right, ?_⟩
      rw [← hD]; congr 1
      ext z
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter, ← hG, Finset.mem_Icc, Finset.mem_Ico]
      constructor
      · rintro (rfl | h | h)
        · exact hA.2.1
        · exact h.1
        · exact h.1
      · intro hz
        by_cases h0 : z = 0
        · exact Or.inl h0
        · have h1 := hmin z hz h0
          have h2 := hA.1 z hz
          by_cases h3 : z < n/2+s
          · exact Or.inr (Or.inl ⟨hz, h1, h3⟩)
          · exact Or.inr (Or.inr ⟨hz, by omega, h2⟩)) (by
      rintro D ⟨A, hA, hD, hmin, hc⟩
      refine ⟨_, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 Finset.inter_subset_right, ?_⟩, A, hA, hD, hmin, rfl⟩
      exact (Nat.mul_le_mul_right _ hc.le).trans hK)
  refine f.mono (fun _ h => h) ?_
  have h1 := hwb (Finset.Ico b (n/2+s)) p
  have h2 : (Finset.Ico b (n/2+s)).card ≤ 2 * p := by simp only [Nat.card_Ico]; omega
  have h2 : ((Finset.Ico b (n/2+s)).card:ℝ) ≤ 2 * p := by exact_mod_cast h2
  have h3 : 40 * (Finset.Icc (n/2+s) n).card + 2 * p ≤ 20 * n + 120 := by simp only [Nat.card_Icc]; omega
  have h3 : 40 * ((Finset.Icc (n/2+s) n).card:ℝ) + 2 * p ≤ 20 * n + 120 := by exact_mod_cast h3
  have hp0 : (0:ℝ) ≤ p := by positivity
  calc _ ≤ (2:ℝ) ^ ((1/5000:ℝ) * ((Finset.Ico b (n/2+s)).card + p)) * (2:ℝ)^((Finset.Icc (n/2+s) n).card:ℝ) := by
        rw [Real.rpow_natCast]; gcongr
    _ = (2:ℝ) ^ ((1/5000:ℝ) * ((Finset.Ico b (n/2+s)).card + p) + ((Finset.Icc (n/2+s) n).card:ℝ)) := by
        rw [← Real.rpow_add (by norm_num)]
    _ ≤ (2:ℝ)^(3 + ((n:ℝ)/2 - p/100)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = _ := by rw [Real.rpow_add (by norm_num)]; norm_num

lemma int_code (n p s b M c dd : ℕ) (F W : Finset ℕ) (hs : s = p/20) (hpn : 50 * p ≤ n) (hp : 2 ≤ p)
    (hb : b = n/2 - p) (hM : M = n/2 - 15*p) (hdd : 0 < dd) (hF : F ⊆ Finset.Icc b c) (hbF : b ∈ F)
    (hcs : c < n/2 + s) (hFc : F.card = 640 * dd) (hW : W ⊆ Finset.Icc M (n-c)) :
    Few (IntS n b M c dd F W) (4 * (2:ℝ)^((n:ℝ)/2 - p/50)) := by
  have hbc : b ≤ c := (Finset.mem_Icc.1 (hF hbF)).2
  have hA := int_A n b M c dd F W (by omega) hW (by omega) (by omega) (by omega)
  have hY := int_Y n b M c dd F W hF (by omega) 640 hFc hdd (by norm_num)
  have hD := int_D n b M c dd F W (by omega) hW (by omega) hbc (by omega) hbF (by omega) (by omega) (by omega)
  have hYc : ((Finset.Icc M (n-c)).filter (fun d => (Nn F (Finset.Icc (M+b) n) d \ W.biUnion (Nn F (Finset.Icc (M+b) n))).card < dd)).card ≤ 17 * p := by
    refine (Finset.card_filter_le _ _).trans ?_
    simp only [Nat.card_Icc]; omega
  generalize ((Finset.Icc M (n-c)).filter (fun d => (Nn F (Finset.Icc (M+b) n) d \ W.biUnion (Nn F (Finset.Icc (M+b) n))).card < dd)).card = y at *
  generalize (W.biUnion (Nn F (Finset.Icc (M+b) n))).card = z at *
  have e4 : (4:ℝ) * (2:ℝ)^((n:ℝ)/2 - p/50) = (2:ℝ)^(2 + ((n:ℝ)/2 - p/50)) := by
    rw [Real.rpow_add (by norm_num)]; norm_num
  have hp0 : (0:ℝ) ≤ p := by positivity
  rw [e4]
  by_cases h1 : p + s ≤ z + (c - b)
  · refine hA.mono (fun _ h => h) (pow_rp _ _ ?_)
    have : 40 * (n - c - z) + 2 * p ≤ 20 * n + 80 := by omega
    have : 40 * ((n - c - z : ℕ):ℝ) + 2 * p ≤ 20 * n + 80 := by exact_mod_cast this
    linarith
  · by_cases h2 : c - b + s ≤ p
    · refine (hD 0 (by omega)).mono (fun _ h => h) ?_
      rw [pow_zero, mul_one]
      apply pow_rp
      have : 640 * (y + (c - z)) + 15 * p ≤ 320 * n + 640 := by omega
      have : 640 * ((y + (c - z) : ℕ):ℝ) + 15 * p ≤ 320 * n + 640 := by exact_mod_cast this
      linarith
    · refine (hD (c - b - z) (by omega)).mono (fun _ h => h) ?_
      have a1 : 640 * (y + (c - z)) ≤ 320 * n + 49 * p := by omega
      have a1 : 640 * ((y + (c - z) : ℕ):ℝ) ≤ 320 * n + 49 * p := by exact_mod_cast a1
      have a2 : 17 * p ≤ 20 * (c - b - z) := by omega
      have a2 : 17 * (p:ℝ) ≤ 20 * ((c - b - z : ℕ):ℝ) := by exact_mod_cast a2
      have a3 : (3/4:ℝ) ≤ (2:ℝ)^(-(2/5):ℝ) := by
        have : (3/4:ℝ)^(5:ℕ) ≤ (1/4:ℝ) := by norm_num
        calc (3/4:ℝ) = ((3/4:ℝ)^(5:ℕ))^(1/5:ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ (1/4:ℝ)^(1/5:ℝ) := Real.rpow_le_rpow (by positivity) this (by norm_num)
          _ = ((2:ℝ)^(-2:ℝ))^(1/5:ℝ) := by
              congr 1; rw [Real.rpow_neg (by norm_num)]; norm_num
          _ = _ := by rw [← Real.rpow_mul (by norm_num)]; norm_num
      calc _ ≤ (2:ℝ)^((y + (c - z) : ℕ):ℝ) * ((2:ℝ)^(-(2/5):ℝ))^(c - b - z) := by
            rw [Real.rpow_natCast]; gcongr
        _ = (2:ℝ)^(((y + (c - z) : ℕ):ℝ) + (-(2/5)) * ((c-b-z:ℕ):ℝ)) := by
            rw [Real.rpow_add (by norm_num), Real.rpow_mul (by norm_num), Real.rpow_natCast, Real.rpow_natCast]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

lemma int_iii (n p s d1 dd b M : ℕ) (hs : s = p/20) (hd1 : 0 < d1) (hdd : 0 < dd) (hK : 640 * dd * d1 ≤ p)
    (hpn : 50 * p ≤ n) (hp : 2 ≤ p) (hb : b = n/2 - p) (hM : M = n/2 - 15*p)
    (hwb1 : ∀ (X : Finset ℕ) (L : ℕ),
      ((X.powerset.filter (fun W => W.card * d1 ≤ L)).card : ℝ) ≤ (2:ℝ) ^ ((1/5000:ℝ) * (X.card + L)))
    (hwb2 : ∀ (X : Finset ℕ) (L : ℕ),
      ((X.powerset.filter (fun W => W.card * dd ≤ L)).card : ℝ) ≤ (2:ℝ) ^ ((1/5000:ℝ) * (X.card + L))) :
    Few {D | ∃ A, NF n A ∧ dif A = D ∧ b ∈ A ∧ (∀ a ∈ A, a ≠ 0 → b ≤ a) ∧
      640 * dd ≤ (A ∩ Finset.Ico b (n/2+s)).card ∧ (∀ d, 1 ≤ d → d < M → d ∈ dif A)}
      (4 * (2:ℝ)^((n:ℝ)/2 - p/100)) := by
  classical
  have f := Few.const (((Finset.Ico b (n/2+s)).powerset.filter (fun W => W.card * d1 ≤ p)) ×ˢ
      ((Finset.Icc M (M+17*p)).powerset.filter (fun W => W.card * dd ≤ 17*p)))
    {D | ∃ A, NF n A ∧ dif A = D ∧ b ∈ A ∧ (∀ a ∈ A, a ≠ 0 → b ≤ a) ∧
      640 * dd ≤ (A ∩ Finset.Ico b (n/2+s)).card ∧ (∀ d, 1 ≤ d → d < M → d ∈ dif A)}
    (fun q => {D | ∃ c, (q.1 ⊆ Finset.Icc b c ∧ c ∈ q.1) ∧ (b ∈ q.1 ∧ c < n/2+s ∧ q.1.card = 640*dd ∧ q.2 ⊆ Finset.Icc M (n-c)) ∧
      D ∈ IntS n b M c dd q.1 q.2})
    (4 * (2:ℝ)^((n:ℝ)/2 - p/50)) (by
      rintro ⟨F, W⟩ _
      by_cases h : ∃ c, (F ⊆ Finset.Icc b c ∧ c ∈ F) ∧ (b ∈ F ∧ c < n/2+s ∧ F.card = 640*dd ∧ W ⊆ Finset.Icc M (n-c))
      · obtain ⟨c, ⟨h1, h1'⟩, h2, h3, h4, h5⟩ := h
        refine (int_code n p s b M c dd F W hs hpn hp hb hM hdd h1 h2 h3 h4 h5).mono ?_ le_rfl
        rintro D ⟨c', ⟨a1, a1'⟩, _, a2⟩
        have e1 := (Finset.mem_Icc.1 (h1 a1')).2
        have e2 := (Finset.mem_Icc.1 (a1 h1')).2
        have : c' = c := by omega
        exact this ▸ a2
      · refine ⟨∅, ?_, by simp; positivity⟩
        rintro D ⟨c, a1, a2, _⟩
        exact (h ⟨c, a1, a2⟩).elim) (by
      rintro D ⟨A, hA, hD, hbA, hmin, hcard, hlow⟩
      obtain ⟨c, hc, hcK⟩ := exists_kth _ (640*dd) (by omega) hcard
      have hc2 := Finset.mem_Ico.1 (Finset.mem_inter.1 hc).2
      have hFe : (A ∩ Finset.Ico b (n/2+s)).filter (fun x => x ≤ c) = A ∩ Finset.Icc b c := by
        ext z; simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_Ico, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨h1, h2, h4⟩
        · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2, by omega⟩, h3⟩
      rw [hFe] at hcK
      set F := A ∩ Finset.Icc b c with hF
      obtain ⟨W, hW1, hW2, hW3⟩ := gc (Nn F (Finset.Icc (M+b) n)) (Finset.Icc (M+b) n)
        (fun _ => Finset.inter_subset_right) dd ((Finset.Icc M (n-c)).filter (fun d => d ∉ dif A))
      have hWs : W ⊆ Finset.Icc M (n-c) := hW1.trans (Finset.filter_subset _ _)
      refine ⟨(F, W), Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ?_, ?_⟩,
        Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ?_, ?_⟩⟩, c, ⟨Finset.inter_subset_right, ?_⟩, ⟨?_, hc2.2, hcK, hWs⟩,
        A, hA, hD, hmin, rfl, hlow, ?_, ?_⟩
      · intro z hz
        have := Finset.mem_Icc.1 (Finset.mem_inter.1 hz).2
        exact Finset.mem_Ico.2 ⟨this.1, by omega⟩
      · simp only [hcK]; exact hK
      · intro z hz
        have := Finset.mem_Icc.1 (hWs hz)
        exact Finset.mem_Icc.2 ⟨this.1, by omega⟩
      · refine hW2.trans ?_
        simp only [Nat.card_Icc]; omega
      · exact Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hc).1, Finset.mem_Icc.2 ⟨hc2.1, le_rfl⟩⟩
      · exact Finset.mem_inter.2 ⟨hbA, Finset.mem_Icc.2 ⟨le_rfl, hc2.1⟩⟩
      · intro d hd; exact (Finset.mem_filter.1 (hW1 hd)).2
      · intro d hd hd2
        exact (hW3 d (Finset.mem_filter.2 ⟨hd, hd2⟩)).resolve_right (by omega))
  refine f.mono (fun _ h => h) ?_
  rw [Finset.card_product]
  have h1 := hwb1 (Finset.Ico b (n/2+s)) p
  have h2 : (Finset.Ico b (n/2+s)).card ≤ 2 * p := by simp only [Nat.card_Ico]; omega
  have h2 : ((Finset.Ico b (n/2+s)).card:ℝ) ≤ 2 * p := by exact_mod_cast h2
  have h3 := hwb2 (Finset.Icc M (M+17*p)) (17*p)
  have h4 : (Finset.Icc M (M+17*p)).card ≤ 18 * p := by simp only [Nat.card_Icc]; omega
  have h4 : ((Finset.Icc M (M+17*p)).card:ℝ) ≤ 18 * p := by exact_mod_cast h4
  have hp0 : (0:ℝ) ≤ p := by positivity
  push_cast at h3 ⊢
  calc _ ≤ ((2:ℝ) ^ ((1/5000:ℝ) * ((Finset.Ico b (n/2+s)).card + p)) *
        (2:ℝ) ^ ((1/5000:ℝ) * ((Finset.Icc M (M+17*p)).card + 17*p))) * (4 * (2:ℝ)^((n:ℝ)/2 - p/50)) := by gcongr
    _ = 4 * (2:ℝ) ^ (((1/5000:ℝ) * ((Finset.Ico b (n/2+s)).card + p)) +
        ((1/5000:ℝ) * ((Finset.Icc M (M+17*p)).card + 17*p)) + ((n:ℝ)/2 - p/50)) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)]; ring
    _ ≤ _ := by
        gcongr
        · norm_num
        · linarith

lemma int_count : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, Few {D | ∃ A, NF n A ∧ dif A = D ∧ ∀ a ∈ A, a ≠ 0 → 49 * n ≤ 100 * a}
    (C * (2:ℝ) ^ ((n:ℝ)/2)) := by
  classical
  obtain ⟨d1, hd1, hwb⟩ := wb (1/5000) (by norm_num)
  set p0 := 640 * d1 * d1 + 2 with hp0
  set r : ℝ := (2:ℝ)^(-(1/100):ℝ) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hr2 : 0 < 1 - r := by linarith
  refine ⟨(2:ℝ)^(p0+3) + 72 * (1 / (1-r)), by positivity, fun n => ?_⟩
  have f1 := few_pow {D | ∃ A, NF n A ∧ dif A = D ∧ ∀ a ∈ A, a ≠ 0 → n/2 - p0 ≤ a}
    (insert 0 (Finset.Icc (n/2-p0) n)) dif (by
      rintro D ⟨A, hA, hD, h⟩
      refine ⟨A, fun a ha => ?_, hD⟩
      by_cases h0 : a = 0
      · simp [h0]
      · exact Finset.mem_insert_of_mem (Finset.mem_Icc.2 ⟨h a ha h0, hA.1 a ha⟩))
  have f2 := Few.biUnion (Finset.Ico p0 (n+1)) {D | ∃ A, NF n A ∧ dif A = D ∧ ∃ p, p0 ≤ p ∧ 50 * p ≤ n ∧ n/2 - p ∈ A ∧
      ∀ a ∈ A, a ≠ 0 → n/2 - p ≤ a}
    (fun p => {D | 50 * p ≤ n ∧ ∃ A, NF n A ∧ dif A = D ∧ n/2 - p ∈ A ∧ ∀ a ∈ A, a ≠ 0 → n/2 - p ≤ a})
    (fun p => 72 * (2:ℝ)^((n:ℝ)/2) * r^p) (by
      intro p hp
      have hp := (Finset.mem_Ico.1 hp).1
      by_cases hpn : 50 * p ≤ n
      · have g1 := int_i n p (by omega) hpn
        have g2 := int_ii n p (p/20) d1 (640*d1) rfl hd1 (by omega) hpn (by omega) hwb
        have g3 := int_iii n p (p/20) d1 d1 (n/2-p) (n/2-15*p) rfl hd1 hd1 (by omega) hpn (by omega) rfl rfl hwb hwb
        refine ((g1.union g2 (fun s (h : s ∈ {D | D ∈ _ ∨ D ∈ _}) => h)).union g3 (S := {D | ∃ A, NF n A ∧ dif A = D ∧ n/2 - p ∈ A ∧ ∀ a ∈ A, a ≠ 0 → n/2 - p ≤ a}) ?_).mono
          (fun s hs => hs.2) ?_
        · rintro D ⟨A, hA, hD, hbA, hmin⟩
          by_cases c1 : ∃ d, 1 ≤ d ∧ d < n/2 - 15*p ∧ d ∉ dif A
          · exact Or.inl (Or.inl ⟨A, hA, hD, hmin, c1⟩)
          · by_cases c2 : (A ∩ Finset.Ico (n/2-p) (n/2+p/20)).card < 640*d1
            · exact Or.inl (Or.inr ⟨A, hA, hD, hmin, c2⟩)
            · refine Or.inr ⟨A, hA, hD, hbA, hmin, by omega, fun d h1 h2 => ?_⟩
              by_contra h3
              exact c1 ⟨d, h1, h2, h3⟩
        · have : (2:ℝ)^((n:ℝ)/2 - p/100) = (2:ℝ)^((n:ℝ)/2) * r^p := by
            rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
            congr 1; ring
          rw [this]
          exact le_of_eq (by ring)
      · exact ⟨∅, fun s hs => (hpn hs.1).elim, by simp; positivity⟩) (by
      rintro s ⟨A, h1, h2, p, h3, h4, h5, h6⟩
      exact ⟨p, Finset.mem_Ico.2 ⟨h3, by omega⟩, h4, A, h1, h2, h5, h6⟩)
  refine (Few.union f1 f2 (S := {D | ∃ A, NF n A ∧ dif A = D ∧ ∀ a ∈ A, a ≠ 0 → 49 * n ≤ 100 * a}) ?_).mono
    (fun _ h => h) ?_
  · rintro D ⟨A, hA, hD, h⟩
    by_cases h1 : ∀ a ∈ A, a ≠ 0 → n/2 - p0 ≤ a
    · exact Or.inl ⟨A, hA, hD, h1⟩
    · right
      push Not at h1
      obtain ⟨a, ha, ha0, hlt⟩ := h1
      have hne : (A.erase 0).Nonempty := ⟨a, Finset.mem_erase.2 ⟨ha0, ha⟩⟩
      set b := (A.erase 0).min' hne with hb
      have hbA := Finset.mem_erase.1 ((A.erase 0).min'_mem hne)
      have hba : b ≤ a := (A.erase 0).min'_le _ (Finset.mem_erase.2 ⟨ha0, ha⟩)
      have h49 := h b hbA.2 hbA.1
      have e : n/2 - (n/2 - b) = b := by omega
      refine ⟨A, hA, hD, n/2 - b, by omega, by omega, by rw [e]; exact hbA.2, fun x hx hx0 => ?_⟩
      rw [e]
      exact (A.erase 0).min'_le _ (Finset.mem_erase.2 ⟨hx0, hx⟩)
  · have g := geom_tail r hr0 hr1 p0 (n+1)
    have g2 : r^p0 / (1-r) ≤ 1/(1-r) := by
      gcongr
      exact pow_le_one₀ hr0.le hr1.le
    rw [← Finset.mul_sum, add_mul]
    have c1 : (2:ℝ)^(insert 0 (Finset.Icc (n/2-p0) n)).card ≤ (2:ℝ)^(p0+3) * (2:ℝ)^((n:ℝ)/2) := by
      rw [← Real.rpow_natCast 2 (p0+3), ← Real.rpow_add (by norm_num)]
      apply pow_rp
      have a1 := Finset.card_insert_le 0 (Finset.Icc (n/2-p0) n)
      simp only [Nat.card_Icc] at a1
      have a2 : 2 * (insert 0 (Finset.Icc (n/2-p0) n)).card ≤ 2 * (p0+3) + n := by omega
      have a2 : 2 * ((insert 0 (Finset.Icc (n/2-p0) n)).card:ℝ) ≤ 2 * ((p0+3:ℕ):ℝ) + n := by exact_mod_cast a2
      linarith
    have h2 : (0:ℝ) < (2:ℝ)^((n:ℝ)/2) := by positivity
    have c2 : 72 * (2:ℝ)^((n:ℝ)/2) * ∑ p ∈ Finset.Ico p0 (n+1), r^p ≤ 72 * (1/(1-r)) * (2:ℝ)^((n:ℝ)/2) := by
      calc _ ≤ 72 * (2:ℝ)^((n:ℝ)/2) * (1/(1-r)) := by gcongr; exact g.trans g2
        _ = _ := by ring
    linarith

def nd (x f : ℕ) : ℕ := (x - f) + (f - x)

def Bs (n : ℕ) (A : Finset ℕ) : Finset ℕ := (Finset.Icc 1 n).filter (fun d => d ∉ dif A)

lemma nd_not_Bs {n : ℕ} {A : Finset ℕ} {a f : ℕ} (ha : a ∈ A) (hf : f ∈ A) : nd a f ∉ Bs n A := by
  intro h
  simp only [Bs, Finset.mem_filter, Finset.mem_Icc, nd] at h
  apply h.2
  rw [mem_dif]
  rcases lt_trichotomy a f with h1 | h1 | h1
  · exact ⟨f, hf, a, ha, h1, by omega⟩
  · omega
  · exact ⟨a, ha, f, hf, h1, by omega⟩

lemma nd_fiber (P : Finset ℕ) (f q : ℕ) : (P.filter (fun x => nd x f = q)).card ≤ 2 := by
  classical
  have : P.filter (fun x => nd x f = q) ⊆ {f + q, f - q} := by
    intro x hx
    have hx2 := (Finset.mem_filter.1 hx).2
    unfold nd at hx2
    rw [Finset.mem_insert, Finset.mem_singleton]
    omega
  exact (Finset.card_le_card this).trans Finset.card_le_two

lemma nd_fiber' (P : Finset ℕ) (f q : ℕ) : (P.filter (fun x => nd f x = q)).card ≤ 2 := by
  classical
  have : P.filter (fun x => nd f x = q) ⊆ {f + q, f - q} := by
    intro x hx
    have hx2 := (Finset.mem_filter.1 hx).2
    unfold nd at hx2
    rw [Finset.mem_insert, Finset.mem_singleton]
    omega
  exact (Finset.card_le_card this).trans Finset.card_le_two

def nbh (F Q : Finset ℕ) (x : ℕ) : Finset ℕ := (F.image (fun f => nd x f)) ∩ Q

def stepQ (F Q W : Finset ℕ) : Finset ℕ := Q \ W.biUnion (nbh F Q)
def stepP (d : ℕ) (F P Q W : Finset ℕ) : Finset ℕ :=
  P.filter (fun x => (nbh F Q x \ W.biUnion (nbh F Q)).card < d)

lemma step_card (n K d m h : ℕ) (hK : 2 * K * m + 2 * d * (n+1) < K * h)
    (P Q F W : Finset ℕ) (hP : P ⊆ Finset.range (n+1)) (hF : F.card = K)
    (hh : ∀ f ∈ F, h ≤ (P.filter (fun x => nd x f ∈ Q)).card) :
    (stepP d F P Q W).card + (stepQ F Q W).card + m ≤ P.card + Q.card := by
  classical
  set C := W.biUnion (nbh F Q) with hC
  set P' := stepP d F P Q W with hP'
  set Q' := stepQ F Q W with hQ'
  have hP1 : P' ⊆ P := Finset.filter_subset _ _
  have hQ1 : Q' ⊆ Q := Finset.sdiff_subset
  have e1 := Finset.card_sdiff_add_card_eq_card hP1
  have e2 := Finset.card_sdiff_add_card_eq_card hQ1
  by_contra hcon
  have h1 : (P \ P').card + (Q \ Q').card ≤ m := by omega
  have h2 : K * h ≤ ∑ f ∈ F, (P.filter (fun x => nd x f ∈ Q)).card := by
    rw [← hF, ← smul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ hh
  have h3 : ∀ f ∈ F, (P.filter (fun x => nd x f ∈ Q)).card ≤
      (P \ P').card + 2 * (Q \ Q').card + (P'.filter (fun x => nd x f ∈ Q')).card := by
    intro f hf
    have hs : P.filter (fun x => nd x f ∈ Q) ⊆
        (P \ P') ∪ (P.filter (fun x => nd x f ∈ Q \ Q') ∪ P'.filter (fun x => nd x f ∈ Q')) := by
      intro x hx
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff] at hx ⊢
      tauto
    have a1 := Finset.card_le_card hs
    have a2 := Finset.card_union_le (P \ P') (P.filter (fun x => nd x f ∈ Q \ Q') ∪ P'.filter (fun x => nd x f ∈ Q'))
    have a3 := Finset.card_union_le (P.filter (fun x => nd x f ∈ Q \ Q')) (P'.filter (fun x => nd x f ∈ Q'))
    have a4 : (P.filter (fun x => nd x f ∈ Q \ Q')).card ≤ 2 * (Q \ Q').card := by
      refine Finset.card_le_mul_card_image_of_maps_to (f := fun x => nd x f) ?_ 2 ?_
      · intro x hx; exact (Finset.mem_filter.1 hx).2
      · intro b _
        exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans (nd_fiber P f b)
    omega
  have h4 : ∑ f ∈ F, (P'.filter (fun x => nd x f ∈ Q')).card ≤ 2 * d * (n+1) := by
    have : ∑ f ∈ F, (P'.filter (fun x => nd x f ∈ Q')).card = ∑ x ∈ P', (F.filter (fun f => nd x f ∈ Q')).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [this]
    have hx : ∀ x ∈ P', (F.filter (fun f => nd x f ∈ Q')).card ≤ 2 * d := by
      intro x hx
      have hx' : (nbh F Q x \ C).card < d := (Finset.mem_filter.1 hx).2
      have : (F.filter (fun f => nd x f ∈ Q')).card ≤ 2 * (nbh F Q x \ C).card := by
        refine Finset.card_le_mul_card_image_of_maps_to (f := fun f => nd x f) ?_ 2 ?_
        · intro f hf
          have hf' := Finset.mem_filter.1 hf
          have hq := Finset.mem_sdiff.1 hf'.2
          exact Finset.mem_sdiff.2 ⟨Finset.mem_inter.2 ⟨Finset.mem_image.2 ⟨f, hf'.1, rfl⟩, hq.1⟩, hq.2⟩
        · intro b _
          exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans (nd_fiber' F x b)
      omega
    have h5 := Finset.sum_le_card_nsmul _ _ _ hx
    have h6 : P'.card ≤ n + 1 := by simpa using Finset.card_le_card (hP1.trans hP)
    rw [smul_eq_mul] at h5
    calc _ ≤ _ := h5
      _ ≤ (n+1) * (2*d) := Nat.mul_le_mul_right _ h6
      _ = _ := by ring
  have h7 := Finset.sum_le_sum h3
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hF] at h7
  have h8 : K * ((P \ P').card + 2 * (Q \ Q').card) ≤ K * (2 * m) := Nat.mul_le_mul_left _ (by omega)
  have h9 : K * (2*m) = 2 * K * m := by ring
  omega

def smallW (n d : ℕ) : Finset (Finset ℕ) :=
  (Finset.range (n+1)).powerset.filter (fun W => W.card * d ≤ n)

lemma cont (n K d m h : ℕ) (hd : 0 < d) (hK : 2 * K * m + 2 * d * (n+1) < K * h) (i : ℕ) :
    ∃ 𝒞 : Finset (Finset ℕ × Finset ℕ), 𝒞.card ≤ ((n+1)^K * (smallW n d).card + 1)^i ∧
      (∀ p ∈ 𝒞, p.1 ⊆ Finset.range (n+1) ∧ p.2 ⊆ Finset.Icc 1 n) ∧
      ∀ A, NF n A → ∃ p ∈ 𝒞, A ⊆ p.1 ∧ Bs n A ⊆ p.2 ∧
        ((A.filter (fun a => h ≤ (p.1.filter (fun x => nd x a ∈ p.2)).card)).card < K ∨
          p.1.card + p.2.card + i * m ≤ 2 * n + 1) := by
  classical
  induction i with
  | zero =>
    refine ⟨{(Finset.range (n+1), Finset.Icc 1 n)}, by simp, by simp, ?_⟩
    intro A hA
    refine ⟨_, Finset.mem_singleton_self _, ?_, Finset.filter_subset _ _, Or.inr ?_⟩
    · intro a ha; have := hA.1 a ha; simp; omega
    · simp; omega
  | succ i ih =>
    obtain ⟨𝒞, h1, h2, h3⟩ := ih
    refine ⟨𝒞 ∪ (𝒞 ×ˢ ((Finset.range (n+1)).powersetCard K ×ˢ smallW n d)).image
      (fun q => (stepP d q.2.1 q.1.1 q.1.2 q.2.2, stepQ q.2.1 q.1.2 q.2.2)), ?_, ?_, ?_⟩
    · refine (Finset.card_union_le _ _).trans ?_
      have a1 := Finset.card_image_le (s := 𝒞 ×ˢ ((Finset.range (n+1)).powersetCard K ×ˢ smallW n d))
        (f := fun q => (stepP d q.2.1 q.1.1 q.1.2 q.2.2, stepQ q.2.1 q.1.2 q.2.2))
      rw [Finset.card_product, Finset.card_product, Finset.card_powersetCard, Finset.card_range] at a1
      have a2 : (n+1).choose K ≤ (n+1)^K := Nat.choose_le_pow _ _
      calc _ ≤ 𝒞.card + 𝒞.card * ((n+1)^K * (smallW n d).card) := by
            refine Nat.add_le_add_left (a1.trans ?_) _
            gcongr
        _ = 𝒞.card * ((n+1)^K * (smallW n d).card + 1) := by ring
        _ ≤ _ := by rw [pow_succ]; gcongr
    · intro p hp
      rcases Finset.mem_union.1 hp with hp | hp
      · exact h2 p hp
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
        have := h2 q.1 (Finset.mem_product.1 hq).1
        exact ⟨(Finset.filter_subset _ _).trans this.1, Finset.sdiff_subset.trans this.2⟩
    · intro A hA
      obtain ⟨p, hp, a1, a2, a3⟩ := h3 A hA
      by_cases hgood : (A.filter (fun a => h ≤ (p.1.filter (fun x => nd x a ∈ p.2)).card)).card < K
      · exact ⟨p, Finset.mem_union_left _ hp, a1, a2, Or.inl hgood⟩
      · have a3 := a3.resolve_left hgood
        obtain ⟨F, hF1, hF2⟩ := Finset.exists_subset_card_eq (not_lt.1 hgood)
        obtain ⟨W, hW1, hW2, hW3⟩ := gc (nbh F p.2) p.2 (fun _ => Finset.inter_subset_right) d A
        have hA' : A ⊆ Finset.range (n+1) := by
          intro a ha; have := hA.1 a ha; simp; omega
        have hFA : F ⊆ A := hF1.trans (Finset.filter_subset _ _)
        refine ⟨(stepP d F p.1 p.2 W, stepQ F p.2 W), Finset.mem_union_right _ (Finset.mem_image.2
          ⟨(p, (F, W)), Finset.mem_product.2 ⟨hp, Finset.mem_product.2 ⟨Finset.mem_powersetCard.2
            ⟨hFA.trans hA', hF2⟩, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (hW1.trans hA'), hW2.trans ?_⟩⟩⟩, rfl⟩), ?_, ?_, Or.inr ?_⟩
        · simpa using Finset.card_le_card (h2 p hp).2
        · intro a ha
          exact Finset.mem_filter.2 ⟨a1 ha, (hW3 a ha).resolve_right (by omega)⟩
        · intro b hb
          refine Finset.mem_sdiff.2 ⟨a2 hb, fun hcon => ?_⟩
          obtain ⟨w, hw, hbw⟩ := Finset.mem_biUnion.1 hcon
          obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 (Finset.mem_inter.1 hbw).1
          exact nd_not_Bs (hW1 hw) (hFA hf) hb
        · have := step_card n K d m h hK p.1 p.2 F W (h2 p hp).1 hF2
            (fun f hf => (Finset.mem_filter.1 (hF1 hf)).2)
          simp only
          have e : (i+1) * m = i * m + m := by ring
          omega

lemma prod_two (J : Finset ℕ) (p : ℕ → Prop) (a b : ℝ) {i1 : DecidablePred p} [i2 : DecidablePred p] :
    ∏ d ∈ J, (@ite _ (p d) (i1 d) a b) = a ^ (J.filter p).card * b ^ (J.card - (J.filter p).card) := by
  obtain rfl : i1 = i2 := Subsingleton.elim _ _
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  congr 2
  have := Finset.card_filter_add_card_filter_not (s := J) p
  omega

lemma few_cover (n : ℕ) (R Q J E0 : Finset ℕ) (u v : ℕ → ℕ)
    (hJ : J ⊆ Finset.Icc 1 n)
    (hR : ∀ d ∈ J, u d ∈ R ∧ v d ∈ R) (hu : Set.InjOn u J) (hv : Set.InjOn v J)
    (huv : ∀ d ∈ J, ∀ e ∈ J, u d ≠ v e) (hQ : 6 * J.card ≤ 7 * (J ∩ Q).card) :
    Few {D | ∃ A, NF n A ∧ dif A = D ∧ A \ R = E0 ∧ (Finset.Icc 1 n).filter (fun d => d ∉ dif A) ⊆ Q ∧
        ∀ d ∈ J, (u d ∈ A ∨ v d ∈ A) → d ∈ dif A}
      (2 ^ R.card * (97/100) ^ J.card + 2 ^ Q.card * (995/1000) ^ (J ∩ Q).card) := by
  classical
  have f1 := few_weight {D | ∃ A, NF n A ∧ dif A = D ∧ A \ R = E0 ∧
      16 * (J.filter (fun d => u d ∈ A ∨ v d ∈ A)).card ≤ 10 * J.card} R (fun U => dif (E0 ∪ U))
      (fun U => ∏ d ∈ J, (fun p q : Prop => if p ∨ q then ((11:ℝ)/12)^3 else ((12:ℝ)/11)^5) (u d ∈ U) (v d ∈ U))
      (fun U => Finset.prod_nonneg (fun d _ => by dsimp only; split_ifs <;> positivity)) (by
        rintro D ⟨A, hA, hD, hE, hc⟩
        refine ⟨A ∩ R, Finset.inter_subset_right, ?_, ?_⟩
        · dsimp only
          refine le_of_le_of_eq ?_ (prod_two J (fun d => u d ∈ A ∩ R ∨ v d ∈ A ∩ R) _ _).symm
          have : J.filter (fun d => u d ∈ A ∩ R ∨ v d ∈ A ∩ R) = J.filter (fun d => u d ∈ A ∨ v d ∈ A) := by
            refine Finset.filter_congr (fun d hd => ?_)
            have := hR d hd
            simp [this.1, this.2]
          rw [this]
          set c := (J.filter (fun d => u d ∈ A ∨ v d ∈ A)).card
          rw [← pow_mul, ← pow_mul]
          have h1 : ((11:ℝ)/12)^(3*c) * ((12:ℝ)/11)^(3*c) = 1 := by rw [← mul_pow]; norm_num
          have h2 : ((12:ℝ)/11)^(3*c) ≤ ((12:ℝ)/11)^(5 * (J.card - c)) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          calc (1:ℝ) = _ := h1.symm
            _ ≤ _ := by gcongr
        · rw [← hD, ← hE]; congr 1
          ext z; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto)
  rw [sum_pair J u v (fun p q : Prop => if p ∨ q then ((11:ℝ)/12)^3 else ((12:ℝ)/11)^5) R hR hu hv huv] at f1
  have f2 := few_weight {D | ∃ A, NF n A ∧ dif A = D ∧ (Finset.Icc 1 n).filter (fun d => d ∉ dif A) ⊆ Q ∧
      16 * ((J ∩ Q).filter (fun d => d ∈ (Finset.Icc 1 n).filter (fun d => d ∉ dif A))).card ≤ 7 * (J ∩ Q).card} Q
      (fun U => Finset.Icc 1 n \ U)
      (fun U => ∏ d ∈ J ∩ Q, (fun p : Prop => if p then ((63:ℝ)/64)^9 else ((64:ℝ)/63)^7) (d ∈ U))
      (fun U => Finset.prod_nonneg (fun d _ => by dsimp only; split_ifs <;> positivity)) (by
        rintro D ⟨A, hA, hD, hE, hc⟩
        refine ⟨_, hE, ?_, ?_⟩
        · dsimp only
          refine le_of_le_of_eq ?_ (prod_two (J ∩ Q) (fun d => d ∈ (Finset.Icc 1 n).filter (fun d => d ∉ dif A)) _ _).symm
          set c := ((J ∩ Q).filter (fun d => d ∈ (Finset.Icc 1 n).filter (fun d => d ∉ dif A))).card
          rw [← pow_mul, ← pow_mul]
          have h1 : ((63:ℝ)/64)^(9*c) * ((64:ℝ)/63)^(9*c) = 1 := by rw [← mul_pow]; norm_num
          have h2 : ((64:ℝ)/63)^(9*c) ≤ ((64:ℝ)/63)^(7 * ((J ∩ Q).card - c)) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          calc (1:ℝ) = _ := h1.symm
            _ ≤ _ := by gcongr
        · rw [← hD]; ext z
          simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc]
          constructor
          · intro h; by_contra h'; exact h.2 ⟨h.1, h'⟩
          · intro h
            refine ⟨?_, fun h' => h'.2 h⟩
            obtain ⟨x, hx, y, hy, h3, h4⟩ := mem_dif.1 h
            have := hA.1 x hx
            omega)
  rw [sum_single (fun p : Prop => if p then ((63:ℝ)/64)^9 else ((64:ℝ)/63)^7) (J ∩ Q) Q Finset.inter_subset_right] at f2
  refine (Few.union f1 f2 (S := {D | ∃ A, NF n A ∧ dif A = D ∧ A \ R = E0 ∧ (Finset.Icc 1 n).filter (fun d => d ∉ dif A) ⊆ Q ∧
        ∀ d ∈ J, (u d ∈ A ∨ v d ∈ A) → d ∈ dif A}) ?_).mono (fun _ h => h) ?_
  · rintro D ⟨A, hA, hD, hE, hQ', hcov⟩
    by_cases hc : 16 * (J.filter (fun d => u d ∈ A ∨ v d ∈ A)).card ≤ 10 * J.card
    · exact Or.inl ⟨A, hA, hD, hE, hc⟩
    · refine Or.inr ⟨A, hA, hD, hQ', ?_⟩
      have h1 : ((J ∩ Q).filter (fun d => d ∈ (Finset.Icc 1 n).filter (fun d => d ∉ dif A))) ⊆
          J.filter (fun d => ¬ (u d ∈ A ∨ v d ∈ A)) := by
        intro d hd
        simp only [Finset.mem_filter, Finset.mem_inter] at hd ⊢
        exact ⟨hd.1.1, fun h => hd.2.2 (hcov d hd.1.1 h)⟩
      have h2 := Finset.card_le_card h1
      have h3 := Finset.card_filter_add_card_filter_not (s := J) (fun d => u d ∈ A ∨ v d ∈ A)
      omega
  · refine add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ _) (by positivity))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ _) (by positivity))
    all_goals norm_num

def phi (b c : ℕ) (x : ℕ) : ZMod b := ((x - c : ℕ) : ZMod b)

noncomputable def pf {G : Type*} [AddCommGroup G] (Y : Finset G) (z : G) : ℕ := by
  classical exact (Y.filter (fun y => y + z ∉ Y)).card

lemma pf_zero {G : Type*} [AddCommGroup G] (Y : Finset G) : pf Y 0 = 0 := by
  classical
  simp only [pf, add_zero]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx h; exact h hx

lemma pf_add {G : Type*} [AddCommGroup G] (Y : Finset G) (z w : G) : pf Y (z + w) ≤ pf Y z + pf Y w := by
  classical
  simp only [pf]
  have h : Y.filter (fun y => y + (z + w) ∉ Y) ⊆ Y.filter (fun y => y + z ∉ Y) ∪
      (Y.filter (fun y => y + w ∉ Y)).image (fun y => y - z) := by
    intro y hy
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hy
    by_cases h3 : y + z ∈ Y
    · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨y + z, Finset.mem_filter.2 ⟨h3, ?_⟩, by simp⟩)
      rwa [add_assoc]
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h1, h3⟩)
  refine (Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans ?_)
  exact Nat.add_le_add_left Finset.card_image_le _

lemma pf_neg {G : Type*} [AddCommGroup G] (Y : Finset G) (z : G) : pf Y (-z) = pf Y z := by
  classical
  simp only [pf]
  have e1 := Finset.card_filter_add_card_filter_not (s := Y) (fun y => y + z ∈ Y)
  have e2 := Finset.card_filter_add_card_filter_not (s := Y) (fun y => y + -z ∈ Y)
  have e3 : (Y.filter (fun y => y + z ∈ Y)).card = (Y.filter (fun y => y + -z ∈ Y)).card := by
    refine Finset.card_bij (fun y _ => y + z) ?_ ?_ ?_
    · intro y hy
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hy
      exact Finset.mem_filter.2 ⟨h2, by simpa using h1⟩
    · intro a _ b _ h; simpa using h
    · intro y hy
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hy
      exact ⟨y + -z, Finset.mem_filter.2 ⟨h2, by simpa using h1⟩, by simp⟩
  omega

lemma pf_sum {G : Type*} [AddCommGroup G] [Fintype G] (Y : Finset G) :
    ∑ z, pf Y z = Y.card * (Fintype.card G - Y.card) := by
  classical
  simp only [pf, Finset.card_filter]
  rw [Finset.sum_comm]
  rw [Finset.card_eq_sum_ones, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [one_mul, ← Finset.card_eq_sum_ones, ← Finset.card_compl, ← Finset.card_filter]
  refine Finset.card_bij (fun z _ => y + z) ?_ ?_ ?_
  · intro z hz; simpa using hz
  · intro a _ b _ h; simpa using h
  · intro z hz; exact ⟨z - y, by simpa using hz, by simp⟩

lemma period (n b c g : ℕ) (hb : 0 < b) (hcb : c + b ≤ n) (X Q : Finset ℕ) (hX : X ⊆ Finset.Icc c (c+b))
    (hcX : c ∈ X)
    (hcomp : ((Finset.Icc 1 n).filter (fun d => d ∉ Q ∧ c + d ∉ X)).card ≤ 4 * g)
    (ht : (X.filter (fun x => nd x (c+b) ∈ Q)).card ≤ g)
    (a : ℕ) (hac : c ≤ a) (hat : a ≤ c + b) (ha : (X.filter (fun x => nd x a ∈ Q)).card ≤ g) :
    pf (X.image (phi b c)) (phi b c a) ≤ 15 * g := by
  classical
  rw [← pf_neg]
  set Z := (Finset.Icc 1 n).filter (fun d => d ∉ Q ∧ c + d ∉ X) with hZ
  set B1 := X.filter (fun x => nd x a ∈ Q)
  set B2 := X.filter (fun x => a ≤ x ∧ x - a ∈ Z)
  set B3 := X.filter (fun x => x < a ∧ a - x ∈ Z)
  set B4 := X.filter (fun x => x < a ∧ c + (a - x) ∈ X ∧ nd (c + (a-x)) (c+b) ∈ Q)
  set B5 := X.filter (fun x => x < a ∧ b - (a - x) ∈ Z)
  have c2 : B2.card ≤ Z.card := Finset.card_le_card_of_injOn (fun x => x - a)
    (fun x hx => (Finset.mem_filter.1 hx).2.2) (by
      intro x hx y hy h
      have h1 := (Finset.mem_filter.1 hx).2.1; have h2 := (Finset.mem_filter.1 hy).2.1
      have h : x - a = y - a := h
      omega)
  have c3 : B3.card ≤ Z.card := Finset.card_le_card_of_injOn (fun x => a - x)
    (fun x hx => (Finset.mem_filter.1 hx).2.2) (by
      intro x hx y hy h
      have h1 := (Finset.mem_filter.1 hx).2.1; have h2 := (Finset.mem_filter.1 hy).2.1
      have h : a - x = a - y := h
      omega)
  have c4 : B4.card ≤ (X.filter (fun x => nd x (c+b) ∈ Q)).card := Finset.card_le_card_of_injOn (fun x => c + (a - x))
    (fun x hx => Finset.mem_filter.2 (Finset.mem_filter.1 hx).2.2) (by
      intro x hx y hy h
      have h1 := (Finset.mem_filter.1 hx).2.1; have h2 := (Finset.mem_filter.1 hy).2.1
      have h : c + (a - x) = c + (a - y) := h
      omega)
  have c5 : B5.card ≤ Z.card := Finset.card_le_card_of_injOn (fun x => b - (a - x))
    (fun x hx => (Finset.mem_filter.1 hx).2.2) (by
      intro x hx y hy h
      have h1 := (Finset.mem_filter.1 hx).2.1; have h2 := (Finset.mem_filter.1 hy).2.1
      have h3 := Finset.mem_Icc.1 (hX (Finset.mem_filter.1 hx).1)
      have h4 := Finset.mem_Icc.1 (hX (Finset.mem_filter.1 hy).1)
      have h : b - (a - x) = b - (a - y) := h
      omega)
  have hsub : (X.image (phi b c)).filter (fun y => y + -(phi b c a) ∉ X.image (phi b c)) ⊆
      (B1 ∪ (B2 ∪ (B3 ∪ (B4 ∪ B5)))).image (phi b c) := by
    intro y hy
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h1
    refine Finset.mem_image.2 ⟨x, ?_, rfl⟩
    by_contra hcon
    simp only [Finset.mem_union, not_or] at hcon
    obtain ⟨n1, n2, n3, n4, n5⟩ := hcon
    have hxr := Finset.mem_Icc.1 (hX hx)
    have n1 : nd x a ∉ Q := fun h => n1 (Finset.mem_filter.2 ⟨hx, h⟩)
    apply h2
    have cx : phi b c x = (x:ZMod b) - c := by rw [phi, Nat.cast_sub hxr.1]
    have ca : phi b c a = (a:ZMod b) - c := by rw [phi, Nat.cast_sub hac]
    have c0 : (0 : ZMod b) = phi b c c := by simp [phi]
    have pc : ∀ d, phi b c (c + d) = (d : ZMod b) := by intro d; simp [phi]
    rw [cx, ca]
    rcases lt_trichotomy x a with hlt | heq | hgt
    · have m1 : a - x ∉ Q := by
        have : nd x a = a - x := by unfold nd; omega
        rwa [this] at n1
      have m2 : a - x ∉ Z := fun h => n3 (Finset.mem_filter.2 ⟨hx, hlt, h⟩)
      have m3 : c + (a - x) ∈ X := by
        by_contra h
        exact m2 (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, m1, h⟩)
      have m4 : nd (c + (a-x)) (c+b) ∉ Q := fun h => n4 (Finset.mem_filter.2 ⟨hx, hlt, m3, h⟩)
      have e4 : nd (c + (a-x)) (c+b) = b - (a - x) := by unfold nd; omega
      rw [e4] at m4
      have m5 : b - (a - x) ∉ Z := fun h => n5 (Finset.mem_filter.2 ⟨hx, hlt, h⟩)
      have m6 : c + (b - (a - x)) ∈ X := by
        by_cases h0 : b - (a - x) = 0
        · rw [h0]; exact hcX
        · by_contra h
          exact m5 (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, m4, h⟩)
      refine Finset.mem_image.2 ⟨_, m6, ?_⟩
      rw [pc, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      simp
    · subst heq
      refine Finset.mem_image.2 ⟨c, hcX, ?_⟩
      rw [← c0]; simp
    · have m1 : x - a ∉ Q := by
        have : nd x a = x - a := by unfold nd; omega
        rwa [this] at n1
      have m2 : x - a ∉ Z := fun h => n2 (Finset.mem_filter.2 ⟨hx, hgt.le, h⟩)
      have m3 : c + (x - a) ∈ X := by
        by_contra h
        exact m2 (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, m1, h⟩)
      refine Finset.mem_image.2 ⟨_, m3, ?_⟩
      rw [pc, Nat.cast_sub (by omega)]
      ring
  have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
  have h2 := Finset.card_union_le B1 (B2 ∪ (B3 ∪ (B4 ∪ B5)))
  have h3 := Finset.card_union_le B2 (B3 ∪ (B4 ∪ B5))
  have h4 := Finset.card_union_le B3 (B4 ∪ B5)
  have h5 := Finset.card_union_le B4 B5
  have h6 : pf (X.image (phi b c)) (-(phi b c a)) =
    ((X.image (phi b c)).filter (fun y => y + -(phi b c a) ∉ X.image (phi b c))).card := by
    unfold pf; congr
  rw [h6]
  have h7 : B1.card ≤ g := ha
  omega

lemma phi_inj (b c : ℕ) (Y : Finset ℕ) (hY : ∀ y ∈ Y, c ≤ y ∧ y < c + b) : Set.InjOn (phi b c) Y := by
  intro x hx y hy h
  have h1 := hY x hx; have h2 := hY y hy
  simp only [phi] at h
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  omega

lemma phi_card (b c : ℕ) (Y : Finset ℕ) (hY : Y ⊆ Finset.Icc c (c+b)) :
    Y.card ≤ (Y.image (phi b c)).card + 1 := by
  classical
  have h1 : (Y.erase (c+b)).card ≤ (Y.image (phi b c)).card := by
    rw [← Finset.card_image_of_injOn (phi_inj b c (Y.erase (c+b)) (by
      intro y hy
      obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hy
      have := Finset.mem_Icc.1 (hY h2)
      omega))]
    exact Finset.card_le_card (Finset.image_subset_image (Finset.erase_subset _ _))
  have := Finset.pred_card_le_card_erase (s := Y) (a := c+b)
  omega


lemma struct (n b c g L : ℕ) (hb : 0 < b) (hcb : c + b ≤ n) (P Q A' : Finset ℕ)
    (hA' : A' ⊆ Finset.Icc c (c+b)) (hcA : c ∈ A') (htA : c + b ∈ A') (hAP : A' ⊆ P)
    (hQn : Q ⊆ Finset.Icc 1 n)
    (hgood : ∀ a ∈ A', (P.filter (fun x => nd x a ∈ Q)).card ≤ g)
    (hL : b < L * (A'.card - 1)) (hbig : 100 * (g + 1) ≤ n) :
    ∃ g0 : ZMod b, A' ⊆ (Finset.Icc c (c+b)).filter (fun x => phi b c x ∈ AddSubgroup.zmultiples g0) ∧
      (n ≤ 2 * (P ∩ (Finset.Icc c (c+b)).filter (fun x => phi b c x ∈ AddSubgroup.zmultiples g0)).card + 4 * g + 2 →
        n ≤ 2 * Q.card + 2 * g + 2 →
        2 * Q.card ≤ n + 6 * g + 6 ∧
        ((Finset.Icc 1 n).filter (fun d => d ∉ Q ∧ c + d ∉ P ∩ (Finset.Icc c (c+b)).filter (fun x => phi b c x ∈ AddSubgroup.zmultiples g0))).card ≤ 4 * (g + 1) ∧
        n ≤ 2 * b + 4 * g + 4 ∧
        ((2 * b ≤ n + 6 * g + 6 + 6 * (3 * L * (15 * (g + 1)))) ∨ (n ≤ b + 4 * g + 6 ∧ ∀ x ∈ Finset.Icc c (c+b), phi b c x ∈ AddSubgroup.zmultiples g0 → x % 2 = c % 2))) := by
  classical
  haveI : NeZero b := ⟨by omega⟩
  set S := A'.image (phi b c) with hS
  obtain ⟨g0, hg0⟩ : ∃ g0 : ZMod b, AddSubgroup.zmultiples g0 = AddSubgroup.closure (S : Set (ZMod b)) :=
    (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq_top _).1 inferInstance
  refine ⟨g0, ?_, ?_⟩
  · intro a ha
    refine Finset.mem_filter.2 ⟨hA' ha, ?_⟩
    rw [hg0]
    exact AddSubgroup.subset_closure (Finset.mem_coe.2 (Finset.mem_image_of_mem _ ha))
  set H := AddSubgroup.zmultiples g0 with hH
  set R := (Finset.Icc c (c+b)).filter (fun x => phi b c x ∈ H) with hR
  have hA'R : A' ⊆ R := by
    intro a ha
    refine Finset.mem_filter.2 ⟨hA' ha, ?_⟩
    rw [hg0]
    exact AddSubgroup.subset_closure (Finset.mem_coe.2 (Finset.mem_image_of_mem _ ha))
  intro h1 h2
  set X := P ∩ R with hX
  have hXR : X ⊆ Finset.Icc c (c+b) := Finset.inter_subset_right.trans (Finset.filter_subset _ _)
  have hA'X : A' ⊆ X := Finset.subset_inter hAP hA'R
  have hgX : ∀ a ∈ A', (X.filter (fun x => nd x a ∈ Q)).card ≤ g := fun a ha =>
    (Finset.card_le_card (Finset.filter_subset_filter _ Finset.inter_subset_left)).trans (hgood a ha)
  set X1 := X.image (fun x => x - c) with hX1
  have hX1c : X1.card = X.card := Finset.card_image_of_injOn (by
    intro x hx y hy h
    have a1 := Finset.mem_Icc.1 (hXR hx); have a2 := Finset.mem_Icc.1 (hXR hy)
    have h : x - c = y - c := h
    omega)
  have hint : (Q ∩ X1).card ≤ g := by
    refine le_trans ?_ (hgX c hcA)
    have : Q ∩ X1 ⊆ (X.filter (fun x => nd x c ∈ Q)).image (fun x => x - c) := by
      intro z hz
      obtain ⟨hz1, hz2⟩ := Finset.mem_inter.1 hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz2
      have a1 := Finset.mem_Icc.1 (hXR hx)
      refine Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hx, ?_⟩, rfl⟩
      have : nd x c = x - c := by unfold nd; omega
      rw [this]; exact hz1
    exact (Finset.card_le_card this).trans Finset.card_image_le
  have hun := Finset.card_union_add_card_inter Q X1
  have hUs : Q ∪ X1 ⊆ Finset.range (n+1) := by
    intro z hz
    rcases Finset.mem_union.1 hz with h | h
    · have := Finset.mem_Icc.1 (hQn h); exact Finset.mem_range.2 (by omega)
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
      have a1 := Finset.mem_Icc.1 (hXR hx)
      exact Finset.mem_range.2 (by omega)
  have hUc := Finset.card_sdiff_add_card_eq_card hUs
  rw [Finset.card_range] at hUc
  have hZc : ((Finset.Icc 1 n).filter (fun d => d ∉ Q ∧ c + d ∉ X)).card ≤ (Finset.range (n+1) \ (Q ∪ X1)).card := by
    refine Finset.card_le_card (fun d hd => ?_)
    obtain ⟨d1, d2, d3⟩ := Finset.mem_filter.1 hd
    have := Finset.mem_Icc.1 d1
    refine Finset.mem_sdiff.2 ⟨Finset.mem_range.2 (by omega), fun h => ?_⟩
    rcases Finset.mem_union.1 h with h | h
    · exact d2 h
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
      have a1 := Finset.mem_Icc.1 (hXR hx)
      apply d3
      rwa [show c + (x - c) = x by omega]
  have hcomp : ((Finset.Icc 1 n).filter (fun d => d ∉ Q ∧ c + d ∉ X)).card ≤ 4 * (g+1) := by omega
  have hper : ∀ a ∈ A', pf (X.image (phi b c)) (phi b c a) ≤ 15 * (g+1) := by
    intro a ha
    have := Finset.mem_Icc.1 (hA' ha)
    exact period n b c (g+1) hb hcb X Q hXR (hA'X hcA) hcomp ((hgX _ htA).trans (by omega)) a this.1 this.2
      ((hgX a ha).trans (by omega))
  set Y := X.image (phi b c) with hY
  have hSc : A'.card ≤ S.card + 1 := phi_card b c A' hA'
  have hw := walk (pf Y) S (15 * (g+1)) (pf_zero Y) (by
      intro s hs z
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hs
      have k1 := hper a ha
      have k2 := pf_add Y (phi b c a) z
      have k3 := pf_add Y (-(phi b c a)) z
      rw [pf_neg] at k3
      omega) (by
      intro s hs z
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hs
      have k1 := hper a ha
      have k3 := pf_add Y (-(phi b c a)) (phi b c a + z)
      rw [pf_neg, neg_add_cancel_left] at k3
      omega) L (by
      rw [ZMod.card]
      refine lt_of_lt_of_le hL (Nat.mul_le_mul_left _ ?_)
      omega)
  rw [← hg0] at hw
  have hXY : X.card ≤ Y.card + 1 := phi_card b c X hXR
  have hYX : Y.card ≤ X.card := Finset.card_image_le
  have hYH : Y.card ≤ Nat.card H := by
    have hsub : (Y : Set (ZMod b)) ⊆ (H : Set (ZMod b)) := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      exact (Finset.mem_filter.1 (Finset.mem_inter.1 hx).2).2
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset] at this
    exact this.trans (Nat.card_coe_set_eq (H : Set (ZMod b))).symm.le
  have hidx := H.card_mul_index
  rw [Nat.card_eq_fintype_card (α := ZMod b), ZMod.card] at hidx
  have hYb : Y.card ≤ b := by simpa [ZMod.card] using Finset.card_le_univ Y
  refine ⟨by omega, hcomp, by omega, ?_⟩
  have hi : H.index = 0 ∨ H.index = 1 ∨ H.index = 2 ∨ 3 ≤ H.index := by omega
  rcases hi with hi | hi | hi | hi
  · rw [hi] at hidx; omega
  · left
    have htop : H = ⊤ := AddSubgroup.index_eq_one.1 hi
    have hsum := pf_sum Y
    rw [ZMod.card] at hsum
    set Λ := 3 * L * (15 * (g+1)) with hΛ
    have hle : ∑ z, pf Y z ≤ b * Λ := by
      have := Finset.sum_le_card_nsmul Finset.univ (pf Y) Λ (fun z _ => hw z (by rw [htop]; trivial))
      simpa [ZMod.card] using this
    rw [hsum] at hle
    have h3 : b - Y.card ≤ 3 * Λ := by
      by_contra hcon
      have hcon : 3 * Λ + 1 ≤ b - Y.card := by omega
      have e1 := Nat.mul_le_mul_left Y.card hcon
      have e2 : b * Λ ≤ 3 * Y.card * Λ := Nat.mul_le_mul_right _ (by omega)
      have e3 : Y.card * (3 * Λ + 1) = 3 * Y.card * Λ + Y.card := by ring
      omega
    omega
  · right
    rw [hi] at hidx
    refine ⟨by omega, fun x hx hxH => ?_⟩
    have hx := Finset.mem_Icc.1 hx
    have h3 : Nat.card H • (⟨phi b c x, hxH⟩ : H) = 0 := card_nsmul_eq_zero'
    have h4 : (Nat.card H : ℕ) • (phi b c x) = 0 := by
      have h := congrArg Subtype.val h3
      exact h
    have h5 : ((Nat.card H * (x - c) : ℕ) : ZMod b) = 0 := by
      rw [nsmul_eq_mul, phi] at h4
      rw [Nat.cast_mul]; exact h4
    rw [ZMod.natCast_eq_zero_iff] at h5
    obtain ⟨k, hk⟩ := h5
    have hpos : 0 < Nat.card H := by omega
    have h6 : Nat.card H * (x - c) = Nat.card H * (2 * k) := by rw [hk]; nth_rewrite 1 [← hidx]; ring
    have h7 := Nat.eq_of_mul_eq_mul_left hpos h6
    omega
  · have := Nat.mul_le_mul_left (Nat.card H) hi
    omega

lemma pow_half (r : ℝ) (m k : ℕ) (hm : 0 < m) (h0 : 0 ≤ r) (h : r ^ m ≤ 1/2) :
    r ^ k ≤ (2:ℝ) ^ (-((k:ℝ)/m)) := by
  have h1 : r = (r^m)^(1/(m:ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
    rw [mul_one_div_cancel (by positivity), Real.rpow_one]
  have h2 : r ≤ (2:ℝ)^(-(1/(m:ℝ))) := by
    rw [h1, Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
  calc r^k ≤ ((2:ℝ)^(-(1/(m:ℝ))))^k := pow_le_pow_left₀ h0 h2 _
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring

lemma cov_gen (n g : ℕ) (hg : 1 ≤ g) (hn : 100000000 * g ≤ n) (R Q E0 I : Finset ℕ) (u v : ℕ → ℕ)
    (hI : I ⊆ Finset.Icc 1 n) (hR : ∀ d ∈ I, u d ∈ R ∧ v d ∈ R) (hu : Set.InjOn u I) (hv : Set.InjOn v I)
    (huv : ∀ d ∈ I, u d ≠ v d) (hIc : n ≤ 1000 * I.card)
    (hIQ : (I.filter (fun d => d ∉ Q)).card ≤ 4 * (g+1))
    (hRc : 1000000 * (2 * R.card) ≤ 1000001 * n) (hQc : 2 * Q.card ≤ n + 6 * g + 6) :
    Few {D | ∃ A, NF n A ∧ dif A = D ∧ A \ R = E0 ∧ Bs n A ⊆ Q ∧
        ∀ d ∈ I, (u d ∈ A ∨ v d ∈ A) → d ∈ dif A} (4 * (2:ℝ)^((n:ℝ)/2 - g)) := by
  classical
  obtain ⟨J, hJ, hJc, hJd⟩ := disj_sel I u v hu hv huv
  have hJQ : J.card ≤ (J ∩ Q).card + 4 * (g+1) := by
    have h1 := Finset.card_sdiff_add_card_inter J Q
    have h2 : (J \ Q).card ≤ (I.filter (fun d => d ∉ Q)).card := by
      refine Finset.card_le_card (fun d hd => ?_)
      obtain ⟨a, b⟩ := Finset.mem_sdiff.1 hd
      exact Finset.mem_filter.2 ⟨hJ a, b⟩
    omega
  have f := few_cover n R Q J E0 u v (hJ.trans hI) (fun d hd => hR d (hJ hd)) (hu.mono hJ) (hv.mono hJ) hJd (by omega)
  refine f.mono ?_ ?_
  · rintro D ⟨A, h1, h2, h3, h4, h5⟩
    exact ⟨A, h1, h2, h3, h4, fun d hd => h5 d (hJ hd)⟩
  · have p1 := pow_half (97/100) 25 J.card (by norm_num) (by norm_num) (by norm_num)
    have p2 := pow_half (995/1000) 140 (J ∩ Q).card (by norm_num) (by norm_num) (by norm_num)
    have b1 : n ≤ 3000 * J.card := by omega
    have b1 : (n:ℝ) ≤ 3000 * J.card := by exact_mod_cast b1
    have b2 : n ≤ 4000 * (J ∩ Q).card := by omega
    have b2 : (n:ℝ) ≤ 4000 * (J ∩ Q).card := by exact_mod_cast b2
    have b3 : 1000000 * (2 * (R.card:ℝ)) ≤ 1000001 * n := by exact_mod_cast hRc
    have b4 : 2 * (Q.card:ℝ) ≤ n + 6 * g + 6 := by exact_mod_cast hQc
    have b5 : 100000000 * (g:ℝ) ≤ n := by exact_mod_cast hn
    have b6 : (1:ℝ) ≤ g := by exact_mod_cast hg
    push_cast at p1 p2
    have q1 : (2:ℝ)^R.card * (97/100)^J.card ≤ (2:ℝ)^((n:ℝ)/2 - g) := by
      calc _ ≤ (2:ℝ)^(R.card:ℝ) * (2:ℝ)^(-((J.card:ℝ)/25)) := by rw [Real.rpow_natCast]; gcongr
        _ = (2:ℝ)^((R.card:ℝ) + -((J.card:ℝ)/25)) := by rw [Real.rpow_add (by norm_num)]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have q2 : (2:ℝ)^Q.card * (995/1000)^(J ∩ Q).card ≤ (2:ℝ)^((n:ℝ)/2 - g) := by
      calc _ ≤ (2:ℝ)^(Q.card:ℝ) * (2:ℝ)^(-(((J ∩ Q).card:ℝ)/140)) := by rw [Real.rpow_natCast]; gcongr
        _ = (2:ℝ)^((Q.card:ℝ) + -(((J ∩ Q).card:ℝ)/140)) := by rw [Real.rpow_add (by norm_num)]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have : (0:ℝ) < (2:ℝ)^((n:ℝ)/2 - g) := by positivity
    linarith

noncomputable def RR (b c k : ℕ) : Finset ℕ := by
  classical exact (Finset.Icc c (c+b)).filter (fun x => phi b c x ∈ AddSubgroup.zmultiples ((k:ℕ) : ZMod b))

def Data (n : ℕ) (P Q E : Finset ℕ) (c b k : ℕ) (A : Finset ℕ) : Prop :=
  NF n A ∧ A \ E ⊆ P ∩ RR b c k ∧ E ⊆ A ∧ Bs n A ⊆ Q

def Cond (n g : ℕ) (P Q : Finset ℕ) (c b k x y : ℕ) : Prop :=
  2 * (P ∩ RR b c k).card + 4 * g + 2 < n ∨ 2 * Q.card + 2 * g + 2 < n ∨
  (2 * Q.card ≤ n + 6 * g + 6 ∧
    ((Finset.Icc 1 n).filter (fun d => d ∉ Q ∧ c + d ∉ P ∩ RR b c k)).card ≤ 4 * (g + 1) ∧
    n ≤ 2 * b + 4 * g + 4 ∧ c + b ≤ n ∧
    ((1000000 * (2 * b + 2) ≤ 1000001 * n ∧
        ((n < 200 * c ∧ 200 * (c + b) < 199 * n) ∨ (199 * n ≤ 200 * (c+b) ∧ 0 < y ∧ 100 * y < 49 * n) ∨
          (200 * c ≤ n ∧ y < n ∧ 51 * n < 100 * y))) ∨
      ((∀ z ∈ RR b c k, z % 2 = c % 2) ∧ x % 2 ≠ c % 2 ∧ y % 2 ≠ c % 2 ∧ x ≠ y)))

set_option maxHeartbeats 4000000 in
lemma data_few (n g : ℕ) (hg : 1 ≤ g) (hn : 100000000 * g ≤ n) (P Q E : Finset ℕ) (c b k x y : ℕ)
    (hQn : Q ⊆ Finset.Icc 1 n)
    (hC : Cond n g P Q c b k x y) :
    Few {D | ∃ A, dif A = D ∧ Data n P Q E c b k A ∧ x ∈ A ∧ y ∈ A} (4 * (2:ℝ)^((n:ℝ)/2 - g)) := by
  classical
  have hRR : RR b c k ⊆ Finset.Icc c (c+b) := by unfold RR; exact Finset.filter_subset _ _
  have h4 : ∀ m : ℕ, 2 * m + 2 * g ≤ n → (2:ℝ)^m ≤ 4 * (2:ℝ)^((n:ℝ)/2 - g) := by
    intro m hm
    have h1 : 2 * (m:ℝ) + 2 * g ≤ n := by exact_mod_cast hm
    have := pow_rp m ((n:ℝ)/2 - g) (by linarith)
    have : (0:ℝ) < (2:ℝ)^((n:ℝ)/2 - g) := by positivity
    linarith
  have hdn : ∀ A, NF n A → ∀ d ∈ dif A, 1 ≤ d ∧ d ≤ n := by
    intro A hA d hd
    obtain ⟨x, hx, y, hy, h1, h2⟩ := mem_dif.1 hd
    have := hA.1 x hx; omega
  rcases hC with hC | hC | ⟨hQ, hZ, hbn, hcb, hC⟩
  · refine (few_pow _ (P ∩ RR b c k) (fun U => dif (E ∪ U)) ?_).mono (fun _ h => h) (h4 _ (by omega))
    rintro D ⟨A, hD, ⟨hA, h1, h2, h3⟩, _⟩
    refine ⟨A \ E, h1, ?_⟩
    rw [← hD]; congr 1
    exact Finset.union_sdiff_of_subset h2
  · refine (few_pow _ Q (fun U => Finset.Icc 1 n \ U) ?_).mono (fun _ h => h) (h4 _ (by omega))
    rintro D ⟨A, hD, ⟨hA, h1, h2, h3⟩, _⟩
    refine ⟨_, h3, ?_⟩
    rw [← hD]; ext z
    simp only [Finset.mem_sdiff, Bs, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · intro h; by_contra h'; exact h.2 ⟨h.1, h'⟩
    · intro h; exact ⟨hdn A hA z h, fun h' => h'.2 h⟩
  rcases hC with ⟨hb2, hC⟩ | ⟨hpar, hx, hy, hxy⟩
  · have hbig : ∀ d, b < d → c + d ∉ P ∩ RR b c k := by
      intro d hd h
      have := Finset.mem_Icc.1 (hRR (Finset.mem_inter.1 h).2)
      omega
    have hsd : ∀ A, Data n P Q E c b k A → A \ Finset.Icc c (c+b) = E \ Finset.Icc c (c+b) := by
      rintro A ⟨hA, h1, h2, h3⟩
      ext z
      simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨h5, h6⟩
        refine ⟨?_, h6⟩
        by_contra h7
        exact h6 (hRR (Finset.mem_inter.1 (h1 (Finset.mem_sdiff.2 ⟨h5, h7⟩))).2)
      · rintro ⟨h5, h6⟩; exact ⟨h2 h5, h6⟩
    rcases hC with ⟨c1, c2⟩ | hC
    · set r := n / 200 with hr
      have hcount : 2 * (Q ∩ Finset.Icc 1 (n-r)).card + 2 * g ≤ n := by
        have e1 := Finset.card_sdiff_add_card_inter Q (Finset.Icc 1 (n-r))
        have e2 : r ≤ (Q \ Finset.Icc 1 (n-r)).card + 4 * (g+1) := by
          have : Finset.Ioc (n-r) n ⊆ (Q \ Finset.Icc 1 (n-r)) ∪ (Finset.Icc 1 n).filter (fun d => d ∉ Q ∧ c + d ∉ P ∩ RR b c k) := by
            intro d hd
            have hd := Finset.mem_Ioc.1 hd
            by_cases hdQ : d ∈ Q
            · refine Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hdQ, fun h => ?_⟩)
              have := Finset.mem_Icc.1 h; omega
            · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, hd.2⟩, hdQ, hbig d (by omega)⟩)
          have := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
          rw [Nat.card_Ioc] at this
          omega
        omega
      refine (few_pow _ (Q ∩ Finset.Icc 1 (n-r)) (fun U => (Finset.Icc 1 (n-r) \ U) ∪ (dif E).filter (fun d => n - r < d)) ?_).mono (fun _ h => h) (h4 _ hcount)
      rintro D ⟨A, hD, ⟨hA, h1, h2, h3⟩, _⟩
      refine ⟨Bs n A ∩ Finset.Icc 1 (n-r), Finset.inter_subset_inter_right h3, ?_⟩
      rw [← hD]; ext z
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, Bs, Finset.mem_filter, Finset.mem_Icc]
      have hE : ∀ a ∈ A, a < c ∨ c + b < a → a ∈ E := by
        intro a ha hh
        by_contra h7
        have := Finset.mem_Icc.1 (hRR (Finset.mem_inter.1 (h1 (Finset.mem_sdiff.2 ⟨ha, h7⟩))).2)
        omega
      constructor
      · rintro (⟨h5, h6⟩ | ⟨h5, h6⟩)
        · by_contra h7; exact h6 ⟨⟨⟨h5.1, by omega⟩, h7⟩, h5⟩
        · obtain ⟨a, ha, a', ha', h7, h8⟩ := mem_dif.1 h5
          exact mem_dif.2 ⟨a, h2 ha, a', h2 ha', h7, h8⟩
      · intro hz
        have hzn := hdn A hA z hz
        by_cases h5 : z ≤ n - r
        · exact Or.inl ⟨⟨hzn.1, h5⟩, fun h => h.1.2 hz⟩
        · right
          refine ⟨?_, by omega⟩
          obtain ⟨a, ha, a', ha', h7, h8⟩ := mem_dif.1 hz
          have := hA.1 a ha
          exact mem_dif.2 ⟨a, hE a ha (by omega), a', hE a' ha' (by omega), h7, h8⟩
    · set I := Finset.Ioc (n/2 + n/1000) (n/2 + n/400) with hI
      have hIr : ∀ d ∈ I, n/2 + n/1000 < d ∧ d ≤ n/2 + n/400 := fun d hd => Finset.mem_Ioc.1 hd
      have hIn : I ⊆ Finset.Icc 1 n := by
        intro d hd; have := hIr d hd; exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
      have hIc : n ≤ 1000 * I.card := by rw [hI, Nat.card_Ioc]; omega
      have hIQ : (I.filter (fun d => d ∉ Q)).card ≤ 4 * (g+1) := by
        refine le_trans (Finset.card_le_card (fun d hd => ?_)) hZ
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hd
        have := hIr d h1
        exact Finset.mem_filter.2 ⟨hIn h1, h2, hbig d (by omega)⟩
      have hRc : 1000000 * (2 * (Finset.Icc c (c+b)).card) ≤ 1000001 * n := by rw [Nat.card_Icc]; omega
      rcases hC with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
      · refine (cov_gen n g hg hn (Finset.Icc c (c+b)) Q (E \ Finset.Icc c (c+b)) I (fun d => d) (fun d => d + y)
          hIn ?_ (fun a _ b _ h => h) (fun a _ b _ h => by simpa using h) (fun d _ => by simp; omega) hIc hIQ hRc hQ).mono ?_ le_rfl
        · intro d hd; have := hIr d hd
          exact ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩
        · rintro D ⟨A, hD, hdat, hxA, hyA⟩
          refine ⟨A, hdat.1, hD, hsd A hdat, hdat.2.2.2, fun d hd h => ?_⟩
          have := hIr d hd
          rcases h with h | h
          · exact mem_dif.2 ⟨d, h, 0, hdat.1.2.1, by omega, by omega⟩
          · exact mem_dif.2 ⟨d + y, h, y, hyA, by omega, by omega⟩
      · refine (cov_gen n g hg hn (Finset.Icc c (c+b)) Q (E \ Finset.Icc c (c+b)) I (fun d => n - d) (fun d => y - d)
          hIn ?_ ?_ ?_ ?_ hIc hIQ hRc hQ).mono ?_ le_rfl
        · intro d hd; have := hIr d hd
          exact ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩
        · intro d hd e he h
          have := hIr d hd; have := hIr e he
          have h : n - d = n - e := h
          omega
        · intro d hd e he h
          have := hIr d hd; have := hIr e he
          have h : y - d = y - e := h
          omega
        · intro d hd
          have := hIr d hd
          show n - d ≠ y - d
          omega
        · rintro D ⟨A, hD, hdat, hxA, hyA⟩
          refine ⟨A, hdat.1, hD, hsd A hdat, hdat.2.2.2, fun d hd h => ?_⟩
          have := hIr d hd
          rcases h with h | h
          · exact mem_dif.2 ⟨n, hdat.1.2.2, n - d, h, by omega, by omega⟩
          · exact mem_dif.2 ⟨y, hyA, y - d, h, by omega, by omega⟩
  · by_cases hxyn : x ≤ n ∧ y ≤ n
    swap
    · refine ⟨∅, ?_, by simp; positivity⟩
      rintro D ⟨A, hD, hdat, hxA, hyA⟩
      exact (hxyn ⟨hdat.1.1 x hxA, hdat.1.1 y hyA⟩).elim
    obtain ⟨hxn, hyn⟩ := hxyn
    set R2 := (Finset.range (n+1)).filter (fun a => a % 2 = c % 2) with hR2
    set u : ℕ → ℕ := fun d => if 2 * x ≤ n then x + d else x - d with hu
    set v : ℕ → ℕ := fun d => if 2 * y ≤ n then y + d else y - d with hv
    set I0 := (Finset.Ico (n/16+1) (n/8-1)).image (fun j => 2 * j + 1) with hI0
    set I := I0.filter (fun d => u d ≠ v d) with hI
    have hIr : ∀ d ∈ I0, d % 2 = 1 ∧ 1 ≤ d ∧ 4 * d ≤ n := by
      intro d hd
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hd
      have := Finset.mem_Ico.1 hj
      refine ⟨by omega, by omega, by omega⟩
    have hII : I ⊆ I0 := Finset.filter_subset _ _
    have hI0c : I0.card = n/8 - 1 - (n/16+1) := by
      rw [hI0, Finset.card_image_of_injective _ (fun a b h => by simpa using h), Nat.card_Ico]
    have hbad : (I0.filter (fun d => ¬ (u d ≠ v d))).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro d hd e he
      obtain ⟨d1, d2⟩ := Finset.mem_filter.1 hd
      obtain ⟨e1, e2⟩ := Finset.mem_filter.1 he
      have := hIr d d1; have := hIr e e1
      simp only [hu, hv, not_not] at d2 e2
      split_ifs at d2 e2 <;> omega
    have hsplit := Finset.card_filter_add_card_filter_not (s := I0) (fun d => u d ≠ v d)
    have hIc : n ≤ 1000 * I.card := by
      have e : I.card = (I0.filter (fun d => u d ≠ v d)).card := rfl
      omega
    have hIn : I ⊆ Finset.Icc 1 n := by
      intro d hd; have := hIr d (hII hd); exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
    refine (cov_gen n g hg hn R2 Q (E \ R2) I u v hIn ?_ ?_ ?_ (fun d hd => (Finset.mem_filter.1 hd).2) hIc ?_ ?_ hQ).mono ?_ le_rfl
    · intro d hd
      have := hIr d (hII hd)
      constructor
      · refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, ?_⟩ <;> simp only [hu] <;> split_ifs <;> omega
      · refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, ?_⟩ <;> simp only [hv] <;> split_ifs <;> omega
    · intro d hd e he h
      have := hIr d (hII hd); have := hIr e (hII he)
      simp only [hu] at h
      split_ifs at h <;> omega
    · intro d hd e he h
      have := hIr d (hII hd); have := hIr e (hII he)
      simp only [hv] at h
      split_ifs at h <;> omega
    · refine le_trans (Finset.card_le_card (fun d hd => ?_)) hZ
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hd
      have := hIr d (hII h1)
      refine Finset.mem_filter.2 ⟨hIn h1, h2, fun h => ?_⟩
      have := hpar _ (Finset.mem_inter.1 h).2
      omega
    · have : R2.card ≤ (n+1+1)/2 := (card_par' (n+1) (c%2) (by omega)).1
      omega
    · rintro D ⟨A, hD, hdat, hxA, hyA⟩
      refine ⟨A, hdat.1, hD, ?_, hdat.2.2.2, fun d hd h => ?_⟩
      · obtain ⟨hA, h1, h2, h3⟩ := hdat
        ext z
        simp only [Finset.mem_sdiff]
        constructor
        · rintro ⟨h5, h6⟩
          refine ⟨?_, h6⟩
          by_contra h7
          have h8 := hpar z (Finset.mem_inter.1 (h1 (Finset.mem_sdiff.2 ⟨h5, h7⟩))).2
          have := hA.1 z h5
          exact h6 (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), h8⟩)
        · rintro ⟨h5, h6⟩; exact ⟨h2 h5, h6⟩
      · have := hIr d (hII hd)
        simp only [hu, hv] at h
        rcases h with h | h
        · split_ifs at h
          · exact mem_dif.2 ⟨x + d, h, x, hxA, by omega, by omega⟩
          · exact mem_dif.2 ⟨x, hxA, x - d, h, by omega, by omega⟩
        · split_ifs at h
          · exact mem_dif.2 ⟨y + d, h, y, hyA, by omega, by omega⟩
          · exact mem_dif.2 ⟨y, hyA, y - d, h, by omega, by omega⟩


lemma reflect (n : ℕ) (A : Finset ℕ) (hA : NF n A) :
    ∃ A', NF n A' ∧ dif A' = dif A ∧ ∀ a ∈ A', n - a ∈ A ∧ a ≤ n := by
  classical
  refine ⟨A.image (fun a => n - a), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
    exact Nat.sub_le _ _
  · exact Finset.mem_image.2 ⟨n, hA.2.2, by simp⟩
  · exact Finset.mem_image.2 ⟨0, hA.2.1, by simp⟩
  · ext d
    simp only [mem_dif, Finset.exists_mem_image]
    constructor
    · rintro ⟨x, hx, y, hy, h1, h2⟩
      have a1 := hA.1 x hx; have a2 := hA.1 y hy
      exact ⟨y, hy, x, hx, by omega, by omega⟩
    · rintro ⟨x, hx, y, hy, h1, h2⟩
      have a1 := hA.1 x hx; have a2 := hA.1 y hy
      exact ⟨y, hy, x, hx, by omega, by omega⟩
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
    have := hA.1 x hx
    exact ⟨by rwa [show n - (n - x) = x by omega], Nat.sub_le _ _⟩

lemma data_ex (n g K d2 : ℕ) (hg : 1 ≤ g) (hd2 : 0 < d2)
    (hn : (1000000 * (14 + 540 * (4 * d2)) + 100000000) * g ≤ n) (hnK : d2 * (4 * K + 8) ≤ n)
    (A : Finset ℕ) (hA : NF n A) (hsp : n < A.card * d2)
    (hInt : ¬ ∃ A', NF n A' ∧ dif A' = dif A ∧ ∀ a ∈ A', a ≠ 0 → 49 * n ≤ 100 * a)
    (hPar : ¬ ∃ x p, ∀ a ∈ A, a ≠ x → a % 2 = p)
    (P Q : Finset ℕ) (hQn : Q ⊆ Finset.Icc 1 n) (hAP : A ⊆ P) (hBQ : Bs n A ⊆ Q)
    (hE : (A.filter (fun a => g + 1 ≤ (P.filter (fun x => nd x a ∈ Q)).card)).card < K) :
    ∃ E ⊆ A, E.card < K ∧ ∃ c ≤ n, ∃ b ≤ n, ∃ k ≤ n, ∃ x ∈ A, ∃ y ∈ A,
      Data n P Q E c b k A ∧ Cond n g P Q c b k x y := by
  classical
  set E := A.filter (fun a => g + 1 ≤ (P.filter (fun x => nd x a ∈ Q)).card) with hEdef
  have hEA : E ⊆ A := Finset.filter_subset _ _
  have hcard := Finset.card_sdiff_add_card_eq_card hEA
  set A' := A \ E with hA'
  have hAc : 4 * K + 8 < A.card := by
    by_contra h
    have h := Nat.mul_le_mul_left d2 (not_lt.1 h)
    rw [mul_comm A.card d2] at hsp
    omega
  have hne : A'.Nonempty := Finset.card_pos.1 (by omega)
  have hA'A : A' ⊆ A := Finset.sdiff_subset
  set c := A'.min' hne with hc
  have hcA' : c ∈ A' := A'.min'_mem hne
  have htA' : A'.max' hne ∈ A' := A'.max'_mem hne
  have hct : c ≤ A'.max' hne := A'.min'_le _ htA'
  have htn : A'.max' hne ≤ n := hA.1 _ (hA'A htA')
  obtain ⟨b, hb⟩ : ∃ b, A'.max' hne = c + b := ⟨A'.max' hne - c, by omega⟩
  have hA'I : A' ⊆ Finset.Icc c (c+b) := by
    intro a ha
    exact Finset.mem_Icc.2 ⟨A'.min'_le a ha, hb ▸ A'.le_max' a ha⟩
  have hb0 : 0 < b := by
    have := Finset.card_le_card hA'I
    rw [Nat.card_Icc] at this
    omega
  rw [hb] at htA' htn
  haveI : NeZero b := ⟨by omega⟩
  have hbig : 100 * (g+1) ≤ n := by nlinarith
  obtain ⟨g0, hs1, hs2⟩ := struct n b c g (4 * d2) hb0 htn P Q A' hA'I hcA' htA' (hA'A.trans hAP) hQn (by
      intro a ha
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 ha
      by_contra h3
      exact h2 (Finset.mem_filter.2 ⟨h1, by omega⟩)) (by
      have h1 : A.card ≤ 4 * (A'.card - 1) := by omega
      have h2 := Nat.mul_le_mul_left d2 h1
      calc b ≤ n := by omega
        _ < A.card * d2 := hsp
        _ = d2 * A.card := by ring
        _ ≤ d2 * (4 * (A'.card - 1)) := h2
        _ = _ := by ring) hbig
  have hk : ((g0.val : ℕ) : ZMod b) = g0 := ZMod.natCast_zmod_val g0
  have hkb : g0.val < b := ZMod.val_lt g0
  have hRR : RR b c g0.val = (Finset.Icc c (c+b)).filter (fun x => phi b c x ∈ AddSubgroup.zmultiples g0) := by
    unfold RR
    rw [hk]
  have hmemRR : ∀ x, x ∈ RR b c g0.val ↔ x ∈ Finset.Icc c (c+b) ∧ phi b c x ∈ AddSubgroup.zmultiples g0 := by
    intro x; rw [hRR, Finset.mem_filter]
  rw [← hRR] at hs1 hs2
  have hdata : Data n P Q E c b g0.val A :=
    ⟨hA, fun a ha => Finset.mem_inter.2 ⟨hAP (hA'A ha), hs1 ha⟩, hEA, hBQ⟩
  suffices h : ∃ x ∈ A, ∃ y ∈ A, Cond n g P Q c b g0.val x y by
    obtain ⟨x, hx, y, hy, h⟩ := h
    exact ⟨E, hEA, hE, c, by omega, b, by omega, g0.val, by omega, x, hx, y, hy, hdata, h⟩
  by_cases c1 : 2 * (P ∩ RR b c g0.val).card + 4 * g + 2 < n
  · exact ⟨0, hA.2.1, 0, hA.2.1, Or.inl c1⟩
  by_cases c2 : 2 * Q.card + 2 * g + 2 < n
  · exact ⟨0, hA.2.1, 0, hA.2.1, Or.inr (Or.inl c2)⟩
  obtain ⟨r1, r2, r3, r4⟩ := hs2 (by omega) (by omega)
  rcases r4 with r4 | ⟨r4, r5⟩
  · have hb2 : 1000000 * (2 * b + 2) ≤ 1000001 * n := by
      have e1 : 6 * (3 * (4 * d2) * (15 * (g+1))) ≤ 540 * (4 * d2) * g := by nlinarith
      have e2 : 1000000 * (14 + 540 * (4 * d2)) * g = 14000000 * g + 1000000 * (540 * (4 * d2) * g) := by ring
      have e3 : (1000000 * (14 + 540 * (4 * d2)) + 100000000) * g = 1000000 * (14 + 540 * (4 * d2)) * g + 100000000 * g := by ring
      omega
    by_cases d1 : n < 200 * c ∧ 200 * (c + b) < 199 * n
    · exact ⟨0, hA.2.1, 0, hA.2.1, Or.inr (Or.inr ⟨r1, r2, r3, htn, Or.inl ⟨hb2, Or.inl d1⟩⟩)⟩
    by_cases d3 : 199 * n ≤ 200 * (c+b)
    · by_cases d4 : ∃ y ∈ A, 0 < y ∧ 100 * y < 49 * n
      · obtain ⟨y, hy, hy1, hy2⟩ := d4
        exact ⟨0, hA.2.1, y, hy, Or.inr (Or.inr ⟨r1, r2, r3, htn, Or.inl ⟨hb2, Or.inr (Or.inl ⟨d3, hy1, hy2⟩)⟩⟩)⟩
      · exfalso
        refine hInt ⟨A, hA, rfl, fun a ha ha0 => ?_⟩
        by_contra h
        exact d4 ⟨a, ha, by omega, by omega⟩
    · by_cases d4 : ∃ y ∈ A, y < n ∧ 51 * n < 100 * y
      · obtain ⟨y, hy, hy1, hy2⟩ := d4
        exact ⟨0, hA.2.1, y, hy, Or.inr (Or.inr ⟨r1, r2, r3, htn, Or.inl ⟨hb2, Or.inr (Or.inr ⟨by omega, hy1, hy2⟩)⟩⟩)⟩
      · exfalso
        obtain ⟨A2, h1, h2, h3⟩ := reflect n A hA
        refine hInt ⟨A2, h1, h2, fun a ha ha0 => ?_⟩
        by_contra h
        have := h3 a ha
        exact d4 ⟨n - a, this.1, by omega, by omega⟩
  · push Not at hPar
    obtain ⟨x, hx, hx1, hx2⟩ := hPar (n+1) (c%2)
    obtain ⟨y, hy, hy1, hy2⟩ := hPar x (c%2)
    refine ⟨x, hx, y, hy, Or.inr (Or.inr ⟨r1, r2, r3, htn, Or.inr ⟨fun z hz => ?_, hx2, hy2, fun h => hy1 h.symm⟩⟩)⟩
    have := (hmemRR z).1 hz
    exact r5 z this.1 this.2

lemma poly_ev (K : ℕ) (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, ((n:ℝ)+1)^K ≤ (2:ℝ)^(ε * n) := by
  have h1 : (1:ℝ) < (2:ℝ)^ε := Real.one_lt_rpow (by norm_num) hε
  have h := tendsto_pow_const_div_const_pow_of_one_lt K h1
  have h2 := h.comp (tendsto_add_atTop_nat 1)
  have hpos : (0:ℝ) < ((2:ℝ)^ε)⁻¹ := by positivity
  have h3 := h2.eventually (gt_mem_nhds hpos)
  obtain ⟨N, hN⟩ := eventually_atTop.1 h3
  refine ⟨N, fun n hn => ?_⟩
  have := hN n hn
  simp only [Function.comp] at this
  rw [div_lt_iff₀ (by positivity), pow_succ] at this
  push_cast at this
  have e : ((2:ℝ)^ε)⁻¹ * (((2:ℝ)^ε)^n * (2:ℝ)^ε) = ((2:ℝ)^ε)^n := by field_simp
  rw [e] at this
  rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
  exact this.le

lemma few_pow_sparse (n d2 : ℕ) (e : ℝ)
    (h : (((Finset.range (n+1)).powerset.filter (fun W => W.card * d2 ≤ n)).card : ℝ) ≤ (2:ℝ) ^ (e * ((Finset.range (n+1)).card + n))) :
    Few {D | ∃ A, NF n A ∧ dif A = D ∧ A.card * d2 ≤ n} ((2:ℝ) ^ (e * ((Finset.range (n+1)).card + n))) := by
  classical
  refine ⟨((Finset.range (n+1)).powerset.filter (fun W => W.card * d2 ≤ n)).image dif, ?_, le_trans ?_ h⟩
  · rintro D ⟨A, hA, hD, hc⟩
    exact Finset.mem_image.2 ⟨A, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (fun a ha => Finset.mem_range.2 (by
      have := hA.1 a ha; omega)), hc⟩, hD⟩
  · exact_mod_cast Finset.card_image_le

lemma stab : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, Few {D | ∃ A, NF n A ∧ dif A = D ∧
    (¬ ∃ A', NF n A' ∧ dif A' = dif A ∧ ∀ a ∈ A', a ≠ 0 → 49 * n ≤ 100 * a) ∧
    ¬ ∃ x p, ∀ a ∈ A, a ≠ x → a % 2 = p} (C * (2:ℝ) ^ ((n:ℝ)/2)) := by
  classical
  obtain ⟨d2, hd2, hwb2⟩ := wb (1/10) (by norm_num)
  obtain ⟨G, hG⟩ : ∃ G, G = 1000000 * (14 + 540 * (4 * d2)) + 100000000 := ⟨_, rfl⟩
  have hG1 : 1 ≤ G := by omega
  have hGr : (1:ℝ) ≤ G := by exact_mod_cast hG1
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = 1 / (1024 * (G:ℝ)^2) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; positivity
  obtain ⟨d, hd, hwb⟩ := wb ε hε
  set K := 8 * d * G with hK
  have hK8 : 8 ≤ K := by rw [hK]; nlinarith [Nat.mul_le_mul hd hG1]
  obtain ⟨N0, hN0⟩ := poly_ev K ε hε
  set N1 := N0 + d2 * (4 * K + 8) + K * d + 4 * G with hN1
  refine ⟨(2:ℝ)^(N1+1) + (2 + (2:ℝ)^(32 * G + 3)), by positivity, fun n => ?_⟩
  have h2p : (0:ℝ) < (2:ℝ)^((n:ℝ)/2) := by positivity
  by_cases hnN : n < N1
  · refine (few_pow {D | ∃ A, NF n A ∧ dif A = D} (Finset.range (n+1)) dif ?_).mono ?_ ?_
    · rintro D ⟨A, hA, hD⟩
      exact ⟨A, fun a ha => Finset.mem_range.2 (by have := hA.1 a ha; omega), hD⟩
    · rintro D ⟨A, hA, hD, _⟩; exact ⟨A, hA, hD⟩
    · rw [Finset.card_range]
      have e1 : (2:ℝ)^(n+1) ≤ (2:ℝ)^(N1+1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have e2 : (1:ℝ) ≤ (2:ℝ)^((n:ℝ)/2) := Real.one_le_rpow (by norm_num) (by positivity)
      have e3 : (0:ℝ) < (2:ℝ)^(N1+1) := by positivity
      have e4 : (0:ℝ) < 2 + (2:ℝ)^(32 * G + 3) := by positivity
      nlinarith
  have hnN := not_lt.1 hnN
  set g := n / G with hg
  have hg1 : 4 ≤ g := by rw [hg, Nat.le_div_iff_mul_le (by omega)]; omega
  have hgG : G * g ≤ n := Nat.mul_div_le n G
  have hgG2 : n < G * (g + 1) := Nat.lt_mul_div_succ n (by omega)
  have hKh : 2 * K * ((g+1)/4) + 2 * d * (n+1) < K * (g+1) := by
    have e1 : 4 * (K * ((g+1)/4)) ≤ K * (g+1) := by
      have := Nat.mul_le_mul_left K (Nat.mul_div_le (g+1) 4)
      calc _ = K * (4 * ((g+1)/4)) := by ring
        _ ≤ _ := this
    have e2 : 4 * (2 * d * (n+1)) ≤ K * (g+1) := by
      have := Nat.mul_le_mul_left (8 * d) (Nat.succ_le_of_lt hgG2)
      calc _ = 8 * d * (n+1) := by ring
        _ ≤ 8 * d * (G * (g+1)) := this
        _ = _ := by rw [hK]; ring
    have e3 : 0 < K * (g+1) := by positivity
    have e4 : 2 * K * ((g+1)/4) = 2 * (K * ((g+1)/4)) := by ring
    omega
  obtain ⟨𝒞, hC1, hC2, hC3⟩ := cont n K d ((g+1)/4) (g+1) hd hKh (16 * G)
  have him : 2 * n + 1 < 16 * G * ((g+1)/4) := by
    have e1 : g + 1 ≤ 7 * ((g+1)/4) := by omega
    have e2 := Nat.mul_le_mul_left (16 * G) e1
    have e3 : 16 * G * (g+1) = 16 * (G * (g+1)) := by ring
    have e4 : 16 * G * (7 * ((g+1)/4)) = 7 * (16 * G * ((g+1)/4)) := by ring
    omega
  have f1 := few_pow_sparse n d2 (1/10) (hwb2 (Finset.range (n+1)) n)
  have f2 := Few.const (𝒞 ×ˢ (smallW n d ×ˢ ((Finset.range (n+1)) ×ˢ ((Finset.range (n+1)) ×ˢ ((Finset.range (n+1)) ×ˢ
      ((Finset.range (n+1)) ×ˢ (Finset.range (n+1))))))))
    {D | ∃ A, NF n A ∧ dif A = D ∧ n < A.card * d2 ∧
    (¬ ∃ A', NF n A' ∧ dif A' = dif A ∧ ∀ a ∈ A', a ≠ 0 → 49 * n ≤ 100 * a) ∧
    ¬ ∃ x p, ∀ a ∈ A, a ≠ x → a % 2 = p}
    (fun q => {D | q.1.2 ⊆ Finset.Icc 1 n ∧ Cond n g q.1.1 q.1.2 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2 ∧
      ∃ A, dif A = D ∧ Data n q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 A ∧ q.2.2.2.2.2.1 ∈ A ∧ q.2.2.2.2.2.2 ∈ A})
    (4 * (2:ℝ)^((n:ℝ)/2 - g)) (by
      rintro ⟨⟨P, Q⟩, E, c, b, k, x, y⟩ _
      by_cases h : Q ⊆ Finset.Icc 1 n ∧ Cond n g P Q c b k x y
      · refine (data_few n g (by omega) ?_ P Q E c b k x y h.1 h.2).mono (fun D hD => hD.2.2) le_rfl
        have : 100000000 * g ≤ G * g := Nat.mul_le_mul_right _ (by omega)
        omega
      · exact ⟨∅, fun D hD => (h ⟨hD.1, hD.2.1⟩).elim, by simp; positivity⟩) (by
      rintro D ⟨A, hA, hD, hsp, hInt, hPar⟩
      obtain ⟨⟨P, Q⟩, hPQ, a1, a2, a3⟩ := hC3 A hA
      have a3 := a3.resolve_right (by omega)
      obtain ⟨E, hEA, hEK, c, hc, b, hb, k, hk, x, hx, y, hy, hdat, hcond⟩ :=
        data_ex n g K d2 (by omega) hd2 (by rw [← hG]; exact hgG) (by omega) A hA hsp hInt hPar P Q (hC2 _ hPQ).2 a1 a2 a3
      have hxn := hA.1 x hx; have hyn := hA.1 y hy
      refine ⟨⟨⟨P, Q⟩, E, c, b, k, x, y⟩, ?_, (hC2 _ hPQ).2, hcond, A, hD, hdat, hx, hy⟩
      simp only [Finset.mem_product, Finset.mem_range]
      refine ⟨hPQ, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (fun a ha => Finset.mem_range.2 ?_), ?_⟩,
        by omega, by omega, by omega, by omega, by omega⟩
      · have := hA.1 a (hEA ha); omega
      · have := Nat.mul_le_mul_right d hEK.le
        omega)
  refine (Few.union f1 f2 ?_).mono (fun _ h => h) ?_
  · rintro D ⟨A, hA, hD, hInt, hPar⟩
    by_cases hsp : A.card * d2 ≤ n
    · exact Or.inl ⟨A, hA, hD, hsp⟩
    · exact Or.inr ⟨A, hA, hD, by omega, hInt, hPar⟩
  · have s1 : (2:ℝ)^((1/10:ℝ) * ((Finset.range (n+1)).card + n)) ≤ 2 * (2:ℝ)^((n:ℝ)/2) := by
      have : (2:ℝ) * (2:ℝ)^((n:ℝ)/2) = (2:ℝ)^(1 + (n:ℝ)/2) := by rw [Real.rpow_add (by norm_num), Real.rpow_one]
      rw [this]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      rw [Finset.card_range]; push_cast
      have : (0:ℝ) ≤ n := by positivity
      linarith
    have hn0 : (0:ℝ) ≤ n := by positivity
    have hεG : ε * (G * (g+1)) * (16 * G) = (g+1)/64 := by
      rw [hεdef]; field_simp; norm_num
    have hng : (n:ℝ) + 1 ≤ G * (g+1) := by exact_mod_cast hgG2
    have w1 : ((smallW n d).card:ℝ) ≤ (2:ℝ)^(ε * (2 * (n + 1))) := by
      refine (hwb (Finset.range (n+1)) n).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      rw [Finset.card_range]; push_cast
      nlinarith
    have w2 : ((n:ℝ)+1)^K ≤ (2:ℝ)^(ε * (n+1)) := by
      refine (hN0 n (by omega)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      nlinarith
    have w3 : ((n:ℝ)+1)^5 ≤ (2:ℝ)^(ε * (n+1)) :=
      (pow_le_pow_right₀ (by linarith) (by omega)).trans w2
    have w4 : (𝒞.card:ℝ) ≤ (2:ℝ)^((1 + ε * (3 * (n+1))) * (16 * G)) := by
      have e1 : (𝒞.card:ℝ) ≤ (((n:ℝ)+1)^K * (smallW n d).card + 1)^(16*G) := by exact_mod_cast hC1
      have e2 : ((n:ℝ)+1)^K * (smallW n d).card + 1 ≤ (2:ℝ)^(1 + ε * (3 * (n+1))) := by
        have e3 : ((n:ℝ)+1)^K * (smallW n d).card ≤ (2:ℝ)^(ε * (n+1)) * (2:ℝ)^(ε * (2 * (n+1))) := by gcongr
        rw [← Real.rpow_add (by norm_num)] at e3
        have e4 : ε * (n+1) + ε * (2 * (n+1)) = ε * (3 * ((n:ℝ)+1)) := by ring
        rw [e4] at e3
        have e5 : (1:ℝ) ≤ (2:ℝ)^(ε * (3 * ((n:ℝ)+1))) := Real.one_le_rpow (by norm_num) (by positivity)
        rw [Real.rpow_add (by norm_num), Real.rpow_one]
        linarith
      refine e1.trans ((pow_le_pow_left₀ (by positivity) e2 _).trans (le_of_eq ?_))
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      push_cast; rfl
    have hεn : ε * ((n:ℝ)+1) * (16 * G) ≤ (g+1)/64 := by
      rw [← hεG]
      gcongr
    have hεn2 : ε * ((n:ℝ)+1) ≤ (g+1)/64 := by
      refine le_trans ?_ hεn
      have : 0 ≤ ε * ((n:ℝ)+1) := by positivity
      nlinarith
    have hg4 : (4:ℝ) ≤ g := by exact_mod_cast hg1
    have tot : ((𝒞 ×ˢ (smallW n d ×ˢ ((Finset.range (n+1)) ×ˢ ((Finset.range (n+1)) ×ˢ ((Finset.range (n+1)) ×ˢ
      ((Finset.range (n+1)) ×ˢ (Finset.range (n+1)))))))).card : ℝ) * (4 * (2:ℝ)^((n:ℝ)/2 - g)) ≤
        (2:ℝ)^(32 * G + 3) * (2:ℝ)^((n:ℝ)/2) := by
      simp only [Finset.card_product, Finset.card_range]
      push_cast
      have e1 : (𝒞.card:ℝ) * ((smallW n d).card * (((n:ℝ)+1) * (((n:ℝ)+1) * (((n:ℝ)+1) * (((n:ℝ)+1) * ((n:ℝ)+1)))))) ≤
          (2:ℝ)^((1 + ε * (3 * (n+1))) * (16 * G)) * ((2:ℝ)^(ε * (2 * (n + 1))) * (2:ℝ)^(ε * (n+1))) := by
        have : ((n:ℝ)+1) * (((n:ℝ)+1) * (((n:ℝ)+1) * (((n:ℝ)+1) * ((n:ℝ)+1)))) = ((n:ℝ)+1)^5 := by ring
        rw [this]
        gcongr
      have e4 : (4:ℝ) = (2:ℝ)^(2:ℝ) := by norm_num
      have e5 : (2:ℝ)^(32 * G + 3) = (2:ℝ)^(32 * (G:ℝ) + 3) := by
        rw [← Real.rpow_natCast]; push_cast; rfl
      rw [e5]
      calc _ ≤ ((2:ℝ)^((1 + ε * (3 * (n+1))) * (16 * G)) * ((2:ℝ)^(ε * (2 * (n + 1))) * (2:ℝ)^(ε * (n+1)))) * (4 * (2:ℝ)^((n:ℝ)/2 - g)) := by gcongr
        _ = (2:ℝ)^((1 + ε * (3 * (n+1))) * (16 * G) + (ε * (2 * (n + 1)) + ε * (n+1)) + (2 + ((n:ℝ)/2 - g))) := by
            rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num) _ (ε * (2 * (n + 1)) + ε * (n+1)),
              Real.rpow_add (by norm_num) (ε * (2 * ((n:ℝ) + 1))), Real.rpow_add (by norm_num) 2, ← e4]
        _ ≤ (2:ℝ)^((32 * (G:ℝ) + 3) + (n:ℝ)/2) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have : (1 + ε * (3 * ((n:ℝ)+1))) * (16 * G) = 16 * G + 3 * (ε * ((n:ℝ)+1) * (16 * G)) := by ring
            rw [this]
            nlinarith
        _ = _ := by rw [Real.rpow_add (by norm_num)]
    have z1 : (0:ℝ) < (2:ℝ)^(N1+1) * (2:ℝ)^((n:ℝ)/2) := by positivity
    have := add_le_add s1 tot
    refine this.trans ?_
    rw [add_mul, add_mul]
    linarith

lemma main_count : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, Few {D | ∃ A, NF n A ∧ dif A = D} (C * (2:ℝ) ^ ((n:ℝ)/2)) := by
  obtain ⟨C1, h1, f1⟩ := stab
  obtain ⟨C2, h2, f2⟩ := int_count
  refine ⟨C1 + C2 + 50000, by positivity, fun n => ?_⟩
  refine (((f1 n).union (f2 n) (fun s (h : s ∈ {D | D ∈ _ ∨ D ∈ _}) => h)).union (par_count n)
    (S := {D | ∃ A, NF n A ∧ dif A = D}) ?_).mono (fun _ h => h) (le_of_eq (by ring))
  rintro D ⟨A, hA, hD⟩
  by_cases c1 : ∃ x p, ∀ a ∈ A, a ≠ x → a % 2 = p
  · exact Or.inr ⟨A, hA, hD, c1⟩
  · by_cases c2 : ∃ A', NF n A' ∧ dif A' = dif A ∧ ∀ a ∈ A', a ≠ 0 → 49 * n ≤ 100 * a
    · obtain ⟨A', a1, a2, a3⟩ := c2
      exact Or.inl (Or.inr ⟨A', a1, a2.trans hD, a3⟩)
    · exact Or.inl (Or.inl ⟨A, hA, hD, c2, c1⟩)

lemma dist_eq (A : Finset ℕ) : distances A = ((dif A : Finset ℕ) : Set ℕ) := by
  ext d
  simp only [distances, Set.mem_setOf_eq, Finset.mem_coe, mem_dif]

lemma exists_shift (A : Finset ℕ) (m : ℕ) (hm : 0 < m) (hA : A ⊆ Finset.range m) :
    ∃ n < m, ∃ A', NF n A' ∧ dif A' = dif A := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hne
  · refine ⟨0, hm, {0}, ⟨by simp, by simp, by simp⟩, ?_⟩
    ext d; simp [mem_dif]
  · have hb := Finset.mem_range.1 (hA (A.max'_mem hne))
    have hlt := A.min'_le_max' hne
    refine ⟨A.max' hne - A.min' hne, by omega, A.image (fun a => a - A.min' hne), ⟨?_, ?_, ?_⟩, ?_⟩
    · intro a ha
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
      have := A.le_max' x hx
      omega
    · exact Finset.mem_image.2 ⟨_, A.min'_mem hne, by simp⟩
    · exact Finset.mem_image.2 ⟨_, A.max'_mem hne, rfl⟩
    · ext d
      simp only [mem_dif, Finset.exists_mem_image]
      constructor
      · rintro ⟨x, hx, y, hy, h1, h2⟩
        have a1 := A.min'_le x hx; have a2 := A.min'_le y hy
        exact ⟨x, hx, y, hy, by omega, by omega⟩
      · rintro ⟨x, hx, y, hy, h1, h2⟩
        have a1 := A.min'_le x hx; have a2 := A.min'_le y hy
        exact ⟨x, hx, y, hy, by omega, by omega⟩

lemma geom_two (m : ℕ) : ∑ n ∈ Finset.range m, (2:ℝ) ^ ((n:ℝ)/2) ≤ 4 * (2:ℝ) ^ ((m:ℝ)/2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have h1 : (2:ℝ) ^ (((m+1:ℕ):ℝ)/2) = (2:ℝ) ^ ((m:ℝ)/2) * Real.sqrt 2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
    have h2 : (1.25:ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    have h3 : (0:ℝ) < (2:ℝ) ^ ((m:ℝ)/2) := by positivity
    rw [h1]; nlinarith

lemma upper_fin : ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m → ∃ T : Finset (Finset ℕ),
    (∀ A ⊆ Finset.range m, dif A ∈ T) ∧ (T.card : ℝ) ≤ C * (2:ℝ) ^ ((m:ℝ)/2) := by
  obtain ⟨C, hC, h⟩ := main_count
  refine ⟨4 * C, by positivity, fun m hm => ?_⟩
  obtain ⟨T, h1, h2⟩ := Few.biUnion (Finset.range m) {D | ∃ A ⊆ Finset.range m, dif A = D}
    (fun n => {D | ∃ A, NF n A ∧ dif A = D}) (fun n => C * (2:ℝ) ^ ((n:ℝ)/2)) (fun n _ => h n) (by
      rintro s ⟨A, hA, rfl⟩
      obtain ⟨n, hn, A', h1, h2⟩ := exists_shift A m hm hA
      exact ⟨n, Finset.mem_range.2 hn, A', h1, h2⟩)
  refine ⟨T, fun A hA => h1 _ ⟨A, hA, rfl⟩, h2.trans ?_⟩
  rw [← Finset.mul_sum]
  nlinarith [geom_two m]

end Prove2MeIntervalDifferences.Proof_sharp_order

open Prove2MeIntervalDifferences.Proof_sharp_order

theorem Prove2MeIntervalDifferences.sharp_order :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ m : ℕ in atTop,
      c * (2 : ℝ) ^ ((m : ℝ) / 2) ≤ (countSets m : ℝ) ∧
      (countSets m : ℝ) ≤ C * (2 : ℝ) ^ ((m : ℝ) / 2) := by
  classical
  obtain ⟨C, hC, h⟩ := upper_fin
  refine ⟨1/2, C, by norm_num, hC, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with m hm
  obtain ⟨T, h1, h2⟩ := h m hm
  have hsub : {S | ∃ A : Finset ℕ, A ⊆ Finset.range m ∧ distances A = S} ⊆
      ((T.image (fun s : Finset ℕ => (s : Set ℕ)) : Finset (Set ℕ)) : Set (Set ℕ)) := by
    rintro S ⟨A, hA, rfl⟩
    rw [dist_eq]
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨_, h1 A hA, rfl⟩)
  constructor
  · set k := (m+1)/2 with hk
    have hinj : Set.InjOn (fun S : Finset ℕ => distances (insert 0 S)) ((Finset.Ico k m).powerset : Set (Finset ℕ)) := by
      have key : ∀ S ⊆ Finset.Ico k m, ∀ d, d ∈ S ↔ k ≤ d ∧ d ∈ distances (insert 0 S) := by
        intro S hS d
        constructor
        · intro hd
          have := Finset.mem_Ico.1 (hS hd)
          exact ⟨this.1, d, by simp [hd], 0, by simp, by omega, by omega⟩
        · rintro ⟨hkd, x, hx, y, hy, h3, h4⟩
          rcases Finset.mem_insert.1 hx with rfl | hx
          · omega
          · have a1 := Finset.mem_Ico.1 (hS hx)
            rcases Finset.mem_insert.1 hy with rfl | hy
            · have : x = d := by omega
              exact this ▸ hx
            · have a2 := Finset.mem_Ico.1 (hS hy)
              omega
      intro S hS S' hS' hSS
      simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset] at hS hS'
      simp only at hSS
      ext d
      rw [key S hS d, key S' hS' d, hSS]
    have h3 : (2:ℕ) ^ (m - k) ≤ countSets m := by
      have : (2:ℕ)^(m-k) = (((Finset.Ico k m).powerset.image (fun S : Finset ℕ => distances (insert 0 S)) : Finset (Set ℕ)) : Set (Set ℕ)).ncard := by
        rw [Set.ncard_coe_finset, Finset.card_image_of_injOn hinj]; simp
      rw [this, countSets]
      refine Set.ncard_le_ncard ?_ ((Finset.finite_toSet _).subset hsub)
      intro S hS
      obtain ⟨U, hU, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hS)
      refine ⟨insert 0 U, ?_, rfl⟩
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · simpa using hm
      · exact Finset.mem_range.2 (Finset.mem_Ico.1 (Finset.mem_powerset.1 hU hz)).2
    have h4 : ((2:ℕ) ^ (m-k) : ℝ) ≤ countSets m := by exact_mod_cast h3
    refine le_trans ?_ h4
    have h5 : (1/2:ℝ) = (2:ℝ)^(-1:ℝ) := by rw [Real.rpow_neg_one]; norm_num
    rw [h5, ← Real.rpow_add (by norm_num)]
    push_cast
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have : m ≤ 2 * (m-k) + 1 := by omega
    have : (m:ℝ) ≤ 2 * ((m-k:ℕ):ℝ) + 1 := by exact_mod_cast this
    linarith
  · refine le_trans ?_ h2
    have := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at this
    exact_mod_cast this.trans Finset.card_image_le
