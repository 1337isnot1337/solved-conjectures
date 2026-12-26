-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeBollobasErdosTuzaTransversals.Proof_induced_biclique_upper_bound.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeBollobasErdosTuzaTransversals

open Prove2MeBollobasErdosTuzaTransversals

open scoped BigOperators

namespace Prove2MeBollobasErdosTuzaTransversals.Proof_induced_biclique_upper_bound

lemma biclique_of_sets {V : Type*} (G : SimpleGraph V) (s t : ℕ) (P Q : Finset V) (hP : P.card = s) (hQ : Q.card = t)
    (iP : ∀ u ∈ P, ∀ v ∈ P, ¬ G.Adj u v) (iQ : ∀ u ∈ Q, ∀ v ∈ Q, ¬ G.Adj u v)
    (h : ∀ p ∈ P, ∀ q ∈ Q, G.Adj p q) : HasInducedBiclique G s t := by
  classical
  let eP := (P.equivFinOfCardEq hP).symm
  let eQ := (Q.equivFinOfCardEq hQ).symm
  let f : Fin (s+t) → V := Fin.addCases (fun i => (eP i : V)) (fun j => (eQ j : V))
  have f1 : ∀ i, f (Fin.castAdd t i) = eP i := fun i => by simp [f]
  have f2 : ∀ i, f (Fin.natAdd s i) = eQ i := fun i => by simp [f]
  refine ⟨⟨f, ?_⟩, ?_⟩
  · intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [f1, f1]; intro h; rw [eP.injective (Subtype.ext h)]
    · rw [f1, f2]; intro h'; have := h _ (eP i).2 _ (eQ j).2; rw [h'] at this; exact absurd this (G.loopless.irrefl _)
    · rw [f1, f2]; intro h'; have := h _ (eP j).2 _ (eQ i).2; rw [h'] at this; exact absurd this (G.loopless.irrefl _)
    · rw [f2, f2]; intro h; rw [eQ.injective (Subtype.ext h)]
  · intro i j
    show G.Adj (f i) (f j) ↔ _
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [f1, f1]
      have := iP _ (eP i).2 _ (eP j).2
      have := i.2; have := j.2
      simp only [Fin.val_castAdd]
      constructor
      · intro h; contradiction
      · intro h; omega
    · rw [f1, f2]
      have := h _ (eP i).2 _ (eQ j).2
      simp [this]
    · rw [f1, f2]
      have := (h _ (eP j).2 _ (eQ i).2).symm
      simp [this]
    · rw [f2, f2]
      have := iQ _ (eQ i).2 _ (eQ j).2
      simp only [Fin.val_natAdd]
      constructor
      · intro h; contradiction
      · intro h; omega

lemma kst {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (s t : ℕ)
    (hG : ¬ HasInducedBiclique G s t) (S Y : Finset V)
    (iS : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) (iY : ∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v) (d : ℝ)
    (hd : ∀ y ∈ Y, d ≤ ((S.filter (G.Adj y)).card : ℝ)) (hY : 0 < Y.card)
    (h1 : 2 * s * (Fintype.card V : ℝ) ≤ Y.card * d) (h2 : 2 * t * (Y.card : ℝ)^s < d) : False := by
  have key : ∀ P ∈ Y.powersetCard s, (S.filter (fun v => ∀ p ∈ P, G.Adj p v)).card ≤ t := by
    intro P hP
    rw [Finset.mem_powersetCard] at hP
    by_contra hcon
    push Not at hcon
    obtain ⟨Q, hQ, hQc⟩ := Finset.exists_subset_card_eq hcon.le
    apply hG
    refine biclique_of_sets G s t P Q hP.2 hQc (fun u hu v hv => iY u (hP.1 hu) v (hP.1 hv))
      (fun u hu v hv => iS u (Finset.mem_filter.1 (hQ hu)).1 v (Finset.mem_filter.1 (hQ hv)).1)
      (fun p hp q hq => (Finset.mem_filter.1 (hQ hq)).2 p hp)
  set S1 := S.filter (fun v => s ≤ (Y.filter (fun y => G.Adj y v)).card) with hS1
  have hS1c : S1.card ≤ t * Y.card ^ s := by
    have : S1 ⊆ (Y.powersetCard s).biUnion (fun P => S.filter (fun v => ∀ p ∈ P, G.Adj p v)) := by
      intro v hv
      rw [hS1, Finset.mem_filter] at hv
      obtain ⟨P, hP, hPc⟩ := Finset.exists_subset_card_eq hv.2
      rw [Finset.mem_biUnion]
      refine ⟨P, Finset.mem_powersetCard.2 ⟨fun x hx => (Finset.mem_filter.1 (hP hx)).1, hPc⟩, ?_⟩
      exact Finset.mem_filter.2 ⟨hv.1, fun p hp => (Finset.mem_filter.1 (hP hp)).2⟩
    calc S1.card ≤ _ := Finset.card_le_card this
      _ ≤ (Y.powersetCard s).card * t := Finset.card_biUnion_le_card_mul _ _ _ key
      _ ≤ t * Y.card ^ s := by
        rw [Finset.card_powersetCard, mul_comm]
        exact Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _)
  have e : ∑ y ∈ Y, (S.filter (G.Adj y)).card = ∑ v ∈ S, (Y.filter (fun y => G.Adj y v)).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (r := fun y v => G.Adj y v)
  have e2 : ∑ v ∈ S, (Y.filter (fun y => G.Adj y v)).card ≤ S.card * s + S1.card * Y.card := by
    calc _ ≤ ∑ v ∈ S, (s + if s ≤ (Y.filter (fun y => G.Adj y v)).card then Y.card else 0) := by
            apply Finset.sum_le_sum
            intro v hv
            split_ifs with h
            · exact (Finset.card_filter_le _ _).trans (Nat.le_add_left _ _)
            · omega
      _ = _ := by
            rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
  have e3 : (Y.card : ℝ) * d ≤ ((∑ y ∈ Y, (S.filter (G.Adj y)).card : ℕ) : ℝ) := by
    push_cast
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ hd
  rw [e] at e3
  have e4 : (Y.card : ℝ) * d ≤ S.card * s + S1.card * Y.card := e3.trans (by exact_mod_cast e2)
  have e5 : (S.card : ℝ) ≤ Fintype.card V := by exact_mod_cast Finset.card_le_univ S
  have e6 : (S1.card : ℝ) ≤ t * Y.card ^ s := by exact_mod_cast hS1c
  have hY' : (0:ℝ) < Y.card := by exact_mod_cast hY
  have e7 : (S.card : ℝ) * s ≤ Fintype.card V * s := by gcongr
  have e8 : (S1.card : ℝ) * Y.card ≤ (t * Y.card ^ s) * Y.card := by gcongr
  have e9 := mul_lt_mul_of_pos_left h2 hY'
  nlinarith

lemma hitting {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (F : Finset (Finset V)) (β : ℝ) (hβ1 : β ≤ 1)
    (hF : ∀ A ∈ F, β * Fintype.card V ≤ (A.card : ℝ)) (q : ℕ) :
    ∃ Q : Finset V, Q.card ≤ q ∧ ((F.filter (fun A => Disjoint Q A)).card : ℝ) ≤ (1-β)^q * F.card := by
  induction q with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ q ih =>
    obtain ⟨Q, hQ, hQF⟩ := ih
    set F' := F.filter (fun A => Disjoint Q A) with hF'
    have e : ∑ A ∈ F', A.card = ∑ v : V, (F'.filter (fun A => v ∈ A)).card := by
      have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := F') (t := (Finset.univ : Finset V)) (r := fun A v => v ∈ A)
      refine Eq.trans ?_ this
      apply Finset.sum_congr rfl
      intro A _
      congr 1
      ext v; simp [Finset.bipartiteAbove]
    have e1 : (F'.card : ℝ) * (β * Fintype.card V) ≤ ((∑ A ∈ F', A.card : ℕ) : ℝ) := by
      push_cast
      rw [← nsmul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ (fun A hA => hF A (Finset.mem_filter.1 hA).1)
    obtain ⟨v, -, hv⟩ : ∃ v ∈ (Finset.univ : Finset V), β * F'.card ≤ ((F'.filter (fun A => v ∈ A)).card : ℝ) := by
      apply Finset.exists_le_of_sum_le Finset.univ_nonempty
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      rw [e] at e1
      push_cast at e1
      linarith
    refine ⟨insert v Q, (Finset.card_insert_le _ _).trans (by omega), ?_⟩
    have h3 : F.filter (fun A => Disjoint (insert v Q) A) = F'.filter (fun A => ¬ v ∈ A) := by
      ext A; simp [hF', Finset.disjoint_insert_left]; tauto
    have h4 := Finset.card_filter_add_card_filter_not (s := F') (fun A => v ∈ A)
    have h5 : ((F'.filter (fun A => v ∈ A)).card : ℝ) + (F'.filter (fun A => ¬ v ∈ A)).card = F'.card := by exact_mod_cast h4
    rw [h3]
    have h6 : (1-β) * F'.card ≤ (1-β) * ((1-β)^q * F.card) := mul_le_mul_of_nonneg_left hQF (by linarith)
    rw [pow_succ]
    linarith

lemma single {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S U X : Finset V) (d D β : ℝ) (q a : ℕ)
    (hX : ∀ v, v ∈ X ↔ d ≤ ((S.filter (G.Adj v)).card : ℝ))
    (hU : ∀ I : Finset V, (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → (I ∩ U).card ≤ a)
    (hd : 0 ≤ d) (hD : 0 < D) (hdD : d * Fintype.card V ≤ D * (β * Fintype.card V)) (hβ1 : β ≤ 1)
    (hq : (1-β)^q * ((Fintype.card V : ℝ)+1)^a < 1) :
    ∃ T : Finset V, (T.card : ℝ) ≤ (X \ U).card + q + q * D ∧
      ∀ S', MaximalIndependent G S' → 2 * β * Fintype.card V ≤ ((S' ∩ S).card : ℝ) → ∃ u, u ∈ T ∧ u ∈ S' := by
  classical
  set W : Finset V := Finset.univ.filter (fun v => v ∉ X ∧ v ∉ U) with hW
  set Good := S.filter (fun u => ((W.filter (G.Adj u)).card : ℝ) ≤ D) with hGood
  set Bad := S.filter (fun u => ¬ ((W.filter (G.Adj u)).card : ℝ) ≤ D) with hBad
  have hBadc : (Bad.card : ℝ) ≤ β * Fintype.card V := by
    have e : ∑ u ∈ S, (W.filter (G.Adj u)).card = ∑ v ∈ W, (S.filter (fun u => G.Adj u v)).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (r := fun y v => G.Adj y v)
    have e1 : (Bad.card : ℝ) * D ≤ ((∑ u ∈ Bad, (W.filter (G.Adj u)).card : ℕ) : ℝ) := by
      push_cast
      rw [← nsmul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ (fun u hu => (not_le.1 (Finset.mem_filter.1 hu).2).le)
    have e2 : ∑ u ∈ Bad, (W.filter (G.Adj u)).card ≤ ∑ u ∈ S, (W.filter (G.Adj u)).card :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have e3 : ((∑ v ∈ W, (S.filter (fun u => G.Adj u v)).card : ℕ) : ℝ) ≤ W.card * d := by
      push_cast
      rw [← nsmul_eq_mul]
      apply Finset.sum_le_card_nsmul
      intro v hv
      have h1 := (Finset.mem_filter.1 hv).2.1
      rw [hX, not_le] at h1
      simp_rw [G.adj_comm _ v]
      exact h1.le
    have e4 : (W.card : ℝ) ≤ Fintype.card V := by exact_mod_cast Finset.card_le_univ W
    have e5 : (W.card : ℝ) * d ≤ Fintype.card V * d := by gcongr
    have e6 : ((∑ u ∈ Bad, (W.filter (G.Adj u)).card : ℕ) : ℝ) ≤ ((∑ v ∈ W, (S.filter (fun u => G.Adj u v)).card : ℕ) : ℝ) := by
      rw [← e]; exact_mod_cast e2
    have e7 : (Bad.card : ℝ) * D ≤ (β * Fintype.card V) * D := by linarith
    exact le_of_mul_le_mul_right e7 hD
  have hGB : (Good.card : ℝ) + Bad.card = S.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := S) (fun u => ((W.filter (G.Adj u)).card : ℝ) ≤ D)
  let φ : (Fin a → Option V) → Finset V := fun f => Good.filter (fun u => ∀ i v, f i = some v → ¬ G.Adj u v)
  set F : Finset (Finset V) := ((Finset.univ : Finset (Fin a → Option V)).image φ).filter
    (fun A => β * Fintype.card V ≤ (A.card : ℝ)) with hF
  have hFc : (F.card : ℝ) ≤ ((Fintype.card V : ℝ)+1)^a := by
    have : F.card ≤ (Fintype.card V + 1)^a := by
      calc F.card ≤ _ := Finset.card_filter_le _ _
        _ ≤ _ := Finset.card_image_le
        _ = _ := by simp
    exact_mod_cast this
  obtain ⟨Q, hQ, hQF⟩ := hitting F β hβ1 (fun A hA => (Finset.mem_filter.1 hA).2) q
  have hQ0 : F.filter (fun A => Disjoint Q A) = ∅ := by
    rw [← Finset.card_eq_zero]
    have h1 : ((F.filter (fun A => Disjoint Q A)).card : ℝ) < 1 := by
      refine lt_of_le_of_lt (hQF.trans ?_) hq
      exact mul_le_mul_of_nonneg_left hFc (pow_nonneg (by linarith) _)
    have h2 : (F.filter (fun A => Disjoint Q A)).card < 1 := by exact_mod_cast h1
    omega
  refine ⟨(X \ U) ∪ (Q ∩ Good) ∪ (Q ∩ Good).biUnion (fun u => W.filter (G.Adj u)), ?_, ?_⟩
  · have h1 := Finset.card_union_le ((X \ U) ∪ (Q ∩ Good)) ((Q ∩ Good).biUnion (fun u => W.filter (G.Adj u)))
    have h2 := Finset.card_union_le (X \ U) (Q ∩ Good)
    have h3 : (Q ∩ Good).card ≤ q := (Finset.card_le_card Finset.inter_subset_left).trans hQ
    have h4 : (((Q ∩ Good).biUnion (fun u => W.filter (G.Adj u))).card : ℝ) ≤ q * D := by
      calc _ ≤ ((∑ u ∈ Q ∩ Good, (W.filter (G.Adj u)).card : ℕ) : ℝ) := by exact_mod_cast Finset.card_biUnion_le
        _ ≤ (Q ∩ Good).card * D := by
          push_cast
          rw [← nsmul_eq_mul]
          apply Finset.sum_le_card_nsmul
          intro u hu
          exact (Finset.mem_filter.1 (Finset.mem_inter.1 hu).2).2
        _ ≤ q * D := by gcongr
    have h5 : ((((X \ U) ∪ (Q ∩ Good)) ∪ ((Q ∩ Good).biUnion (fun u => W.filter (G.Adj u)))).card : ℝ) ≤
      ((X \ U).card + (Q ∩ Good).card) + ((Q ∩ Good).biUnion (fun u => W.filter (G.Adj u))).card := by
      exact_mod_cast h1.trans (Nat.add_le_add_right h2 _)
    have h3' : ((Q ∩ Good).card : ℝ) ≤ q := by exact_mod_cast h3
    linarith
  · intro S' hS' hS'c
    have hA := hU S' hS'.1
    let f : Fin a → Option V := fun i => (S' ∩ U).toList[i.1]?
    have hf1 : ∀ i v, f i = some v → v ∈ S' ∩ U := by
      intro i v h
      rw [← Finset.mem_toList]
      exact List.mem_of_getElem? h
    have hf2 : ∀ v ∈ S' ∩ U, ∃ i, f i = some v := by
      intro v hv
      rw [← Finset.mem_toList] at hv
      obtain ⟨i, hi, h⟩ := List.mem_iff_getElem.1 hv
      refine ⟨⟨i, by rw [Finset.length_toList] at hi; omega⟩, ?_⟩
      show (S' ∩ U).toList[i]? = some v
      rw [List.getElem?_eq_getElem hi, h]
    have hsub : S' ∩ S ⊆ φ f ∪ Bad := by
      intro u hu
      rw [Finset.mem_inter] at hu
      rw [Finset.mem_union]
      by_cases hg : ((W.filter (G.Adj u)).card : ℝ) ≤ D
      · left
        refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hu.2, hg⟩, ?_⟩
        intro i v hv
        exact hS'.1 u hu.1 v (Finset.mem_inter.1 (hf1 i v hv)).1
      · right; exact Finset.mem_filter.2 ⟨hu.2, hg⟩
    have hc1 : ((S' ∩ S).card : ℝ) ≤ (φ f).card + Bad.card := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hmem : φ f ∈ F := by
      refine Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
      linarith
    have hnd : ¬ Disjoint Q (φ f) := by
      intro h
      have : φ f ∈ F.filter (fun A => Disjoint Q A) := Finset.mem_filter.2 ⟨hmem, h⟩
      rw [hQ0] at this
      simp at this
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨z, hzQ, hz⟩ := hnd
    have hz' := Finset.mem_filter.1 hz
    have hzQG : z ∈ Q ∩ Good := Finset.mem_inter.2 ⟨hzQ, hz'.1⟩
    by_cases hzS : z ∈ S'
    · exact ⟨z, by simp only [Finset.mem_union]; left; right; exact hzQG, hzS⟩
    · obtain ⟨v, hv, hzv⟩ := hS'.2 z hzS
      have hvU : v ∉ U := by
        intro hvU
        obtain ⟨i, hi⟩ := hf2 v (Finset.mem_inter.2 ⟨hv, hvU⟩)
        exact hz'.2 i v hi hzv
      refine ⟨v, ?_, hv⟩
      simp only [Finset.mem_union]
      by_cases hvX : v ∈ X
      · left; left; exact Finset.mem_sdiff.2 ⟨hvX, hvU⟩
      · right
        refine Finset.mem_biUnion.2 ⟨z, hzQG, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hvX, hvU⟩, hzv⟩⟩

lemma pack {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) (c γ B : ℝ) (M : ℕ)
    (hB : 0 ≤ B) (hγ0 : 0 ≤ γ) (hγM : M * γ ≤ c / 2) (hM : 2 < M * c)
    (hs : ∀ S, MaximalIndependent G S → c * Fintype.card V ≤ (S.card : ℝ) → ∃ T : Finset V, (T.card : ℝ) ≤ B ∧
      ∀ S', MaximalIndependent G S' → γ * Fintype.card V ≤ ((S' ∩ S).card : ℝ) → ∃ u, u ∈ T ∧ u ∈ S') :
    ∃ T : Finset V, Transversal G (c * Fintype.card V) T ∧ (T.card : ℝ) ≤ M * B := by
  have hn : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have main : ∀ i : ℕ, i ≤ M → ∃ T : Finset V, (T.card : ℝ) ≤ i * B ∧ (Transversal G (c * Fintype.card V) T ∨
      ∃ W : Finset V, i * (c / 2 * Fintype.card V) ≤ (W.card : ℝ) ∧ ∀ S', MaximalIndependent G S' →
        c * Fintype.card V ≤ (S'.card : ℝ) → (¬ ∃ u, u ∈ T ∧ u ∈ S') → ((S' ∩ W).card : ℝ) ≤ i * (γ * Fintype.card V)) := by
    intro i
    induction i with
    | zero => intro _; exact ⟨∅, by simp, Or.inr ⟨∅, by simp, by simp⟩⟩
    | succ i ih =>
      intro hi
      obtain ⟨T, hT, h⟩ := ih (by omega)
      by_cases hTr : Transversal G (c * Fintype.card V) T
      · refine ⟨T, ?_, Or.inl hTr⟩
        push_cast; linarith
      · have h := h.resolve_left hTr
        obtain ⟨W, hW, hW2⟩ := h
        unfold Transversal at hTr
        push Not at hTr
        obtain ⟨S, hS, hSc, hST⟩ := hTr
        obtain ⟨T', hT', hT'2⟩ := hs S hS hSc
        have h1 := hW2 S hS hSc (by rintro ⟨u, hu, hu'⟩; exact hST u hu hu')
        refine ⟨T ∪ T', ?_, Or.inr ⟨W ∪ S, ?_, ?_⟩⟩
        · have : ((T ∪ T').card : ℝ) ≤ T.card + T'.card := by exact_mod_cast Finset.card_union_le _ _
          push_cast; linarith
        · have h2 : ((S ∪ W).card : ℝ) + (S ∩ W).card = S.card + W.card := by exact_mod_cast Finset.card_union_add_card_inter S W
          rw [Finset.union_comm]
          have h3 : (i:ℝ) * γ ≤ M * γ := by
            have : (i:ℝ) ≤ M := by exact_mod_cast (by omega : i ≤ M)
            gcongr
          have h4 : (i * γ) * Fintype.card V ≤ (c/2) * Fintype.card V := by
            have := h3.trans hγM
            gcongr
          push_cast; linarith
        · intro S' hS' hS'c hS'n
          have h2 := hW2 S' hS' hS'c (fun ⟨u, hu, hu'⟩ => hS'n ⟨u, Finset.mem_union_left _ hu, hu'⟩)
          have h3 : ((S' ∩ S).card : ℝ) < γ * Fintype.card V := by
            by_contra hcon
            obtain ⟨u, hu, hu'⟩ := hT'2 S' hS' (not_lt.1 hcon)
            exact hS'n ⟨u, Finset.mem_union_right _ hu, hu'⟩
          have h4 : ((S' ∩ (W ∪ S)).card : ℝ) ≤ (S' ∩ W).card + (S' ∩ S).card := by
            rw [Finset.inter_union_distrib_left]
            exact_mod_cast Finset.card_union_le _ _
          push_cast; linarith
  obtain ⟨T, hT, h⟩ := main M le_rfl
  refine ⟨T, ?_, hT⟩
  rcases h with h | ⟨W, hW, -⟩
  · exact h
  · exfalso
    have h1 : (W.card : ℝ) ≤ Fintype.card V := by exact_mod_cast Finset.card_le_univ W
    have h2 : 2 * (Fintype.card V : ℝ) < M * c * Fintype.card V := by gcongr
    linarith

lemma step {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) (s t : ℕ)
    (hG : ¬ HasInducedBiclique G s t) (U : Finset V) (a k q M : ℕ) (c d D β E : ℝ)
    (hU : ∀ I : Finset V, (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → (I ∩ U).card ≤ a)
    (hd : 0 ≤ d) (hD : 0 < D) (hdD : d * Fintype.card V ≤ D * (β * Fintype.card V)) (hβ1 : β ≤ 1) (hβ0 : 0 ≤ β)
    (hq : (1-β)^q * ((Fintype.card V : ℝ)+1)^a < 1) (hE : 0 ≤ E)
    (hβM : M * (2 * β) ≤ c / 2) (hM : 2 < M * c) (hk : 0 < k)
    (h1 : 2 * s * (Fintype.card V : ℝ) ≤ k * d) (h2 : 2 * t * (k : ℝ)^s < d) :
    (∃ U' : Finset V, (U.card : ℝ) + E ≤ U'.card ∧
      ∀ I : Finset V, (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → (I ∩ U').card ≤ a + k) ∨
    ∃ T : Finset V, Transversal G (c * Fintype.card V) T ∧ (T.card : ℝ) ≤ M * (E + q + q * D) := by
  classical
  let X : Finset V → Finset V := fun S => Finset.univ.filter (fun v => d ≤ ((S.filter (G.Adj v)).card : ℝ))
  have hX : ∀ S v, v ∈ X S ↔ d ≤ ((S.filter (G.Adj v)).card : ℝ) := fun S v => by simp [X]
  by_cases hcase : ∃ S, MaximalIndependent G S ∧ E ≤ ((X S \ U).card : ℝ)
  · left
    obtain ⟨S, hS, hSE⟩ := hcase
    refine ⟨U ∪ X S, ?_, ?_⟩
    · have : (U ∪ X S).card = (X S \ U).card + U.card := by
        rw [Finset.union_comm]; exact (Finset.card_sdiff_add_card _ _).symm
      rw [this]; push_cast; linarith
    · intro I hI
      have h3 : (I ∩ X S).card ≤ k := by
        by_contra hcon
        obtain ⟨Y, hY, hYc⟩ := Finset.exists_subset_card_eq (not_le.1 hcon).le
        refine kst G s t hG S Y hS.1 (fun u hu v hv => hI u (Finset.mem_inter.1 (hY hu)).1 v (Finset.mem_inter.1 (hY hv)).1) d
          (fun y hy => (hX S y).1 (Finset.mem_inter.1 (hY hy)).2) (by omega) (by rw [hYc]; exact h1) (by rw [hYc]; exact h2)
      rw [Finset.inter_union_distrib_left]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add (hU I hI) h3)
  · right
    push Not at hcase
    refine pack G c (2*β) _ M (by positivity) (by positivity) hβM hM ?_
    intro S hS _
    obtain ⟨T, hT, hT2⟩ := single G S U (X S) d D β q a (hX S) hU hd hD hdD hβ1 hq
    exact ⟨T, by linarith [hcase S hS], hT2⟩

lemma iterate {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) (s t : ℕ)
    (hG : ¬ HasInducedBiclique G s t) (M R J : ℕ) (c β E : ℝ)
    (hβ1 : β ≤ 1) (hβ0 : 0 ≤ β) (hE : 0 ≤ E)
    (hβM : M * (2 * β) ≤ c / 2) (hM : 2 < M * c) (hR : 1 ≤ R) (hJ : (Fintype.card V : ℝ) < J * E)
    (H : ∀ a : ℕ, 1 ≤ a → a ≤ R^J → ∃ k q : ℕ, ∃ d D : ℝ, 0 ≤ d ∧ 0 < D ∧
      d * Fintype.card V ≤ D * (β * Fintype.card V) ∧ (1-β)^q * ((Fintype.card V : ℝ)+1)^a < 1 ∧ 0 < k ∧
      2 * s * (Fintype.card V : ℝ) ≤ k * d ∧ 2 * t * (k : ℝ)^s < d ∧ a + k ≤ R * a ∧ q + q * D ≤ E) :
    ∃ T : Finset V, Transversal G (c * Fintype.card V) T ∧ (T.card : ℝ) ≤ M * (2 * E) := by
  by_contra hcon
  have main : ∀ j : ℕ, j ≤ J → ∃ U : Finset V, j * E ≤ (U.card : ℝ) ∧
      ∀ I : Finset V, (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → (I ∩ U).card ≤ R^j := by
    intro j
    induction j with
    | zero => intro _; exact ⟨∅, by simp, by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨U, hU, hU2⟩ := ih (by omega)
      obtain ⟨k, q, d, D, hd, hD, hdD, hq, hk, h1, h2, h3, h4⟩ := H (R^j) (Nat.one_le_pow _ _ hR) (Nat.pow_le_pow_right hR (by omega))
      rcases step G s t hG U (R^j) k q M c d D β E hU2 hd hD hdD hβ1 hβ0 hq hE hβM hM hk h1 h2 with ⟨U', h5, h6⟩ | ⟨T, h5, h6⟩
      · refine ⟨U', by push_cast; linarith, fun I hI => (h6 I hI).trans ?_⟩
        rw [pow_succ, mul_comm]; exact h3
      · exfalso
        apply hcon
        refine ⟨T, h5, h6.trans ?_⟩
        gcongr
        linarith
  obtain ⟨U, hU, -⟩ := main J le_rfl
  have : (U.card : ℝ) ≤ Fintype.card V := by exact_mod_cast Finset.card_le_univ U
  linarith

lemma params (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t) (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (n : ℕ) (hn2 : 2 ≤ n)
    (x : ℝ) (hx : 1 ≤ x) (hl : 1 ≤ Real.log n) (R J : ℕ) (hR : 16 * s * Real.log n * x / β^2 ≤ R)
    (hn : (t : ℝ) * (R:ℝ)^((J+1)*(s+1)) < n) (a : ℕ) (ha : 1 ≤ a) (haR : a ≤ R^J) :
    ∃ k q : ℕ, ∃ d D : ℝ, 0 ≤ d ∧ 0 < D ∧
      d * n ≤ D * (β * n) ∧ (1-β)^q * ((n : ℝ)+1)^a < 1 ∧ 0 < k ∧
      2 * s * (n : ℝ) ≤ k * d ∧ 2 * t * (k : ℝ)^s < d ∧ a + k ≤ R * a ∧ q + q * D ≤ (n:ℝ) / x := by
  set l := Real.log n with hldef
  have hn0 : (0:ℝ) < n := by positivity
  have hn2' : (2:ℝ) ≤ n := by exact_mod_cast hn2
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hx0 : 0 < x := by linarith
  have hl0 : 0 < l := by linarith
  have hal : 1 ≤ a * l := one_le_mul_of_one_le_of_one_le ha' hl
  obtain ⟨q, hq1, hq2⟩ : ∃ q : ℕ, 2 * a * l / β ≤ q ∧ (q:ℝ) ≤ 3 * a * l / β := by
    refine ⟨⌈2 * a * l / β⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le.trans ?_⟩
    have : 1 ≤ a * l / β := by rw [le_div_iff₀ hβ0]; linarith
    have e : 3 * a * l / β = 2 * a * l / β + a * l / β := by ring
    linarith
  have hq1' : 2 * a * l ≤ q * β := by rwa [div_le_iff₀ hβ0] at hq1
  have hq0 : (0:ℝ) < q := lt_of_lt_of_le (by positivity) hq1
  have hqN : (1:ℝ) ≤ q := by exact_mod_cast (by exact_mod_cast hq0 : 0 < q)
  have hqx : 1 ≤ q * x := one_le_mul_of_one_le_of_one_le hqN hx
  have hsqx : 1 ≤ s * (q * x) := one_le_mul_of_one_le_of_one_le hs' hqx
  obtain ⟨k, hk1, hk2⟩ : ∃ k : ℕ, 4 * s * q * x / β ≤ k ∧ (k:ℝ) ≤ 5 * s * q * x / β := by
    refine ⟨⌈4 * s * q * x / β⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le.trans ?_⟩
    have : 1 ≤ s * (q * x) / β := by rw [le_div_iff₀ hβ0]; linarith
    have e : 5 * s * q * x / β = 4 * s * q * x / β + s * (q * x) / β := by ring
    linarith
  have hk0 : (0:ℝ) < k := lt_of_lt_of_le (by positivity) hk1
  have hk1' : 4 * s * q * x ≤ k * β := by rwa [div_le_iff₀ hβ0] at hk1
  have hk15 : (k:ℝ) ≤ 15 * s * a * l * x / β^2 := by
    calc (k:ℝ) ≤ 5 * s * q * x / β := hk2
      _ ≤ 5 * s * (3 * a * l / β) * x / β := by gcongr
      _ = _ := by field_simp; ring
  have hakR : (a:ℝ) + k ≤ R * a := by
    have h1 : 16 * s * l * x / β^2 * a ≤ R * a := by gcongr
    have h2 : (a:ℝ) ≤ s * l * x / β^2 * a := by
      have : 1 ≤ s * l * x / β^2 := by
        rw [le_div_iff₀ (by positivity)]
        have : 1 ≤ s * l * x := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hs' hl) hx
        nlinarith
      nlinarith
    have e : 16 * s * l * x / β^2 * a = 15 * s * a * l * x / β^2 + s * l * x / β^2 * a := by ring
    linarith
  have hkR : (k:ℝ) ≤ (R:ℝ)^(J+1) := by
    have h1 : (a:ℝ) ≤ (R:ℝ)^J := by exact_mod_cast haR
    calc (k:ℝ) ≤ R * a := by linarith
      _ ≤ R * R^J := by gcongr
      _ = _ := by ring
  have hkn : (t:ℝ) * (k:ℝ)^(s+1) < n := by
    refine lt_of_le_of_lt ?_ hn
    rw [pow_mul]
    gcongr
  have hkN : (1:ℝ) ≤ k := by exact_mod_cast (by exact_mod_cast hk0 : 0 < k)
  have hqxk : 4 * q * x ≤ k * β := by
    have : 4 * q * x ≤ s * (4 * q * x) := le_mul_of_one_le_left (by positivity) hs'
    linarith
  have hqn : 4 * q * x ≤ n := by
    have h1 : (k:ℝ) ≤ (k:ℝ)^(s+1) := le_self_pow₀ hkN (by omega)
    have h2 : (k:ℝ)^(s+1) ≤ t * (k:ℝ)^(s+1) := le_mul_of_one_le_left (by positivity) ht'
    have h3 : k * β ≤ k := mul_le_of_le_one_right hk0.le hβ1
    linarith
  refine ⟨k, q, β * (n / (2 * q * x)), n / (2 * q * x), by positivity, by positivity, le_of_eq (by ring), ?_, by exact_mod_cast hk0, ?_, ?_, by exact_mod_cast hakR, ?_⟩
  · have h1 : (1-β)^q ≤ Real.exp (-(q*β)) := by
      calc (1-β)^q ≤ (Real.exp (-β))^q := by
            apply pow_le_pow_left₀ (by linarith)
            linarith [Real.add_one_le_exp (-β)]
        _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
    have h2 : ((n:ℝ)+1)^a ≤ Real.exp (a * Real.log (n+1)) := by
      rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
    have h3 : Real.log (n+1) < 2 * l := by
      have : 2 * l = Real.log ((n:ℝ)^2) := by rw [Real.log_pow]; push_cast; rfl
      rw [this]
      apply Real.log_lt_log (by positivity)
      nlinarith
    calc (1-β)^q * ((n : ℝ)+1)^a ≤ Real.exp (-(q*β)) * Real.exp (a * Real.log (n+1)) := by gcongr
      _ = Real.exp (-(q*β) + a * Real.log (n+1)) := (Real.exp_add _ _).symm
      _ < 1 := by
        rw [Real.exp_lt_one_iff]
        have : a * Real.log (n+1) < a * (2*l) := by gcongr
        linarith
  · have e : (k:ℝ) * (β * (n / (2 * q * x))) = (k * β) * n / (2 * q * x) := by ring
    rw [e, le_div_iff₀ (by positivity)]
    calc 2 * s * (n:ℝ) * (2 * q * x) = (4 * s * q * x) * n := by ring
      _ ≤ _ := by gcongr
  · have e : β * (n / (2 * q * x)) = β * n / (2 * q * x) := by ring
    rw [e, lt_div_iff₀ (by positivity)]
    calc 2 * t * (k:ℝ)^s * (2 * q * x) = (t * k^s) * (4 * q * x) := by ring
      _ ≤ (t * k^s) * (k * β) := by gcongr
      _ = β * (t * k^(s+1)) := by ring
      _ < β * n := by gcongr
  · have e : (q:ℝ) * (n / (2 * q * x)) = n / x / 2 := by field_simp
    rw [e]
    have : (q:ℝ) ≤ n / x / 2 := by
      rw [div_div, le_div_iff₀ (by positivity)]
      nlinarith
    linarith

lemma asym (s t : ℕ) (β : ℝ) (hβ0 : 0 < β) :
    ∀ᶠ x : ℝ in Filter.atTop, 1 ≤ x ∧ 16 * s * Real.exp x * x / β^2 + 1 ≤ Real.exp (3 * x) ∧
      t * Real.exp (3 * x * ((x + 2) * (s + 1))) < Real.exp (Real.exp x) := by
  have h1 : ∀ᶠ x : ℝ in Filter.atTop, x^3 ≤ Real.exp x := by
    have := (Real.isLittleO_pow_exp_atTop (n := 3)).bound (one_pos)
    filter_upwards [this, Filter.eventually_ge_atTop 0] with x hx hx0
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos x).le] at hx
    linarith
  filter_upwards [h1, Filter.eventually_ge_atTop 2, Filter.eventually_ge_atTop (16 * s / β^2 + 1),
    Filter.eventually_ge_atTop (6 * ((s:ℝ) + 1) + t + 1)] with x h1 h2 h3 h4
  have hx0 : 0 < x := by linarith
  refine ⟨by linarith, ?_, ?_⟩
  · have e1 : 1 ≤ Real.exp x := Real.one_le_exp hx0.le
    have e2 : x^2 ≤ Real.exp x := by nlinarith
    have e3 : 16 * s * Real.exp x * x / β^2 = (16 * s / β^2) * x * Real.exp x := by ring
    have e4 : (16 * s / β^2) * x * Real.exp x ≤ (x - 1) * x * Real.exp x := by gcongr; linarith
    have e5 : Real.exp (3*x) = Real.exp x * Real.exp x * Real.exp x := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have e6 : x^2 * Real.exp x ≤ Real.exp x * Real.exp x := by gcongr
    have e7 : Real.exp x * Real.exp x * 1 ≤ Real.exp x * Real.exp x * Real.exp x := by gcongr
    have e8 : 1 ≤ x * Real.exp x := one_le_mul_of_one_le_of_one_le (by linarith) e1
    rw [e3, e5]; nlinarith
  · have e1 : (t:ℝ) ≤ Real.exp t := by linarith [Real.add_one_le_exp (t:ℝ)]
    have ht : (0:ℝ) ≤ t := by positivity
    have hs : (0:ℝ) ≤ s := by positivity
    calc t * Real.exp (3 * x * ((x + 2) * (s + 1))) ≤ Real.exp t * Real.exp (3 * x * ((x + 2) * (s + 1))) := by gcongr
      _ = Real.exp (t + 3 * x * ((x + 2) * (s + 1))) := (Real.exp_add _ _).symm
      _ < _ := by
        rw [Real.exp_lt_exp]
        refine lt_of_lt_of_le ?_ h1
        have a1 : 3 * x * ((x + 2) * (s + 1)) ≤ 3 * x * ((x + x) * (s + 1)) := by gcongr
        have a2 : (6 * ((s:ℝ) + 1) + t + 1) * x^2 ≤ x * x^2 := by gcongr
        have a3 : (t:ℝ) * 1 ≤ t * x^2 := by gcongr; nlinarith
        nlinarith [sq_nonneg x, pow_pos hx0 2]

end Prove2MeBollobasErdosTuzaTransversals.Proof_induced_biclique_upper_bound

open Prove2MeBollobasErdosTuzaTransversals.Proof_induced_biclique_upper_bound

theorem Prove2MeBollobasErdosTuzaTransversals.induced_biclique_upper_bound (s t : ℕ) (hs : 2 ≤ s) (ht : 2 ≤ t) (c : ℝ) (hc : 0 < c) (hc' : c < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∀ G : SimpleGraph (Fin n), ¬ HasInducedBiclique G s t →
        ∃ T : Finset (Fin n), Transversal G (c*n) T ∧
          (T.card : ℝ) ≤ C*n/Real.log (Real.log n) := by
  classical
  obtain ⟨M, hM1, hM2⟩ : ∃ M : ℕ, 2 < M * c ∧ (M:ℝ) ≤ 3 / c := by
    refine ⟨⌊2 / c⌋₊ + 1, ?_, ?_⟩
    · have := Nat.lt_floor_add_one (2 / c)
      rw [div_lt_iff₀ hc] at this
      push_cast; exact this
    · have h1 := Nat.floor_le (show 0 ≤ 2 / c by positivity)
      have h2 : 1 ≤ 1 / c := by rw [le_div_iff₀ hc]; linarith
      have e : 3 / c = 2 / c + 1 / c := by ring
      push_cast; linarith
  have hM0 : (0:ℝ) < M := by
    by_contra h
    nlinarith
  set β := c^2 / 12 with hβ
  have hβ0 : 0 < β := by positivity
  have hβ1 : β ≤ 1 := by nlinarith
  have hβM : M * (2 * β) ≤ c / 2 := by
    rw [le_div_iff₀ hc] at hM2
    rw [hβ]; nlinarith
  have hlim : Filter.Tendsto (fun n : ℕ => Real.log (Real.log (n:ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hlim.eventually (asym s t β hβ0))
  refine ⟨2 * M, by positivity, max N 3, le_max_right _ _, ?_⟩
  intro n hn G hG
  have hn3 : 3 ≤ n := (le_max_right _ _).trans hn
  obtain ⟨hx, hx2, hx3⟩ := hN n ((le_max_left _ _).trans hn)
  set x := Real.log (Real.log (n:ℝ)) with hxdef
  have hn0 : (0:ℝ) < n := by positivity
  have hl0 : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hex : Real.exp x = Real.log n := Real.exp_log hl0
  have hl1 : 1 ≤ Real.log (n:ℝ) := by rw [← hex]; exact Real.one_le_exp (by linarith)
  rw [hex, Real.exp_log hn0] at hx3
  rw [hex] at hx2
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hx0 : 0 < x := by linarith
  set R := ⌈16 * s * Real.log (n:ℝ) * x / β^2⌉₊ with hR
  have hR1 : 16 * s * Real.log (n:ℝ) * x / β^2 ≤ R := Nat.le_ceil _
  have hR2 : (R:ℝ) ≤ Real.exp (3 * x) := (Nat.ceil_lt_add_one (by positivity)).le.trans hx2
  have hRpos : 1 ≤ R := Nat.ceil_pos.2 (by positivity)
  set J := ⌊x⌋₊ + 1 with hJ
  have hJ1 : x < J := by rw [hJ]; push_cast; exact Nat.lt_floor_add_one x
  have hJ2 : (J:ℝ) ≤ x + 1 := by rw [hJ]; push_cast; linarith [Nat.floor_le hx0.le]
  have hnR : (t : ℝ) * (R:ℝ)^((J+1)*(s+1)) < n := by
    refine lt_of_le_of_lt ?_ hx3
    gcongr
    calc (R:ℝ)^((J+1)*(s+1)) ≤ (Real.exp (3 * x))^((J+1)*(s+1)) := by gcongr
      _ = Real.exp ((((J+1)*(s+1) : ℕ) : ℝ) * (3 * x)) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := by
        rw [Real.exp_le_exp]
        push_cast
        rw [mul_comm]
        have hJ3 : (J:ℝ) + 1 ≤ x + 2 := by linarith
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hJ3 (by positivity)) (by positivity)
  have hfin := iterate G s t hG M R J c β ((n:ℝ) / x) hβ1 hβ0.le (by positivity) hβM hM1 hRpos
    (by rw [Fintype.card_fin, ← mul_div_assoc, lt_div_iff₀ hx0, mul_comm]; gcongr)
    (by
      intro a ha haR
      rw [Fintype.card_fin]
      exact params s t (by omega) (by omega) β hβ0 hβ1 n (by omega) x hx hl1 R J hR1 hnR a ha haR)
  rw [Fintype.card_fin] at hfin
  obtain ⟨T, hT, hTc⟩ := hfin
  refine ⟨T, hT, hTc.trans (le_of_eq (by ring))⟩
