import Conjectures.LinearChordFraction.Base
import Conjectures.LinearChordFraction.Pairs
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Cycles, path covers and pruning (Section 4 of PROOF.md)
-/

namespace LinearChordFraction

open Finset
open scoped Classical

noncomputable section

lemma dg_le_of_sub (G : SimpleGraph ℕ) (W : Finset ℕ) (v : ℕ) (S : Finset ℕ)
    (h : ∀ b ∈ W, G.Adj v b → b ∈ S) : dg G W v ≤ S.card := by
  unfold dg
  apply Finset.card_le_card
  intro b hb
  rw [Finset.mem_filter] at hb
  exact h b hb.1 hb.2

lemma one_le_dg (G : SimpleGraph ℕ) (W : Finset ℕ) (v b : ℕ) (hb : b ∈ W) (h : G.Adj v b) :
    1 ≤ dg G W v := by
  unfold dg
  exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, h⟩⟩

lemma ep_singleton (G : SimpleGraph ℕ) (v : ℕ) : ep G {v} = 0 := by
  simp [ep]

/-- Repeatedly deleting vertices of degree less than `d` loses at most `2 d` ordered pairs per
deleted vertex. -/
lemma prune (G : SimpleGraph ℕ) (d : ℕ) : ∀ (n : ℕ) (V : Finset ℕ), V.card = n →
    ∃ U ⊆ V, (∀ v ∈ U, d ≤ dg G U v) ∧ ep G V ≤ ep G U + 2 * d * V.card := by
  intro n
  induction n with
  | zero =>
    intro V hV
    rw [Finset.card_eq_zero] at hV
    subst hV
    exact ⟨∅, le_rfl, fun v hv => absurd hv (Finset.notMem_empty v), by simp⟩
  | succ n ih =>
    intro V hV
    by_cases h : ∀ v ∈ V, d ≤ dg G V v
    · exact ⟨V, le_rfl, h, by omega⟩
    push Not at h
    obtain ⟨v, hv, hdv⟩ := h
    have hc : (V.erase v).card = n := by rw [Finset.card_erase_of_mem hv]; omega
    obtain ⟨U, hUV, hUd, hUep⟩ := ih (V.erase v) hc
    refine ⟨U, hUV.trans (Finset.erase_subset _ _), hUd, ?_⟩
    have hV' : V = {v} ∪ V.erase v := by
      rw [← Finset.insert_eq, Finset.insert_erase hv]
    have hdisj : Disjoint {v} (V.erase v) := by
      rw [Finset.disjoint_singleton_left]; exact Finset.notMem_erase v V
    have e := ep_union G hdisj
    rw [← hV', ep_singleton, cr_eq_sum, Finset.sum_singleton] at e
    have h1 : dg G (V.erase v) v ≤ dg G V v := dg_mono_set G (Finset.erase_subset _ _) v
    rw [e, hV]
    nlinarith

/-- The path on the vertices of a list without repetitions whose consecutive entries are
adjacent is a linear forest with `|l| - 1` edges. -/
lemma path_forest (G : SimpleGraph ℕ) : ∀ (l : List ℕ) (x : ℕ), (x :: l).Nodup →
    (x :: l).IsChain G.Adj → ∃ F, LinForest G (x :: l).toFinset F ∧
      2 * l.length ≤ ep F (x :: l).toFinset ∧ dg F (x :: l).toFinset x ≤ 1 := by
  intro l
  induction l with
  | nil =>
    intro x _ _
    have hbot : ∀ U : Finset ℕ, ep (⊥ : SimpleGraph ℕ) U = 0 := fun U => by simp [ep]
    have hdg : ∀ U v, dg (⊥ : SimpleGraph ℕ) U v = 0 := fun U v => by simp [dg]
    refine ⟨⊥, ⟨bot_le, fun a b h => absurd h (by simp), fun v => by rw [hdg]; omega, ?_⟩,
      by simp, by rw [hdg]; omega⟩
    intro U _ hU
    rw [hbot]
    have := Finset.card_pos.mpr hU
    omega
  | cons y t ih =>
    intro x hnd hch
    have hnd' : (y :: t).Nodup := (List.nodup_cons.mp hnd).2
    have hx : x ∉ y :: t := (List.nodup_cons.mp hnd).1
    have hch' : (y :: t).IsChain G.Adj := hch.tail
    have hxy : G.Adj x y := (List.isChain_cons_cons.mp hch).1
    obtain ⟨F', hF', hep', hhead⟩ := ih y hnd' hch'
    set W' := (y :: t).toFinset with hW'
    have hxW' : x ∉ W' := by simpa [hW'] using hx
    have hyW' : y ∈ W' := by simp [hW']
    have hxney : x ≠ y := fun h => hxW' (h ▸ hyW')
    set W := (x :: y :: t).toFinset with hW
    have hWins : W = insert x W' := by simp [hW, hW']
    set E : SimpleGraph ℕ := SimpleGraph.fromRel (fun a b => a = x ∧ b = y) with hE
    set F := F' ⊔ E with hFdef
    have hFadj : ∀ a b, F.Adj a b ↔ F'.Adj a b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
      intro a b
      simp only [hFdef, hE, SimpleGraph.sup_adj, SimpleGraph.fromRel_adj]
      constructor
      · rintro (h | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · exact Or.inr (Or.inr ⟨h2, h1⟩)
      · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl h
        · exact Or.inr ⟨hxney, Or.inl ⟨rfl, rfl⟩⟩
        · exact Or.inr ⟨hxney.symm, Or.inr ⟨rfl, rfl⟩⟩
    have hF'x : ∀ b, ¬ F'.Adj x b := fun b h => hxW' (hF'.inW x b h).1
    have hF'x' : ∀ a, ¬ F'.Adj a x := fun a h => hxW' (hF'.inW a x h).2
    -- upper bound on pairs
    have hsplit : ∀ U : Finset ℕ, ep F U ≤ ep F' (U.erase x) +
        (({(x, y), (y, x)} : Finset (ℕ × ℕ)).filter (fun p => p.1 ∈ U ∧ p.2 ∈ U)).card := by
      intro U
      unfold ep
      refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, hFadj] at hp
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_erase,
        Finset.mem_insert, Finset.mem_singleton]
      obtain ⟨⟨h1, h2⟩, h | ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := hp
      · left
        exact ⟨⟨⟨fun e => hF'x _ (e ▸ h), h1⟩, ⟨fun e => hF'x' _ (e ▸ h), h2⟩⟩, h⟩
      · right
        exact ⟨Or.inl (Prod.ext e1 e2), h1, h2⟩
      · right
        exact ⟨Or.inr (Prod.ext e1 e2), h1, h2⟩
    refine ⟨F, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro a b h
      rcases (hFadj a b).mp h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hF'.le h
      · exact hxy
      · exact hxy.symm
    · intro a b h
      rw [hWins]
      rcases (hFadj a b).mp h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Finset.mem_insert_of_mem (hF'.inW a b h).1,
          Finset.mem_insert_of_mem (hF'.inW a b h).2⟩
      · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hyW'⟩
      · exact ⟨Finset.mem_insert_of_mem hyW', Finset.mem_insert_self _ _⟩
    · intro v
      by_cases hvx : v = x
      · subst hvx
        refine le_trans (dg_le_of_sub F W v {y} ?_) (by simp)
        intro b _ hb
        rcases (hFadj v b).mp hb with h | ⟨_, rfl⟩ | ⟨h, _⟩
        · exact absurd h (hF'x b)
        · exact Finset.mem_singleton_self _
        · exact absurd h hxney
      by_cases hvy : v = y
      · subst hvy
        have h1 := dg_le_of_sub F W v (insert x (W'.filter (F'.Adj v))) (by
          intro b _ hb
          rcases (hFadj v b).mp hb with h | ⟨h, _⟩ | ⟨_, rfl⟩
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(hF'.inW v b h).2, h⟩)
          · exact absurd h.symm hxney
          · exact Finset.mem_insert_self _ _)
        have h2 := Finset.card_insert_le x (W'.filter (F'.Adj v))
        have h3 : (W'.filter (F'.Adj v)).card ≤ 1 := hhead
        omega
      · refine le_trans (dg_le_of_sub F W v (W'.filter (F'.Adj v)) ?_) (hF'.deg v)
        intro b _ hb
        rcases (hFadj v b).mp hb with h | ⟨h, _⟩ | ⟨h, _⟩
        · exact Finset.mem_filter.mpr ⟨(hF'.inW v b h).2, h⟩
        · exact absurd h hvx
        · exact absurd h hvy
    · intro U hUW hU
      have hs := hsplit U
      by_cases hxU : x ∈ U
      · have hUe : U.erase x ⊆ W' := by
          intro a ha
          have := hUW (Finset.mem_of_mem_erase ha)
          rw [hWins] at this
          rcases Finset.mem_insert.mp this with h | h
          · exact absurd h (Finset.ne_of_mem_erase ha)
          · exact h
        have hcU : (U.erase x).card + 1 = U.card := Finset.card_erase_add_one hxU
        by_cases hyU : y ∈ U
        · have hne : (U.erase x).Nonempty := ⟨y, Finset.mem_erase.mpr ⟨hxney.symm, hyU⟩⟩
          have h1 := hF'.forest _ hUe hne
          have h2 : (({(x, y), (y, x)} : Finset (ℕ × ℕ)).filter
              (fun p => p.1 ∈ U ∧ p.2 ∈ U)).card ≤ 2 :=
            le_trans (Finset.card_filter_le _ _) Finset.card_le_two
          omega
        · have h2 : ({(x, y), (y, x)} : Finset (ℕ × ℕ)).filter (fun p => p.1 ∈ U ∧ p.2 ∈ U) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro p hp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl
            · exact fun h => hyU h.2
            · exact fun h => hyU h.1
          rw [h2, Finset.card_empty, add_zero] at hs
          rcases (U.erase x).eq_empty_or_nonempty with h0 | hne
          · rw [h0, ep_empty] at hs
            have := Finset.card_pos.mpr hU
            omega
          · have h1 := hF'.forest _ hUe hne
            omega
      · have hUW' : U ⊆ W' := by
          intro a ha
          have := hUW ha
          rw [hWins] at this
          rcases Finset.mem_insert.mp this with h | h
          · exact absurd (h ▸ ha) hxU
          · exact h
        have h2 : ({(x, y), (y, x)} : Finset (ℕ × ℕ)).filter (fun p => p.1 ∈ U ∧ p.2 ∈ U) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl
          · exact fun h => hxU h.1
          · exact fun h => hxU h.2
        rw [h2, Finset.card_empty, add_zero, Finset.erase_eq_of_notMem hxU] at hs
        have h1 := hF'.forest U hUW' hU
        omega
    · -- many edges
      have hdisj : Disjoint {x} W' := Finset.disjoint_singleton_left.mpr hxW'
      have e := ep_union F hdisj
      rw [← Finset.insert_eq, ← hWins, ep_singleton, cr_eq_sum, Finset.sum_singleton] at e
      have h1 : ep F' W' ≤ ep F W' := ep_mono_graph le_sup_left W'
      have h2 : 1 ≤ dg F W' x :=
        one_le_dg F W' x y hyW' ((hFadj x y).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      simp only [List.length_cons] at hep' ⊢
      omega
    · -- the new head has degree one
      refine le_trans (dg_le_of_sub F W x {y} ?_) (by simp)
      intro b _ hb
      rcases (hFadj x b).mp hb with h | ⟨_, rfl⟩ | ⟨h, _⟩
      · exact absurd h (hF'x b)
      · exact Finset.mem_singleton_self _
      · exact absurd h hxney

end

end LinearChordFraction
