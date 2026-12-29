-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeEdgeStableForest.Proof_polynomial_bound.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeEdgeStableForest

open Prove2MeEdgeStableForest

namespace Prove2MeEdgeStableForest.Proof_polynomial_bound

theorem PB.leaf {m : ℕ} (F : SimpleGraph (Fin m)) (hF : F.IsAcyclic) (S : Finset (Fin m))
    (hS : S.Nonempty) :
    ∃ v ∈ S, ∀ a ∈ S, ∀ b ∈ S, F.Adj v a → F.Adj v b → a = b := by
  classical
  obtain ⟨v0, hv0⟩ := hS
  by_cases hn : Nontrivial (↑S : Set (Fin m))
  · haveI : Nonempty (↑S : Set (Fin m)) := ⟨⟨v0, hv0⟩⟩
    obtain ⟨T, hT1, _, hT⟩ :=
      (SimpleGraph.connected_top (V := (↑S : Set (Fin m)))).exists_isTree_le_of_le_of_isAcyclic
        (le_top : F.induce (↑S : Set (Fin m)) ≤ ⊤) (hF.induce _)
    obtain ⟨v, hv⟩ := hT.exists_vert_degree_one_of_nontrivial
    rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj] at hv
    obtain ⟨u, _, hu⟩ := hv
    refine ⟨v, v.2, fun a ha b hb h1 h2 => ?_⟩
    have e1 := hu ⟨a, ha⟩ (hT1 (by simpa using h1))
    have e2 := hu ⟨b, hb⟩ (hT1 (by simpa using h2))
    exact congrArg Subtype.val (e1.trans e2.symm)
  · rw [not_nontrivial_iff_subsingleton] at hn
    exact ⟨v0, hv0, fun a ha b hb _ _ =>
      congrArg Subtype.val (Subsingleton.elim (⟨a, ha⟩ : (↑S : Set (Fin m))) ⟨b, hb⟩)⟩

theorem PB.forest_code_aux {m : ℕ} (F : SimpleGraph (Fin m)) (hF : F.IsAcyclic) :
    ∀ k : ℕ, ∀ S : Finset (Fin m), S.card = k → ∃ (t : ℕ) (p : ℕ → ℕ) (g : Fin m → ℕ), 0 < t ∧
      (∀ i, 0 < i → i < t → p i < i) ∧ (∀ v ∈ S, g v < t) ∧
      (∀ u ∈ S, ∀ v ∈ S, g u = g v → u = v) ∧
      ∀ u ∈ S, ∀ v ∈ S, g u < g v → (F.Adj u v ↔ g u = p (g v)) := by
  classical
  intro k
  induction k with
  | zero =>
    intro S hS
    rw [Finset.card_eq_zero] at hS
    subst hS
    exact ⟨1, id, fun _ => 0, by norm_num, fun i h1 h2 => by omega, by simp, by simp, by simp⟩
  | succ k ih =>
    intro S hS
    obtain ⟨v, hvS, hv⟩ := PB.leaf F hF S (Finset.card_pos.mp (by omega))
    obtain ⟨t, p, g, ht, hp, hg, hinj, hadj⟩ := ih (S.erase v) (by
      rw [Finset.card_erase_of_mem hvS]; omega)
    have mem : ∀ u ∈ S, u ≠ v → u ∈ S.erase v := fun u hu h => Finset.mem_erase.mpr ⟨h, hu⟩
    by_cases hu : ∃ u ∈ S, F.Adj v u
    · obtain ⟨u, huS, huv⟩ := hu
      have hune : u ≠ v := fun h => F.loopless.irrefl v (h ▸ huv)
      have hgu := hg u (mem u huS hune)
      refine ⟨t + 1, fun i => if i = t then g u else p i, fun a => if a = v then t else g a,
        by omega, ?_, ?_, ?_, ?_⟩
      · intro i h1 h2
        dsimp only
        split_ifs with h
        · omega
        · exact hp i h1 (by omega)
      · intro a ha
        dsimp only
        split_ifs with h
        · omega
        · have := hg a (mem a ha h); omega
      · intro a ha b hb
        dsimp only
        split_ifs with h1 h2 h2
        · intro _; rw [h1, h2]
        · have := hg b (mem b hb h2); omega
        · have := hg a (mem a ha h1); omega
        · exact hinj a (mem a ha h1) b (mem b hb h2)
      · intro a ha b hb
        dsimp only
        by_cases h1 : a = v <;> by_cases h2 : b = v
        · simp [h1, h2]
        · have := hg b (mem b hb h2)
          simp only [h1, h2, if_true, if_false]
          intro h; omega
        · have := hg a (mem a ha h1)
          simp only [h1, h2, if_true, if_false]
          intro _
          constructor
          · intro h
            rw [hv a ha u huS h.symm huv]
          · intro h
            rw [hinj a (mem a ha h1) u (mem u huS hune) h]
            exact huv.symm
        · have := hg b (mem b hb h2)
          have hne : g b ≠ t := by omega
          simp only [h1, h2, hne, if_false]
          exact hadj a (mem a ha h1) b (mem b hb h2)
    · refine ⟨t + 2, fun i => if i = t + 1 then t else if i = t then 0 else p i,
        fun a => if a = v then t + 1 else g a, by omega, ?_, ?_, ?_, ?_⟩
      · intro i h1 h2
        dsimp only
        split_ifs with h h'
        · omega
        · omega
        · exact hp i h1 (by omega)
      · intro a ha
        dsimp only
        split_ifs with h
        · omega
        · have := hg a (mem a ha h); omega
      · intro a ha b hb
        dsimp only
        split_ifs with h1 h2 h2
        · intro _; rw [h1, h2]
        · have := hg b (mem b hb h2); omega
        · have := hg a (mem a ha h1); omega
        · exact hinj a (mem a ha h1) b (mem b hb h2)
      · intro a ha b hb
        dsimp only
        by_cases h1 : a = v <;> by_cases h2 : b = v
        · simp [h1, h2]
        · have := hg b (mem b hb h2)
          simp only [h1, h2, if_true, if_false]
          intro h; omega
        · have := hg a (mem a ha h1)
          simp only [h1, h2, if_true, if_false]
          intro _
          constructor
          · intro h
            exact absurd ⟨a, ha, h.symm⟩ hu
          · intro h
            omega
        · have := hg b (mem b hb h2)
          have hne : g b ≠ t := by omega
          have hne' : g b ≠ t + 1 := by omega
          simp only [h1, h2, hne, hne', if_false]
          exact hadj a (mem a ha h1) b (mem b hb h2)

theorem PB.enum {α : Type*} (p : α → Prop) (a0 : α) (h0 : p a0) (s : Finset α)
    (hs : ∀ a ∈ s, p a) (b : ℕ) (hc : s.card ≤ b) :
    ∃ e : Fin b → α, (∀ i, p (e i)) ∧ ∀ a ∈ s, ∃ i, e i = a := by
  classical
  refine ⟨fun i => if h : i.1 < s.card then (s.equivFin.symm ⟨i.1, h⟩ : α) else a0, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs with h
    · exact hs _ (s.equivFin.symm ⟨i.1, h⟩).2
    · exact h0
  · intro a ha
    refine ⟨Fin.castLE hc (s.equivFin ⟨a, ha⟩), ?_⟩
    simp

theorem PB.digraph_color {α : Type*} [Fintype α] (b : ℕ) (R : α → α → Prop)
    (h : ∀ q, ∀ S : Finset α, (∀ p ∈ S, R p q) → S.card ≤ b) :
    ∃ c : α → Fin (2 * b + 1), ∀ p q, p ≠ q → R p q → c p ≠ c q := by
  classical
  have main : ∀ k : ℕ, ∀ T : Finset α, T.card = k →
      ∃ c : α → Fin (2 * b + 1), ∀ p ∈ T, ∀ q ∈ T, p ≠ q → R p q → c p ≠ c q := by
    intro k
    induction k with
    | zero =>
      intro T hT
      rw [Finset.card_eq_zero] at hT
      subst hT
      exact ⟨fun _ => 0, by simp⟩
    | succ k ih =>
      intro T hT
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hvT, hv⟩ : ∃ v ∈ T, (T.filter (fun q => R v q)).card ≤ b := by
        apply Finset.exists_le_of_sum_le hne
        have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := T) (t := T) R
        unfold Finset.bipartiteAbove Finset.bipartiteBelow at this
        rw [this]
        apply Finset.sum_le_sum
        intro q _
        exact h q _ (fun p hp => (Finset.mem_filter.mp hp).2)
      have hv2 : (T.filter (fun p => R p v)).card ≤ b :=
        h v _ (fun p hp => (Finset.mem_filter.mp hp).2)
      obtain ⟨c, hc⟩ := ih (T.erase v) (by rw [Finset.card_erase_of_mem hvT]; omega)
      obtain ⟨col, hcol⟩ : ∃ col : Fin (2 * b + 1),
          col ∉ (T.filter (fun q => R v q) ∪ T.filter (fun p => R p v)).image c := by
        by_contra hcon
        push Not at hcon
        have h1 : (Finset.univ : Finset (Fin (2 * b + 1))).card ≤ _ :=
          Finset.card_le_card (fun x _ => hcon x)
        have h2 := Finset.card_image_le (s := T.filter (fun q => R v q) ∪ T.filter (fun p => R p v))
          (f := c)
        have h3 := Finset.card_union_le (T.filter (fun q => R v q)) (T.filter (fun p => R p v))
        rw [Finset.card_univ, Fintype.card_fin] at h1
        omega
      refine ⟨fun x => if x = v then col else c x, ?_⟩
      intro p hp q hq hpq hR
      dsimp only
      by_cases h1 : p = v <;> by_cases h2 : q = v
      · exact absurd (h1.trans h2.symm) hpq
      · simp only [h1, h2, if_true, if_false]
        intro he
        apply hcol
        rw [he]
        exact Finset.mem_image_of_mem _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hq, h1 ▸ hR⟩))
      · simp only [h1, h2, if_true, if_false]
        intro he
        apply hcol
        rw [← he]
        exact Finset.mem_image_of_mem _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hp, h2 ▸ hR⟩))
      · simp only [h1, h2, if_false]
        exact hc p (Finset.mem_erase.mpr ⟨h1, hp⟩) q (Finset.mem_erase.mpr ⟨h2, hq⟩) hpq hR
  obtain ⟨c, hc⟩ := main _ Finset.univ rfl
  exact ⟨c, fun p q => hc p (Finset.mem_univ _) q (Finset.mem_univ _)⟩

theorem PB.rank_mono {n : ℕ} (G : SimpleGraph (Fin n)) : ∀ (r : ℕ) {A B : Set (Fin n)}, A ⊆ B →
    rankAtLeast G r A → rankAtLeast G r B
  | 0, _, _, h, hA => Set.Nonempty.mono h hA
  | r + 1, _, _, h, ⟨z, h1, h2⟩ =>
    ⟨z, PB.rank_mono G r (fun _ hx => ⟨h hx.1, hx.2⟩) h1,
      PB.rank_mono G r (fun _ hx => ⟨h hx.1, hx.2⟩) h2⟩

theorem PB.rank_ne {n : ℕ} (G : SimpleGraph (Fin n)) : ∀ (r : ℕ) {A : Set (Fin n)},
    rankAtLeast G r A → A.Nonempty
  | 0, _, hA => hA
  | r + 1, _, ⟨_, h1, _⟩ => by
    obtain ⟨x, hx⟩ := PB.rank_ne G r h1
    exact ⟨x, hx.1⟩

theorem PB.rank_wit {n : ℕ} (G : SimpleGraph (Fin n)) : ∀ (r : ℕ) (A : Set (Fin n)),
    rankAtLeast G r A → ∃ U : Finset (Fin n), (↑U : Set (Fin n)) ⊆ A ∧ U.card ≤ 2 ^ r ∧
      rankAtLeast G r (↑U : Set (Fin n)) := by
  classical
  intro r
  induction r with
  | zero =>
    rintro A ⟨x, hx⟩
    exact ⟨{x}, by simpa using hx, by simp, ⟨x, by simp⟩⟩
  | succ r ih =>
    rintro A ⟨z, h1, h2⟩
    obtain ⟨U1, a1, b1, c1⟩ := ih _ h1
    obtain ⟨U2, a2, b2, c2⟩ := ih _ h2
    refine ⟨U1 ∪ U2, ?_, ?_, z, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with h | h
      · exact (a1 h).1
      · exact (a2 h).1
    · have := Finset.card_union_le U1 U2
      rw [pow_succ]; omega
    · exact PB.rank_mono G r (fun x hx => ⟨by simpa using Or.inl hx, (a1 hx).2⟩) c1
    · exact PB.rank_mono G r (fun x hx => ⟨by simpa using Or.inr hx, (a2 hx).2⟩) c2

def PB.Cov {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℕ) (A : Set (Fin n)) (k : ℕ) : Prop :=
  ∃ S : Finset (Set (Fin n)), S.card ≤ k ∧ (∀ s ∈ S, ¬ rankAtLeast G r s) ∧
    ∀ x ∈ A, ∃ s ∈ S, x ∈ s

theorem PB.cov_mono {n : ℕ} {G : SimpleGraph (Fin n)} {r : ℕ} {A B : Set (Fin n)} {k l : ℕ}
    (h : A ⊆ B) (hkl : k ≤ l) (hB : PB.Cov G r B k) : PB.Cov G r A l := by
  obtain ⟨S, h1, h2, h3⟩ := hB
  exact ⟨S, h1.trans hkl, h2, fun x hx => h3 x (h hx)⟩

theorem PB.cov_one {n : ℕ} {G : SimpleGraph (Fin n)} {r : ℕ} {A : Set (Fin n)}
    (h : ¬ rankAtLeast G r A) : PB.Cov G r A 1 :=
  ⟨{A}, by simp, by simpa using h, fun x hx => ⟨A, by simp, hx⟩⟩

theorem PB.cov_union {n : ℕ} {G : SimpleGraph (Fin n)} {r : ℕ} {A B : Set (Fin n)} {k l : ℕ}
    (hA : PB.Cov G r A k) (hB : PB.Cov G r B l) : PB.Cov G r (A ∪ B) (k + l) := by
  classical
  obtain ⟨S, h1, h2, h3⟩ := hA
  obtain ⟨T, k1, k2, k3⟩ := hB
  refine ⟨S ∪ T, (Finset.card_union_le _ _).trans (by omega), ?_, ?_⟩
  · intro s hs
    rcases Finset.mem_union.mp hs with h | h
    · exact h2 s h
    · exact k2 s h
  · rintro x (hx | hx)
    · obtain ⟨s, hs, hxs⟩ := h3 x hx
      exact ⟨s, Finset.mem_union_left _ hs, hxs⟩
    · obtain ⟨s, hs, hxs⟩ := k3 x hx
      exact ⟨s, Finset.mem_union_right _ hs, hxs⟩

theorem PB.cov_biUnion {n : ℕ} {G : SimpleGraph (Fin n)} {r : ℕ} {ι : Type*} (I : Finset ι)
    (A : ι → Set (Fin n)) (k : ℕ) (h : ∀ i ∈ I, PB.Cov G r (A i) k) :
    PB.Cov G r {x | ∃ i ∈ I, x ∈ A i} (I.card * k) := by
  classical
  unfold PB.Cov at h
  choose! S h1 h2 h3 using h
  refine ⟨I.biUnion S, Finset.card_biUnion_le_card_mul _ _ _ h1, ?_, ?_⟩
  · intro s hs
    obtain ⟨i, hi, hsi⟩ := Finset.mem_biUnion.mp hs
    exact h2 i hi s hsi
  · rintro x ⟨i, hi, hx⟩
    obtain ⟨s, hs, hxs⟩ := h3 i hi x hx
    exact ⟨s, Finset.mem_biUnion.mpr ⟨i, hi, hs⟩, hxs⟩

def PB.Pred {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℕ) (X A : Set (Fin n)) : Set (Fin n) :=
  {z | z ∈ X ∧ ¬ rankAtLeast G r {x | x ∈ A ∧ ¬ G.Adj z x}}

def PB.Piece {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℕ) (X : Set (Fin n)) (M : ℕ)
    (A : Set (Fin n)) : Prop :=
  A ⊆ X ∧ ¬ rankAtLeast G (r + 1) A ∧ ¬ PB.Cov G r A M

theorem PB.small_of_not_pred {n r : ℕ} {G : SimpleGraph (Fin n)} {X A : Set (Fin n)} {z : Fin n}
    (hA : ¬ rankAtLeast G (r + 1) A) (hz : z ∈ X) (h : z ∉ PB.Pred G r X A) :
    ¬ rankAtLeast G r {x | x ∈ A ∧ G.Adj z x} := by
  intro h1
  apply hA
  refine ⟨z, h1, ?_⟩
  by_contra h2
  exact h ⟨hz, h2⟩

theorem PB.incidence {n r b M : ℕ} {G : SimpleGraph (Fin n)} {X : Set (Fin n)}
    (hX : ∀ x ∈ X, PB.Cov G (r + 1) {y | y ∈ X ∧ G.Adj x y} b) (hM : 2 * b + 1 ≤ M)
    (z : Fin n) (hz : z ∈ X) (S : Finset (Set (Fin n)))
    (hS : ∀ P ∈ S, ∃ A, PB.Piece G r X M A ∧ PB.Pred G r X A = P ∧ z ∈ P) : S.card ≤ b := by
  classical
  obtain ⟨J, hJc, hJs, hJ⟩ := hX z hz
  have key : ∀ P ∈ S, ∃ j ∈ J, ∃ A, PB.Piece G r X M A ∧ PB.Pred G r X A = P ∧
      ¬ PB.Cov G r (A ∩ j) 2 := by
    intro P hP
    obtain ⟨A, hA, hAP, hzP⟩ := hS P hP
    by_contra hcon
    push Not at hcon
    apply hA.2.2
    have h1 := PB.cov_biUnion J (fun j => A ∩ j) 2 (fun j hj => hcon j hj A hA hAP)
    have h2 : PB.Cov G r {x | x ∈ A ∧ ¬ G.Adj z x} 1 :=
      PB.cov_one (by rw [← hAP] at hzP; exact hzP.2)
    refine PB.cov_mono ?_ (by omega) (PB.cov_union h1 h2)
    intro x hx
    by_cases h : G.Adj z x
    · left
      obtain ⟨j, hj, hxj⟩ := hJ x ⟨hA.1 hx, h⟩
      exact ⟨j, hj, hx, hxj⟩
    · right
      exact ⟨hx, h⟩
  have sep : ∀ A A' j, PB.Piece G r X M A → PB.Piece G r X M A' → j ∈ J →
      ¬ PB.Cov G r (A ∩ j) 2 → ¬ PB.Cov G r (A' ∩ j) 2 → PB.Pred G r X A ⊆ PB.Pred G r X A' := by
    intro A A' j hA hA' hj hc hc' z0 hz0
    by_contra h0
    have hs' := PB.small_of_not_pred hA'.2.1 hz0.1 h0
    apply hJs j hj
    refine ⟨z0, ?_, ?_⟩
    · by_contra hs
      apply hc
      refine PB.cov_mono ?_ le_rfl (PB.cov_union (PB.cov_one hs) (PB.cov_one hz0.2))
      intro x hx
      by_cases h : G.Adj z0 x
      · exact Or.inl ⟨hx.2, h⟩
      · exact Or.inr ⟨hx.1, h⟩
    · by_contra hs
      apply hc'
      refine PB.cov_mono ?_ le_rfl (PB.cov_union (PB.cov_one hs) (PB.cov_one hs'))
      intro x hx
      by_cases h : G.Adj z0 x
      · exact Or.inr ⟨hx.1, h⟩
      · exact Or.inl ⟨hx.2, h⟩
  choose! φ hφ1 A hA hAP hAc using key
  refine (Finset.card_le_card_of_injOn φ hφ1 ?_).trans hJc
  intro P hP Q hQ he
  have hP' := Finset.mem_coe.mp hP
  have hQ' := Finset.mem_coe.mp hQ
  have h1 := hAc P hP'
  have h2 := hAc Q hQ'
  rw [he] at h1
  rw [← hAP P hP', ← hAP Q hQ']
  exact Set.Subset.antisymm
    (sep _ _ _ (hA P hP') (hA Q hQ') (hφ1 Q hQ') h1 h2)
    (sep _ _ _ (hA Q hQ') (hA P hP') (hφ1 Q hQ') h2 h1)

theorem PB.interaction {n r M : ℕ} {G : SimpleGraph (Fin n)} {X A W : Set (Fin n)}
    (hA : PB.Piece G r X M A) (hW : W ⊆ X) (hU : rankAtLeast G r (A ∩ PB.Pred G r X W)) :
    PB.Cov G r {x | x ∈ W ∧ x ∉ PB.Pred G r X A} (2 ^ r) := by
  obtain ⟨U, hU1, hU2, hU3⟩ := PB.rank_wit G r _ hU
  have h := PB.cov_biUnion (G := G) (r := r) U (fun u => {x | x ∈ W ∧ ¬ G.Adj u x}) 1
    (fun u hu => PB.cov_one (hU1 hu).2.2)
  refine PB.cov_mono ?_ (by omega) h
  rintro x ⟨hxW, hx⟩
  have hs := PB.small_of_not_pred hA.2.1 (hW hxW) hx
  by_contra hcon
  apply hs
  refine PB.rank_mono G r ?_ hU3
  intro u hu
  refine ⟨(hU1 hu).1, ?_⟩
  by_contra hadj
  exact hcon ⟨u, hu, hxW, fun h => hadj h.symm⟩

theorem PB.indeg {n r b M : ℕ} {G : SimpleGraph (Fin n)} {X : Set (Fin n)}
    (hX : ∀ x ∈ X, PB.Cov G (r + 1) {y | y ∈ X ∧ G.Adj x y} b) (hM : 2 * b + 1 ≤ M)
    (hM2 : (b + 1) * 2 ^ r ≤ M) (W : Set (Fin n)) (hW : PB.Piece G r X M W)
    (S : Finset (Set (Fin n)))
    (hS : ∀ P ∈ S, ∃ A, PB.Piece G r X M A ∧ PB.Pred G r X A = P ∧
      rankAtLeast G r (A ∩ PB.Pred G r X W)) : S.card ≤ b := by
  classical
  by_contra hcon
  obtain ⟨S', hS', hc⟩ := Finset.exists_subset_card_eq (show b + 1 ≤ S.card by omega)
  have h := PB.cov_biUnion (G := G) (r := r) S' (fun P => {x | x ∈ W ∧ x ∉ P}) (2 ^ r) (by
    intro P hP
    obtain ⟨A, hA, hAP, hr⟩ := hS P (hS' hP)
    rw [← hAP]
    exact PB.interaction hA hW.1 hr)
  rw [hc] at h
  obtain ⟨w, hwW, hw⟩ : ∃ w ∈ W, ∀ P ∈ S', w ∈ P := by
    by_contra hno
    push Not at hno
    apply hW.2.2
    refine PB.cov_mono ?_ hM2 h
    intro x hx
    obtain ⟨P, hP, hxP⟩ := hno x hx
    exact ⟨P, hP, hx, hxP⟩
  have := PB.incidence hX hM w (hW.1 hwW) S' (by
    intro P hP
    obtain ⟨A, hA, hAP, _⟩ := hS P (hS' hP)
    exact ⟨A, hA, hAP, hw P hP⟩)
  omega

theorem PB.coloring {n r b M : ℕ} {G : SimpleGraph (Fin n)} {X : Set (Fin n)}
    (hX : ∀ x ∈ X, PB.Cov G (r + 1) {y | y ∈ X ∧ G.Adj x y} b) (hM : 2 * b + 1 ≤ M)
    (hM2 : (b + 1) * 2 ^ r ≤ M) :
    ∃ c : Set (Fin n) → Fin (2 * b + 1), ∀ A W, PB.Piece G r X M A → PB.Piece G r X M W →
      PB.Pred G r X A ≠ PB.Pred G r X W → c (PB.Pred G r X A) = c (PB.Pred G r X W) →
      ¬ rankAtLeast G r (A ∩ PB.Pred G r X W) := by
  classical
  obtain ⟨c, hc⟩ := PB.digraph_color b
    (fun P Q : Set (Fin n) => ∃ A W, PB.Piece G r X M A ∧ PB.Piece G r X M W ∧
      PB.Pred G r X A = P ∧ PB.Pred G r X W = Q ∧ rankAtLeast G r (A ∩ PB.Pred G r X W)) (by
    intro Q S hS
    rcases S.eq_empty_or_nonempty with h | ⟨P0, hP0⟩
    · simp [h]
    · obtain ⟨_, W, _, hW, _, hWQ, _⟩ := hS P0 hP0
      apply PB.indeg hX hM hM2 W hW S
      intro P hP
      obtain ⟨A, W', hA, hW', hAP, hWQ', hr⟩ := hS P hP
      rw [hWQ', ← hWQ] at hr
      exact ⟨A, hA, hAP, hr⟩)
  exact ⟨c, fun A W hA hW hne hcc hr => hc _ _ hne ⟨A, W, hA, hW, rfl, rfl, hr⟩ hcc⟩

theorem PB.clique_index {n w : ℕ} {G : SimpleGraph (Fin n)} [Nonempty (Fin n)]
    (hw : G.CliqueFree (w + 1)) (P : Set (Fin n)) :
    ∃ q : Fin (w + 1) → Fin n, ∀ u ∈ P, ∃ i, q i ∈ P ∧ ¬ G.Adj (q i) u := by
  classical
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image
    ((Finset.univ : Finset (Finset (Fin n))).filter
      (fun s : Finset (Fin n) => (↑s : Set (Fin n)) ⊆ P ∧ G.IsClique (↑s : Set (Fin n)))) Finset.card
    ⟨∅, by simp⟩
  obtain ⟨hsP, hsc⟩ := (Finset.mem_filter.mp hs).2
  have hcard : s.card ≤ w := by
    by_contra h
    obtain ⟨s', hs', hc'⟩ := Finset.exists_subset_card_eq (show w + 1 ≤ s.card by omega)
    exact hw s' ⟨hsc.subset (by exact_mod_cast hs'), hc'⟩
  obtain ⟨q, _, hq⟩ := PB.enum (fun _ : Fin n => True) (Classical.arbitrary _) trivial s
    (fun _ _ => trivial) (w + 1) (by omega)
  refine ⟨q, fun u hu => ?_⟩
  obtain ⟨a, ha, hau⟩ : ∃ a ∈ s, ¬ G.Adj a u := by
    by_contra hcon
    push Not at hcon
    have hus : u ∉ s := fun h => G.loopless.irrefl u (hcon u h)
    have := hmax (insert u s) (by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with h | h
        · exact h ▸ hu
        · exact hsP h
      · rw [Finset.coe_insert]
        exact hsc.insert (fun b hb _ => (hcon b hb).symm))
    rw [Finset.card_insert_of_notMem hus] at this
    omega
  obtain ⟨i, hi⟩ := hq a ha
  exact ⟨i, hi ▸ hsP ha, hi ▸ hau⟩

theorem PB.diag {n r b M w : ℕ} {G : SimpleGraph (Fin n)} {X : Set (Fin n)}
    (hX : ∀ x ∈ X, PB.Cov G (r + 1) {y | y ∈ X ∧ G.Adj x y} b) (hM : 2 * b + 1 ≤ M)
    (hw : G.CliqueFree (w + 1)) :
    ∃ e : Fin n → Fin b → Fin (w + 1), ∀ A, PB.Piece G r X M A → ∀ val,
      PB.Cov G r {x | x ∈ A ∧ x ∈ PB.Pred G r X A ∧ e x = val} b := by
  classical
  rcases isEmpty_or_nonempty (Fin n) with hE | hE
  · exact ⟨fun _ _ => 0, fun A _ val => ⟨∅, by simp, by simp, fun x => hE.elim x⟩⟩
  choose q hq using fun P => PB.clique_index hw P
  choose! idx hidx1 hidx2 using hq
  have he : ∀ u, ∃ e : Fin b → Fin (w + 1), u ∈ X → ∀ A, PB.Piece G r X M A →
      u ∈ PB.Pred G r X A → ∃ j, e j = idx (PB.Pred G r X A) u := by
    intro u
    by_cases hu : u ∈ X
    · obtain ⟨e, _, he⟩ := PB.enum (fun _ : Fin (w + 1) => True) 0 trivial
        ((Finset.univ.filter (fun P : Set (Fin n) =>
          ∃ A, PB.Piece G r X M A ∧ PB.Pred G r X A = P ∧ u ∈ P)).image (fun P => idx P u))
        (fun _ _ => trivial) b
        (Finset.card_image_le.trans (PB.incidence hX hM u hu _
          (fun P hP => (Finset.mem_filter.mp hP).2)))
      refine ⟨e, fun _ A hA huA => he _ ?_⟩
      exact Finset.mem_image_of_mem (fun P => idx P u)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, A, hA, rfl, huA⟩)
    · exact ⟨fun _ => 0, fun h => absurd h hu⟩
  choose e he using he
  refine ⟨e, fun A hA val => ?_⟩
  have h := PB.cov_biUnion (G := G) (r := r) (Finset.univ : Finset (Fin b))
    (fun j => {x | x ∈ A ∧ q (PB.Pred G r X A) (val j) ∈ PB.Pred G r X A ∧
      ¬ G.Adj (q (PB.Pred G r X A) (val j)) x}) 1 (by
    intro j _
    apply PB.cov_one
    intro hr
    obtain ⟨x, _, hx, _⟩ := PB.rank_ne G r hr
    exact hx.2 (PB.rank_mono G r (fun y hy => ⟨hy.1, hy.2.2⟩) hr))
  refine PB.cov_mono ?_ (by simp) h
  rintro x ⟨hxA, hxP, hxe⟩
  obtain ⟨j, hj⟩ := he x (hA.1 hxA) A hA hxP
  rw [hxe] at hj
  refine ⟨j, Finset.mem_univ _, hxA, ?_, ?_⟩
  · rw [hj]; exact hidx1 _ _ hxP
  · rw [hj]; exact hidx2 _ _ hxP

def PB.Z {n : ℕ} (G : SimpleGraph (Fin n)) (r K : ℕ) (Y : Fin n → Set (Fin n))
    (B : Set (Fin n)) : ℕ → Set (Fin n)
  | 0 => B
  | j + 1 => {x | x ∈ PB.Z G r K Y B j ∧ ¬ PB.Cov G r {y | y ∈ Y x ∧ y ∈ PB.Z G r K Y B j} K}

theorem PB.Z_anti {n : ℕ} (G : SimpleGraph (Fin n)) (r K : ℕ) (Y : Fin n → Set (Fin n))
    (B : Set (Fin n)) {i j : ℕ} (h : i ≤ j) : PB.Z G r K Y B j ⊆ PB.Z G r K Y B i := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih => exact fun x hx => ih hx.1

theorem PB.grow_aux {n r b M t : ℕ} {G : SimpleGraph (Fin n)} {X B : Set (Fin n)}
    {Y : Fin n → Set (Fin n)} {p : ℕ → ℕ} (hp : ∀ i, 0 < i → i < t → p i < i)
    (hinc : ∀ z ∈ X, ∀ S : Finset (Set (Fin n)),
      (∀ P ∈ S, ∃ A, PB.Piece G r X M A ∧ PB.Pred G r X A = P ∧ z ∈ P) → S.card ≤ b)
    (hBX : B ⊆ X) (hY : ∀ x ∈ B, PB.Piece G r X M (Y x)) (hYN : ∀ x ∈ B, ∀ y ∈ Y x, G.Adj x y)
    (hdiag : ∀ x ∈ B, PB.Cov G r {y | y ∈ Y x ∧ y ∈ PB.Pred G r X (Y x) ∧ y ∈ B} b)
    (hcol : ∀ x ∈ B, ∀ y ∈ B, PB.Pred G r X (Y x) ≠ PB.Pred G r X (Y y) →
      ¬ rankAtLeast G r (Y x ∩ PB.Pred G r X (Y y)))
    (v : Fin n) (hv : v ∈ PB.Z G r (M + t * (b * (b + 1) + 1)) Y B t) (s : ℕ) (hs : 1 ≤ s) :
    s ≤ t → ∃ f : ℕ → Fin n,
      (∀ i < s, f i ∈ PB.Z G r (M + t * (b * (b + 1) + 1)) Y B (t - i)) ∧
      ∀ i < s, ∀ j < i, f i ≠ f j ∧ (G.Adj (f i) (f j) ↔ j = p i) ∧
        f i ∉ PB.Pred G r X (Y (f j)) ∧ f j ∉ PB.Pred G r X (Y (f i)) := by
  classical
  have hself : ∀ x ∈ B, x ∈ PB.Pred G r X (Y x) := by
    intro x hx
    refine ⟨hBX hx, fun hr => ?_⟩
    obtain ⟨y, hy1, hy2⟩ := PB.rank_ne G r hr
    exact hy2 (hYN x hx y hy1)
  induction s, hs using Nat.le_induction with
  | base =>
    intro _
    refine ⟨fun _ => v, fun i hi => ?_, fun i hi j hj => by omega⟩
    have : i = 0 := by omega
    subst this
    exact hv
  | succ s hs ih =>
    intro hst
    obtain ⟨f, hf1, hf2⟩ := ih (by omega)
    have hps : p s < s := hp s (by omega) (by omega)
    have hfB : ∀ i < s, f i ∈ B := fun i hi => PB.Z_anti G r _ Y B (Nat.zero_le _) (hf1 i hi)
    have hxZ := hf1 (p s) hps
    rw [show t - p s = (t - p s - 1) + 1 by omega] at hxZ
    have hW := hxZ.2
    have hxB := hfB (p s) hps
    have hYx := hY _ hxB
    generalize hWdef : {y | y ∈ Y (f (p s)) ∧
      y ∈ PB.Z G r (M + t * (b * (b + 1) + 1)) Y B (t - p s - 1)} = W at hW
    have hWY : ∀ y ∈ W, y ∈ Y (f (p s)) := by
      intro y hy; rw [← hWdef] at hy; exact hy.1
    have hWZ : ∀ y ∈ W, y ∈ PB.Z G r (M + t * (b * (b + 1) + 1)) Y B (t - p s - 1) := by
      intro y hy; rw [← hWdef] at hy; exact hy.2
    have hWB : ∀ y ∈ W, y ∈ B := fun y hy => PB.Z_anti G r _ Y B (Nat.zero_le _) (hWZ y hy)
    have hForb : ∀ j ∈ Finset.range s, PB.Cov G r {y | y ∈ W ∧
        ((∃ z ∈ B, f j ∈ PB.Pred G r X (Y z) ∧ y ∈ PB.Pred G r X (Y z)) ∨
          (j ≠ p s ∧ G.Adj (f j) y))} (b * (b + 1) + 1) := by
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hcard := hinc (f j) (hBX (hfB j hj')) (Finset.univ.filter (fun P : Set (Fin n) =>
          ∃ z ∈ B, PB.Pred G r X (Y z) = P ∧ f j ∈ P)) (by
        intro P hP
        obtain ⟨z, hz, h1, h2⟩ := (Finset.mem_filter.mp hP).2
        exact ⟨Y z, hY z hz, h1, h2⟩)
      have h1 := PB.cov_biUnion (G := G) (r := r) (Finset.univ.filter (fun P : Set (Fin n) =>
          ∃ z ∈ B, PB.Pred G r X (Y z) = P ∧ f j ∈ P)) (fun P => {y | y ∈ W ∧ y ∈ P}) (b + 1) (by
        intro P hP
        obtain ⟨z, hz, h1, h2⟩ := (Finset.mem_filter.mp hP).2
        by_cases heq : PB.Pred G r X (Y (f (p s))) = P
        · refine PB.cov_mono ?_ (Nat.le_succ b) (hdiag _ hxB)
          rintro y ⟨hyW, hyP⟩
          exact ⟨hWY y hyW, heq ▸ hyP, hWB y hyW⟩
        · have := hcol _ hxB z hz (by rw [h1]; exact heq)
          refine PB.cov_mono ?_ (by omega) (PB.cov_one this)
          rintro y ⟨hyW, hyP⟩
          exact ⟨hWY y hyW, h1 ▸ hyP⟩)
      have h2 : PB.Cov G r {y | y ∈ W ∧ j ≠ p s ∧ G.Adj (f j) y} 1 := by
        apply PB.cov_one
        intro hr
        obtain ⟨_, _, hne, _⟩ := PB.rank_ne G r hr
        have hnot : f j ∉ PB.Pred G r X (Y (f (p s))) := by
          rcases lt_or_gt_of_ne hne with h | h
          · exact (hf2 (p s) hps j h).2.2.2
          · exact (hf2 j hj' (p s) h).2.2.1
        exact PB.small_of_not_pred hYx.2.1 (hBX (hfB j hj')) hnot
          (PB.rank_mono G r (fun y hy => ⟨hWY y hy.1, hy.2.2⟩) hr)
      refine PB.cov_mono ?_ (Nat.add_le_add_right (Nat.mul_le_mul_right (b + 1) hcard) 1)
        (PB.cov_union h1 h2)
      rintro y ⟨hyW, ⟨z, hz, h3, h4⟩ | h3⟩
      · exact Or.inl ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hz, rfl, h3⟩, hyW, h4⟩
      · exact Or.inr ⟨hyW, h3⟩
    obtain ⟨y, hyW, hy⟩ : ∃ y ∈ W, ∀ j < s,
        ¬ ((∃ z ∈ B, f j ∈ PB.Pred G r X (Y z) ∧ y ∈ PB.Pred G r X (Y z)) ∨
          (j ≠ p s ∧ G.Adj (f j) y)) := by
      by_contra hno
      apply hW
      refine PB.cov_mono ?_ ?_ (PB.cov_biUnion _ _ _ hForb)
      · intro y hy
        by_contra hcon
        apply hno
        refine ⟨y, hy, fun j hj h => hcon ⟨j, Finset.mem_range.mpr hj, hy, h⟩⟩
      · rw [Finset.card_range]
        have := Nat.mul_le_mul_right (b * (b + 1) + 1) (show s ≤ t by omega)
        omega
    refine ⟨fun i => if i = s then y else f i, ?_, ?_⟩
    · intro i hi
      dsimp only
      split_ifs with h
      · exact PB.Z_anti G r _ Y B (by omega) (hWZ y hyW)
      · exact hf1 i (by omega)
    · intro i hi j hj
      have hjs : j ≠ s := by omega
      dsimp only
      rw [if_neg hjs]
      split_ifs with h
      · subst h
        have h1 := hy j hj
        have hjB := hfB j hj
        have hyP : y ∉ PB.Pred G r X (Y (f j)) := fun h =>
          h1 (Or.inl ⟨f j, hjB, hself _ hjB, h⟩)
        refine ⟨?_, ?_, hyP, ?_⟩
        · intro h
          rw [h] at hyP
          exact hyP (hself _ hjB)
        · constructor
          · intro h
            by_contra hne
            exact h1 (Or.inr ⟨hne, h.symm⟩)
          · intro h
            rw [h]
            exact (hYN _ hxB y (hWY y hyW)).symm
        · intro h
          exact h1 (Or.inl ⟨y, hWB y hyW, h, hself _ (hWB y hyW)⟩)
      · exact hf2 i (by omega) j hj

theorem PB.grow {n r b M t : ℕ} {G : SimpleGraph (Fin n)} {X B : Set (Fin n)}
    {Y : Fin n → Set (Fin n)} {p : ℕ → ℕ} (ht : 0 < t) (hp : ∀ i, 0 < i → i < t → p i < i)
    (hfree : ¬ ∃ f : ℕ → Fin n, ∀ i < t, ∀ j < i, f i ≠ f j ∧ (G.Adj (f i) (f j) ↔ j = p i))
    (hinc : ∀ z ∈ X, ∀ S : Finset (Set (Fin n)),
      (∀ P ∈ S, ∃ A, PB.Piece G r X M A ∧ PB.Pred G r X A = P ∧ z ∈ P) → S.card ≤ b)
    (hBX : B ⊆ X) (hY : ∀ x ∈ B, PB.Piece G r X M (Y x)) (hYN : ∀ x ∈ B, ∀ y ∈ Y x, G.Adj x y)
    (hdiag : ∀ x ∈ B, PB.Cov G r {y | y ∈ Y x ∧ y ∈ PB.Pred G r X (Y x) ∧ y ∈ B} b)
    (hcol : ∀ x ∈ B, ∀ y ∈ B, PB.Pred G r X (Y x) ≠ PB.Pred G r X (Y y) →
      ¬ rankAtLeast G r (Y x ∩ PB.Pred G r X (Y y))) :
    ∃ g : Fin n → Fin t, ∀ x ∈ B,
      PB.Cov G r {y | y ∈ Y x ∧ y ∈ B ∧ g y = g x} (M + t * (b * (b + 1) + 1)) := by
  classical
  have hempty : ∀ v, v ∉ PB.Z G r (M + t * (b * (b + 1) + 1)) Y B t := by
    intro v hv
    obtain ⟨f, _, hf⟩ := PB.grow_aux hp hinc hBX hY hYN hdiag hcol v hv t ht le_rfl
    exact hfree ⟨f, fun i hi j hj => ⟨(hf i hi j hj).1, (hf i hi j hj).2.1⟩⟩
  have hlev : ∀ x, ∃ j : Fin t, x ∈ B → x ∈ PB.Z G r (M + t * (b * (b + 1) + 1)) Y B j.1 ∧
      x ∉ PB.Z G r (M + t * (b * (b + 1) + 1)) Y B (j.1 + 1) := by
    intro x
    by_contra hcon
    push Not at hcon
    have hxB : x ∈ B := (hcon ⟨0, ht⟩).1
    have : ∀ j ≤ t, x ∈ PB.Z G r (M + t * (b * (b + 1) + 1)) Y B j := by
      intro j
      induction j with
      | zero => intro _; exact hxB
      | succ j ih => intro hj; exact (hcon ⟨j, by omega⟩).2 (ih (by omega))
    exact hempty x (this t le_rfl)
  choose g hg using hlev
  refine ⟨g, fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := hg x hx
  have h3 : PB.Cov G r {y | y ∈ Y x ∧ y ∈ PB.Z G r (M + t * (b * (b + 1) + 1)) Y B (g x).1}
      (M + t * (b * (b + 1) + 1)) := by
    by_contra h
    exact h2 ⟨h1, h⟩
  refine PB.cov_mono ?_ le_rfl h3
  rintro y ⟨hy1, hy2, hy3⟩
  refine ⟨hy1, ?_⟩
  rw [← hy3]
  exact (hg y hy2).1

def PB.ColOn {n : ℕ} (G : SimpleGraph (Fin n)) (X : Set (Fin n)) (N : ℕ) : Prop :=
  ∃ c : Fin n → Fin N, ∀ x ∈ X, ∀ y ∈ X, G.Adj x y → c x ≠ c y

theorem PB.colOn_split {n : ℕ} {G : SimpleGraph (Fin n)} {ι : Type} [Fintype ι] (κ : Fin n → ι)
    (X : Set (Fin n)) (N : ℕ) (h : ∀ i, PB.ColOn G {x | x ∈ X ∧ κ x = i} N) :
    PB.ColOn G X (Fintype.card ι * N) := by
  classical
  choose c hc using h
  let E : ι × Fin N ≃ Fin (Fintype.card ι * N) :=
    ((Fintype.equivFin ι).prodCongr (Equiv.refl _)).trans finProdFinEquiv
  refine ⟨fun x => E (κ x, c (κ x) x), fun x hx y hy ha he => ?_⟩
  have h1 := Prod.mk.inj (E.injective he)
  refine hc (κ x) x ⟨hx, rfl⟩ y ⟨hy, h1.1.symm⟩ ha ?_
  rw [h1.2, h1.1]

theorem PB.main (t : ℕ) (ht : 0 < t) (p : ℕ → ℕ) (hp : ∀ i, 0 < i → i < t → p i < i) (r : ℕ) :
    ∀ b : ℕ, ∃ C k : ℕ, ∀ n w : ℕ, ∀ G : SimpleGraph (Fin n),
      (¬ ∃ f : ℕ → Fin n, ∀ i < t, ∀ j < i, f i ≠ f j ∧ (G.Adj (f i) (f j) ↔ j = p i)) →
      G.CliqueFree (w + 1) → ∀ X : Set (Fin n),
      (∀ x ∈ X, PB.Cov G r {y | y ∈ X ∧ G.Adj x y} b) → PB.ColOn G X (C * (w + 1) ^ k) := by
  classical
  induction r with
  | zero =>
    intro b
    refine ⟨1, 0, fun n w G _ _ X hX => ⟨fun _ => ⟨0, by simp⟩, fun x hx y hy ha => ?_⟩⟩
    obtain ⟨S, _, h2, h3⟩ := hX x hx
    obtain ⟨s, hs, hys⟩ := h3 y ⟨hy, ha⟩
    exact absurd ⟨y, hys⟩ (h2 s hs)
  | succ r ih =>
    intro b
    obtain ⟨M, hMdef⟩ : ∃ M, M = (2 * b + 2) * 2 ^ r := ⟨_, rfl⟩
    have hpos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have hM : 2 * b + 1 ≤ M := by rw [hMdef]; nlinarith
    have hM2 : (b + 1) * 2 ^ r ≤ M := by rw [hMdef]; nlinarith
    obtain ⟨C', k', h'⟩ := ih (b * (M + t * (b * (b + 1) + 1)))
    refine ⟨(2 * b + 2) ^ b * t ^ b * C', b + k', fun n w G hfree hw X hX => ?_⟩
    have hYex : ∀ x, ∃ Y : Fin b → Set (Fin n), (∀ i, ¬ rankAtLeast G (r + 1) (Y i)) ∧
        (∀ i, ∀ y ∈ Y i, y ∈ X ∧ G.Adj x y) ∧
        (x ∈ X → ∀ y ∈ X, G.Adj x y → ∃ i, y ∈ Y i) := by
      intro x
      have hem : ¬ rankAtLeast G (r + 1) (∅ : Set (Fin n)) := fun h => by
        simpa using PB.rank_ne G _ h
      by_cases hx : x ∈ X
      · obtain ⟨S, h1, h2, h3⟩ := hX x hx
        obtain ⟨e, he1, he2⟩ := PB.enum (fun s => ¬ rankAtLeast G (r + 1) s) ∅ hem S h2 b h1
        refine ⟨fun i => {y | y ∈ e i ∧ y ∈ X ∧ G.Adj x y}, fun i hr => ?_, fun i y hy => hy.2, ?_⟩
        · exact he1 i (PB.rank_mono G _ (fun y hy => hy.1) hr)
        · intro _ y hy ha
          obtain ⟨s, hs, hys⟩ := h3 y ⟨hy, ha⟩
          obtain ⟨i, hi⟩ := he2 s hs
          exact ⟨i, by rw [hi]; exact hys, hy, ha⟩
      · exact ⟨fun _ => ∅, fun _ => hem, fun i y hy => absurd hy (by simp), fun h => absurd h hx⟩
    choose Y hY1 hY2 hY3 using hYex
    obtain ⟨c, hc⟩ := PB.coloring hX hM hM2
    obtain ⟨e, he⟩ := PB.diag hX hM hw
    have hfin := PB.colOn_split (G := G) (ι := (Fin b → Fin (w + 1)) × (Fin b → Option (Fin (2 * b + 1))))
      (fun x => (e x, fun i => if PB.Cov G r (Y x i) M then none
        else some (c (PB.Pred G r X (Y x i))))) X
      (Fintype.card (Fin b → Fin t) * (C' * (w + 1) ^ k')) (by
      rintro ⟨val1, val2⟩
      obtain ⟨B, hB⟩ : ∃ B : Set (Fin n), B = {x | x ∈ X ∧
        (e x, fun i => if PB.Cov G r (Y x i) M then none
          else some (c (PB.Pred G r X (Y x i)))) = (val1, val2)} := ⟨_, rfl⟩
      rw [← hB]
      have hBX : B ⊆ X := by rw [hB]; exact fun x hx => hx.1
      have hB1 : ∀ x ∈ B, e x = val1 := by
        rw [hB]; exact fun x hx => (Prod.mk.inj hx.2).1
      have hB2 : ∀ x ∈ B, ∀ i, (if PB.Cov G r (Y x i) M then none
          else some (c (PB.Pred G r X (Y x i)))) = val2 i := by
        rw [hB]; exact fun x hx i => congrFun (Prod.mk.inj hx.2).2 i
      have hg : ∀ i, ∃ g : Fin n → Fin t, ∀ x ∈ B,
          PB.Cov G r {y | y ∈ Y x i ∧ y ∈ B ∧ g y = g x} (M + t * (b * (b + 1) + 1)) := by
        intro i
        rcases hval : val2 i with _ | col
        · refine ⟨fun _ => ⟨0, ht⟩, fun x hx => ?_⟩
          have h1 := hB2 x hx i
          rw [hval] at h1
          split_ifs at h1 with h2
          exact PB.cov_mono (fun y hy => hy.1) (by omega) h2
        · have hlarge : ∀ x ∈ B, ¬ PB.Cov G r (Y x i) M ∧ c (PB.Pred G r X (Y x i)) = col := by
            intro x hx
            have h1 := hB2 x hx i
            rw [hval] at h1
            split_ifs at h1 with h2
            exact ⟨h2, Option.some.inj h1⟩
          have hpiece : ∀ x ∈ B, PB.Piece G r X M (Y x i) := fun x hx =>
            ⟨fun y hy => (hY2 x i y hy).1, hY1 x i, (hlarge x hx).1⟩
          refine PB.grow (Y := fun x => Y x i) ht hp hfree (PB.incidence hX hM) hBX hpiece
            (fun x _ y hy => (hY2 x i y hy).2) ?_ ?_
          · intro x hx
            refine PB.cov_mono ?_ le_rfl (he (Y x i) (hpiece x hx) val1)
            rintro y ⟨h1, h2, h3⟩
            exact ⟨h1, h2, hB1 y h3⟩
          · intro x hx y hy hne
            exact hc _ _ (hpiece x hx) (hpiece y hy) hne
              ((hlarge x hx).2.trans (hlarge y hy).2.symm)
      choose g hg using hg
      apply PB.colOn_split (fun x i => g i x)
      intro val
      apply h' n w G hfree hw
      rintro x ⟨hxB, hxv⟩
      have h := PB.cov_biUnion (G := G) (r := r) (Finset.univ : Finset (Fin b))
        (fun i => {y | y ∈ Y x i ∧ y ∈ B ∧ g i y = g i x}) _ (fun i _ => hg i x hxB)
      refine PB.cov_mono ?_ (by simp) h
      rintro y ⟨⟨hyB, hyv⟩, ha⟩
      obtain ⟨i, hi⟩ := hY3 x (hBX hxB) y (hBX hyB) ha
      exact ⟨i, Finset.mem_univ _, hi, hyB, congrFun (hyv.trans hxv.symm) i⟩)
    have hcard : Fintype.card ((Fin b → Fin (w + 1)) × (Fin b → Option (Fin (2 * b + 1)))) *
        (Fintype.card (Fin b → Fin t) * (C' * (w + 1) ^ k')) =
        (2 * b + 2) ^ b * t ^ b * C' * (w + 1) ^ (b + k') := by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_option]
      rw [pow_add]
      ring
    rw [hcard] at hfin
    exact hfin

end Prove2MeEdgeStableForest.Proof_polynomial_bound

open Prove2MeEdgeStableForest.Proof_polynomial_bound

theorem Prove2MeEdgeStableForest.polynomial_bound (m D : ℕ) (F : SimpleGraph (Fin m))
    (hF : F.IsAcyclic) :
    ∃ C k : ℕ, ∀ n w : ℕ, ∀ G : SimpleGraph (Fin n),
      ¬ rankAtLeast G (D+1) Set.univ → ¬ containsForest F G →
      G.CliqueFree (w+1) → G.Colorable (C * (w+1)^k) := by
  obtain ⟨t, p, g, ht, hp, hg, hinj, hadj⟩ := PB.forest_code_aux F hF _ Finset.univ rfl
  obtain ⟨C, k, h⟩ := PB.main t ht p hp (D + 1) 1
  refine ⟨C, k, fun n w G hr hfree hw => ?_⟩
  obtain ⟨c, hc⟩ := h n w G (by
    rintro ⟨f, hf⟩
    apply hfree
    refine ⟨⟨fun a => f (g a), ?_⟩, ?_⟩
    · intro a b hab
      dsimp only at hab
      apply hinj a (Finset.mem_univ _) b (Finset.mem_univ _)
      rcases lt_trichotomy (g a) (g b) with h1 | h1 | h1
      · exact absurd hab.symm (hf _ (hg b (Finset.mem_univ _)) _ h1).1
      · exact h1
      · exact absurd hab (hf _ (hg a (Finset.mem_univ _)) _ h1).1
    · intro a b
      change F.Adj a b ↔ G.Adj (f (g a)) (f (g b))
      rcases lt_trichotomy (g a) (g b) with h1 | h1 | h1
      · rw [hadj a (Finset.mem_univ _) b (Finset.mem_univ _) h1, G.adj_comm,
          (hf _ (hg b (Finset.mem_univ _)) _ h1).2]
      · have := hinj a (Finset.mem_univ _) b (Finset.mem_univ _) h1
        subst this
        simp
      · rw [F.adj_comm, hadj b (Finset.mem_univ _) a (Finset.mem_univ _) h1,
          (hf _ (hg a (Finset.mem_univ _)) _ h1).2]) hw Set.univ
    (fun x _ => PB.cov_one (fun h => hr (PB.rank_mono G _ (Set.subset_univ _) h)))
  exact ⟨SimpleGraph.Coloring.mk c (fun {a b} hab =>
    hc a (Set.mem_univ _) b (Set.mem_univ _) hab)⟩
