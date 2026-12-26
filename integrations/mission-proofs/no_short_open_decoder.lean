-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeSoukupInducedMatchingShortOrders.Proof_no_short_open_decoder.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeSoukupInducedMatchingShortOrders

open Prove2MeSoukupInducedMatchingShortOrders

open scoped BigOperators

namespace Prove2MeSoukupInducedMatchingShortOrders.Proof_no_short_open_decoder

theorem aux_pig {α β : Type*} [Countable β] {S : Set α} (hS : ¬ S.Countable) (f : α → β) :
    ∃ b, ¬ {x | x ∈ S ∧ f x = b}.Countable := by
  by_contra hcon
  push Not at hcon
  apply hS
  refine (Set.countable_iUnion hcon).mono ?_
  intro x hx
  exact Set.mem_iUnion.2 ⟨f x, hx, rfl⟩

theorem aux_two {α : Type*} {S : Set α} (hS : ¬ S.Countable) : ∀ x, ∃ y ∈ S, y ≠ x := by
  intro x
  by_contra hcon
  push Not at hcon
  exact hS ((Set.countable_singleton x).mono (fun y hy => hcon y hy))

theorem aux_no_clique {V : Type*} (H : SimpleGraph V) (c : V × V → ℕ)
    (hc : ∀ x x' y y', H.Adj x x' → y ≠ y' → ¬ H.Adj y y' → c (x, y) ≠ c (x', y'))
    (hn : ¬ NatColor (Compl H)) {K : Set V} (hK : ¬ K.Countable) :
    ∃ x ∈ K, ∃ y ∈ K, x ≠ y ∧ ¬ H.Adj x y := by
  by_contra hcon
  push Not at hcon
  apply hn
  choose m hm using fun v => aux_pig hK (fun k => c (k, v))
  refine ⟨m, ?_⟩
  rintro u v ⟨huv, hadj⟩ heq
  obtain ⟨k, hk, -⟩ := aux_two (hm u) u
  obtain ⟨k', hk', hne⟩ := aux_two (hm v) k
  exact hc k k' u v (hcon k hk.1 k' hk'.1 hne.symm) huv hadj (by rw [hk.2, hk'.2, heq])

theorem aux_no_indep {V : Type*} (H : SimpleGraph V) (c : V × V → ℕ)
    (hc : ∀ x x' y y', H.Adj x x' → y ≠ y' → ¬ H.Adj y y' → c (x, y) ≠ c (x', y'))
    (hn : ¬ NatColor H) {K : Set V} (hK : ¬ K.Countable) :
    ∃ x ∈ K, ∃ y ∈ K, H.Adj x y := by
  by_contra hcon
  push Not at hcon
  apply hn
  choose m hm using fun v => aux_pig hK (fun k => c (v, k))
  refine ⟨m, ?_⟩
  intro u v huv heq
  obtain ⟨k, hk, -⟩ := aux_two (hm u) u
  obtain ⟨k', hk', hne⟩ := aux_two (hm v) k
  exact hc u v k k' huv hne.symm (hcon k hk.1 k' hk'.1) (by rw [hk.2, hk'.2, heq])

theorem aux_Iic {q : Ordinal} (hq : q < Ordinal.omega 1) : (Set.Iic q).Countable := by
  have h1 : (Set.Iio q).Countable := by
    rw [Cardinal.countable_iff_lt_aleph_one, Cardinal.mk_Iio_ordinal]
    rw [← Cardinal.ord_aleph, Cardinal.lt_ord] at hq
    simpa using Cardinal.lift_lt.2 hq
  refine (h1.insert q).mono ?_
  intro x hx
  rcases lt_or_eq_of_le (Set.mem_Iic.1 hx) with h | h
  · exact Or.inr h
  · exact Or.inl h

theorem aux_label.{w} (o : Ordinal.{w}) (ho : o < (Ordinal.omega 1) ^ (2 : ℕ)) :
    ∃ q : o.ToType → ℕ,
      (∀ x y x' y', q x = q x' → q y = q y' → q x ≠ q y → (x < y ↔ x' < y')) ∧
      ∀ y, {x | q x = q y ∧ x ≤ y}.Countable := by
  have hw : (Ordinal.omega 1) ≠ 0 := (Ordinal.omega_pos 1).ne'
  let t : o.ToType → Ordinal.{w} := fun x => Ordinal.typein (α := o.ToType) (· < ·) x
  have ht : ∀ x y, t x < t y ↔ x < y := fun x y => Ordinal.typein_lt_typein (α := o.ToType) (· < ·)
  have ht' : ∀ x y, t x ≤ t y ↔ x ≤ y := fun x y => by
    rw [← not_lt, ht, not_lt]
  have hinj : Function.Injective t := Ordinal.typein_injective (α := o.ToType) (· < ·)
  have hto : ∀ x, t x < o := fun x => Ordinal.typein_lt_self x
  have hmono : ∀ a b : Ordinal, a ≤ b → a / Ordinal.omega 1 ≤ b / Ordinal.omega 1 :=
    fun a b h => Ordinal.div_le_left h _
  have hoq : o / Ordinal.omega 1 < Ordinal.omega 1 := by
    rw [pow_two] at ho
    exact (Ordinal.lt_mul_iff_div_lt hw).1 ho
  have hC := aux_Iic hoq
  have := hC.to_subtype
  obtain ⟨f, hf⟩ := exists_injective_nat (Set.Iic (o / Ordinal.omega 1))
  let q : o.ToType → ℕ := fun x => f ⟨t x / Ordinal.omega 1, hmono _ _ (hto x).le⟩
  have hq : ∀ x y, q x = q y ↔ t x / Ordinal.omega 1 = t y / Ordinal.omega 1 := by
    intro x y
    constructor
    · intro h
      exact congrArg Subtype.val (hf h)
    · intro h
      exact congrArg f (Subtype.ext h)
  have hlt : ∀ x y, q x ≠ q y → (x < y ↔ t x / Ordinal.omega 1 < t y / Ordinal.omega 1) := by
    intro x y hne
    rw [Ne, hq] at hne
    constructor
    · intro h
      exact lt_of_le_of_ne (hmono _ _ ((ht' x y).2 h.le)) hne
    · intro h
      by_contra h'
      exact absurd (hmono _ _ ((ht' y x).2 (not_lt.1 h'))) (not_le.2 h)
  refine ⟨q, ?_, ?_⟩
  · intro x y x' y' hx hy hne
    rw [hlt x y hne, hlt x' y' (by rw [← hx, ← hy]; exact hne), (hq _ _).1 hx, (hq _ _).1 hy]
  · intro y
    refine Set.MapsTo.countable_of_injOn (f := fun x => t x % Ordinal.omega 1)
      (t := Set.Iic (t y % Ordinal.omega 1)) ?_ ?_ (aux_Iic (Ordinal.mod_lt _ hw))
    · rintro x ⟨hx, hxy⟩
      have h1 := (ht' x y).2 hxy
      rw [← Ordinal.div_add_mod (t x) (Ordinal.omega 1),
        ← Ordinal.div_add_mod (t y) (Ordinal.omega 1), (hq _ _).1 hx] at h1
      exact (add_le_add_iff_left _).1 h1
    · rintro x ⟨hx, -⟩ x' ⟨hx', -⟩ h
      apply hinj
      have h' : t x % Ordinal.omega 1 = t x' % Ordinal.omega 1 := h
      rw [← Ordinal.div_add_mod (t x) (Ordinal.omega 1),
        ← Ordinal.div_add_mod (t x') (Ordinal.omega 1), h', (hq _ _).1 hx, (hq _ _).1 hx']

theorem aux_thin {Y : Type*} [Uncountable Y] (P : Y → Set Y) (hP : ∀ y, (P y).Countable) :
    ∃ g : (Cardinal.aleph 1 : Cardinal.{0}).ord.ToType → Y,
      ∀ a b, a < b → g b ∉ P (g a) ∧ g b ≠ g a := by
  have key : ∀ (b : (Cardinal.aleph 1 : Cardinal.{0}).ord.ToType)
      (F : ∀ a, a < b → Y), ∃ y, ∀ a (h : a < b), y ∉ P (F a h) ∧ y ≠ F a h := by
    intro b F
    have hb : (Set.Iio b).Countable := by
      rw [Cardinal.countable_iff_lt_aleph_one]
      exact Cardinal.mk_Iio_toType_ord_lt b
    have := hb.to_subtype
    have hU : (⋃ a : Set.Iio b, insert (F a.1 a.2) (P (F a.1 a.2))).Countable :=
      Set.countable_iUnion fun a => (hP _).insert _
    obtain ⟨y, hy⟩ : ∃ y, y ∉ (⋃ a : Set.Iio b, insert (F a.1 a.2) (P (F a.1 a.2))) := by
      by_contra hcon
      push Not at hcon
      exact Set.not_countable_univ (hU.mono fun y _ => hcon y)
    refine ⟨y, fun a h => ⟨fun h' => hy ?_, fun h' => hy ?_⟩⟩
    · exact Set.mem_iUnion.2 ⟨⟨a, h⟩, Or.inr h'⟩
    · exact Set.mem_iUnion.2 ⟨⟨a, h⟩, Or.inl h'⟩
  choose G hG using key
  let g := (wellFounded_lt (α := (Cardinal.aleph 1 : Cardinal.{0}).ord.ToType)).fix G
  refine ⟨g, fun a b hab => ?_⟩
  have h := hG b (fun a _ => g a) a hab
  have he : g b = G b (fun a _ => g a) := WellFounded.fix_eq _ _ _
  rw [he]
  exact h

theorem aux_open {U : Set (ℕ → Bool)} (hU : IsOpen U) {x : ℕ → Bool} (hx : x ∈ U) :
    ∃ n : ℕ, ∀ y : ℕ → Bool, (∀ i < n, y i = x i) → y ∈ U := by
  obtain ⟨I, u, h1, h2⟩ := isOpen_pi_iff.1 hU x hx
  refine ⟨I.sup id + 1, fun y hy => h2 ?_⟩
  intro i hi
  rw [hy i (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))]
  exact (h1 i hi).2

theorem aux_main {V : Type*} (H : SimpleGraph V) (c : V × V → ℕ)
    (hc : ∀ x x' y y', H.Adj x x' → y ≠ y' → ¬ H.Adj y y' → c (x, y) ≠ c (x', y'))
    (hn : ¬ NatColor H) (hn' : ¬ NatColor (Compl H)) (Y : Set V) (hY : ¬ Y.Countable) :
    ¬ ShortOpen (H.induce Y) := by
  rintro ⟨o, ho, e, U, hU, hadj⟩
  have : Uncountable Y := by
    rw [← not_countable_iff]
    exact fun h => hY (Set.countable_coe_iff.1 h)
  choose q hq1 hq2 using fun i => aux_label (o i) (ho i)
  obtain ⟨g, hg⟩ := aux_thin (fun y : Y => ⋃ i, {x : Y | q i (e i x) = q i (e i y) ∧ e i x ≤ e i y})
    (fun y => Set.countable_iUnion fun i => (hq2 i (e i y)).preimage (e i).injective)
  have hsame : ∀ i a b, a < b → q i (e i (g a)) = q i (e i (g b)) → e i (g a) < e i (g b) := by
    intro i a b hab h
    by_contra h'
    exact (hg a b hab).1 (Set.mem_iUnion.2 ⟨i, h.symm, not_lt.1 h'⟩)
  have hsign : ∀ i a b a' b', a < b → a' < b' → q i (e i (g a)) = q i (e i (g a')) →
      q i (e i (g b)) = q i (e i (g b')) → (e i (g a) < e i (g b) ↔ e i (g a') < e i (g b')) := by
    intro i a b a' b' h h' ha hb
    by_cases heq : q i (e i (g a)) = q i (e i (g b))
    · exact iff_of_true (hsame i a b h heq) (hsame i a' b' h' (by rw [← ha, ← hb, heq]))
    · exact hq1 i _ _ _ _ ha hb heq
  have hgi : Function.Injective g := by
    intro a b h
    by_contra hne
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact (hg _ _ h').2 h.symm
    · exact (hg _ _ h').2 h
  let v := fun a => (g a : V)
  have hvi : Function.Injective v := fun a b h => hgi (Subtype.ext h)
  have hun : ¬ (Set.univ : Set (Cardinal.aleph 1 : Cardinal.{0}).ord.ToType).Countable := by
    rw [Cardinal.countable_iff_lt_aleph_one]
    simp
  -- colour of an edge
  have hcol : ∀ a b, a < b → H.Adj (v a) (v b) → ∃ n : ℕ, ∀ a' b', a' < b' →
      (∀ i < n, q i (e i (g a)) = q i (e i (g a'))) →
      (∀ i < n, q i (e i (g b)) = q i (e i (g b'))) → H.Adj (v a') (v b') := by
    intro a b hab h
    obtain ⟨n, hn⟩ := aux_open hU ((hadj (g a) (g b) (hgi.ne hab.ne)).1 h)
    refine ⟨n, fun a' b' hab' h1 h2 => ?_⟩
    refine (hadj (g a') (g b') (hgi.ne hab'.ne)).2 (hn _ fun i hi => ?_)
    exact decide_eq_decide.2 (hsign i a b a' b' hab hab' (h1 i hi) (h2 i hi)).symm
  -- fibres
  choose m hm using fun j => aux_pig hun (fun x => c (v x, v j))
  have hedge : ∀ j, ∃ a b, a < b ∧ H.Adj (v a) (v b) ∧ c (v a, v j) = m j ∧ c (v b, v j) = m j := by
    intro j
    have h1 : ¬ (v '' {x | x ∈ Set.univ ∧ c (v x, v j) = m j}).Countable := fun h =>
      hm j (Set.countable_of_injective_of_countable_image hvi.injOn h)
    obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab⟩ := aux_no_indep H c hc hn h1
    have hne : a ≠ b := fun h => hab.ne (by rw [h])
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨a, b, h, hab, ha.2, hb.2⟩
    · exact ⟨b, a, h, hab.symm, hb.2, ha.2⟩
  choose a b hab hE hma hmb using hedge
  choose n hN using fun j => hcol (a j) (b j) (hab j) (hE j)
  let F : _ → ℕ × (Σ n : ℕ, (Fin n → ℕ) × (Fin n → ℕ)) := fun j =>
    (m j, ⟨n j, fun i => q i (e i (g (a j))), fun i => q i (e i (g (b j)))⟩)
  obtain ⟨k, hk⟩ := aux_pig hun F
  have h1 : ¬ (v '' {x | x ∈ Set.univ ∧ F x = k}).Countable := fun h =>
      hk (Set.countable_of_injective_of_countable_image hvi.injOn h)
  obtain ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, hne, hnon⟩ := aux_no_clique H c hc hn' h1
  have hF : F i = F j := hi.2.trans hj.2.symm
  have hmij : m i = m j := congrArg Prod.fst hF
  have hlab : ∀ l < n i, q l (e l (g (a i))) = q l (e l (g (a j))) ∧
      q l (e l (g (b i))) = q l (e l (g (b j))) := by
    have h2 := congrArg Prod.snd hF
    have h3 : ∀ (s t : Σ n : ℕ, (Fin n → ℕ) × (Fin n → ℕ)), s = t → ∀ l (h : l < s.1)
        (h' : l < t.1), s.2.1 ⟨l, h⟩ = t.2.1 ⟨l, h'⟩ ∧ s.2.2 ⟨l, h⟩ = t.2.2 ⟨l, h'⟩ := by
      rintro s t rfl l h h'
      exact ⟨rfl, rfl⟩
    have h4 : n i = n j := congrArg Sigma.fst h2
    intro l hl
    exact h3 _ _ h2 l hl (lt_of_lt_of_eq hl h4)
  rcases lt_or_ge (a i) (b j) with h | h
  · have hA := hN i (a i) (b j) h (fun _ _ => rfl) (fun l hl => (hlab l hl).2)
    exact hc _ _ _ _ hA hne hnon (by rw [hma, hmb, hmij])
  · have h' : a j < b i := (hab j).trans_le (h.trans (hab i).le)
    have hA := hN i (a j) (b i) h' (fun l hl => (hlab l hl).1) (fun _ _ => rfl)
    exact hc _ _ _ _ hA.symm hne hnon (by rw [hma, hmb, hmij])

end Prove2MeSoukupInducedMatchingShortOrders.Proof_no_short_open_decoder

open Prove2MeSoukupInducedMatchingShortOrders.Proof_no_short_open_decoder

theorem Prove2MeSoukupInducedMatchingShortOrders.no_short_open_decoder {V : Type*} (G : SimpleGraph V) (hV : Cardinal.mk V=Cardinal.aleph 1)
    (h : Witness G) (b : Bool) (Y : Set V) (hY : Cardinal.aleph0 < Cardinal.mk Y) :
    ¬ ShortOpen ((factor G b).induce Y) := by
  have hY' : ¬ Y.Countable := by
    rw [← Cardinal.le_aleph0_iff_set_countable]
    exact not_le.2 hY
  obtain ⟨h1, h2, c, hc⟩ := h
  have hCC : Compl (Compl G) = G := by
    ext x y
    constructor
    · rintro ⟨hne, h⟩
      by_contra h'
      exact h ⟨hne, h'⟩
    · intro h
      exact ⟨h.ne, fun h' => h'.2 h⟩
  cases b with
  | false =>
    refine aux_main G c ?_ h1 h2 Y hY'
    intro x x' y y' hx hy hn
    exact hc (x, y) (x', y') ⟨fun h => hy (congrArg Prod.snd h), hx, hy, hn⟩
  | true =>
    refine aux_main (Compl G) (fun p => c (p.2, p.1)) ?_ h2 (by rw [hCC]; exact h1) Y hY'
    intro x x' y y' hx hy hn
    have hG : G.Adj y y' := by
      by_contra h'
      exact hn ⟨hy, h'⟩
    exact hc (y, x) (y', x') ⟨fun h => hy (congrArg Prod.fst h), hG, hx⟩
