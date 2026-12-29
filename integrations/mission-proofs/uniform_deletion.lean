-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeErdosVertexCriticalOrientations.Proof_uniform_deletion.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeErdosVertexCriticalOrientations

open Prove2MeErdosVertexCriticalOrientations

namespace Prove2MeErdosVertexCriticalOrientations.Proof_uniform_deletion

def Acy {V : Type*} (R : V → V → Prop) : Prop := ∀ v, ¬ Relation.TransGen R v v

theorem Acy.mono {V : Type*} {R R' : V → V → Prop} (h : ∀ x y, R x y → R' x y) (H : Acy R') : Acy R :=
  fun v hv => H v (Relation.TransGen.mono h _ _ hv)

theorem acy_of_sets {V : Type*} {R : V → V → Prop}
    (h : ∀ S : Set V, S.Nonempty → (∀ w ∈ S, (∃ u ∈ S, R w u) ∧ (∃ u ∈ S, R u w)) → False) : Acy R := by
  intro v hv
  refine h {w | Relation.TransGen R v w ∧ Relation.TransGen R w v} ⟨v, hv, hv⟩ ?_
  rintro w ⟨h1, h2⟩
  constructor
  · rcases Relation.TransGen.head'_iff.1 h2 with ⟨u, hu, hu2⟩
    refine ⟨u, ⟨h1.tail hu, ?_⟩, hu⟩
    rcases Relation.reflTransGen_iff_eq_or_transGen.1 hu2 with h | h
    · rw [← h]; exact hv
    · exact h
  · rcases Relation.TransGen.tail'_iff.1 h1 with ⟨u, hu, hu2⟩
    refine ⟨u, ⟨?_, Relation.TransGen.head hu2 h2⟩, hu2⟩
    rcases Relation.reflTransGen_iff_eq_or_transGen.1 hu with h | h
    · rw [h]; exact hv
    · exact h

theorem acy_no_set {V : Type*} [Finite V] {R : V → V → Prop} (H : Acy R)
    (S : Set V) (hS : S.Nonempty) (h : ∀ w ∈ S, ∃ u ∈ S, R w u) : False := by
  let T : V → V → Prop := fun x y => Relation.TransGen R y x
  have : IsTrans V T := ⟨fun a b c h1 h2 => Relation.TransGen.trans h2 h1⟩
  have : Std.Irrefl T := ⟨fun a ha => H a ha⟩
  have wf : WellFounded T := Finite.wellFounded_of_trans_of_irrefl T
  obtain ⟨m, hm, hm2⟩ := wf.has_min S hS
  obtain ⟨u, hu, hr⟩ := h m hm
  exact hm2 u hu (Relation.TransGen.single hr)

theorem cyc_through {V : Type*} {R : V → V → Prop} (s : V)
    (H : Acy (fun x y => R x y ∧ x ≠ s ∧ y ≠ s)) (w : V) (hw : Relation.TransGen R w w) :
    Relation.TransGen R s s := by
  have key : ∀ y, Relation.TransGen R w y → (Relation.ReflTransGen R w s ∧ Relation.ReflTransGen R s y) ∨
      Relation.TransGen (fun x y => R x y ∧ x ≠ s ∧ y ≠ s) w y := by
    intro y hy
    induction hy with
    | @single y h =>
      by_cases h1 : w = s
      · subst h1; exact Or.inl ⟨.refl, .single h⟩
      by_cases h2 : y = s
      · subst h2; exact Or.inl ⟨.single h, .refl⟩
      exact Or.inr (.single ⟨h, h1, h2⟩)
    | @tail y z h1 h ih =>
      rcases ih with ⟨h3, h4⟩ | h3
      · exact Or.inl ⟨h3, h4.tail h⟩
      by_cases h4 : y = s
      · subst h4; exact Or.inl ⟨h1.to_reflTransGen, .single h⟩
      by_cases h2 : z = s
      · subst h2; exact Or.inl ⟨h1.to_reflTransGen.tail h, .refl⟩
      exact Or.inr (.tail h3 ⟨h, h4, h2⟩)
  rcases key w hw with ⟨h1, h2⟩ | h
  · exact Relation.TransGen.trans_left (Relation.TransGen.trans_right h2 hw) h1
  · exact absurd h (H w)

theorem loop_split {V : Type*} {R : V → V → Prop} (s : V) (irr : ¬ R s s)
    (h0 : Relation.TransGen R s s) :
    ∃ a b, R s a ∧ a ≠ s ∧ Relation.ReflTransGen (fun x y => R x y ∧ x ≠ s ∧ y ≠ s) a b ∧ R b s := by
  have key : ∀ y, Relation.TransGen R s y → (∃ a b, R s a ∧ a ≠ s ∧
      Relation.ReflTransGen (fun x y => R x y ∧ x ≠ s ∧ y ≠ s) a b ∧ R b s) ∨
      (y ≠ s ∧ ∃ a, R s a ∧ a ≠ s ∧ Relation.ReflTransGen (fun x y => R x y ∧ x ≠ s ∧ y ≠ s) a y) := by
    intro y hy
    induction hy with
    | @single y h =>
      have : y ≠ s := by rintro rfl; exact irr h
      exact Or.inr ⟨this, y, h, this, .refl⟩
    | @tail y z h1 h ih =>
      rcases ih with h3 | ⟨h3, a, h4, h5, h6⟩
      · exact Or.inl h3
      by_cases h2 : z = s
      · exact Or.inl ⟨a, y, h4, h5, h6, h2 ▸ h⟩
      exact Or.inr ⟨h2, a, h4, h5, h6.tail ⟨h, h3, h2⟩⟩
  rcases key s h0 with h | h
  · exact h
  · exact absurd rfl h.1

def WW {V : Type*} (E : V → V → Prop) (c : V → Bool) (t : V) : V → V → Prop :=
  fun x y => (E x y ∧ c x = c y) ∧ x ≠ t ∧ y ≠ t

theorem brooks {V : Type*} [Fintype V] [DecidableEq V] (E : V → V → Prop) [DecidableRel E]
    (anti : ∀ x y, E x y → ¬ E y x)
    (deg : ∀ x, (Finset.univ.filter (fun y => E x y)).card + (Finset.univ.filter (fun y => E y x)).card ≤ 4)
    (bad : ∀ c : V → Bool, ¬ Acy (fun x y => E x y ∧ c x = c y))
    (v₀ : V) (c₀ : V → Bool) (h₀ : Acy (WW E c₀ v₀)) : False := by
  have irr : ∀ x, ¬ E x x := fun x h => anti x x h h
  have upd : ∀ v c a, Acy (WW E c v) → Acy (WW E (Function.update c v a) v) := by
    intro v c a h
    refine h.mono ?_
    rintro x y ⟨⟨h1, h2⟩, h3, h4⟩
    rw [Function.update_of_ne h3, Function.update_of_ne h4] at h2
    exact ⟨⟨h1, h2⟩, h3, h4⟩
  have key : ∀ v c a, Acy (WW E c v) → (∃ y, E v y ∧ c y = a) ∧ (∃ y, E y v ∧ c y = a) := by
    intro v c a h
    by_contra hcon
    apply bad (Function.update c v a)
    apply acy_of_sets
    intro S hS hcl
    by_cases hv : v ∈ S
    · apply hcon
      obtain ⟨⟨u, hu, h1, h2⟩, ⟨w, hw, h3, h4⟩⟩ := hcl v hv
      have hu' : u ≠ v := by rintro rfl; exact irr _ h1
      have hw' : w ≠ v := by rintro rfl; exact irr _ h3
      rw [Function.update_self, Function.update_of_ne hu'] at h2
      rw [Function.update_self, Function.update_of_ne hw'] at h4
      exact ⟨⟨u, h1, h2.symm⟩, ⟨w, h3, h4⟩⟩
    · refine acy_no_set (upd v c a h) S hS ?_
      intro w hw
      obtain ⟨⟨u, hu, h1⟩, -⟩ := hcl w hw
      exact ⟨u, hu, h1, fun h => hv (h ▸ hw), fun h => hv (h ▸ hu)⟩
  have two : ∀ (s : Finset V) (c : V → Bool), (∃ y ∈ s, c y = true) → (∃ y ∈ s, c y = false) → 2 ≤ s.card := by
    rintro s c ⟨y, hy, h1⟩ ⟨z, hz, h2⟩
    have : y ≠ z := by rintro rfl; simp [h1] at h2
    exact Finset.one_lt_card.2 ⟨y, hy, z, hz, this⟩
  have three : ∀ (s : Finset V) (c : V → Bool) y1 y2, (∃ y ∈ s, c y = true) → (∃ y ∈ s, c y = false) →
      y1 ∈ s → y2 ∈ s → c y1 = c y2 → y1 ≠ y2 → 3 ≤ s.card := by
    rintro s c y1 y2 ⟨y, hy, h1⟩ ⟨z, hz, h2⟩ hy1 hy2 he hne
    apply Finset.two_lt_card.2
    cases h : c y1
    · refine ⟨y1, hy1, y2, hy2, y, hy, hne, ?_, ?_⟩ <;> rintro rfl <;> simp_all
    · refine ⟨y1, hy1, y2, hy2, z, hz, hne, ?_, ?_⟩ <;> rintro rfl <;> simp_all
  have uout : ∀ v c y1 y2, Acy (WW E c v) → E v y1 → E v y2 → c y1 = c y2 → y1 = y2 := by
    intro v c y1 y2 h h1 h2 he
    by_contra hne
    obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩ := key v c true h
    obtain ⟨⟨a3, b3⟩, ⟨a4, b4⟩⟩ := key v c false h
    have := deg v
    have t1 := three (Finset.univ.filter (fun y => E v y)) c y1 y2 ⟨a1, by simp [b1.1], b1.2⟩ ⟨a3, by simp [b3.1], b3.2⟩
      (by simp [h1]) (by simp [h2]) he hne
    have t2 := two (Finset.univ.filter (fun y => E y v)) c ⟨a2, by simp [b2.1], b2.2⟩ ⟨a4, by simp [b4.1], b4.2⟩
    omega
  have uin : ∀ v c y1 y2, Acy (WW E c v) → E y1 v → E y2 v → c y1 = c y2 → y1 = y2 := by
    intro v c y1 y2 h h1 h2 he
    by_contra hne
    obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩ := key v c true h
    obtain ⟨⟨a3, b3⟩, ⟨a4, b4⟩⟩ := key v c false h
    have := deg v
    have t1 := three (Finset.univ.filter (fun y => E y v)) c y1 y2 ⟨a2, by simp [b2.1], b2.2⟩ ⟨a4, by simp [b4.1], b4.2⟩
      (by simp [h1]) (by simp [h2]) he hne
    have t2 := two (Finset.univ.filter (fun y => E v y)) c ⟨a1, by simp [b1.1], b1.2⟩ ⟨a3, by simp [b3.1], b3.2⟩
    omega
  have mvo : ∀ v c s, Acy (WW E c v) → E v s → c v = c s → Acy (WW E c s) := by
    intro v c s h h1 h2
    apply acy_of_sets
    intro S hS hcl
    by_cases hv : v ∈ S
    · obtain ⟨⟨u, hu, ⟨h3, h4⟩, h5, h6⟩, -⟩ := hcl v hv
      exact h6 (uout v c u s h h3 h1 (by rw [← h4, h2]))
    · refine acy_no_set h S hS ?_
      intro w hw
      obtain ⟨⟨u, hu, h1, h2⟩, -⟩ := hcl w hw
      exact ⟨u, hu, h1, fun h => hv (h ▸ hw), fun h => hv (h ▸ hu)⟩
  have mvi : ∀ v c s, Acy (WW E c v) → E s v → c v = c s → Acy (WW E c s) := by
    intro v c s h h1 h2
    apply acy_of_sets
    intro S hS hcl
    by_cases hv : v ∈ S
    · obtain ⟨-, ⟨u, hu, ⟨h3, h4⟩, h5, h6⟩⟩ := hcl v hv
      exact h5 (uin v c u s h h3 h1 (by rw [h4, h2]))
    · refine acy_no_set h S hS ?_
      intro w hw
      obtain ⟨⟨u, hu, h1, h2⟩, -⟩ := hcl w hw
      exact ⟨u, hu, h1, fun h => hv (h ▸ hw), fun h => hv (h ▸ hu)⟩
  -- K'
  have K : ∀ v c s u w, Acy (WW E c v) → E v s → E u s → u ≠ v → c u ≠ c s → E w u →
      Relation.ReflTransGen (WW E c v) s w → False := by
    intro v c s u w h hvs hus huv hcu hwu hwalk
    have hsv : s ≠ v := by rintro rfl; exact irr _ hvs
    set c1 := Function.update c v (c s) with hc1
    have e1 : ∀ x, x ≠ v → c1 x = c x := fun x hx => Function.update_of_ne hx _ _
    have e2 : c1 v = c s := Function.update_self _ _ _
    have V1 : Acy (WW E c1 v) := upd _ _ _ h
    have Vs : Acy (WW E c1 s) := mvo v c1 s V1 hvs (by rw [e2, e1 s hsv])
    have trav : ∀ w, Relation.ReflTransGen (WW E c v) s w → Acy (WW E c1 w) ∧ c1 w = c s := by
      intro w hw
      induction hw with
      | refl => exact ⟨Vs, e1 s hsv⟩
      | @tail b d _ hbc ih =>
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hbc
        have : c1 b = c1 d := by rw [e1 b h3, e1 d h4, h2]
        exact ⟨mvo b c1 d ih.1 h1 this, this ▸ ih.2⟩
    obtain ⟨Vw, hw⟩ := trav w hwalk
    have hu1 : c1 u = c u := e1 u huv
    -- at s
    have no_out : ∀ x, E u x → c1 x = c u → False := by
      intro x hx hxc
      have V2 := upd s c1 (c u) Vs
      have hus' : u ≠ s := by rintro rfl; exact irr _ hus
      have V3 := mvi s _ u V2 hus (by rw [Function.update_self, Function.update_of_ne hus', hu1])
      have hxs : x ≠ s := by
        rintro rfl; rw [e1 _ hsv] at hxc; exact hcu hxc.symm
      exact hxs (uout u _ x s V3 hx hus (by rw [Function.update_self, Function.update_of_ne hxs, hxc]))
    have huw : u ≠ w := by rintro rfl; exact irr _ hwu
    have V2 := upd w c1 (c u) Vw
    have V3 := mvo w _ u V2 hwu (by rw [Function.update_self, Function.update_of_ne huw, hu1])
    obtain ⟨⟨y, hy, hyc⟩, -⟩ := key u _ (c u) V3
    by_cases hyw : y = w
    · subst hyw; exact anti _ _ hy hwu
    · rw [Function.update_of_ne hyw] at hyc
      exact no_out y hy hyc
  have main : ∀ j : ℕ, ∃ (v : ℕ → V) (c : V → Bool), Acy (WW E c (v j)) ∧
      (∀ i i', i < i' → i' ≤ j → v i ≠ v i') ∧
      ∀ i < j, c (v i) = Nat.bodd i ∧ E (v i) (v (i+1)) ∧
        ∃ s, E (v (i+1)) s ∧ Relation.ReflTransGen (WW E c (v j)) s (v i) ∧ c s = Nat.bodd i ∧ s ≠ v j := by
    intro j
    induction j with
    | zero => exact ⟨fun _ => v₀, c₀, h₀, by intro i i' h h'; omega, by intro i h; omega⟩
    | succ j ih =>
      obtain ⟨v, c, h, hinj, hI⟩ := ih
      set t := v j with ht
      obtain ⟨⟨s, hts, hcs⟩, -⟩ := key t c (Nat.bodd j) h
      have hst : s ≠ t := by rintro h; rw [h] at hts; exact irr _ hts
      set c' := Function.update c t (Nat.bodd j) with hc'
      have e1 : ∀ x, x ≠ t → c' x = c x := fun x hx => Function.update_of_ne hx _ _
      have e2 : c' t = Nat.bodd j := Function.update_self _ _ _
      have V' : Acy (WW E c' s) := mvo t c' s (upd _ _ _ h) hts (by rw [e2, e1 s hst, hcs])
      have noIn : ∀ x, E x s → c x = Nat.bodd j → x ≠ t → False := by
        intro x hx hxc hxt
        exact hxt (uin s c' x t V' hx hts (by rw [e1 x hxt, hxc, e2]))
      have hvs : ∀ i < j, v i ≠ s := by
        intro i hi he
        obtain ⟨h1, h2, si, h3, h4, h5, h6⟩ := hI i hi
        rcases Relation.ReflTransGen.cases_tail h4 with h7 | ⟨b, -, ⟨h8, h9⟩, h10, h11⟩
        · rw [← h7] at h3; exact anti _ _ h2 h3
        · rw [he] at h8 h9
          exact noIn b h8 (h9.trans hcs) h10
      have hv' : ∀ i ≤ j, Function.update v (j+1) s i = v i := fun i hi => Function.update_of_ne (by omega) _ _
      have hv'' : Function.update v (j+1) s (j+1) = s := Function.update_self _ _ _
      refine ⟨Function.update v (j+1) s, c', by rw [hv'']; exact V', ?_, ?_⟩
      · intro i i' h1 h2
        rcases Nat.lt_or_ge i' (j+1) with h3 | h3
        · rw [hv' i (by omega), hv' i' (by omega)]; exact hinj i i' h1 (by omega)
        · obtain rfl : i' = j+1 := by omega
          rw [hv' i (by omega), hv'']
          rcases Nat.lt_or_ge i j with h4 | h4
          · exact hvs i h4
          · obtain rfl : i = j := by omega
            exact hst.symm
      · intro i hi
        rw [hv'']
        rcases Nat.lt_or_ge i j with h4 | h4
        · rw [hv' i (by omega), hv' (i+1) (by omega)]
          obtain ⟨h1, h2, si, h3, h5, h6, h7⟩ := hI i h4
          have hsis : si ≠ s := by
            intro he
            rw [he] at h3 h5 h6
            have hb : Nat.bodd i = Nat.bodd j := by rw [← h6, hcs]
            have hij : i + 1 ≠ j := by
              rintro rfl; simp [Nat.bodd_succ] at hb
            have hlt : i + 1 < j := by omega
            refine K t c s (v (i+1)) (v i) h hts h3 (hinj _ _ hlt le_rfl) ?_ h2 h5
            rw [(hI (i+1) hlt).1, h6]; simp [Nat.bodd_succ]
          refine ⟨by rw [e1 _ (hinj i j h4 le_rfl)]; exact h1, h2, si, h3, ?_, by rw [e1 _ h7, h6], hsis⟩
          have : ∀ y, Relation.ReflTransGen (WW E c t) si y → Relation.ReflTransGen (WW E c' s) si y ∧ y ≠ s := by
            intro y hy
            induction hy with
            | refl => exact ⟨.refl, hsis⟩
            | @tail b d _ hbc ih =>
              obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hbc
              have hd : d ≠ s := by
                rintro rfl
                exact noIn b h1 (h2.trans hcs) h3
              exact ⟨ih.1.tail ⟨⟨h1, by rw [e1 _ h3, e1 _ h4, h2]⟩, ih.2, hd⟩, hd⟩
          exact (this _ h5).1
        · obtain rfl : i = j := by omega
          rw [hv' i le_rfl, hv'']
          have hb := bad c'
          unfold Acy at hb
          push Not at hb
          obtain ⟨w, hw⟩ := hb
          have h8 := cyc_through s V' w hw
          obtain ⟨a, b, h9, h10, h11, h12⟩ := loop_split s (fun h => irr _ h.1) h8
          have hbt : b = t := uin s c' b t V' h12.1 hts (by rw [h12.2, e2, e1 s hst, hcs])
          rw [hbt] at h11
          exact ⟨e2, hts, a, h9.1, h11, by rw [← h9.2, e1 s hst, hcs], h10⟩
  obtain ⟨v, c, -, hinj, -⟩ := main (Fintype.card V)
  have : Function.Injective (fun i : Fin (Fintype.card V + 1) => v i) := by
    intro i i' he
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hinj i i' h (by omega) he
    · exact hinj i' i h (by omega) he.symm
  have := Fintype.card_le_of_injective _ this
  simp at this

def DC {V : Type*} (D : V → V → Prop) (W : Set V) (q : ℕ) : Prop :=
  ∃ c : V → ℕ, (∀ x ∈ W, c x < q) ∧ Acy (fun x y => D x y ∧ c x = c y ∧ x ∈ W ∧ y ∈ W)

theorem DC.mono {V : Type*} {D : V → V → Prop} {W W' : Set V} {q q' : ℕ} (hW : W ⊆ W') (hq : q' ≤ q)
    (h : DC D W' q') : DC D W q := by
  obtain ⟨c, h1, h2⟩ := h
  exact ⟨c, fun x hx => (h1 x (hW hx)).trans_le hq, h2.mono fun x y h => ⟨h.1, h.2.1, hW h.2.2.1, hW h.2.2.2⟩⟩

theorem DC.union {V : Type*} [Finite V] {D : V → V → Prop} {W W1 W2 : Set V} {q1 q2 : ℕ}
    (h1 : DC D W1 q1) (h2 : DC D W2 q2) (hW : ∀ x ∈ W, x ∈ W1 ∨ x ∈ W2) : DC D W (q1 + q2) := by
  classical
  obtain ⟨c1, h1, h3⟩ := h1
  obtain ⟨c2, h2, h4⟩ := h2
  refine ⟨fun x => if x ∈ W1 then c1 x else q1 + c2 x, ?_, ?_⟩
  · intro x hx
    by_cases h : x ∈ W1
    · simp only [h, if_true]; have := h1 x h; omega
    · simp only [h, if_false]; have := h2 x ((hW x hx).resolve_left h); omega
  · apply acy_of_sets
    intro S hS hcl
    by_cases hne : (S ∩ W1).Nonempty
    · refine acy_no_set h3 _ hne ?_
      rintro w ⟨hw, hw1⟩
      obtain ⟨⟨u, hu, h5, h6, h7, h8⟩, -⟩ := hcl w hw
      by_cases hu1 : u ∈ W1
      · simp only [hw1, hu1, if_true] at h6
        exact ⟨u, ⟨hu, hu1⟩, h5, h6, hw1, hu1⟩
      · simp only [hw1, hu1, if_true, if_false] at h6
        have := h1 w hw1; omega
    · have hn : ∀ w ∈ S, w ∉ W1 := fun w hw h => hne ⟨w, hw, h⟩
      refine acy_no_set h4 _ hS ?_
      intro w hw
      obtain ⟨⟨u, hu, h5, h6, h7, h8⟩, -⟩ := hcl w hw
      simp only [hn w hw, hn u hu, if_false] at h6
      exact ⟨u, hu, h5, by omega, (hW _ h7).resolve_left (hn w hw), (hW _ h8).resolve_left (hn u hu)⟩

open Classical in
theorem two_col {V : Type*} [Fintype V] (D : V → V → Prop) (anti : ∀ x y, D x y → ¬ D y x) (U : Finset V)
    (deg : ∀ x ∈ U, (Finset.univ.filter (fun y => D x y ∧ y ∈ U)).card +
      (Finset.univ.filter (fun y => D y x ∧ y ∈ U)).card ≤ 4) :
    ∃ c : V → Bool, Acy (fun x y => (D x y ∧ x ∈ U ∧ y ∈ U) ∧ c x = c y) := by
  have : ∀ W : Finset V, W ⊆ U → ∃ c : V → Bool, Acy (fun x y => (D x y ∧ x ∈ W ∧ y ∈ W) ∧ c x = c y) := by
    intro W
    induction W using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨fun _ => true, acy_of_sets ?_⟩
      rintro S ⟨w, hw⟩ hcl
      obtain ⟨⟨u, hu, h⟩, -⟩ := hcl w hw
      simp at h
    | @insert v W hv ih =>
      intro hWU
      obtain ⟨c, hc⟩ := ih (fun x hx => hWU (Finset.mem_insert_of_mem hx))
      by_contra hcon
      push Not at hcon
      refine brooks (fun x y => D x y ∧ x ∈ insert v W ∧ y ∈ insert v W) (fun x y h h' => anti x y h.1 h'.1)
        ?_ hcon v c ?_
      · intro x
        by_cases hx : x ∈ insert v W
        · refine le_trans (add_le_add (Finset.card_le_card ?_) (Finset.card_le_card ?_)) (deg x (hWU hx))
          · intro y hy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
            exact ⟨hy.1, hWU hy.2.2⟩
          · intro y hy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
            exact ⟨hy.1, hWU hy.2.1⟩
        · simp [hx]
      · refine hc.mono ?_
        rintro x y ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5, h6⟩
        exact ⟨⟨h1, Finset.mem_of_mem_insert_of_ne h2 h5, Finset.mem_of_mem_insert_of_ne h3 h6⟩, h4⟩
  exact this U (Finset.Subset.refl _)

open Classical in
theorem sum_split {V : Type*} [Fintype V] (F : V → V → ℕ) (x : V) (h : F x x = 0) :
    ∑ a, ∑ b, F a b = (∑ b, F x b + ∑ a, F a x) +
      ∑ a ∈ Finset.univ.erase x, ∑ b ∈ Finset.univ.erase x, F a b := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
  have h1 : ∑ a, F a x = ∑ a ∈ Finset.univ.erase x, F a x := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), h, zero_add]
  rw [h1, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]

open Classical in
theorem partition_low {V : Type*} [Fintype V] (E : V → V → Prop) (irr : ∀ x, ¬ E x x) (d p : ℕ) (hp : d < 5 * p)
    (deg : ∀ x, (Finset.univ.filter (fun y => E x y)).card + (Finset.univ.filter (fun y => E y x)).card ≤ d) :
    ∃ f : V → Fin p, ∀ x, (Finset.univ.filter (fun y => E x y ∧ f y = f x)).card +
      (Finset.univ.filter (fun y => E y x ∧ f y = f x)).card ≤ 4 := by
  have hp0 : 0 < p := by omega
  haveI : Nonempty (Fin p) := ⟨⟨0, hp0⟩⟩
  let Φ : (V → Fin p) → ℕ := fun f => ∑ a, ∑ b, if E a b ∧ f a = f b then 1 else 0
  obtain ⟨f, -, hf⟩ := Finset.exists_min_image (Finset.univ : Finset (V → Fin p)) Φ Finset.univ_nonempty
  refine ⟨f, fun x => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨i, hi⟩ : ∃ i : Fin p, (Finset.univ.filter (fun y => E x y ∧ f y = i)).card +
      (Finset.univ.filter (fun y => E y x ∧ f y = i)).card ≤ 4 := by
    by_contra hc
    push Not at hc
    have h1 : ∑ i : Fin p, 5 ≤ ∑ i : Fin p, ((Finset.univ.filter (fun y => E x y ∧ f y = i)).card +
      (Finset.univ.filter (fun y => E y x ∧ f y = i)).card) := Finset.sum_le_sum fun i _ => hc i
    rw [Finset.sum_add_distrib] at h1
    have h2 := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ.filter (fun y => E x y))
      (t := Finset.univ) (by intro y _; simp)
    have h3 := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ.filter (fun y => E y x))
      (t := Finset.univ) (by intro y _; simp)
    simp only [Finset.filter_filter] at h2 h3
    rw [← h2, ← h3] at h1
    have := deg x
    simp at h1
    omega
  have hg := hf (Function.update f x i) (Finset.mem_univ _)
  have e1 := sum_split (fun a b => if E a b ∧ f a = f b then 1 else 0) x (by simp [irr])
  have e2 := sum_split (fun a b => if E a b ∧ Function.update f x i a = Function.update f x i b then 1 else 0) x
    (by simp [irr])
  have e3 : ∑ a ∈ Finset.univ.erase x, ∑ b ∈ Finset.univ.erase x,
      (if E a b ∧ Function.update f x i a = Function.update f x i b then 1 else 0) =
      ∑ a ∈ Finset.univ.erase x, ∑ b ∈ Finset.univ.erase x, (if E a b ∧ f a = f b then 1 else 0) := by
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase ha), Function.update_of_ne (Finset.ne_of_mem_erase hb)]
  have e4 : ∑ b, (if E x b ∧ Function.update f x i x = Function.update f x i b then 1 else 0) =
      (Finset.univ.filter (fun y => E x y ∧ f y = i)).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : b = x
    · subst hb; simp [irr]
    · rw [Function.update_self, Function.update_of_ne hb]; simp only [eq_comm]
  have e5 : ∑ b, (if E b x ∧ Function.update f x i b = Function.update f x i x then 1 else 0) =
      (Finset.univ.filter (fun y => E y x ∧ f y = i)).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : b = x
    · subst hb; simp [irr]
    · rw [Function.update_self, Function.update_of_ne hb]
  have e6 : ∑ b, (if E x b ∧ f x = f b then 1 else 0) =
      (Finset.univ.filter (fun y => E x y ∧ f y = f x)).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [eq_comm]
  have e7 : ∑ b, (if E b x ∧ f b = f x then 1 else 0) =
      (Finset.univ.filter (fun y => E y x ∧ f y = f x)).card := by
    rw [Finset.card_filter]
  simp only [Φ] at hg
  simp only [e3, e4, e5, e6, e7] at e1 e2
  omega

open Classical in
theorem low_col {V : Type*} [Fintype V] (D : V → V → Prop) (anti : ∀ x y, D x y → ¬ D y x) (U : Finset V)
    (d p : ℕ) (hp : d < 5 * p)
    (deg : ∀ x ∈ U, (Finset.univ.filter (fun y => D x y)).card + (Finset.univ.filter (fun y => D y x)).card ≤ d) :
    DC D (U : Set V) (2 * p) := by
  obtain ⟨f, hf⟩ := partition_low (fun x y => D x y ∧ x ∈ U ∧ y ∈ U) (fun x h => anti x x h.1 h.1) d p hp (by
    intro x
    by_cases hx : x ∈ U
    · refine le_trans (add_le_add (Finset.card_le_card ?_) (Finset.card_le_card ?_)) (deg x hx)
      · intro y hy; simp at hy ⊢; exact hy.1
      · intro y hy; simp at hy ⊢; exact hy.1
    · simp [hx])
  have h2 : ∀ i : Fin p, ∃ c : V → Bool, Acy (fun x y => (D x y ∧ x ∈ U.filter (fun z => f z = i) ∧
      y ∈ U.filter (fun z => f z = i)) ∧ c x = c y) := by
    intro i
    apply two_col D anti
    intro x hx
    simp only [Finset.mem_filter] at hx
    refine le_trans (add_le_add (Finset.card_le_card ?_) (Finset.card_le_card ?_)) (hf x)
    · intro y hy; simp at hy ⊢; exact ⟨⟨hy.1, hx.1, hy.2.1⟩, by rw [hy.2.2, hx.2]⟩
    · intro y hy; simp at hy ⊢; exact ⟨⟨hy.1, hy.2.1, hx.1⟩, by rw [hy.2.2, hx.2]⟩
  choose c hc using h2
  refine ⟨fun x => 2 * (f x : ℕ) + (c (f x) x).toNat, ?_, ?_⟩
  · intro x _
    have := (f x).2
    have : (c (f x) x).toNat ≤ 1 := Bool.toNat_le _
    show 2 * (f x : ℕ) + (c (f x) x).toNat < 2 * p
    omega
  · apply acy_of_sets
    rintro S ⟨w, hw⟩ hcl
    refine acy_no_set (hc (f w)) (S ∩ {x | f x = f w}) ⟨w, hw, rfl⟩ ?_
    rintro x ⟨hx, hx2⟩
    obtain ⟨⟨u, hu, h1, h2, h3, h4⟩, -⟩ := hcl x hx
    have b1 : (c (f x) x).toNat ≤ 1 := Bool.toNat_le _
    have b2 : (c (f u) u).toNat ≤ 1 := Bool.toNat_le _
    dsimp only at h2
    have e : f x = f u := Fin.ext (by omega)
    have hx3 : f x = f w := hx2
    have e2 : c (f w) x = c (f w) u := by
      have : (c (f x) x).toNat = (c (f u) u).toNat := by omega
      rw [← e, hx3] at this
      revert this
      cases c (f w) x <;> cases c (f w) u <;> simp
    exact ⟨u, ⟨hu, e.symm.trans hx3⟩, ⟨h1, by simp [hx3]; exact h3, by simp [← e, hx3]; exact h4⟩, e2⟩

open Classical in
theorem log_set {V : Type*} [Finite V] (D : V → V → Prop) (anti : ∀ x y, D x y → ¬ D y x) :
    ∀ (a : ℕ) (H : Finset V), 2 ^ a ≤ H.card → ∃ A ⊆ H, A.card = a ∧ Acy (fun x y => D x y ∧ x ∈ A ∧ y ∈ A) := by
  intro a
  induction a with
  | zero =>
    intro H _
    refine ⟨∅, by simp, by simp, acy_of_sets ?_⟩
    rintro S ⟨w, hw⟩ hcl
    obtain ⟨⟨u, hu, h⟩, -⟩ := hcl w hw
    simp at h
  | succ a ih =>
    intro H hH
    have h0 : 0 < H.card := lt_of_lt_of_le (by positivity) hH
    obtain ⟨v, hv⟩ := Finset.card_pos.1 h0
    have h1 := Finset.card_filter_add_card_filter_not (s := H.erase v) (fun y => D v y)
    rw [Finset.card_erase_of_mem hv] at h1
    rw [pow_succ] at hH
    have hins : ∀ B : Finset V, B ⊆ H.erase v → 2 ^ a ≤ B.card → ((∀ y ∈ B, D v y) ∨ (∀ y ∈ B, ¬ D v y)) →
        ∃ A ⊆ H, A.card = a + 1 ∧ Acy (fun x y => D x y ∧ x ∈ A ∧ y ∈ A) := by
      intro B hB hc hor
      obtain ⟨A, hA, hAc, hAa⟩ := ih B hc
      have hvA : v ∉ A := fun h => by simpa using hB (hA h)
      refine ⟨insert v A, ?_, by rw [Finset.card_insert_of_notMem hvA, hAc], ?_⟩
      · intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact hv
        · exact Finset.mem_of_mem_erase (hB (hA hx))
      · apply acy_of_sets
        intro S hS hcl
        by_cases hvS : v ∈ S
        · obtain ⟨⟨u, hu, h1, h2, h3⟩, ⟨w, hw, h4, h5, h6⟩⟩ := hcl v hvS
          have hu : u ∈ A := (Finset.mem_insert.1 h3).resolve_left (by rintro rfl; exact anti _ _ h1 h1)
          have hw : w ∈ A := (Finset.mem_insert.1 h5).resolve_left (by rintro rfl; exact anti _ _ h4 h4)
          rcases hor with h | h
          · exact anti _ _ h4 (h w (hA hw))
          · exact h u (hA hu) h1
        · refine acy_no_set hAa S hS ?_
          intro w hw
          obtain ⟨⟨u, hu, h1, h2, h3⟩, -⟩ := hcl w hw
          exact ⟨u, hu, h1, (Finset.mem_insert.1 h2).resolve_left (by rintro rfl; exact hvS hw),
            (Finset.mem_insert.1 h3).resolve_left (by rintro rfl; exact hvS hu)⟩
    rcases Nat.lt_or_ge ((H.erase v).filter (fun y => D v y)).card (2 ^ a) with h | h
    · exact hins _ (Finset.filter_subset _ _) (by omega) (Or.inr fun y hy => (Finset.mem_filter.1 hy).2)
    · exact hins _ (Finset.filter_subset _ _) h (Or.inl fun y hy => (Finset.mem_filter.1 hy).2)

open Classical in
theorem log_col {V : Type*} [Fintype V] (D : V → V → Prop) (anti : ∀ x y, D x y → ¬ D y x) (a : ℕ) :
    ∀ (q : ℕ) (H : Finset V), H.card ≤ a * q → DC D (H : Set V) (q + 2 ^ a) := by
  intro q
  induction q with
  | zero =>
    intro H hH
    have : H = ∅ := by simpa using hH
    subst this
    refine ⟨fun _ => 0, by simp, acy_of_sets ?_⟩
    rintro S ⟨w, hw⟩ hcl
    obtain ⟨⟨u, hu, h⟩, -⟩ := hcl w hw
    simp at h
  | succ q ih =>
    intro H hH
    rcases Nat.lt_or_ge H.card (2 ^ a) with h | h
    · let e := H.equivFin
      refine ⟨fun x => if hx : x ∈ H then (e ⟨x, hx⟩ : ℕ) else 0, ?_, acy_of_sets ?_⟩
      · intro x hx
        have hx' : x ∈ H := hx
        have := (e ⟨x, hx'⟩).2
        simp only [hx', dif_pos]
        omega
      · rintro S ⟨w, hw⟩ hcl
        obtain ⟨⟨u, hu, h1, h2, h3, h4⟩, -⟩ := hcl w hw
        have h3' : w ∈ H := h3
        have h4' : u ∈ H := h4
        simp only [h3', h4', dif_pos] at h2
        have := e.injective (Fin.ext h2)
        simp at this
        subst this
        exact anti _ _ h1 h1
    · obtain ⟨A, hA, hAc, hAa⟩ := log_set D anti a H h
      have h1 := ih (H \ A) (by
        rw [Finset.card_sdiff_of_subset hA, hAc]; rw [mul_add] at hH; omega)
      have h2 : DC D (A : Set V) 1 := ⟨fun _ => 0, by simp, hAa.mono fun x y h => ⟨h.1, h.2.2.1, h.2.2.2⟩⟩
      have := DC.union (W := (H : Set V)) h1 h2 (by
        intro x hx
        by_cases hxA : x ∈ A
        · exact Or.inr hxA
        · left; simp; exact ⟨hx, hxA⟩)
      exact this.mono (Set.Subset.refl _) (by omega)

open Classical in
theorem arcs_lb {V : Type*} [Fintype V] (D : V → V → Prop) (anti : ∀ x y, D x y → ¬ D y x) (k a d p q : ℕ)
    (hcr : ∀ v : V, DC D {v}ᶜ k) (hbad : ¬ DC D Set.univ k) (hp : d < 5 * p) (hq : q + 2 ^ a + 2 * p ≤ k)
    (hd : 2 * k ≤ d) :
    2 * k * Fintype.card V + a * q * (d - 2 * k) ≤
      2 * (Finset.univ.filter (fun z : V × V => D z.1 z.2)).card := by
  have hdeg : ∀ v, k ≤ (Finset.univ.filter (fun y => D v y)).card ∧ k ≤ (Finset.univ.filter (fun y => D y v)).card := by
    intro v
    obtain ⟨c, h1, h2⟩ := hcr v
    have key : ∀ i < k, (∃ y, D v y ∧ c y = i) ∧ (∃ y, D y v ∧ c y = i) := by
      intro i hi
      by_contra hcon
      apply hbad
      refine ⟨Function.update c v i, ?_, acy_of_sets ?_⟩
      · intro x _
        by_cases hx : x = v
        · subst hx; simpa using hi
        · rw [Function.update_of_ne hx]; exact h1 x hx
      · intro S hS hcl
        by_cases hv : v ∈ S
        · apply hcon
          obtain ⟨⟨u, hu, h1, h2, -⟩, ⟨w, hw, h3, h4, -⟩⟩ := hcl v hv
          have hu' : u ≠ v := by rintro rfl; exact anti _ _ h1 h1
          have hw' : w ≠ v := by rintro rfl; exact anti _ _ h3 h3
          rw [Function.update_self, Function.update_of_ne hu'] at h2
          rw [Function.update_self, Function.update_of_ne hw'] at h4
          exact ⟨⟨u, h1, h2.symm⟩, ⟨w, h3, h4⟩⟩
        · refine acy_no_set h2 S hS ?_
          intro w hw
          obtain ⟨⟨u, hu, h1, h3, -⟩, -⟩ := hcl w hw
          have hu' : u ≠ v := fun h => hv (h ▸ hu)
          have hw' : w ≠ v := fun h => hv (h ▸ hw)
          rw [Function.update_of_ne hu', Function.update_of_ne hw'] at h3
          exact ⟨u, hu, h1, h3, hw', hu'⟩
    constructor
    · have : Finset.range k ⊆ (Finset.univ.filter (fun y => D v y)).image c := by
        intro i hi
        obtain ⟨⟨y, h3, h4⟩, -⟩ := key i (Finset.mem_range.1 hi)
        exact Finset.mem_image.2 ⟨y, by simpa using h3, h4⟩
      simpa using (Finset.card_le_card this).trans Finset.card_image_le
    · have : Finset.range k ⊆ (Finset.univ.filter (fun y => D y v)).image c := by
        intro i hi
        obtain ⟨-, ⟨y, h3, h4⟩⟩ := key i (Finset.mem_range.1 hi)
        exact Finset.mem_image.2 ⟨y, by simpa using h3, h4⟩
      simpa using (Finset.card_le_card this).trans Finset.card_image_le
  set dg : V → ℕ := fun x => (Finset.univ.filter (fun y => D x y)).card + (Finset.univ.filter (fun y => D y x)).card with hdg
  set H := Finset.univ.filter (fun x => d < dg x) with hH
  have hU := low_col D anti (Finset.univ.filter (fun x => ¬ d < dg x)) d p hp (by
    intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx; exact hx)
  have hHc : a * q ≤ H.card := by
    by_contra hc
    push Not at hc
    have h1 := log_col D anti a q H hc.le
    refine hbad ((DC.union (W := Set.univ) h1 hU ?_).mono (Set.Subset.refl _) hq)
    intro x _
    by_cases h : d < dg x
    · left; simp [hH, h]
    · right; simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]; exact h
  have hs : ∑ x, dg x = 2 * (Finset.univ.filter (fun z : V × V => D z.1 z.2)).card := by
    rw [hdg, Finset.sum_add_distrib]
    simp only [Finset.card_filter]
    rw [Fintype.sum_prod_type, Finset.sum_comm (f := fun x y => if D y x then 1 else 0)]
    ring
  rw [← hs]
  have h3 : ∑ x, (2 * k + if d < dg x then (d - 2 * k) else 0) ≤ ∑ x, dg x := by
    refine Finset.sum_le_sum fun x _ => ?_
    have := hdeg x
    split_ifs with h
    · omega
    · simp only [hdg]; omega
  refine le_trans ?_ h3
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const]
  simp only [Finset.card_univ, smul_eq_mul]
  have := Nat.mul_le_mul_right (d - 2 * k) hHc
  exact add_le_add (le_of_eq (mul_comm _ _)) this

theorem dic_of_DC {V : Type*} {D : V → V → Prop} {q : ℕ} (h : DC D Set.univ q) : Dicolorable D q := by
  obtain ⟨c, h1, h2⟩ := h
  refine ⟨fun x => ⟨c x, h1 x trivial⟩, fun v hv => h2 v ?_⟩
  refine Relation.TransGen.mono ?_ _ _ hv
  rintro x y ⟨h3, h4⟩
  exact ⟨h3, by simpa using h4, trivial, trivial⟩

open Classical in
theorem DC_of_sub {n : ℕ} {D : Fin n → Fin n → Prop} {G J : SimpleGraph (Fin n)} (hJ : J ≤ G)
    (hD : Orientation J D) (v : Fin n) {q : ℕ} (h : HasDichromaticNumber (G.induce {w | w ≠ v}) q) :
    DC D {v}ᶜ q := by
  have h1 := h.1 (fun u w => D u w ∨ (G.Adj u w ∧ ¬ J.Adj u w ∧ (u : Fin n) < w)) (by
    rintro ⟨u, hu⟩ ⟨w, hw⟩
    have h1 := hD u w
    have h2 : J.Adj u w → G.Adj u w := fun h => hJ h
    have h3 : J.Adj w u ↔ J.Adj u w := J.adj_comm w u
    have h4 : G.Adj w u ↔ G.Adj u w := G.adj_comm w u
    have h5 : G.Adj u w → u ≠ w := fun h => h.ne
    simp only [SimpleGraph.comap_adj, Function.Embedding.subtype_apply]
    rcases lt_trichotomy u w with h6 | h6 | h6
    · have := h6.not_gt; tauto
    · tauto
    · have := h6.not_gt; tauto)
  obtain ⟨c, hc⟩ := h1
  refine ⟨fun x => if hx : x ∈ {w | w ≠ v} then (c ⟨x, hx⟩ : ℕ) else 0, ?_, acy_of_sets ?_⟩
  · intro x hx
    have hx' : x ∈ {w | w ≠ v} := hx
    simp only [hx', dif_pos]; exact (c ⟨x, hx'⟩).2
  · rintro S ⟨w, hw⟩ hcl
    obtain ⟨-, ⟨w', -, -, -, -, hwv⟩⟩ := hcl w hw
    refine acy_no_set hc {x | (x : Fin n) ∈ S} ⟨⟨w, hwv⟩, hw⟩ ?_
    rintro ⟨x, hx⟩ hxS
    obtain ⟨⟨u, hu, h2, h3, h4, h5⟩, -⟩ := hcl x hxS
    have hu' : u ∈ {w | w ≠ v} := h5
    refine ⟨⟨u, hu'⟩, hu, Or.inl h2, ?_⟩
    simp only [hx, hu', dif_pos] at h3
    exact Fin.ext h3

open Classical in
theorem arcs_eq {n : ℕ} {D : Fin n → Fin n → Prop} {J : SimpleGraph (Fin n)} (hD : Orientation J D) :
    J.edgeSet.ncard = (Finset.univ.filter (fun z : Fin n × Fin n => D z.1 z.2)).card := by
  rw [Set.ncard_eq_toFinset_card']
  symm
  refine Finset.card_bij (fun z _ => s(z.1, z.2)) ?_ ?_ ?_
  · rintro ⟨x, y⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    simp only [Set.mem_toFinset, SimpleGraph.mem_edgeSet]
    exact (hD x y).1.2 (Or.inl h)
  · rintro ⟨x, y⟩ h ⟨x', y'⟩ h' he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h h'
    rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only at h1 h2; rw [h1, h2]
    · simp only at h1 h2
      subst h1 h2
      exact absurd ⟨h, h'⟩ (hD _ _).2
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Set.mem_toFinset, SimpleGraph.mem_edgeSet] at he
      rcases (hD x y).1.1 he with h | h
      · exact ⟨(x, y), by simpa using h, rfl⟩
      · exact ⟨(y, x), by simpa using h, Sym2.eq_swap⟩

theorem part_one : ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k e r : ℕ, k₀ ≤ k → r ∈ deletionCounts e k →
      ((k : ℝ) - 1) * Real.sqrt (2 * (e : ℝ)) +
        c * (k : ℝ)^2 * (Real.log k / Real.log 2) ≤ (e : ℝ) - (r : ℝ) := by
  classical
  refine ⟨1/800, by norm_num, 10000, ?_⟩
  rintro k e r hk ⟨n, G, J, hGe, ⟨-, hcrit⟩, hJG, hJk, hJr⟩
  obtain ⟨D, hD, hDk⟩ : ∃ D, Orientation J D ∧ ¬ Dicolorable D (k - 1) := by
    by_contra hcon
    push Not at hcon
    have := hJk.2 hcon
    omega
  have anti : ∀ x y, D x y → ¬ D y x := fun x y h h' => (hD x y).2 ⟨h, h'⟩
  have hcr : ∀ v, DC D {v}ᶜ (k - 1) := by
    intro v
    obtain ⟨q, hq, hq2⟩ := hcrit v
    exact (DC_of_sub hJG hD v hq2).mono (Set.Subset.refl _) (by omega)
  set a := Nat.log 2 k / 2 with ha
  have hpow : 2 ^ a * 2 ^ a ≤ k := by
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.pow_log_le_self 2 (by omega))
  have hsmall : 100 * 2 ^ a ≤ k := by
    by_contra h
    push Not at h
    have : 2 ^ a < 100 := by
      by_contra h2
      push Not at h2
      nlinarith
    omega
  set d := 2 * k + k / 10 with hd
  set p := d / 5 + 1 with hp
  set q := k - 1 - 2 ^ a - 2 * p with hq
  have hmain := arcs_lb D anti (k-1) a d p q hcr (fun h => hDk (dic_of_DC h)) (by omega) (by omega) (by omega)
  have hq10 : k ≤ 10 * q := by omega
  have hd10 : k ≤ 10 * (d - 2 * (k - 1)) := by omega
  rw [← arcs_eq hD] at hmain
  set m := J.edgeSet.ncard with hm
  set dd := d - 2 * (k - 1) with hdd
  have he2 : (e : ℝ) - r = m := by rw [← hJr]; push_cast; ring
  rw [he2]
  have hen : 2 * e ≤ n ^ 2 := by
    have h1 := SimpleGraph.card_edgeFinset_le_card_choose_two (G := G)
    rw [← hGe, Set.ncard_eq_toFinset_card']
    rw [Fintype.card_fin, Nat.choose_two_right] at h1
    have h2 : 2 * (n * (n-1) / 2) ≤ n * (n-1) := Nat.mul_div_le _ _
    have h3 : n * (n-1) ≤ n^2 := by rw [pow_two]; exact Nat.mul_le_mul_left _ (by omega)
    have h4 : G.edgeSet.toFinset.card = G.edgeFinset.card := rfl
    omega
  have hs : Real.sqrt (2 * (e:ℝ)) ≤ n := by
    rw [Real.sqrt_le_iff]; exact ⟨by positivity, by exact_mod_cast hen⟩
  have hkR : (10000:ℝ) ≤ k := by exact_mod_cast hk
  set L := Real.log k / Real.log 2 with hL
  have hLlog : L < 2 * a + 2 := by
    have h1 : k < 2 ^ (2 * a + 2) :=
      (Nat.lt_pow_succ_log_self (by norm_num) k).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h2 : (k:ℝ) < 2 ^ (2 * a + 2) := by exact_mod_cast h1
    have h3 := Real.log_lt_log (by positivity) h2
    rw [Real.log_pow] at h3
    rw [hL, div_lt_iff₀ (Real.log_pos (by norm_num))]
    push_cast at h3; exact h3
  have hL4 : 4 ≤ L := by
    rw [hL, le_div_iff₀ (Real.log_pos (by norm_num))]
    have : (4:ℝ) * Real.log 2 = Real.log (2^4) := by rw [Real.log_pow]; norm_num
    rw [this]
    exact Real.log_le_log (by norm_num) (by linarith)
  have haL : L / 4 ≤ a := by linarith
  have hmR : 2 * ((k:ℝ) - 1) * n + a * q * dd ≤ 2 * m := by
    have h1 : ((k - 1 : ℕ) : ℝ) = (k:ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have h2 : ((2 * (k-1) * Fintype.card (Fin n) + a * q * dd : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast hmain
    push_cast [Fintype.card_fin, h1] at h2
    exact h2
  have h1 : (k:ℝ) ≤ 10 * q := by exact_mod_cast hq10
  have h2 : (k:ℝ) ≤ 10 * dd := by exact_mod_cast hd10
  have h3 : (k:ℝ) * k ≤ (10 * q) * (10 * dd) := mul_le_mul h1 h2 (by positivity) (by positivity)
  have h4 : L / 4 * ((k:ℝ) * k) ≤ a * ((10 * q) * (10 * dd)) := mul_le_mul haL h3 (by positivity) (by positivity)
  have h5 : ((k:ℝ) - 1) * Real.sqrt (2 * (e:ℝ)) ≤ ((k:ℝ) - 1) * n := mul_le_mul_of_nonneg_left hs (by linarith)
  nlinarith

def LL (q n : ℕ) (P : ℕ → ℕ → Prop) (x y : ℕ) : Prop :=
  x < y ∧ ((y < n ∧ y = x + q) ∨ (y = n ∧ (x < q ∨ n ≤ x + q)) ∨ (y < n ∧ x % q ≠ y % q ∧ P x y))

def gr (q n : ℕ) (P : ℕ → ℕ → Prop) : SimpleGraph (Fin (n+1)) where
  Adj x y := LL q n P x y ∨ LL q n P y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => by rcases h with h | h <;> exact absurd h.1 (lt_irrefl _)⟩

theorem gr_orient (q n : ℕ) (P : ℕ → ℕ → Prop) :
    Orientation (gr q n P) (fun x y : Fin (n+1) => LL q n P x y) := by
  intro u v
  exact ⟨Iff.rfl, fun h => absurd (h.1.1.trans h.2.1) (lt_irrefl _)⟩

theorem acy_rank {V : Type*} [Finite V] {R : V → V → Prop} (f : V → ℕ) (anti : ∀ x y, R x y → ¬ R y x)
    (hne : ∀ x y, R x y → f x ≠ f y)
    (huniq : ∀ a b b', (R a b ∨ R b a) → (R a b' ∨ R b' a) → f b < f a → f b' < f a → b = b') : Acy R := by
  apply acy_of_sets
  intro S hS hcl
  obtain ⟨w, hw, hmax⟩ := Set.exists_max_image S f (Set.toFinite S) hS
  obtain ⟨⟨u, hu, h1⟩, ⟨u', hu', h2⟩⟩ := hcl w hw
  have h3 : f u < f w := lt_of_le_of_ne (hmax u hu) (hne _ _ h1).symm
  have h4 : f u' < f w := lt_of_le_of_ne (hmax u' hu') (hne _ _ h2)
  have := huniq w u u' (Or.inl h1) (Or.inr h2) h3 h4
  subst this
  exact anti _ _ h1 h2

theorem res_gap {q a b : ℕ} (h : a % q = b % q) (hlt : b < a) : b + q ≤ a := by
  have h1 : (a - b) % q = 0 := Nat.sub_mod_eq_zero_of_mod_eq h
  have h2 := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h1)
  omega

theorem del_col {V : Type*} [Finite V] (q n : ℕ) (hq : 0 < q) (P : ℕ → ℕ → Prop) (i : V → ℕ)
    (hi : Function.Injective i) (hin : ∀ x, i x ≤ n)
    (R : V → V → Prop) (anti : ∀ x y, R x y → ¬ R y x) (hR : ∀ x y, R x y → LL q n P (i x) (i y) ∨ LL q n P (i y) (i x))
    (v : ℕ) (hv : v ≤ n) (hiv : ∀ x, i x ≠ v) : Dicolorable R q := by
  classical
  let c : V → ℕ := fun x => if i x = n then v % q else i x % q
  have hc : ∀ x, c x < q := by
    intro x; simp only [c]; split_ifs <;> exact Nat.mod_lt _ hq
  refine ⟨fun x => ⟨c x, hc x⟩, ?_⟩
  let ρ : ℕ → ℕ := fun x => x % q
  have r1 : ∀ x, ρ (x + q) = ρ x := fun x => Nat.add_mod_right _ _
  have r2 : ∀ a b, ρ a = ρ b → b < a → b + q ≤ a := fun a b h h' => res_gap h h'
  let f : V → ℕ := fun x => if i x = n then 0 else if ρ (i x) = ρ v ∧ v < i x then n + 1 - i x else i x + 1
  have edge : ∀ x y, (R x y ∧ (⟨c x, hc x⟩ : Fin q) = ⟨c y, hc y⟩) →
      (i y = i x + q ∧ i y < n) ∨ (i x = i y + q ∧ i x < n) ∨
      (i y = n ∧ i x < n ∧ ρ (i x) = ρ v ∧ (i x < q ∨ n ≤ i x + q)) ∨
      (i x = n ∧ i y < n ∧ ρ (i y) = ρ v ∧ (i y < q ∨ n ≤ i y + q)) := by
    rintro x y ⟨h1, h2⟩
    have h2 : c x = c y := by simpa using h2
    simp only [c] at h2
    rcases hR x y h1 with ⟨h3, h | h | h⟩ | ⟨h3, h | h | h⟩
    · left; omega
    · right; right; left
      rw [if_neg (by omega), if_pos h.1] at h2
      exact ⟨h.1, by omega, h2, h.2⟩
    · rw [if_neg (by omega), if_neg (by omega)] at h2; exact absurd h2 h.2.1
    · right; left; omega
    · right; right; right
      rw [if_pos h.1, if_neg (by omega)] at h2
      exact ⟨h.1, by omega, h2.symm, h.2⟩
    · rw [if_neg (by omega), if_neg (by omega)] at h2; exact absurd h2.symm h.2.1
  have edge' : ∀ x y, ((R x y ∧ (⟨c x, hc x⟩ : Fin q) = ⟨c y, hc y⟩) ∨ (R y x ∧ (⟨c y, hc y⟩ : Fin q) = ⟨c x, hc x⟩)) →
      (i y = i x + q ∧ i y < n) ∨ (i x = i y + q ∧ i x < n) ∨
      (i y = n ∧ i x < n ∧ ρ (i x) = ρ v ∧ (i x < q ∨ n ≤ i x + q)) ∨
      (i x = n ∧ i y < n ∧ ρ (i y) = ρ v ∧ (i y < q ∨ n ≤ i y + q)) := by
    rintro x y (h | h)
    · exact edge x y h
    · have := edge y x h; tauto
  have fval : ∀ x, (i x = n ∧ f x = 0) ∨ (i x < n ∧ ρ (i x) = ρ v ∧ v + q ≤ i x ∧ f x = n + 1 - i x) ∨
      (i x < n ∧ ρ (i x) = ρ v ∧ i x + q ≤ v ∧ f x = i x + 1) ∨ (i x < n ∧ ρ (i x) ≠ ρ v ∧ f x = i x + 1) := by
    intro x
    have h1 := hin x
    have h2 := hiv x
    simp only [f]
    by_cases h3 : i x = n
    · simp [h3]
    · by_cases h4 : ρ (i x) = ρ v
      · rcases lt_or_gt_of_ne h2 with h5 | h5
        · have := r2 v (i x) h4.symm h5
          rw [if_neg h3, if_neg (by omega)]; omega
        · have := r2 (i x) v h4 h5
          rw [if_neg h3, if_pos ⟨h4, h5⟩]; omega
      · rw [if_neg h3, if_neg (by tauto)]; omega
  intro w
  refine (acy_rank f (fun x y h h' => anti x y h.1 h'.1) ?_ ?_ : Acy _) w
  · intro x y h
    have e := edge x y h
    have hx := fval x
    have hy := fval y
    have hvx := hiv x
    have hvy := hiv y
    have a1 := r1 (i x)
    have a2 := r1 (i y)
    rcases e with e | e | e | e
    · rw [← e.1] at a1; omega
    · rw [← e.1] at a2; omega
    · omega
    · omega
  · intro a b b' h h' hl hl'
    have e := edge' a b h
    have e' := edge' a b' h'
    have ha := fval a
    have hb := fval b
    have hb' := fval b'
    have hva := hiv a
    have hvb := hiv b
    have hvb' := hiv b'
    have a1 := r1 (i a)
    have a2 := r1 (i b)
    have a3 := r1 (i b')
    apply hi
    have E1 : (i b = i a + q ∧ ρ (i b) = ρ (i a) ∧ i b < n) ∨ (i a = i b + q ∧ ρ (i a) = ρ (i b) ∧ i a < n) ∨
      (i b = n ∧ i a < n ∧ ρ (i a) = ρ v ∧ (i a < q ∨ n ≤ i a + q)) ∨
      (i a = n) := by
      rcases e with e | e | e | e
      · left; exact ⟨e.1, by rw [e.1, a1], e.2⟩
      · right; left; exact ⟨e.1, by rw [e.1, a2], e.2⟩
      · right; right; left; exact e
      · right; right; right; exact e.1
    have E2 : (i b' = i a + q ∧ ρ (i b') = ρ (i a) ∧ i b' < n) ∨ (i a = i b' + q ∧ ρ (i a) = ρ (i b') ∧ i a < n) ∨
      (i b' = n ∧ i a < n ∧ ρ (i a) = ρ v ∧ (i a < q ∨ n ≤ i a + q)) ∨
      (i a = n) := by
      rcases e' with e | e | e | e
      · left; exact ⟨e.1, by rw [e.1, a1], e.2⟩
      · right; left; exact ⟨e.1, by rw [e.1, a3], e.2⟩
      · right; right; left; exact e
      · right; right; right; exact e.1
    clear e e' a1 a2 a3 edge edge'
    rcases ha with ha | ha | ha | ha
    · omega
    · rcases E1 with E1 | E1 | E1 | E1 <;> rcases E2 with E2 | E2 | E2 | E2 <;> omega
    · rcases E1 with E1 | E1 | E1 | E1 <;> rcases E2 with E2 | E2 | E2 | E2 <;> omega
    · rcases E1 with E1 | E1 | E1 | E1 <;> rcases E2 with E2 | E2 | E2 | E2 <;> omega

theorem full_col {V : Type*} [Finite V] (q n : ℕ) (hq : 0 < q) (P : ℕ → ℕ → Prop) (i : V → ℕ)
    (hi : Function.Injective i) (hin : ∀ x, i x ≤ n)
    (R : V → V → Prop) (anti : ∀ x y, R x y → ¬ R y x)
    (hR : ∀ x y, R x y → LL q n P (i x) (i y) ∨ LL q n P (i y) (i x)) : Dicolorable R (q+1) := by
  classical
  let c : V → ℕ := fun x => if i x = n then q else i x % q
  have hm : ∀ x, x % q < q := fun x => Nat.mod_lt _ hq
  have hc : ∀ x, c x < q + 1 := by
    intro x; simp only [c]; have := hm (i x); split_ifs <;> omega
  refine ⟨fun x => ⟨c x, hc x⟩, ?_⟩
  have edge : ∀ x y, (R x y ∧ (⟨c x, hc x⟩ : Fin (q+1)) = ⟨c y, hc y⟩) →
      (i y = i x + q) ∨ (i x = i y + q) := by
    rintro x y ⟨h1, h2⟩
    have h2 : c x = c y := by simpa using h2
    simp only [c] at h2
    have hx := hm (i x)
    have hy := hm (i y)
    rcases hR x y h1 with ⟨h3, h | h | h⟩ | ⟨h3, h | h | h⟩
    · left; omega
    · rw [if_neg (by omega), if_pos h.1] at h2; omega
    · rw [if_neg (by omega), if_neg (by omega)] at h2; exact absurd h2 h.2.1
    · right; omega
    · rw [if_pos h.1, if_neg (by omega)] at h2; omega
    · rw [if_neg (by omega), if_neg (by omega)] at h2; exact absurd h2.symm h.2.1
  intro w
  refine (acy_rank i (fun x y h h' => anti x y h.1 h'.1) ?_ ?_ : Acy _) w
  · intro x y h; have := edge x y h; omega
  · intro a b b' h h' hl hl'
    have e : i a = i b + q := by
      rcases h with h | h
      · have := edge _ _ h; omega
      · have := edge _ _ h; omega
    have e' : i a = i b' + q := by
      rcases h' with h | h
      · have := edge _ _ h; omega
      · have := edge _ _ h; omega
    apply hi; omega

def PJ (q m : ℕ) (x y : ℕ) : Prop := y < q * m ∨ x < 2 * q

/-- orientation forcing q+1 colours -/
def DN (q m n : ℕ) (C : ℕ → ℕ → Prop) (x y : ℕ) : Prop :=
  (y = x + q ∧ y < n) ∨ (x = n ∧ y < q) ∨ (y = n ∧ x < n ∧ n ≤ x + q) ∨
  (x < n ∧ y < n ∧ x % q ≠ y % q ∧ ((x < q * m ∧ y < q * m ∧ C x y) ∨ (q * m ≤ x ∧ y < q) ∨
    (q * m ≤ y ∧ q ≤ x ∧ x < 2 * q)))

def CoreOK (q m : ℕ) (C : ℕ → ℕ → Prop) : Prop :=
  (∀ x y, x < q * m → y < q * m → x % q ≠ y % q → (C x y ∨ C y x) ∧ ¬ (C x y ∧ C y x)) ∧
  ∀ S : Finset ℕ, S ⊆ Finset.range (q * m) → S.card = m →
    Acy (fun x y => ((C x y ∧ x % q ≠ y % q) ∨ y = x + q) ∧ x ∈ S ∧ y ∈ S) → ∃ i, ∀ x ∈ S, x % q = i

set_option maxHeartbeats 4000000 in
theorem DN_orient (q m n : ℕ) (C : ℕ → ℕ → Prop) (hq : 2 ≤ q) (hm : 3 ≤ m) (hn : q * m ≤ n) (hC : CoreOK q m C) :
    Orientation (gr q n (PJ q m)) (fun x y : Fin (n+1) => DN q m n C x y) := by
  have hqm : 3 * q ≤ q * m := by nlinarith
  have key : ∀ x y : ℕ, x < y → y ≤ n → (LL q n (PJ q m) x y ↔ DN q m n C x y ∨ DN q m n C y x) ∧
      ¬ (DN q m n C x y ∧ DN q m n C y x) := by
    intro x y hxy hy
    have hres : y = x + q → x % q = y % q := by rintro rfl; simp
    have h1 := hC.1 x y
    have hlow : x < 2 * q → x < q * m := by omega
    unfold LL DN PJ
    generalize q * m = N at *
    generalize x % q = rx at *
    generalize y % q = ry at *
    by_cases hyn : y = n
    · constructor
      · constructor
        · rintro ⟨-, h | h | h⟩
          · omega
          · rcases h.2 with h2 | h2
            · right; right; left; exact ⟨hyn, h2⟩
            · left; right; right; left; exact ⟨hyn, by omega, h2⟩
          · omega
        · intro h
          refine ⟨hxy, Or.inr (Or.inl ⟨hyn, ?_⟩)⟩
          rcases h with (h | h | h | h) | (h | h | h | h) <;> omega
      · rintro ⟨h | h | h | h, h' | h' | h' | h'⟩ <;> omega
    · by_cases hyx : y = x + q
      · have := hres hyx
        constructor
        · constructor
          · intro _; left; left; omega
          · intro _; exact ⟨hxy, Or.inl (by omega)⟩
        · rintro ⟨h | h | h | h, h' | h' | h' | h'⟩ <;> omega
      · by_cases hr : rx = ry
        · constructor
          · constructor
            · rintro ⟨-, h | h | h⟩ <;> omega
            · rintro ((h | h | h | h) | (h | h | h | h)) <;> omega
          · rintro ⟨h | h | h | h, h' | h' | h' | h'⟩ <;> omega
        · by_cases hyN : y < N
          · have h2 := h1 (by omega) hyN hr
            constructor
            · constructor
              · intro _
                rcases h2.1 with h | h
                · left; right; right; right; exact ⟨by omega, by omega, hr, Or.inl ⟨by omega, hyN, h⟩⟩
                · right; right; right; right; exact ⟨by omega, by omega, Ne.symm hr, Or.inl ⟨hyN, by omega, h⟩⟩
              · intro _; exact ⟨hxy, Or.inr (Or.inr ⟨by omega, hr, Or.inl hyN⟩)⟩
            · rintro ⟨h, h'⟩
              apply h2.2
              constructor
              · rcases h with h | h | h | ⟨-, -, -, h | h | h⟩
                · omega
                · omega
                · omega
                · exact h.2.2
                · omega
                · omega
              · rcases h' with h | h | h | ⟨-, -, -, h | h | h⟩
                · omega
                · omega
                · omega
                · exact h.2.2
                · omega
                · omega
          · constructor
            · constructor
              · rintro ⟨-, h | h | ⟨h3, h4, h5⟩⟩
                · omega
                · omega
                · by_cases hxq : x < q
                  · right; right; right; right; exact ⟨by omega, by omega, Ne.symm hr, Or.inr (Or.inl (by omega))⟩
                  · left; right; right; right; exact ⟨by omega, by omega, hr, Or.inr (Or.inr (by omega))⟩
              · intro h
                refine ⟨hxy, Or.inr (Or.inr ⟨by omega, hr, Or.inr ?_⟩)⟩
                rcases h with (h | h | h | h) | (h | h | h | h) <;> omega
            · rintro ⟨h | h | h | h, h' | h' | h' | h'⟩ <;> omega
  intro u v
  rcases lt_trichotomy (u:ℕ) v with h | h | h
  · obtain ⟨h1, h2⟩ := key u v h (by omega)
    refine ⟨?_, h2⟩
    rw [← h1]
    exact ⟨fun h3 => h3.resolve_right (fun h4 => absurd (h4.1.trans h) (lt_irrefl _)), Or.inl⟩
  · have : u = v := Fin.ext h
    subst this
    have h3 : ¬ DN q m n C u u := by
      rintro (h | h | h | h)
      · omega
      · omega
      · omega
      · exact h.2.2.1 rfl
    exact ⟨⟨fun h => absurd h (gr q n (PJ q m)).irrefl, fun h => absurd (h.elim id id) h3⟩, fun h => h3 h.1⟩
  · obtain ⟨h1, h2⟩ := key v u h (by omega)
    refine ⟨?_, fun h => h2 h.symm⟩
    rw [or_comm, ← h1]
    exact ⟨fun h3 => h3.resolve_left (fun h4 => absurd (h4.1.trans h) (lt_irrefl _)), Or.inr⟩

theorem core_le (q m : ℕ) (C : ℕ → ℕ → Prop) (hq : 2 ≤ q) (hm : 3 ≤ m) (hC : CoreOK q m C)
    (S : Finset ℕ) (hS : S ⊆ Finset.range (q * m))
    (hA : Acy (fun x y => ((C x y ∧ x % q ≠ y % q) ∨ y = x + q) ∧ x ∈ S ∧ y ∈ S)) : S.card ≤ m := by
  have hsub : ∀ T ⊆ S, T.card = m → ∃ i, ∀ x ∈ T, x % q = i := fun T hT hc =>
    hC.2 T (hT.trans hS) hc (hA.mono fun x y h => ⟨h.1, hT h.2.1, hT h.2.2⟩)
  by_contra hcon
  push Not at hcon
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hcon.le
  obtain ⟨i, hi⟩ := hsub T hT hTc
  obtain ⟨y, hyS, hyT⟩ : ∃ y ∈ S, y ∉ T := by
    by_contra h
    push Not at h
    have := Finset.card_le_card h
    omega
  -- S has an element off residue i
  have hy : ∃ y ∈ S, y % q ≠ i := by
    by_contra h
    push Not at h
    have : S.card ≤ (Finset.range m).card := by
      refine Finset.card_le_card_of_injOn (fun x => x / q) ?_ ?_
      · intro x hx
        have := Finset.mem_range.1 (hS hx)
        simp only [Finset.coe_range, Set.mem_Iio]
        exact Nat.div_lt_of_lt_mul this
      · intro x hx y hy hxy
        have h1 := Nat.div_add_mod x q
        have h2 := Nat.div_add_mod y q
        simp only at hxy
        rw [h x hx, hxy] at h1
        rw [h y hy] at h2
        omega
    simp at this
    omega
  obtain ⟨y, hyS, hy⟩ := hy
  have hyT : y ∉ T := fun h => hy (hi y h)
  obtain ⟨t, ht, t', ht', htt⟩ := Finset.one_lt_card.1 (show 1 < T.card by omega)
  obtain ⟨i', hi'⟩ := hsub (insert y (T.erase t)) (by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hyS
    · exact hT (Finset.mem_of_mem_erase hx)) (by
    rw [Finset.card_insert_of_notMem (fun h => hyT (Finset.mem_of_mem_erase h)), Finset.card_erase_of_mem ht]; omega)
  have h1 := hi' y (Finset.mem_insert_self _ _)
  have h2 := hi' t' (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨htt.symm, ht'⟩))
  exact hy (by rw [h1, ← h2, hi t' ht'])

theorem DN_not (q m n : ℕ) (C : ℕ → ℕ → Prop) (hq : 2 ≤ q) (hm : 3 ≤ m) (hn : q * m ≤ n) (hC : CoreOK q m C) :
    ¬ Dicolorable (fun x y : Fin (n+1) => DN q m n C x y) q := by
  classical
  rintro ⟨c, hc⟩
  have hqm : 3 * q ≤ q * m := by nlinarith
  haveI : NeZero q := ⟨by omega⟩
  let cN : ℕ → Fin q := fun x => if h : x < n + 1 then c ⟨x, h⟩ else 0
  have hA : Acy (fun x y : ℕ => DN q m n C x y ∧ cN x = cN y ∧ x ≤ n ∧ y ≤ n) := by
    apply acy_of_sets
    rintro S ⟨w, hw⟩ hcl
    obtain ⟨⟨_, _, _, _, hwn, _⟩, -⟩ := hcl w hw
    refine acy_no_set (R := fun x y : Fin (n+1) => DN q m n C x y ∧ c x = c y) hc {x | (x:ℕ) ∈ S} ⟨⟨w, by omega⟩, hw⟩ ?_
    rintro ⟨x, hx⟩ hxS
    obtain ⟨⟨u, hu, h1, h2, h3, h4⟩, -⟩ := hcl x hxS
    have hu' : u < n + 1 := by omega
    simp only [cN, hx, hu', dif_pos] at h2
    exact ⟨⟨u, hu'⟩, hu, h1, h2⟩
  let Sc : Fin q → Finset ℕ := fun a => (Finset.range (q * m)).filter (fun x => cN x = a)
  have hSA : ∀ a, Acy (fun x y => ((C x y ∧ x % q ≠ y % q) ∨ y = x + q) ∧ x ∈ Sc a ∧ y ∈ Sc a) := by
    intro a
    refine hA.mono ?_
    rintro x y ⟨h1, h2, h3⟩
    simp only [Sc, Finset.mem_filter, Finset.mem_range] at h2 h3
    refine ⟨?_, by rw [h2.2, h3.2], by omega, by omega⟩
    rcases h1 with h1 | h1
    · right; right; right; exact ⟨by omega, by omega, h1.2, Or.inl ⟨h2.1, h3.1, h1.1⟩⟩
    · left; omega
  have hle : ∀ a, (Sc a).card ≤ m := fun a => core_le q m C hq hm hC _ (Finset.filter_subset _ _) (hSA a)
  have hsum : ∑ a, (Sc a).card = ∑ a : Fin q, m := by
    have := Finset.card_eq_sum_card_fiberwise (f := cN) (s := Finset.range (q*m)) (t := Finset.univ) (by intro y _; simp)
    rw [Finset.card_range] at this
    simp only [Sc]; rw [← this]; simp
  have heq : ∀ a, (Sc a).card = m := fun a => (Finset.sum_eq_sum_iff_of_le (fun a _ => hle a)).1 hsum a (Finset.mem_univ a)
  have star : ∀ x y, x < q * m → y < q * m → cN x = cN y → x % q = y % q := by
    intro x y hx hy hxy
    obtain ⟨i, hi⟩ := hC.2 (Sc (cN x)) (Finset.filter_subset _ _) (heq _) (hSA _)
    rw [hi x (by simp [Sc, hx]), hi y (by simp [Sc, hy, hxy])]
  have hinj : Function.Injective (fun j : Fin q => cN j) := by
    intro j j' h
    have h1 := star j j' (by have := j.2; omega) (by have := j'.2; omega) h
    rw [Nat.mod_eq_of_lt j.2, Nat.mod_eq_of_lt j'.2] at h1
    exact Fin.ext h1
  have hsurj := Finite.surjective_of_injective hinj
  have hcore : ∀ x < q * m, cN x = cN (x % q) := by
    intro x hx
    obtain ⟨j, hj⟩ := hsurj (cN x)
    have h1 := star j x (by have := j.2; omega) hx hj
    rw [Nat.mod_eq_of_lt j.2] at h1
    rw [← h1]; exact hj.symm
  have hall : ∀ x < n, cN x = cN (x % q) := by
    intro x hx
    rcases Nat.lt_or_ge x (q * m) with h | h
    · exact hcore x h
    obtain ⟨j, hj⟩ := hsurj (cN x)
    simp only at hj
    by_cases hjx : (j:ℕ) = x % q
    · rw [← hjx]; exact hj.symm
    exfalso
    have hj2 := j.2
    have h2 : cN (j + q) = cN j := by
      rw [hcore (j+q) (by omega)]; simp [Nat.mod_eq_of_lt hj2]
    have hjm : (j:ℕ) % q = j := Nat.mod_eq_of_lt hj2
    have s1 : DN q m n C x j := by
      right; right; right; exact ⟨hx, by omega, by rw [hjm]; exact Ne.symm hjx, Or.inr (Or.inl ⟨h, hj2⟩)⟩
    have s2 : DN q m n C j (j+q) := by left; exact ⟨rfl, by omega⟩
    have s3 : DN q m n C (j+q) x := by
      right; right; right; exact ⟨by omega, hx, by rw [Nat.add_mod_right, hjm]; exact hjx, Or.inr (Or.inr ⟨h, by omega, by omega⟩)⟩
    exact hA x (.tail (.tail (.single ⟨s1, hj.symm, by omega, by omega⟩) ⟨s2, h2.symm, by omega, by omega⟩)
      ⟨s3, by rw [h2, hj], by omega, by omega⟩)
  obtain ⟨j, hj⟩ := hsurj (cN n)
  simp only at hj
  have hj2 := j.2
  have hcj : ∀ t, j + t * q < n → cN (j + t * q) = cN n := by
    intro t ht
    rw [hall _ ht, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj2, hj]
  have walk : ∀ t, j + t * q < n → Relation.TransGen (fun x y : ℕ => DN q m n C x y ∧ cN x = cN y ∧ x ≤ n ∧ y ≤ n) n (j + t * q) := by
    intro t
    induction t with
    | zero =>
      intro ht
      refine .single ⟨Or.inr (Or.inl ⟨rfl, by omega⟩), (hcj 0 ht).symm, le_rfl, by omega⟩
    | succ t ih =>
      intro ht
      have e : (j:ℕ) + (t+1) * q = j + t * q + q := by ring
      have ht' : j + t * q < n := by omega
      refine .tail (ih ht') ⟨Or.inl ⟨e, ht⟩, by rw [hcj t ht', hcj _ ht], by omega, by omega⟩
  have hdm := Nat.div_add_mod (n - 1 - j) q
  have hml := Nat.mod_lt (n - 1 - j) (show 0 < q by omega)
  set t := (n - 1 - j) / q with ht
  have hcomm : t * q = q * t := mul_comm _ _
  have h1 : j + t * q < n := by omega
  exact hA n (.tail (walk t h1) ⟨Or.inr (Or.inr (Or.inl ⟨rfl, h1, by omega⟩)), hcj t h1, by omega, le_rfl⟩)

theorem Acy.comap {V W : Type*} {R : V → V → Prop} {R' : W → W → Prop} (f : V → W)
    (h : ∀ x y, R x y → R' (f x) (f y)) (H : Acy R') : Acy R :=
  fun v hv => H (f v) (Relation.TransGen.lift f h _ _ hv)

open Classical in
theorem count_event {ι K : Type*} [Fintype ι] [Fintype K] (T : Finset ι) (A : Finset (ι → Bool))
    (g : K → ι → Bool) (h : ∀ ω ∈ A, ∃ k, ∀ t ∈ T, ω t = g k t) :
    A.card * 2 ^ T.card ≤ Fintype.card K * 2 ^ Fintype.card ι := by
  have hs : A ⊆ Finset.univ.biUnion (fun k => Fintype.piFinset (fun t => if t ∈ T then {g k t} else Finset.univ)) := by
    intro ω hω
    obtain ⟨k, hk⟩ := h ω hω
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    refine ⟨k, fun t => ?_⟩
    by_cases ht : t ∈ T
    · simp [ht, hk t ht]
    · simp [ht]
  have hc : ∀ k, (Fintype.piFinset (fun t => if t ∈ T then {g k t} else (Finset.univ : Finset Bool))).card * 2 ^ T.card =
      2 ^ Fintype.card ι := by
    intro k
    rw [Fintype.card_piFinset]
    have h1 : (2:ℕ) ^ T.card = ∏ t : ι, if t ∈ T then 2 else 1 := by
      rw [Finset.prod_ite_mem]; simp
    rw [h1, ← Finset.prod_mul_distrib]
    have : ∀ t : ι, (if t ∈ T then ({g k t} : Finset Bool) else Finset.univ).card * (if t ∈ T then 2 else 1) = 2 := by
      intro t; by_cases ht : t ∈ T <;> simp [ht]
    simp only [this]; simp
  calc A.card * 2 ^ T.card ≤ (∑ k : K, (Fintype.piFinset (fun t => if t ∈ T then {g k t} else (Finset.univ : Finset Bool))).card) * 2 ^ T.card :=
        Nat.mul_le_mul_right _ ((Finset.card_le_card hs).trans Finset.card_biUnion_le)
    _ = _ := by rw [Finset.sum_mul]; simp only [hc]; simp

def RD {q m : ℕ} (ω : (Fin q × Fin m) × (Fin q × Fin m) → Bool) (x y : Fin q × Fin m) : Prop :=
  (x.1 = y.1 ∧ (y.2 : ℕ) = x.2 + 1) ∨ (x.1 < y.1 ∧ ω (x, y) = true) ∨ (y.1 < x.1 ∧ ω (y, x) = false)

def RDS {q m : ℕ} (ω : (Fin q × Fin m) × (Fin q × Fin m) → Bool) (S : Finset (Fin q × Fin m))
    (x y : Fin q × Fin m) : Prop := RD ω x y ∧ x ∈ S ∧ y ∈ S

open Classical in
theorem ord_bound {q m : ℕ} (S : Finset (Fin q × Fin m)) (A : Finset ((Fin q × Fin m) × (Fin q × Fin m) → Bool))
    (hA : ∀ ω ∈ A, Acy (RDS ω S)) :
    A.card * 2 ^ ((S ×ˢ S).filter (fun z => z.1.1 < z.2.1)).card ≤
      S.card ^ S.card * 2 ^ Fintype.card ((Fin q × Fin m) × (Fin q × Fin m)) := by
  have := count_event (K := S → Fin S.card) ((S ×ˢ S).filter (fun z => z.1.1 < z.2.1)) A
    (fun k z => if h : z.1 ∈ S ∧ z.2 ∈ S then decide (k ⟨z.1, h.1⟩ < k ⟨z.2, h.2⟩) else false) (by
      intro ω hω
      have hac := hA ω hω
      refine ⟨fun x => ⟨(S.filter (fun y => Relation.TransGen (RDS ω S) y x)).card, ?_⟩, ?_⟩
      · apply Finset.card_lt_card
        refine Finset.filter_ssubset.2 ⟨x, x.2, hac x⟩
      · have hlt : ∀ x y, RDS ω S x y → (S.filter (fun z => Relation.TransGen (RDS ω S) z x)).card <
            (S.filter (fun z => Relation.TransGen (RDS ω S) z y)).card := by
          intro x y hxy
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨x, by simp [hxy.2.1, Relation.TransGen.single hxy], by simp [hac x]⟩
          · intro z hz
            simp only [Finset.mem_filter] at hz ⊢
            exact ⟨hz.1, hz.2.tail hxy⟩
        rintro ⟨x, y⟩ ht
        simp only [Finset.mem_filter, Finset.mem_product] at ht
        obtain ⟨⟨hx, hy⟩, hl⟩ := ht
        simp only [hx, hy, and_self, dif_pos, Fin.mk_lt_mk]
        cases hω' : ω (x, y)
        · have := hlt y x ⟨Or.inr (Or.inr ⟨hl, hω'⟩), hy, hx⟩
          symm; simp only [decide_eq_false_iff_not]; omega
        · have := hlt x y ⟨Or.inr (Or.inl ⟨hl, hω'⟩), hx, hy⟩
          symm; simp only [decide_eq_true_eq]; exact this)
  simpa using this

open Classical in
theorem run_bound {q m : ℕ} (S : Finset (Fin q × Fin m)) (i : Fin q)
    (A : Finset ((Fin q × Fin m) × (Fin q × Fin m) → Bool))
    (hA : ∀ ω ∈ A, Acy (RDS ω S)) :
    A.card * 2 ^ ((S.filter (fun x => x.1 ≠ i)).card * (S.filter (fun x => x.1 = i)).card) ≤
      ((m + 1) ^ (m + 1 - (S.filter (fun x => x.1 = i)).card)) ^ (S.filter (fun x => x.1 ≠ i)).card *
        2 ^ Fintype.card ((Fin q × Fin m) × (Fin q × Fin m)) := by
  set O := S.filter (fun x => x.1 ≠ i) with hO
  set W := S.filter (fun x => x.1 = i) with hW
  let gap : Fin (m+1) → Prop := fun t => ∀ h : (t:ℕ) < m, (i, (⟨t, h⟩ : Fin m)) ∉ S
  let N : Fin m → Fin (m+1) → Prop := fun p t => (p:ℕ) ≤ t ∧ ∀ g : Fin (m+1), gap g → (p:ℕ) ≤ g → (t:ℕ) ≤ g
  let φ : (Fin q × Fin m) × (Fin q × Fin m) → (Fin q × Fin m) × (Fin q × Fin m) :=
    fun z => if z.2.1 < z.1.1 then (z.2, z.1) else (z.1, z.2)
  let K := {x // x ∈ O} → ({t // gap t} → Fin (m+1))
  let dec : K → (Fin q × Fin m) → Fin m → Prop := fun k v p =>
    ∃ h : v ∈ O, ∃ t : {t // gap t}, N p t ∧ (p:ℕ) < k ⟨v, h⟩ t
  have hcard : ((O ×ˢ W).image φ).card = O.card * W.card := by
    rw [Finset.card_image_of_injOn, Finset.card_product]
    rintro ⟨v, u⟩ h ⟨v', u'⟩ h' he
    simp only [hO, hW, Finset.coe_product, Finset.coe_filter, Set.mem_prod, Set.mem_setOf_eq] at h h'
    simp only [φ] at he
    split_ifs at he with h1 h2 h2
    · simp only [Prod.mk.injEq] at he ⊢; exact ⟨he.2, he.1⟩
    · simp only [Prod.mk.injEq] at he
      exact absurd (by rw [← he.1]; exact h.2.2) h'.1.2
    · simp only [Prod.mk.injEq] at he
      exact absurd (by rw [he.1]; exact h'.2.2) h.1.2
    · exact he
  have hgap : Fintype.card {t // gap t} ≤ m + 1 - W.card := by
    rw [Fintype.card_subtype]
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (m+1)))) gap
    have h2 : W.card ≤ (Finset.univ.filter (fun t => ¬ gap t)).card := by
      refine Finset.card_le_card_of_injOn (fun x => x.2.castSucc) ?_ ?_
      · rintro ⟨a, b⟩ hx
        simp only [hW, Finset.coe_filter, Set.mem_setOf_eq] at hx
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, gap]
        push Not
        refine ⟨b.2, ?_⟩
        have := hx.1
        rw [hx.2] at this
        exact this
      · rintro ⟨a, b⟩ hx ⟨a', b'⟩ hx' he
        simp only [hW, Finset.coe_filter, Set.mem_setOf_eq] at hx hx'
        simp only [Fin.castSucc_inj] at he
        rw [he, hx.2, hx'.2]
    rw [Finset.card_univ, Fintype.card_fin] at h1
    refine le_trans (le_of_eq (by congr)) (show (Finset.univ.filter gap).card ≤ m + 1 - W.card by omega)
  have hmain := count_event (K := K) ((O ×ˢ W).image φ) A
    (fun k z => if z.1.1 = i then decide (dec k z.2 z.1.2) else ! decide (dec k z.1 z.2.2)) (by
      intro ω hω
      have hac := hA ω hω
      let k : K := fun v t => ⟨(Finset.univ.filter (fun p : Fin m => (i, p) ∈ S ∧ N p t ∧ RD ω (i, p) v)).sup (fun p => (p:ℕ) + 1), by
        rw [Nat.lt_succ_iff]
        apply Finset.sup_le
        intro p _; exact p.2⟩
      have key : ∀ v ∈ O, ∀ p, (i, p) ∈ S → (dec k v p ↔ RD ω (i, p) v) := by
        intro v hv p hp
        have hvi : v.1 ≠ i := (Finset.mem_filter.1 hv).2
        have hvS : v ∈ S := (Finset.mem_filter.1 hv).1
        constructor
        · rintro ⟨h, t, hN, hlt⟩
          simp only [k, Finset.lt_sup_iff, Finset.mem_filter, Finset.mem_univ, true_and] at hlt
          obtain ⟨p', ⟨hp'S, hN', hR⟩, hpp⟩ := hlt
          by_contra hcon
          have hback : RD ω v (i, p) := by
            unfold RD at hcon ⊢
            push Not at hcon
            rcases lt_or_gt_of_ne hvi with h1 | h1
            · right; left; refine ⟨h1, ?_⟩
              have := hcon.2.2 h1
              simpa using this
            · right; right; refine ⟨h1, ?_⟩
              have := hcon.2.1 h1
              simpa using this
          have hwalk : ∀ s, (p:ℕ) ≤ s → ∀ hs : s ≤ p', (i, (⟨s, by omega⟩ : Fin m)) ∈ S ∧
              Relation.ReflTransGen (RDS ω S) (i, p) (i, ⟨s, by omega⟩) := by
            intro s hs
            induction s, hs using Nat.le_induction with
            | base => intro _; exact ⟨hp, .refl⟩
            | succ s hs ih =>
              intro hs'
              obtain ⟨h1, h2⟩ := ih (by omega)
              have h3 : (i, (⟨s+1, by omega⟩ : Fin m)) ∈ S := by
                by_contra h3
                have h4 := hN.2 ⟨s+1, by omega⟩ (fun _ => h3) (by simp only; omega)
                have h5 := hN'.1
                simp only at h4
                have h6 : (⟨s+1, by omega⟩ : Fin m) = p' := Fin.ext (by simp only; omega)
                rw [h6] at h3
                exact h3 hp'S
              exact ⟨h3, h2.tail ⟨Or.inl ⟨rfl, rfl⟩, h1, h3⟩⟩
          obtain ⟨-, h2⟩ := hwalk p' (by omega) le_rfl
          exact hac v (Relation.TransGen.tail (Relation.TransGen.trans_left (.single ⟨hback, hvS, hp⟩) h2) ⟨hR, hp'S, hvS⟩)
        · intro hR
          obtain ⟨t, ht, htm⟩ := Finset.exists_min_image (Finset.univ.filter (fun t : Fin (m+1) => gap t ∧ (p:ℕ) ≤ t)) id
            ⟨Fin.last m, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨fun h => absurd h (by simp), by simp⟩⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht htm
          have hN : N p t := ⟨ht.2, fun g hg hpg => htm g ⟨hg, hpg⟩⟩
          refine ⟨hv, ⟨t, ht.1⟩, hN, ?_⟩
          simp only [k]
          have := Finset.le_sup (f := fun p : Fin m => (p:ℕ) + 1)
            (show p ∈ Finset.univ.filter (fun p : Fin m => (i, p) ∈ S ∧ N p t ∧ RD ω (i, p) v) by simp [hp, hN, hR])
          omega
      refine ⟨k, ?_⟩
      intro z hz
      obtain ⟨⟨v, ⟨i', p⟩⟩, h, rfl⟩ := Finset.mem_image.1 hz
      rw [Finset.mem_product] at h
      obtain ⟨hv, hu⟩ := h
      simp only [hW, Finset.mem_filter] at hu
      obtain ⟨hu, rfl⟩ := hu
      have hvi : v.1 ≠ i' := (Finset.mem_filter.1 hv).2
      have h1 := key v hv p hu
      simp only [φ]
      by_cases hl : i' < v.1
      · simp only [hl, if_true]
        rw [Bool.eq_iff_iff, decide_eq_true_eq, h1]
        unfold RD
        simp [hvi.symm, hl, hl.not_gt]
      · have hl' : v.1 < i' := lt_of_le_of_ne (not_lt.1 hl) hvi
        simp only [hl, if_false, hvi]
        rw [Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_false_iff_not, h1]
        unfold RD
        simp [hvi.symm, hl', hl])
  rw [hcard] at hmain
  refine hmain.trans (Nat.mul_le_mul_right _ ?_)
  have : Fintype.card K = ((m+1) ^ Fintype.card {t // gap t}) ^ O.card := by
    simp [K]
  rw [this]
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_right (by omega) hgap) _

open Classical in
theorem cross_count {q m : ℕ} (S : Finset (Fin q × Fin m)) (j : ℕ) (hj : j ≤ S.card)
    (h : ∀ i, (S.filter (fun x => x.1 = i)).card ≤ S.card - j) :
    S.card * j ≤ 2 * ((S ×ˢ S).filter (fun z => z.1.1 < z.2.1)).card := by
  have h1 : ((S ×ˢ S).filter (fun z => z.1.1 < z.2.1)).card = ((S ×ˢ S).filter (fun z => z.2.1 < z.1.1)).card := by
    refine Finset.card_bij (fun z _ => (z.2, z.1)) ?_ ?_ ?_
    · rintro ⟨x, y⟩ h; simp only [Finset.mem_filter, Finset.mem_product] at h ⊢; exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩
    · rintro ⟨x, y⟩ _ ⟨x', y'⟩ _ h; simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩
    · rintro ⟨x, y⟩ h; simp only [Finset.mem_filter, Finset.mem_product] at h
      exact ⟨(y, x), by simp only [Finset.mem_filter, Finset.mem_product]; exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩, rfl⟩
  have h2 : ∑ x ∈ S, j ≤ ∑ x ∈ S, ((S.filter (fun y => x.1 < y.1)).card + (S.filter (fun y => y.1 < x.1)).card) := by
    refine Finset.sum_le_sum fun x _ => ?_
    have h3 := h x.1
    have h4 := Finset.card_filter_add_card_filter_not (s := S) (fun y => y.1 = x.1)
    have h5 : S.filter (fun y => ¬ y.1 = x.1) ⊆ S.filter (fun y => x.1 < y.1) ∪ S.filter (fun y => y.1 < x.1) := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_union] at hy ⊢
      rcases lt_or_gt_of_ne hy.2 with h | h
      · exact Or.inr ⟨hy.1, h⟩
      · exact Or.inl ⟨hy.1, h⟩
    have h6 := (Finset.card_le_card h5).trans (Finset.card_union_le _ _)
    omega
  rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib] at h2
  have h3 : ((S ×ˢ S).filter (fun z => z.1.1 < z.2.1)).card = ∑ x ∈ S, (S.filter (fun y => x.1 < y.1)).card := by
    simp only [Finset.card_filter]; rw [Finset.sum_product]
  have h4 : ((S ×ˢ S).filter (fun z => z.2.1 < z.1.1)).card = ∑ x ∈ S, (S.filter (fun y => y.1 < x.1)).card := by
    simp only [Finset.card_filter]; rw [Finset.sum_product]
  omega

open Classical in
theorem sets_count {q m : ℕ} (i : Fin q) (j : ℕ) (hj : j ≤ m) (F : Finset (Finset (Fin q × Fin m)))
    (hF : ∀ S ∈ F, S.card = m ∧ (S.filter (fun x => x.1 = i)).card = m - j) :
    F.card ≤ (q * m * m) ^ j := by
  set P := (Finset.univ : Finset (Fin q × Fin m)).filter (fun x => x.1 = i) with hP
  have hPc : P.card = m := by
    have : P = ({i} : Finset (Fin q)) ×ˢ (Finset.univ : Finset (Fin m)) := by
      ext ⟨a, b⟩; simp [hP, eq_comm]
    rw [this, Finset.card_product]; simp
  have h1 : F.card ≤ (Finset.powersetCard j P ×ˢ Finset.powersetCard j (Finset.univ : Finset (Fin q × Fin m))).card := by
    refine Finset.card_le_card_of_injOn (fun S => (P \ S, S.filter (fun x => ¬ x.1 = i))) ?_ ?_
    · intro S hS
      obtain ⟨h1, h2⟩ := hF S hS
      have h3 := Finset.card_filter_add_card_filter_not (s := S) (fun x => x.1 = i)
      have h4 : P ∩ S = S.filter (fun x => x.1 = i) := by ext x; simp [hP, and_comm]
      have h5 := Finset.card_sdiff_add_card_inter P S
      rw [h4] at h5
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_powersetCard]
      exact ⟨⟨Finset.sdiff_subset, by omega⟩, Finset.subset_univ _, by omega⟩
    · intro S hS S' hS' he
      simp only [Prod.mk.injEq] at he
      ext x
      by_cases hx : x.1 = i
      · have := Finset.ext_iff.1 he.1 x
        simp only [hP, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, hx] at this
        tauto
      · have := Finset.ext_iff.1 he.2 x
        simp only [Finset.mem_filter, hx, not_false_eq_true, and_true] at this
        exact this
  refine h1.trans ?_
  rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hPc, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_pow, mul_comm]
  exact Nat.mul_le_mul (Nat.choose_le_pow _ _) (Nat.choose_le_pow _ _)

open Classical in
theorem core_prob (q m : ℕ) (hq : 2 ≤ q) (hm : 3 ≤ m)
    (H : ∀ j : ℕ, 1 ≤ j → j < m → ∃ β : ℝ, 0 ≤ β ∧ (q:ℝ) * m * ((q:ℝ) * m * m) ^ j * β < 1 ∧
      ((((m:ℝ)+1) ^ (j+1)) ^ j ≤ β * 2 ^ (j * (m - j)) ∨ ∀ c : ℕ, m * j ≤ 2 * c → (m:ℝ) ^ m ≤ β * 2 ^ c)) :
    ∃ ω : (Fin q × Fin m) × (Fin q × Fin m) → Bool, ∀ S : Finset (Fin q × Fin m), S.card = m →
      Acy (RDS ω S) → ∃ i, ∀ x ∈ S, x.1 = i := by
  by_contra hcon
  push Not at hcon
  haveI : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  let A : Finset (Fin q × Fin m) → Finset ((Fin q × Fin m) × (Fin q × Fin m) → Bool) :=
    fun S => Finset.univ.filter (fun ω => Acy (RDS ω S))
  let F : Fin q → ℕ → Finset (Finset (Fin q × Fin m)) := fun i j => Finset.univ.filter (fun S =>
    S.card = m ∧ (S.filter (fun x => x.1 = i)).card = m - j ∧ ∀ i', (S.filter (fun x => x.1 = i')).card ≤ m - j)
  set M := Fintype.card ((Fin q × Fin m) × (Fin q × Fin m)) with hM
  have hcov : (Finset.univ : Finset ((Fin q × Fin m) × (Fin q × Fin m) → Bool)) ⊆
      Finset.univ.biUnion (fun i => (Finset.Ico 1 m).biUnion (fun j => (F i j).biUnion A)) := by
    intro ω _
    obtain ⟨S, hS, hac, hmix⟩ := hcon ω
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin q)) (fun i => (S.filter (fun x => x.1 = i)).card)
      Finset.univ_nonempty
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (show 0 < S.card by omega)
    have h1 : 1 ≤ (S.filter (fun x => x.1 = i)).card :=
      le_trans (Finset.card_pos.2 ⟨x, by simp [hx]⟩) (hi x.1 (Finset.mem_univ _))
    have h2 : (S.filter (fun x => x.1 = i)).card < m := by
      obtain ⟨y, hy, hyi⟩ := hmix i
      exact lt_of_lt_of_eq (Finset.card_lt_card (Finset.filter_ssubset.2 ⟨y, hy, hyi⟩)) hS
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_Ico]
    refine ⟨i, m - (S.filter (fun x => x.1 = i)).card, by omega, S, ?_, by simp [A, hac]⟩
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hS, by omega, fun i' => ?_⟩
    have := hi i' (Finset.mem_univ _)
    omega
  have hcardN := (Finset.card_le_card hcov).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun i _ => Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => Finset.card_biUnion_le)))
  have hu : (Finset.univ : Finset ((Fin q × Fin m) × (Fin q × Fin m) → Bool)).card = 2 ^ M := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
  rw [hu] at hcardN
  have hR : (2:ℝ) ^ M ≤ ∑ i : Fin q, ∑ j ∈ Finset.Ico 1 m, ∑ S ∈ F i j, ((A S).card : ℝ) := by exact_mod_cast hcardN
  have hqm : (0:ℝ) < (q:ℝ) * m := by
    have : 0 < q * m := by positivity
    exact_mod_cast this
  have hin : ∀ i : Fin q, ∀ j ∈ Finset.Ico 1 m, ∑ S ∈ F i j, ((A S).card : ℝ) ≤ 1 / ((q:ℝ) * m) * 2 ^ M := by
    intro i j hj
    rw [Finset.mem_Ico] at hj
    obtain ⟨β, hβ, h1, h2⟩ := H j hj.1 hj.2
    have hS : ∀ S ∈ F i j, ((A S).card : ℝ) ≤ β * 2 ^ M := by
      intro S hS
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      obtain ⟨hSc, hSi, hSm⟩ := hS
      have hAS : ∀ ω ∈ A S, Acy (RDS ω S) := fun ω h => (Finset.mem_filter.1 h).2
      rcases h2 with h2 | h2
      · have h3 := run_bound S i (A S) hAS
        have h4 := Finset.card_filter_add_card_filter_not (s := S) (fun x => x.1 = i)
        have h5 : (S.filter (fun x => x.1 ≠ i)).card = j := by
          have : (S.filter (fun x => x.1 ≠ i)).card = (S.filter (fun x => ¬ x.1 = i)).card := rfl
          omega
        rw [h5, hSi, show m + 1 - (m - j) = j + 1 by omega] at h3
        have h6 : ((A S).card : ℝ) * 2 ^ (j * (m - j)) ≤ (((m:ℝ)+1) ^ (j+1)) ^ j * 2 ^ M := by exact_mod_cast h3
        have h7 : (0:ℝ) < 2 ^ (j * (m - j)) := by positivity
        have h8 := mul_le_mul_of_nonneg_right h2 (show (0:ℝ) ≤ 2 ^ M by positivity)
        refine le_of_mul_le_mul_right ?_ h7
        calc _ ≤ _ := h6
          _ ≤ _ := h8
          _ = _ := by ring
      · have h3 := ord_bound S (A S) hAS
        have h4 := cross_count S j (by omega) (by rw [hSc]; exact hSm)
        rw [hSc] at h3 h4
        have h2 := h2 _ h4
        set c := ((S ×ˢ S).filter (fun z => z.1.1 < z.2.1)).card
        have h6 : ((A S).card : ℝ) * 2 ^ c ≤ (m:ℝ) ^ m * 2 ^ M := by exact_mod_cast h3
        have h7 : (0:ℝ) < 2 ^ c := by positivity
        have h8 := mul_le_mul_of_nonneg_right h2 (show (0:ℝ) ≤ 2 ^ M by positivity)
        refine le_of_mul_le_mul_right ?_ h7
        calc _ ≤ _ := h6
          _ ≤ _ := h8
          _ = _ := by ring
    have hFc : ((F i j).card : ℝ) ≤ ((q:ℝ) * m * m) ^ j := by
      have := sets_count i j hj.2.le (F i j) (by
        intro S hS
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hS
        exact ⟨hS.1, hS.2.1⟩)
      exact_mod_cast this
    calc ∑ S ∈ F i j, ((A S).card : ℝ) ≤ ∑ S ∈ F i j, β * 2 ^ M := Finset.sum_le_sum hS
      _ = (F i j).card * β * 2 ^ M := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 1 / ((q:ℝ) * m) * 2 ^ M := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [le_div_iff₀ hqm]
        have := mul_le_mul_of_nonneg_right hFc hβ
        nlinarith
  have hfin := hR.trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum (hin i))
  rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, Nat.card_Ico,
    Nat.cast_sub (by omega)] at hfin
  have h2M : (0:ℝ) < 2 ^ M := by positivity
  have hqp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hmp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have : (q:ℝ) * (((m:ℝ) - (1:ℕ)) * (1 / ((q:ℝ) * m) * 2 ^ M)) = (1 - 1 / m) * 2 ^ M := by
    field_simp; simp
  rw [this] at hfin
  have : 0 < 1 / (m:ℝ) * 2 ^ M := by positivity
  nlinarith

open Classical in
theorem core_exists (q m : ℕ) (hq : 2 ≤ q) (hm : 3 ≤ m)
    (H : ∀ j : ℕ, 1 ≤ j → j < m → ∃ β : ℝ, 0 ≤ β ∧ (q:ℝ) * m * ((q:ℝ) * m * m) ^ j * β < 1 ∧
      ((((m:ℝ)+1) ^ (j+1)) ^ j ≤ β * 2 ^ (j * (m - j)) ∨ ∀ c : ℕ, m * j ≤ 2 * c → (m:ℝ) ^ m ≤ β * 2 ^ c)) :
    ∃ C, CoreOK q m C := by
  obtain ⟨ω, hω⟩ := core_prob q m hq hm H
  let enc : Fin q × Fin m → ℕ := fun a => a.1 + q * a.2
  have emod : ∀ a, enc a % q = a.1 := by
    intro a; simp only [enc]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.1.2]
  have ediv : ∀ a, enc a / q = a.2 := by
    intro a; simp only [enc]
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt a.1.2, zero_add]
  have einj : Function.Injective enc := by
    intro a b h
    have h1 := emod a
    have h2 := ediv a
    rw [h, emod] at h1
    rw [h, ediv] at h2
    exact Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm)
  have esurj : ∀ x < q * m, ∃ a, enc a = x := by
    intro x hx
    exact ⟨(⟨x % q, Nat.mod_lt _ (by omega)⟩, ⟨x / q, Nat.div_lt_of_lt_mul hx⟩), Nat.mod_add_div x q⟩
  refine ⟨fun x y => ∃ a b, enc a = x ∧ enc b = y ∧ RD ω a b, ?_, ?_⟩
  · intro x y hx hy hxy
    obtain ⟨a, rfl⟩ := esurj x hx
    obtain ⟨b, rfl⟩ := esurj y hy
    rw [emod, emod] at hxy
    have hab : a.1 ≠ b.1 := fun h => hxy (by rw [h])
    have e1 : (∃ a' b', enc a' = enc a ∧ enc b' = enc b ∧ RD ω a' b') ↔ RD ω a b :=
      ⟨fun ⟨a', b', h1, h2, h3⟩ => by rw [einj h1, einj h2] at h3; exact h3, fun h => ⟨a, b, rfl, rfl, h⟩⟩
    have e2 : (∃ a' b', enc a' = enc b ∧ enc b' = enc a ∧ RD ω a' b') ↔ RD ω b a :=
      ⟨fun ⟨a', b', h1, h2, h3⟩ => by rw [einj h1, einj h2] at h3; exact h3, fun h => ⟨b, a, rfl, rfl, h⟩⟩
    beta_reduce
    rw [e1, e2]
    unfold RD
    rcases lt_or_gt_of_ne hab with h | h
    · cases h' : ω (a, b) <;> simp [hab, hab.symm, h, h.not_gt, h']
    · cases h' : ω (b, a) <;> simp [hab, hab.symm, h, h.not_gt, h']
  · intro S hS hSc hac
    have himg : (Finset.univ.filter (fun a => enc a ∈ S)).image enc = S := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, h, rfl⟩; exact h
      · intro h
        obtain ⟨a, rfl⟩ := esurj x (Finset.mem_range.1 (hS h))
        exact ⟨a, h, rfl⟩
    obtain ⟨i, hi⟩ := hω (Finset.univ.filter (fun a => enc a ∈ S)) (by
      have hh := Finset.card_image_of_injective (Finset.univ.filter (fun a => enc a ∈ S)) einj
      rw [himg, hSc] at hh; exact hh.symm) (by
      refine Acy.comap enc ?_ hac
      rintro a b ⟨h1, h2, h3⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h2 h3
      refine ⟨?_, h2, h3⟩
      by_cases hab : a.1 = b.1
      · right
        rcases h1 with h | h | h
        · simp only [enc]; rw [h.2, hab]; ring
        · exact absurd h.1 (by rw [hab]; exact lt_irrefl _)
        · exact absurd h.1 (by rw [hab]; exact lt_irrefl _)
      · left
        exact ⟨⟨a, b, rfl, rfl, h1⟩, by rw [emod, emod]; exact fun h => hab (Fin.ext h)⟩)
    refine ⟨i, fun x hx => ?_⟩
    obtain ⟨a, rfl⟩ := esurj x (Finset.mem_range.1 (hS hx))
    rw [emod, hi a (by simp [hx])]

theorem ext_orient {n : ℕ} {D : Fin n → Fin n → Prop} {G J : SimpleGraph (Fin n)} (hJ : J ≤ G)
    (hD : Orientation J D) : Orientation G (fun u w => D u w ∨ (G.Adj u w ∧ ¬ J.Adj u w ∧ u < w)) := by
  intro u w
  have h1 := hD u w
  have h2 : J.Adj u w → G.Adj u w := fun h => hJ h
  have h3 : J.Adj w u ↔ J.Adj u w := J.adj_comm w u
  have h4 : G.Adj w u ↔ G.Adj u w := G.adj_comm w u
  have h5 : G.Adj u w → u ≠ w := fun h => h.ne
  clear hD hJ
  rcases lt_trichotomy u w with h6 | h6 | h6
  · have := h6.not_gt; tauto
  · tauto
  · have := h6.not_gt; tauto

open Classical in
theorem fib_count (n : ℕ) (Q : ℕ → ℕ → Prop) :
    ((Finset.univ : Finset (Fin (n+1) × Fin (n+1))).filter (fun z => Q z.1 z.2)).card =
      ∑ y ∈ Finset.range (n+1), ((Finset.range (n+1)).filter (fun x => Q x y)).card := by
  rw [Finset.card_filter, Fintype.sum_prod_type_right]
  rw [← Fin.sum_univ_eq_sum_range (fun y => ((Finset.range (n+1)).filter (fun x => Q x y)).card)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.card_filter, ← Fin.sum_univ_eq_sum_range (fun x => if Q x y then 1 else 0)]

open Classical in
theorem count_J (q m n : ℕ) (hq : 2 ≤ q) (hm : 3 ≤ m) (hn : q * m ≤ n) :
    2 * ((Finset.univ : Finset (Fin (n+1) × Fin (n+1))).filter (fun z => LL q n (PJ q m) z.1 z.2)).card ≤
      2 * ((2 * q - 1) * n) + (q * m) ^ 2 + 4 * q := by
  have hqm : 3 * q ≤ q * m := by nlinarith
  rw [fib_count n (LL q n (PJ q m)), Finset.sum_range_succ]
  have h1 : ((Finset.range (n+1)).filter (fun x => LL q n (PJ q m) x n)).card ≤ 2 * q := by
    have : (Finset.range (n+1)).filter (fun x => LL q n (PJ q m) x n) ⊆ Finset.range q ∪ Finset.Ico (n - q) n := by
      intro x hx
      rw [Finset.mem_filter, Finset.mem_range] at hx
      obtain ⟨hx0, hx1⟩ := hx
      unfold LL at hx1
      rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      omega
    refine (Finset.card_le_card this).trans ((Finset.card_union_le _ _).trans ?_)
    rw [Finset.card_range, Nat.card_Ico]; omega
  have h2 : ∀ y ∈ Finset.range n, ((Finset.range (n+1)).filter (fun x => LL q n (PJ q m) x y)).card ≤
      (if y < q * m then y else 0) + (2 * q - 1) := by
    intro y hy
    rw [Finset.mem_range] at hy
    by_cases hyq : y < q * m
    · have : (Finset.range (n+1)).filter (fun x => LL q n (PJ q m) x y) ⊆ Finset.range y := by
        intro x hx
        rw [Finset.mem_filter] at hx
        rw [Finset.mem_range]
        exact hx.2.1
      have := Finset.card_le_card this
      rw [Finset.card_range] at this
      rw [if_pos hyq]; omega
    · have hr : y % q < q := Nat.mod_lt _ (by omega)
      have : (Finset.range (n+1)).filter (fun x => LL q n (PJ q m) x y) ⊆
          insert (y - q) (((Finset.range (2 * q)).erase (y % q)).erase (y % q + q)) := by
        intro x hx
        rw [Finset.mem_filter, Finset.mem_range] at hx
        obtain ⟨hx0, hx1⟩ := hx
        unfold LL PJ at hx1
        simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_range]
        rcases hx1.2 with h | h | h
        · left; omega
        · omega
        · right
          refine ⟨?_, ?_, by omega⟩
          · intro hc; apply h.2.1; rw [hc, Nat.add_mod_right, Nat.mod_mod]
          · intro hc; apply h.2.1; rw [hc, Nat.mod_mod]
      have h3 := (Finset.card_le_card this).trans (Finset.card_insert_le _ _)
      rw [Finset.card_erase_of_mem (by simp only [Finset.mem_erase, Finset.mem_range]; omega),
        Finset.card_erase_of_mem (by simp only [Finset.mem_range]; omega), Finset.card_range] at h3
      rw [if_neg hyq]; omega
  have h3 := Finset.sum_le_sum h2
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.sum_filter] at h3
  have h4 : ∑ y ∈ (Finset.range n).filter (fun y => y < q * m), y ≤ ∑ y ∈ Finset.range (q * m), y := by
    refine Finset.sum_le_sum_of_subset ?_
    intro y hy; simp only [Finset.mem_filter] at hy; simpa using hy.2
  have h5 := Finset.sum_range_id_mul_two (q * m)
  have h6 : q * m * (q * m - 1) ≤ (q * m) ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_left _ (by omega)
  have h7 : n * (2 * q - 1) = (2 * q - 1) * n := mul_comm _ _
  omega

open Classical in
theorem count_G (q n : ℕ) (hq : 2 ≤ q) :
    (q - 1) * (n * (n - 1)) ≤
      2 * (q * ((Finset.univ : Finset (Fin (n+1) × Fin (n+1))).filter (fun z => LL q n (fun _ _ => True) z.1 z.2)).card) := by
  rw [fib_count n (LL q n (fun _ _ => True)), Finset.sum_range_succ]
  have h2 : ∀ y ∈ Finset.range n, (q - 1) * y ≤ q * ((Finset.range (n+1)).filter (fun x => LL q n (fun _ _ => True) x y)).card := by
    intro y hy
    rw [Finset.mem_range] at hy
    have h1 := Finset.card_filter_add_card_filter_not (s := Finset.range y) (fun x => x % q = y % q)
    have h3 : ((Finset.range y).filter (fun x => x % q = y % q)).card ≤ (Finset.range (y / q)).card := by
      refine Finset.card_le_card_of_injOn (fun x => x / q) ?_ ?_
      · intro x hx
        simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hx
        have := res_gap hx.2.symm hx.1
        have h4 := Nat.div_le_div_right (c := q) this
        rw [Nat.add_div_right _ (by omega)] at h4
        simp only [Finset.coe_range, Set.mem_Iio]; omega
      · intro x hx x' hx' he
        simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hx hx' he
        have h1 := Nat.div_add_mod x q
        have h2 := Nat.div_add_mod x' q
        rw [he, hx.2, ← hx'.2] at h1
        omega
    have h4 : (Finset.range y).filter (fun x => ¬ x % q = y % q) ⊆ (Finset.range (n+1)).filter (fun x => LL q n (fun _ _ => True) x y) := by
      intro x hx
      rw [Finset.mem_filter, Finset.mem_range] at hx
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hx.1, Or.inr (Or.inr ⟨hy, hx.2, trivial⟩)⟩
    have h5 := Finset.card_le_card h4
    rw [Finset.card_range] at h1 h3
    have h6 := Nat.mul_div_le y q
    have h7 : q * y ≤ q * (y / q) + q * ((Finset.range (n+1)).filter (fun x => LL q n (fun _ _ => True) x y)).card := by
      rw [← mul_add]; exact Nat.mul_le_mul_left _ (by omega)
    have h8 : (q - 1) * y = q * y - y := by rw [Nat.sub_mul, one_mul]
    omega
  have h3 := Finset.sum_le_sum h2
  rw [← Finset.mul_sum, ← Finset.mul_sum] at h3
  have h5 := Finset.sum_range_id_mul_two n
  rw [← h5]
  calc (q - 1) * ((∑ i ∈ Finset.range n, i) * 2) = 2 * ((q - 1) * ∑ i ∈ Finset.range n, i) := by ring
    _ ≤ _ := by
      refine Nat.mul_le_mul_left _ (h3.trans (Nat.mul_le_mul_left _ (by omega)))

open Classical in
theorem dichr_between (q m n : ℕ) (C : ℕ → ℕ → Prop) (hq : 2 ≤ q) (hm : 3 ≤ m) (hn : q * m ≤ n) (hC : CoreOK q m C)
    (G : SimpleGraph (Fin (n+1))) (h1 : gr q n (PJ q m) ≤ G) (h2 : G ≤ gr q n (fun _ _ => True)) :
    HasDichromaticNumber G (q+1) := by
  constructor
  · intro D hD
    refine full_col q n (by omega) (fun _ _ => True) (fun x : Fin (n+1) => (x:ℕ)) (fun a b h => Fin.ext h) (fun x => by omega) D
      (fun x y h h' => (hD x y).2 ⟨h, h'⟩) ?_
    intro x y h
    exact h2 ((hD x y).1.2 (Or.inl h))
  · intro q' hq'
    by_contra hlt
    push Not at hlt
    have hO := DN_orient q m n C hq hm hn hC
    obtain ⟨c, hc⟩ := hq' _ (ext_orient h1 hO)
    apply DN_not q m n C hq hm hn hC
    refine ⟨fun x => Fin.castLE (by omega) (c x), fun v hv => hc v (Relation.TransGen.mono ?_ _ _ hv)⟩
    rintro x y ⟨h3, h4⟩
    exact ⟨Or.inl h3, by simpa using h4⟩

open Classical in
theorem member (q m n e : ℕ) (C : ℕ → ℕ → Prop) (hq : 2 ≤ q) (hm : 3 ≤ m) (hn : q * m ≤ n) (hC : CoreOK q m C)
    (h1 : ((Finset.univ : Finset (Fin (n+1) × Fin (n+1))).filter (fun z => LL q n (PJ q m) z.1 z.2)).card ≤ e)
    (h2 : e ≤ ((Finset.univ : Finset (Fin (n+1) × Fin (n+1))).filter (fun z => LL q n (fun _ _ => True) z.1 z.2)).card) :
    ∃ r ∈ deletionCounts e (q+1),
      ((Finset.univ : Finset (Fin (n+1) × Fin (n+1))).filter (fun z => LL q n (PJ q m) z.1 z.2)).card + r = e := by
  have a1 := arcs_eq (gr_orient q n (PJ q m))
  have a2 := arcs_eq (gr_orient q n (fun _ _ => True))
  have hle : gr q n (PJ q m) ≤ gr q n (fun _ _ => True) := by
    intro x y h
    rcases h with h | h
    · exact Or.inl ⟨h.1, h.2.imp id (Or.imp id fun h => ⟨h.1, h.2.1, trivial⟩)⟩
    · exact Or.inr ⟨h.1, h.2.imp id (Or.imp id fun h => ⟨h.1, h.2.1, trivial⟩)⟩
  rw [← a1] at h1 ⊢
  rw [← a2] at h2
  rw [Set.ncard_eq_toFinset_card'] at h1 h2
  obtain ⟨u, hu1, hu2, hu3⟩ := Finset.exists_subsuperset_card_eq
    (Set.toFinset_subset_toFinset.2 (SimpleGraph.edgeSet_subset_edgeSet.2 hle)) h1 h2
  have hu2' : (u : Set (Sym2 (Fin (n+1)))) ⊆ (gr q n (fun _ _ => True)).edgeSet := by
    intro x hx; simpa using hu2 hx
  have hu1' : (gr q n (PJ q m)).edgeSet ⊆ u := by
    intro x hx; exact hu1 (by simpa using hx)
  have hE : (SimpleGraph.fromEdgeSet (u : Set (Sym2 (Fin (n+1))))).edgeSet = u := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.fromEdgeSet_adj]
      refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
      exact ((SimpleGraph.mem_edgeSet _).1 (hu2' h)).ne
  set G := SimpleGraph.fromEdgeSet (u : Set (Sym2 (Fin (n+1)))) with hG
  have hJG : gr q n (PJ q m) ≤ G := SimpleGraph.edgeSet_subset_edgeSet.1 (by rw [hE]; exact hu1')
  have hGG : G ≤ gr q n (fun _ _ => True) := SimpleGraph.edgeSet_subset_edgeSet.1 (by rw [hE]; exact hu2')
  have h1' : (gr q n (PJ q m)).edgeSet.ncard ≤ e := by rw [Set.ncard_eq_toFinset_card']; exact h1
  refine ⟨e - (gr q n (PJ q m)).edgeSet.ncard, ⟨n+1, G, gr q n (PJ q m), ?_, ⟨?_, ?_⟩, hJG, ?_, ?_⟩, ?_⟩
  · rw [hE, Set.ncard_coe_finset, hu3]
  · exact dichr_between q m n C hq hm hn hC G hJG hGG
  · intro v
    have hmem : q ∈ {q' : ℕ | ∀ D : {w : Fin (n+1) | w ≠ v} → {w : Fin (n+1) | w ≠ v} → Prop,
        Orientation (G.induce {w : Fin (n+1) | w ≠ v}) D → Dicolorable D q'} := by
      intro D hD
      refine del_col (V := {w : Fin (n+1) // w ∈ {w : Fin (n+1) | w ≠ v}}) q n (by omega) (fun _ _ => True) (fun x => ((x.1 : Fin (n+1)) : ℕ)) (fun a b h => Subtype.ext (Fin.ext h))
        (fun x => by have := x.1.2; omega) D
        (fun x y h h' => (hD x y).2 ⟨h, h'⟩) ?_ v (by omega) (fun x h => x.2 (Fin.ext h))
      intro x y h
      exact hGG ((hD x y).1.2 (Or.inl h))
    refine ⟨sInf {q' : ℕ | ∀ D : {w : Fin (n+1) | w ≠ v} → {w : Fin (n+1) | w ≠ v} → Prop,
        Orientation (G.induce {w : Fin (n+1) | w ≠ v}) D → Dicolorable D q'}, ?_, ?_, ?_⟩
    · exact Nat.lt_succ_of_le (Nat.sInf_le hmem)
    · exact Nat.sInf_mem ⟨q, hmem⟩
    · intro x hx; exact Nat.sInf_le hx
  · exact dichr_between q m n C hq hm hn hC _ le_rfl hle
  · omega
  · omega

theorem num_small (ε L l m j : ℝ) (hε : 0 < ε) (hj : 1 ≤ j) (hl : 1 ≤ l) (hL : 1 ≤ L) (hm : (2 + ε) * L ≤ m)
    (h16 : 16 * l ≤ ε * L) (hs : j * l ≤ ε * L / 8) :
    L + l + (L + l + l) * j + l * (j + 1) * j < j * (m - j) := by
  have h1 : j * ((2 + ε) * L) ≤ j * m := mul_le_mul_of_nonneg_left hm (by linarith)
  have h2 : L ≤ j * L := by nlinarith
  have h3 : l ≤ j * l := by nlinarith
  have h4 : j * j ≤ j * (j * l) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith); nlinarith
  have h5 : j * (j * l) ≤ j * (ε * L / 8) := mul_le_mul_of_nonneg_left hs (by linarith)
  have h6 : j * (16 * l) ≤ j * (ε * L) := mul_le_mul_of_nonneg_left h16 (by linarith)
  have h7 : 0 < j * (ε * L) := by positivity
  nlinarith

theorem num_large (ε L l m j : ℝ) (hε : 0 < ε) (hj : 1 ≤ j) (hl : 1 ≤ l) (hL : 1 ≤ L) (hm : (2 + ε) * L ≤ m)
    (hm2 : m ≤ (2 + ε) * L + 1)
    (h16 : 16 * l ≤ ε * L) (h32 : 32 * (4 + ε) * l ^ 2 ≤ ε ^ 2 * L) (hs : ε * L / 8 < j * l) :
    L + l + (L + l + l) * j + l * m < m * j / 2 := by
  have h1 : j * ((2 + ε) * L) ≤ j * m := mul_le_mul_of_nonneg_left hm (by linarith)
  have h3 : l ≤ j * l := by nlinarith
  have h6 : j * (16 * l) ≤ j * (ε * L) := mul_le_mul_of_nonneg_left h16 (by linarith)
  have h7 : l * m ≤ l * ((3 + ε) * L) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h8 : L ≤ l * L := by nlinarith
  have h9 : (4 + ε) * l < j * ε * (5/16) := by
    have a1 : ε * (ε * L / 8) < ε * (j * l) := mul_lt_mul_of_pos_left hs hε
    have a2 : l * ((4 + ε) * l) < l * (j * ε * (5/16)) := by nlinarith
    exact lt_of_mul_lt_mul_left a2 (by linarith)
  have h10 : (4 + ε) * l * L < j * ε * (5/16) * L := mul_lt_mul_of_pos_right h9 (by linarith)
  nlinarith

theorem pw2 (a : ℝ) (j : ℕ) : ((2:ℝ) ^ a) ^ j = (2:ℝ) ^ (a * j) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]

theorem num_H (ε L l : ℝ) (q m : ℕ) (hε : 0 < ε) (hl : 1 ≤ l) (hL : 1 ≤ L)
    (hq : (q:ℝ) = 2 ^ L) (hml : (m:ℝ) + 1 = 2 ^ l) (hm : (2 + ε) * L ≤ m) (hm2 : (m:ℝ) ≤ (2 + ε) * L + 1)
    (h16 : 16 * l ≤ ε * L) (h32 : 32 * (4 + ε) * l ^ 2 ≤ ε ^ 2 * L) :
    ∀ j : ℕ, 1 ≤ j → j < m → ∃ β : ℝ, 0 ≤ β ∧ (q:ℝ) * m * ((q:ℝ) * m * m) ^ j * β < 1 ∧
      ((((m:ℝ)+1) ^ (j+1)) ^ j ≤ β * 2 ^ (j * (m - j)) ∨ ∀ c : ℕ, m * j ≤ 2 * c → (m:ℝ) ^ m ≤ β * 2 ^ c) := by
  intro j hj hjm
  have hjR : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hmle : (m:ℝ) ≤ 2 ^ l := by linarith
  have hm0 : (0:ℝ) ≤ m := by positivity
  have base : (q:ℝ) * m * ((q:ℝ) * m * m) ^ j ≤ (2:ℝ) ^ (L + l + (L + l + l) * j) := by
    have : (2:ℝ) ^ (L + l + (L + l + l) * j) = (2:ℝ)^L * 2^l * ((2:ℝ)^L * 2^l * 2^l) ^ j := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num), pw2, ← Real.rpow_add (by norm_num)]
    rw [this, hq]
    gcongr
  have base0 : 0 ≤ (q:ℝ) * m * ((q:ℝ) * m * m) ^ j := by positivity
  rcases le_or_gt ((j:ℝ) * l) (ε * L / 8) with hs | hs
  · have key := num_small ε L l m j hε hjR hl hL hm h16 hs
    refine ⟨(((m:ℝ)+1) ^ (j+1)) ^ j / 2 ^ (j * (m - j)), by positivity, ?_, Or.inl ?_⟩
    · have e1 : (((m:ℝ)+1) ^ (j+1)) ^ j = (2:ℝ) ^ (l * (j+1) * j) := by
        rw [hml, pw2, pw2]; push_cast; rfl
      have e2 : (2:ℝ) ^ (j * (m - j)) = (2:ℝ) ^ ((j:ℝ) * ((m:ℝ) - j)) := by
        rw [← Real.rpow_natCast]; push_cast [Nat.cast_sub hjm.le]; rfl
      rw [e1, e2, ← mul_div_assoc, div_lt_one (by positivity)]
      calc _ ≤ (2:ℝ) ^ (L + l + (L + l + l) * j) * (2:ℝ) ^ (l * (j+1) * j) :=
            mul_le_mul_of_nonneg_right base (by positivity)
        _ = (2:ℝ) ^ (L + l + (L + l + l) * j + l * (j+1) * j) := by rw [← Real.rpow_add (by norm_num)]
        _ < _ := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) key
    · rw [div_mul_cancel₀ _ (by positivity)]
  · have key := num_large ε L l m j hε hjR hl hL hm hm2 h16 h32 hs
    refine ⟨(m:ℝ) ^ m / (2:ℝ) ^ ((m:ℝ) * j / 2), by positivity, ?_, Or.inr ?_⟩
    · rw [← mul_div_assoc, div_lt_one (by positivity)]
      have e1 : (m:ℝ) ^ m ≤ (2:ℝ) ^ (l * m) := by
        rw [← pw2]; exact pow_le_pow_left₀ hm0 hmle _
      calc _ ≤ (2:ℝ) ^ (L + l + (L + l + l) * j) * (2:ℝ) ^ (l * m) :=
            mul_le_mul base e1 (by positivity) (by positivity)
        _ = (2:ℝ) ^ (L + l + (L + l + l) * j + l * m) := by rw [← Real.rpow_add (by norm_num)]
        _ < _ := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) key
    · intro c hc
      have hcR : (m:ℝ) * j ≤ 2 * c := by exact_mod_cast hc
      have : (2:ℝ) ^ ((m:ℝ) * j / 2) ≤ 2 ^ c := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left this (by positivity)

theorem asym (ε : ℝ) (hε : 0 < ε) : ∃ L0 : ℝ, 1 ≤ L0 ∧ ∀ L : ℝ, L0 ≤ L → ∀ m : ℝ, 1 ≤ m → m ≤ (2 + ε) * L + 1 →
    32 * (4 + ε) * (Real.logb 2 (m + 1)) ^ 2 ≤ ε ^ 2 * L := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c := ε ^ 2 * (Real.log 2) ^ 2 / (32 * (4 + ε) ^ 2) with hc
  have hcpos : 0 < c := by positivity
  have h := (Real.isLittleO_pow_log_id_atTop (n := 2)).def hcpos
  obtain ⟨Y, hY⟩ := Filter.eventually_atTop.1 h
  refine ⟨max 1 Y, le_max_left _ _, ?_⟩
  intro L hL m hm1 hm
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hy1 : m + 1 ≤ (4 + ε) * L := by nlinarith
  have hyY : Y ≤ (4 + ε) * L := ((le_max_right _ _).trans hL).trans (by nlinarith)
  have h1 := hY _ hyY
  simp only [id, Real.norm_eq_abs] at h1
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at h1
  have h2 : Real.log (m + 1) ≤ Real.log ((4 + ε) * L) := Real.log_le_log (by linarith) hy1
  have h3 : 0 ≤ Real.log (m + 1) := Real.log_nonneg (by linarith)
  have h4 : Real.log (m+1) ^ 2 ≤ c * ((4 + ε) * L) := (pow_le_pow_left₀ h3 h2 2).trans h1
  unfold Real.logb
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  calc 32 * (4 + ε) * Real.log (m+1) ^ 2 ≤ 32 * (4 + ε) * (c * ((4 + ε) * L)) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = ε ^ 2 * L * Real.log 2 ^ 2 := by rw [hc]; field_simp

set_option maxHeartbeats 2000000 in
theorem num_final (ε η ε1 k La m s e j : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (hηε : η ≤ ε) (hε1 : ε1 = η / 8)
    (hk : 3 ≤ k) (hLa : 100 / η ≤ La) (hm0 : 0 ≤ m) (hm : m ≤ (2 + ε1) * La + 1)
    (he : (2 + ε) * k ^ 2 * La ^ 2 ≤ e) (hs0 : 0 ≤ s) (hs : s ^ 2 ≤ 4 * e)
    (hj : 2 * j ≤ 2 * ((2 * k - 3) * (s + 2 + k * m)) + (k * m) ^ 2 + 4 * k) :
    j ≤ (2 * k - 3) * s + (2 + ε) * k ^ 2 * La ^ 2 ∧ j ≤ e := by
  have hη100 : 100 ≤ η * La := by rwa [div_le_iff₀ hη, mul_comm] at hLa
  have hLa0 : 0 < La := lt_of_lt_of_le (by positivity) hLa
  have hLa100 : 100 ≤ La := by nlinarith
  have hm2 : m ^ 2 / 2 + 2 * m + 6 ≤ (2 + η / 2) * La ^ 2 := by
    have h1 : m ^ 2 ≤ ((2 + ε1) * La + 1) ^ 2 := pow_le_pow_left₀ hm0 hm 2
    have h2 : 100 * La ≤ η * La * La := mul_le_mul_of_nonneg_right hη100 hLa0.le
    have h3 : ε1 * La ≤ La / 8 := by rw [hε1]; nlinarith
    have h4 : ε1 * ε1 * La ^ 2 ≤ η / 64 * La ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity); rw [hε1]; nlinarith
    have h5 : ε1 * La ^ 2 = η / 8 * La ^ 2 := by rw [hε1]
    nlinarith
  have hk2 : k ≤ k ^ 2 := by nlinarith
  have hJ : j ≤ (2 * k - 3) * s + k ^ 2 * (m ^ 2 / 2 + 2 * m + 6) := by
    have h1 : 0 ≤ k * m := by positivity
    nlinarith
  have hJ2 : j ≤ (2 * k - 3) * s + (2 + η / 2) * (k ^ 2 * La ^ 2) := by
    have := mul_le_mul_of_nonneg_left hm2 (show 0 ≤ k ^ 2 by positivity)
    nlinarith
  have hB : 0 < k ^ 2 * La ^ 2 := by positivity
  set B := k ^ 2 * La ^ 2 with hBdef
  have he' : (2 + ε) * B ≤ e := by rw [hBdef]; linarith
  constructor
  · have : (2 + η / 2) * B ≤ (2 + ε) * B := mul_le_mul_of_nonneg_right (by linarith) hB.le
    have h2 : (2 + ε) * k ^ 2 * La ^ 2 = (2 + ε) * B := by rw [hBdef]; ring
    rw [h2]; linarith
  · have he0 : 0 < e := lt_of_lt_of_le (by nlinarith) he'
    have hBe : (2 + η) * B ≤ e := le_trans (mul_le_mul_of_nonneg_right (by linarith) hB.le) he'
    set t := Real.sqrt e with ht
    have ht2 : t ^ 2 = e := Real.sq_sqrt he0.le
    have ht0 : 0 ≤ t := Real.sqrt_nonneg _
    have hst : s ≤ 2 * t := by
      apply le_of_sq_le_sq _ (by positivity); rw [mul_pow, ht2]; linarith
    have hkt : k * La ≤ t := by
      apply Real.le_sqrt_of_sq_le; rw [mul_pow]; nlinarith
    have h1 : (2 * k - 3) * s ≤ 4 * k * t := by
      have h6 : (2 * k - 3) * s ≤ (2 * k) * s := mul_le_mul_of_nonneg_right (by linarith) hs0
      have h7 : (2 * k) * s ≤ (2 * k) * (2 * t) := mul_le_mul_of_nonneg_left hst (by linarith)
      linarith
    have h2 : 100 * k ≤ η * t := by
      have : k * 100 ≤ k * (η * La) := mul_le_mul_of_nonneg_left hη100 (by linarith)
      nlinarith
    have h3 : 100 * k * t ≤ η * e := by
      have h6 := mul_le_mul_of_nonneg_right h2 ht0
      have h7 : η * t * t = η * e := by rw [← ht2]; ring
      linarith
    have h4 : (2 + η / 2) * B ≤ (1 - η / 6) * e := by
      have : (1 - η / 6) * ((2 + η) * B) ≤ (1 - η / 6) * e := mul_le_mul_of_nonneg_left hBe (by linarith)
      have h5 : 2 + η / 2 ≤ (1 - η / 6) * (2 + η) := by nlinarith
      have := mul_le_mul_of_nonneg_right h5 hB.le
      rw [mul_assoc] at this
      linarith
    have h8 : 0 < η * e := by positivity
    have h9 : (1 - η / 6) * e = e - η * e / 6 := by ring
    rw [h9] at h4
    linarith

set_option maxHeartbeats 2000000 in
theorem part_two : ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, 3 ≤ k₀ ∧ ∀ k e : ℕ, k₀ ≤ k →
      (2 + ε) * (k : ℝ)^2 * (Real.log k / Real.log 2)^2 ≤ (e : ℝ) →
      ∃ r : ℕ, IsGreatest (deletionCounts e k) r ∧
        (e : ℝ) - (r : ℝ) ≤
          (2 * (k : ℝ) - 3) * Real.sqrt (2 * ((k : ℝ) - 1) * e / ((k : ℝ) - 2)) +
            (2 + ε) * (k : ℝ)^2 * (Real.log k / Real.log 2)^2 := by
  classical
  intro ε hε
  set η := min ε 1 with hη
  have hη0 : 0 < η := lt_min hε one_pos
  set ε1 := η / 8 with hε1
  have hε10 : 0 < ε1 := by positivity
  obtain ⟨L0, hL01, hL0⟩ := asym ε1 hε10
  set L1 := max L0 (100 / η) with hL1
  refine ⟨⌈(2:ℝ) ^ L1⌉₊ + 3, by omega, ?_⟩
  intro k e hk he
  obtain ⟨q, rfl⟩ : ∃ q, k = q + 1 := ⟨k - 1, by omega⟩
  have hq2 : 2 ≤ q := by omega
  have hqR2 : (2:ℝ) ≤ q := by exact_mod_cast hq2
  have hqL1 : (2:ℝ) ^ L1 ≤ q := (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈(2:ℝ) ^ L1⌉₊ ≤ q by omega))
  set L := Real.logb 2 q with hL
  have hqL : (q:ℝ) = 2 ^ L := (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
  have hLL1 : L1 ≤ L := by
    rw [hL, Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]; exact hqL1
  have hLL0 : L0 ≤ L := (le_max_left _ _).trans hLL1
  have hL1' : 1 ≤ L := hL01.trans hLL0
  set La := Real.log ((q+1 : ℕ):ℝ) / Real.log 2 with hLa
  have hLLa : L ≤ La := by
    rw [hL, hLa]
    exact Real.logb_le_logb_of_le (by norm_num) (by linarith) (by push_cast; linarith)
  have hLa100 : 100 / η ≤ La := ((le_max_right _ _).trans hLL1).trans hLLa
  set m := ⌈(2 + ε1) * L⌉₊ with hm
  have hm1 : (2 + ε1) * L ≤ m := Nat.le_ceil _
  have hm2 : (m:ℝ) ≤ (2 + ε1) * L + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hm3 : 3 ≤ m := by
    have : (2:ℝ) < m := by nlinarith
    exact_mod_cast this
  have hm3R : (3:ℝ) ≤ m := by exact_mod_cast hm3
  set l := Real.logb 2 ((m:ℝ) + 1) with hl
  have hl32 := hL0 L hLL0 m (by linarith) hm2
  rw [← hl] at hl32
  have hl1 : 1 ≤ l := by
    rw [hl, Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]; simp; linarith
  have hl16 : 16 * l ≤ ε1 * L := by
    by_contra h
    push Not at h
    have h1 : ε1 * (ε1 * L) < ε1 * (16 * l) := mul_lt_mul_of_pos_left h hε10
    have h2 : l ≤ l ^ 2 := by nlinarith
    have h3 : (4 + ε1) * l ≤ (4 + ε1) * l ^ 2 := mul_le_mul_of_nonneg_left h2 (by linarith)
    nlinarith
  obtain ⟨C, hC⟩ := core_exists q m hq2 hm3 (num_H ε1 L l q m hε10 hl1 hL1' hqL
    (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm hm1 hm2 hl16 hl32)
  set s := Real.sqrt (2 * (((q+1 : ℕ) : ℝ) - 1) * e / (((q+1 : ℕ) : ℝ) - 2)) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hq1 : (0:ℝ) < (q:ℝ) - 1 := by linarith
  have hs2 : s ^ 2 = 2 * q * e / (q - 1) := by
    have e1 : (2 * (((q+1 : ℕ) : ℝ) - 1) * e / (((q+1 : ℕ) : ℝ) - 2)) = 2 * q * e / (q - 1) := by
      push_cast; congr 1 <;> ring
    rw [hs, e1, Real.sq_sqrt]
    exact div_nonneg (by positivity) hq1.le
  have hs2' : ((q:ℝ) - 1) * s ^ 2 = 2 * q * e := by rw [hs2]; field_simp
  have hs4 : s ^ 2 ≤ 4 * e := by
    rw [hs2, div_le_iff₀ hq1]
    have : (0:ℝ) ≤ e := by positivity
    nlinarith
  set n := ⌈s⌉₊ + 1 + q * m with hn
  have hn1 : s + 1 ≤ n := by
    have := Nat.le_ceil s
    rw [hn]; push_cast
    have : (0:ℝ) ≤ q * m := by positivity
    linarith
  have hn2 : (n:ℝ) ≤ s + 2 + q * m := by
    have := (Nat.ceil_lt_add_one hs0).le
    rw [hn]; push_cast; linarith
  have cJ := count_J q m n hq2 hm3 (by omega)
  have cG := count_G q n hq2
  set jj := ((Finset.univ : Finset (Fin (n+1) × Fin (n+1))).filter (fun z => LL q n (PJ q m) z.1 z.2)).card with hjj
  set gg := ((Finset.univ : Finset (Fin (n+1) × Fin (n+1))).filter (fun z => LL q n (fun _ _ => True) z.1 z.2)).card with hgg
  have hgge : e ≤ gg := by
    have c1 : (((q - 1) * (n * (n - 1)) : ℕ) : ℝ) ≤ ((2 * (q * gg) : ℕ) : ℝ) := by exact_mod_cast cG
    push_cast [Nat.cast_sub (show 1 ≤ q by omega), Nat.cast_sub (show 1 ≤ n by omega)] at c1
    have c2 : s ^ 2 ≤ (n:ℝ) * ((n:ℝ) - 1) := by
      rw [pow_two]; exact mul_le_mul (by linarith) (by linarith) hs0 (by linarith)
    have c3 := mul_le_mul_of_nonneg_left c2 hq1.le
    rw [hs2'] at c3
    have c4 : (q:ℝ) * e ≤ q * gg := by linarith
    have c5 := le_of_mul_le_mul_left c4 (by linarith)
    exact_mod_cast c5
  have hfin := num_final ε η ε1 ((q+1 : ℕ):ℝ) La m s e jj hη0 (min_le_right _ _) (min_le_left _ _) hε1
    (by push_cast; linarith) hLa100 (by linarith)
    (hm2.trans (by have := mul_le_mul_of_nonneg_left hLLa (show 0 ≤ 2 + ε1 by linarith); linarith)) he hs0 hs4 (by
      have c1 : ((2 * jj : ℕ) : ℝ) ≤ ((2 * ((2 * q - 1) * n) + (q * m) ^ 2 + 4 * q : ℕ) : ℝ) := by exact_mod_cast cJ
      push_cast [Nat.cast_sub (show 1 ≤ 2 * q by omega)] at c1
      push_cast
      have c2 : (n:ℝ) ≤ s + 2 + (q + 1) * m := by linarith
      have c3 : (2 * (q:ℝ) - 1) * n ≤ (2 * (q:ℝ) - 1) * (s + 2 + (q+1) * m) := mul_le_mul_of_nonneg_left c2 (by linarith)
      have c4 : ((q:ℝ) * m) ^ 2 ≤ (((q:ℝ)+1) * m) ^ 2 := pow_le_pow_left₀ (by positivity) (by nlinarith) 2
      have c5 : (2 * ((q:ℝ) + 1) - 3) = 2 * q - 1 := by ring
      rw [c5]
      linarith)
  obtain ⟨r0, hr0, hr0'⟩ := member q m n e C hq2 hm3 (by omega) hC (by exact_mod_cast hfin.2) hgge
  have hbdd : BddAbove (deletionCounts e (q+1)) := by
    refine ⟨e, ?_⟩
    rintro r ⟨n', G, J, -, -, -, -, h⟩
    omega
  refine ⟨sSup (deletionCounts e (q+1)), ⟨Nat.sSup_mem ⟨r0, hr0⟩ hbdd, fun x hx => le_csSup hbdd hx⟩, ?_⟩
  have h1 : r0 ≤ sSup (deletionCounts e (q+1)) := le_csSup hbdd hr0
  have h1R : (r0:ℝ) ≤ (sSup (deletionCounts e (q+1)) : ℕ) := by exact_mod_cast h1
  have h2 : (e:ℝ) = jj + r0 := by exact_mod_cast hr0'.symm
  have := hfin.1
  linarith

end Prove2MeErdosVertexCriticalOrientations.Proof_uniform_deletion

open Prove2MeErdosVertexCriticalOrientations.Proof_uniform_deletion

theorem Prove2MeErdosVertexCriticalOrientations.uniform_deletion :
    (∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k e r : ℕ, k₀ ≤ k → r ∈ deletionCounts e k →
      ((k : ℝ) - 1) * Real.sqrt (2 * (e : ℝ)) +
        c * (k : ℝ)^2 * (Real.log k / Real.log 2) ≤ (e : ℝ) - (r : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, 3 ≤ k₀ ∧ ∀ k e : ℕ, k₀ ≤ k →
      (2 + ε) * (k : ℝ)^2 * (Real.log k / Real.log 2)^2 ≤ (e : ℝ) →
      ∃ r : ℕ, IsGreatest (deletionCounts e k) r ∧
        (e : ℝ) - (r : ℝ) ≤
          (2 * (k : ℝ) - 3) * Real.sqrt (2 * ((k : ℝ) - 1) * e / ((k : ℝ) - 2)) +
            (2 + ε) * (k : ℝ)^2 * (Real.log k / Real.log 2)^2) := by
  exact ⟨part_one, part_two⟩
