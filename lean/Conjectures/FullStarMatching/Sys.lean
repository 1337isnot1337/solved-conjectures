import Conjectures.FullStarMatching.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Covered systems

A triple system on `A ⊕ B` in which every triple meets `A` is the same thing as a graph `G a` on
`B` for each center `a`, a graph `D x` on `A` for each noncenter `x`, and a triple system `C` on
`A`. This file translates between the two descriptions and defines the pullback along a map of
noncenters, which covers cloning, deletion and blow-ups of templates.
-/

namespace FullStarMatching

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

variable {A B B' : Type*}

/-- The number of edges of a graph on a finite type. -/
noncomputable def ne {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := G.edgeFinset.card

theorem two_mul_ne {V : Type*} [Fintype V] (G : SimpleGraph V) :
    2 * ne G = ∑ x, ∑ y, if G.Adj x y then 1 else 0 := by
  rw [ne, ← G.sum_degrees_eq_twice_card_edges]
  refine sum_congr rfl fun x _ => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    card_filter]

theorem ne_le_turan {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ}
    (h : G.CliqueFree (r + 1)) : ne G ≤ SimpleGraph.turanNumber (Fintype.card V) r :=
  h.card_edgeFinset_le

/-- A covered system: links of the centers on the noncenters, links of the noncenters on the
centers, and triples of centers. -/
structure Sys (A B : Type*) where
  G : A → SimpleGraph B
  D : B → SimpleGraph A
  C : Finset (Finset A)
  hC : IsTripleSystem C

namespace Sys

/-- Triples through the center `a`. -/
def relA (S : Sys A B) (a : A) : A ⊕ B → A ⊕ B → Prop
  | .inl c, .inl d => ({a, c, d} : Finset A) ∈ S.C
  | .inl c, .inr x => (S.D x).Adj a c
  | .inr x, .inl c => (S.D x).Adj a c
  | .inr x, .inr y => (S.G a).Adj x y

/-- Triples through the noncenter `x`. -/
def relB (S : Sys A B) (x : B) : A ⊕ B → A ⊕ B → Prop
  | .inl c, .inl d => (S.D x).Adj c d
  | .inl c, .inr y => (S.G c).Adj x y
  | .inr y, .inl c => (S.G c).Adj x y
  | .inr _, .inr _ => False

theorem triple_ne {V : Type*} [DecidableEq V] {C : Finset (Finset V)} (hC : IsTripleSystem C) {a c d : V}
    (h : ({a, c, d} : Finset V) ∈ C) : a ≠ c ∧ a ≠ d ∧ c ≠ d := by
  have := hC _ h
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · have := (card_le_two (a := a) (b := d)); simp_all
  · have := (card_le_two (a := c) (b := a)); simp_all
  · have := (card_le_two (a := a) (b := c)); simp_all

/-- The link of a center. -/
def linkA (S : Sys A B) (a : A) : SimpleGraph (A ⊕ B) where
  Adj := S.relA a
  symm := ⟨by
    rintro (c | x) (d | y) h
    · simpa [relA, pair_comm] using h
    · exact h
    · exact h
    · exact (S.G a).adj_symm h⟩
  loopless := ⟨by
    rintro (c | x) h
    · exact (triple_ne S.hC h).2.2 rfl
    · exact (S.G a).irrefl h⟩

/-- The link of a noncenter. -/
def linkB (S : Sys A B) (x : B) : SimpleGraph (A ⊕ B) where
  Adj := S.relB x
  symm := ⟨by
    rintro (c | x) (d | y) h
    · exact (S.D _).adj_symm h
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (c | x) h
    · exact (S.D _).irrefl h
    · exact h⟩

/-- All links are `K_{q+1}`-free. -/
def Free (S : Sys A B) (q : ℕ) : Prop :=
  (∀ a, (S.linkA a).CliqueFree (q + 1)) ∧ ∀ x, (S.linkB x).CliqueFree (q + 1)

theorem linkA_inl [DecidableEq A] (S : Sys A B) (a c d : A) :
    (S.linkA a).Adj (.inl c) (.inl d) ↔ ({a, c, d} : Finset A) ∈ S.C := by
  have h : ({a, c, d} : Finset A) = @insert A (Finset A) (@instInsert A fun x y =>
      Classical.propDecidable (x = y)) a (@insert A (Finset A) (@instInsert A fun x y =>
      Classical.propDecidable (x = y)) c {d}) := by congr!
  rw [h]; exact Iff.rfl

/-- The number of triples. -/
noncomputable def val [Fintype A] [Fintype B] (S : Sys A B) : ℕ :=
  ∑ a, ne (S.G a) + ∑ x, ne (S.D x) + S.C.card

/-- The link of a point. -/
def link (S : Sys A B) : A ⊕ B → SimpleGraph (A ⊕ B)
  | .inl a => S.linkA a
  | .inr x => S.linkB x

theorem link_swap (S : Sys A B) (u v w : A ⊕ B) (h : (S.link u).Adj v w) :
    (S.link v).Adj u w := by
  rcases u with a | x <;> rcases v with c | y <;> rcases w with d | z
  · change ({c, a, d} : Finset A) ∈ S.C
    rw [insert_comm]; exact h
  · exact (S.D z).adj_symm h
  · exact h
  · exact h
  · exact h
  · exact h
  · exact (S.G _).adj_symm h
  · exact h

/-- The triple system of a covered system. -/
noncomputable def toH [Fintype A] [Fintype B] (S : Sys A B) : Finset (Finset (A ⊕ B)) :=
  univ.filter fun e => ∃ u v w, e = {u, v, w} ∧ (S.link u).Adj v w

variable [Fintype A] [Fintype B] [Fintype B']

theorem link_ne (S : Sys A B) {u v w : A ⊕ B} (h : (S.link u).Adj v w) :
    u ≠ v ∧ u ≠ w ∧ v ≠ w := by
  refine ⟨?_, ?_, h.ne⟩
  · exact (S.link_swap _ _ _ h.symm).ne
  · exact (S.link_swap _ _ _ h).ne

theorem mem_toH (S : Sys A B) (u v w : A ⊕ B) :
    ({u, v, w} : Finset (A ⊕ B)) ∈ S.toH ↔ (S.link u).Adj v w := by
  constructor
  · intro h
    obtain ⟨a, b, c, he, h⟩ := (mem_filter.1 h).2
    obtain ⟨h1, h2, h3⟩ := S.link_ne h
    have h4 := S.link_swap _ _ _ h
    have h5 := S.link_swap _ _ _ h.symm
    have ha : a ∈ ({u, v, w} : Finset _) := by rw [he]; simp
    have hb : b ∈ ({u, v, w} : Finset _) := by rw [he]; simp
    have hc : c ∈ ({u, v, w} : Finset _) := by rw [he]; simp
    simp only [mem_insert, mem_singleton] at ha hb hc
    have := h.symm; have := h4.symm; have := h5.symm
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl <;> first | assumption | exact absurd rfl ‹_›
  · intro h
    exact mem_filter.2 ⟨mem_univ _, u, v, w, rfl, h⟩

theorem toH_triple (S : Sys A B) : IsTripleSystem S.toH := by
  intro e he
  obtain ⟨a, b, c, rfl, h⟩ := (mem_filter.1 he).2
  obtain ⟨h1, h2, h3⟩ := S.link_ne h
  exact card_eq_three.2 ⟨a, b, c, h1, h2, h3, rfl⟩

theorem six_val (S : Sys A B) :
    6 * S.val = ∑ u, ∑ v, ∑ w, if (S.link u).Adj v w then 1 else 0 := by
  have hc := six_mul_card S.hC
  simp only [Fintype.sum_sum_type, sum_add_distrib]
  have e1 : (∑ a, ∑ c, ∑ d, if (S.link (.inl a)).Adj (.inl c) (.inl d) then 1 else 0) =
      6 * S.C.card := by
    rw [hc]
    refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
    congr 1
  have e2 : (∑ a, ∑ c, ∑ x, if (S.link (.inl a)).Adj (.inl c) (.inr x) then 1 else 0) =
      2 * ∑ x, ne (S.D x) := by
    rw [mul_sum]; simp_rw [two_mul_ne]
    rw [sum_comm (s := (univ : Finset B))]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]; rfl
  have e3 : (∑ a, ∑ x, ∑ c, if (S.link (.inl a)).Adj (.inr x) (.inl c) then 1 else 0) =
      2 * ∑ x, ne (S.D x) := by
    rw [mul_sum]; simp_rw [two_mul_ne]
    rw [sum_comm (s := (univ : Finset B))]
    rfl
  have e4 : (∑ a, ∑ x, ∑ y, if (S.link (.inl a)).Adj (.inr x) (.inr y) then 1 else 0) =
      2 * ∑ a, ne (S.G a) := by
    rw [mul_sum]; simp_rw [two_mul_ne]; rfl
  have e5 : (∑ x, ∑ c, ∑ d, if (S.link (.inr x)).Adj (.inl c) (.inl d) then 1 else 0) =
      2 * ∑ x, ne (S.D x) := by
    rw [mul_sum]; simp_rw [two_mul_ne]; rfl
  have e6 : (∑ x, ∑ c, ∑ y, if (S.link (.inr x)).Adj (.inl c) (.inr y) then 1 else 0) =
      2 * ∑ a, ne (S.G a) := by
    rw [mul_sum]; simp_rw [two_mul_ne]; rw [sum_comm]; rfl
  have e7 : (∑ x, ∑ y, ∑ c, if (S.link (.inr x)).Adj (.inr y) (.inl c) then 1 else 0) =
      2 * ∑ a, ne (S.G a) := by
    rw [mul_sum]; simp_rw [two_mul_ne]
    rw [sum_comm (s := (univ : Finset A))]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]; rfl
  have e8 : (∑ x, ∑ y, ∑ z, if (S.link (.inr x)).Adj (.inr y) (.inr z) then 1 else 0) = 0 := by
    refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => sum_eq_zero fun z _ => ?_
    exact ite_eq_right (fun h => h)
  rw [e1, e2, e3, e4, e5, e6, e7, e8, val]
  ring

theorem card_toH (S : Sys A B) : S.toH.card = S.val := by
  have h1 := six_mul_card S.toH_triple
  have h2 := S.six_val
  simp_rw [S.mem_toH] at h1
  omega

theorem toH_covered (S : Sys A B) : ∀ e ∈ S.toH, ∃ a : A, Sum.inl a ∈ e := by
  intro e he
  obtain ⟨u, v, w, rfl, h⟩ := (mem_filter.1 he).2
  rcases u with a | x
  · exact ⟨a, by simp⟩
  rcases v with a | y
  · exact ⟨a, by simp⟩
  rcases w with a | z
  · exact ⟨a, by simp⟩
  exact h.elim

theorem free_iff_link (S : Sys A B) (q : ℕ) :
    S.Free q ↔ ∀ u, (S.link u).CliqueFree (q + 1) :=
  ⟨fun h u => by rcases u with a | x; exacts [h.1 a, h.2 x], fun h =>
    ⟨fun a => h (.inl a), fun x => h (.inr x)⟩⟩

theorem avoids_iff {V : Type*} [Fintype V] [DecidableEq V] {H : Finset (Finset V)} (L : V → SimpleGraph V)
    (hL : ∀ u v w, ({u, v, w} : Finset V) ∈ H ↔ (L u).Adj v w) (hH : IsTripleSystem H)
    {q : ℕ} (hq : 1 ≤ q) :
    AvoidsFullStar (q + 1) H ↔ ∀ u, (L u).CliqueFree (q + 1) := by
  constructor
  · intro h u K hK
    refine h u K ?_ hK.card_eq ?_
    · intro hu
      obtain ⟨v, hv, hne⟩ := exists_mem_ne (show 1 < K.card by rw [hK.card_eq]; omega) u
      have := (hL u u v).2 (hK.isClique hu hv hne.symm)
      exact (triple_ne hH this).1 rfl
    · exact fullStar_subset_iff.2 fun x hx y hy hxy => (hL _ _ _).2 (hK.isClique hx hy hxy)
  · intro h u K _ hc hsub
    refine h u K ⟨fun x hx y hy hxy => (hL _ _ _).1 (fullStar_subset_iff.1 hsub x hx y hy hxy), hc⟩

theorem toH_avoids (S : Sys A B) {q : ℕ} (hq : 1 ≤ q) :
    AvoidsFullStar (q + 1) S.toH ↔ S.Free q := by
  rw [free_iff_link, avoids_iff S.link S.mem_toH S.toH_triple hq]

theorem toH_matching (S : Sys A B) : MatchingLE (Fintype.card A) S.toH := by
  intro M hM hd
  rw [mem_powerset] at hM
  rcases isEmpty_or_nonempty A with hA | hA
  · have : M = ∅ := by
      refine eq_empty_of_forall_notMem fun e he => ?_
      obtain ⟨a, -⟩ := S.toH_covered e (hM he)
      exact hA.false a
    simp [this]
  choose! f hf using fun e he => S.toH_covered e (hM he)
  refine card_le_card_of_injOn f (fun _ _ => mem_univ _) ?_
  intro e he g hg h
  by_contra hne
  have := disjoint_left.1 (hd e he g hg hne) (hf e he)
  rw [h] at this
  exact this (hf g hg)

/-- A free covered system gives a lower bound for `E`. -/
theorem val_le_E (S : Sys A B) {q : ℕ} (hq : 1 ≤ q) (hS : S.Free q) :
    S.val ≤ E (Fintype.card A) q (Fintype.card B) := by
  rw [← S.card_toH]
  exact card_le_E (by rw [Fintype.card_sum]; omega) _
    ⟨S.toH_triple, (S.toH_avoids hq).2 hS, S.toH_matching⟩

theorem val_le_E' (S : Sys A B) {s m q : ℕ} (hq : 1 ≤ q) (hS : S.Free q)
    (hs : Fintype.card A = s) (hm : Fintype.card B = m) : S.val ≤ E s q m := by
  subst hs hm; exact S.val_le_E hq hS

/-- A covered system read off from a triple system. -/
noncomputable def ofH (H : Finset (Finset (A ⊕ B))) : Sys A B where
  G a := SimpleGraph.fromRel fun x y => ({.inl a, .inr x, .inr y} : Finset (A ⊕ B)) ∈ H
  D x := SimpleGraph.fromRel fun a c => ({.inr x, .inl a, .inl c} : Finset (A ⊕ B)) ∈ H
  C := univ.filter fun e => e.card = 3 ∧ e.image .inl ∈ H
  hC := fun _ he => (mem_filter.1 he).2.1

theorem mem_ofH {H : Finset (Finset (A ⊕ B))} (hH : IsTripleSystem H)
    (hc : ∀ e ∈ H, ∃ a : A, Sum.inl a ∈ e) (u v w : A ⊕ B) :
    ({u, v, w} : Finset (A ⊕ B)) ∈ H ↔ ((ofH H).link u).Adj v w := by
  have hG : ∀ a x y, ((ofH H).G a).Adj x y ↔ ({.inl a, .inr x, .inr y} : Finset (A ⊕ B)) ∈ H := by
    intro a x y
    simp only [ofH, SimpleGraph.fromRel_adj]
    rw [pair_comm (Sum.inr y : A ⊕ B), or_self, and_iff_right_iff_imp]
    intro h hxy
    exact (triple_ne hH h).2.2 (by rw [hxy])
  have hD : ∀ x a c, ((ofH H).D x).Adj a c ↔ ({.inr x, .inl a, .inl c} : Finset (A ⊕ B)) ∈ H := by
    intro x a c
    simp only [ofH, SimpleGraph.fromRel_adj]
    rw [pair_comm (Sum.inl c : A ⊕ B), or_self, and_iff_right_iff_imp]
    intro h hxy
    exact (triple_ne hH h).2.2 (by rw [hxy])
  rcases u with a | x <;> rcases v with c | y <;> rcases w with d | z
  · change _ ↔ ({a, c, d} : Finset A) ∈ univ.filter _
    simp only [mem_filter, mem_univ, true_and, image_insert, image_singleton]
    refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
    obtain ⟨h1, h2, h3⟩ := triple_ne hH h
    exact card_eq_three.2 ⟨a, c, d, fun h => h1 (by rw [h]), fun h => h2 (by rw [h]),
      fun h => h3 (by rw [h]), rfl⟩
  · rw [show ((ofH H).link (.inl a)).Adj (.inl c) (.inr z) ↔ ((ofH H).D z).Adj a c from Iff.rfl, hD]
    rw [insert_comm (Sum.inr z : A ⊕ B), pair_comm (Sum.inr z : A ⊕ B)]
  · rw [show ((ofH H).link (.inl a)).Adj (.inr y) (.inl d) ↔ ((ofH H).D y).Adj a d from Iff.rfl, hD]
    rw [insert_comm (Sum.inr y : A ⊕ B)]
  · exact (hG _ _ _).symm
  · exact (hD _ _ _).symm
  · rw [show ((ofH H).link (.inr x)).Adj (.inl c) (.inr z) ↔ ((ofH H).G c).Adj x z from Iff.rfl, hG]
    rw [insert_comm (Sum.inr x : A ⊕ B)]
  · rw [show ((ofH H).link (.inr x)).Adj (.inr y) (.inl d) ↔ ((ofH H).G d).Adj x y from Iff.rfl, hG]
    rw [pair_comm (Sum.inr y : A ⊕ B), insert_comm (Sum.inr x : A ⊕ B)]
  · refine ⟨fun h => ?_, fun h => h.elim⟩
    obtain ⟨a, ha⟩ := hc _ h
    simp at ha

theorem val_ofH {H : Finset (Finset (A ⊕ B))} (hH : IsTripleSystem H)
    (hc : ∀ e ∈ H, ∃ a : A, Sum.inl a ∈ e) : (ofH H).val = H.card := by
  have h1 := six_mul_card hH
  have h2 := (ofH H).six_val
  simp_rw [mem_ofH hH hc] at h1
  omega

theorem free_ofH {H : Finset (Finset (A ⊕ B))} (hH : IsTripleSystem H)
    (hc : ∀ e ∈ H, ∃ a : A, Sum.inl a ∈ e) {q : ℕ} (hq : 1 ≤ q) :
    (ofH H).Free q ↔ AvoidsFullStar (q + 1) H := by
  rw [free_iff_link, avoids_iff _ (mem_ofH hH hc) hH hq]

end Sys

end FullStarMatching
