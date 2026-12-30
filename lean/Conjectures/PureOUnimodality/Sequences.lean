import Conjectures.PureOTypeFive.Sequence
import Conjectures.PureOUnimodality.Links
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Pi.Interval

/-!
# Pure O-sequences of given codimension and socle degree

Monomials in `n` variables are exponent vectors `Fin n → ℕ`, and the notions of pure order ideal,
counting function and unimodality are those of `PureOTypeFive`. The codimension of a sequence `h` is
`h 1`, the number of variables that occur.

`isPureO_iff` passes to sets of generators, written as multisets of variables.
-/

namespace PureOUnimodality

open Finset

open PureOTypeFive (IsPureOrderIdeal count Unimodal)

set_option linter.unusedSectionVars false

/-- `h` is a pure O-sequence of codimension `r` and socle degree `e`: it counts by degree the
monomials of a finite nonempty order ideal whose maximal members all have degree `e`, and
`h 1 = r`. -/
def IsPureO (r e : ℕ) (h : ℕ → ℕ) : Prop :=
  ∃ (n t : ℕ) (Γ : Finset (Fin n → ℕ)), Γ.Nonempty ∧ IsPureOrderIdeal Γ t e ∧
    (∀ l, h l = count Γ l) ∧ h 1 = r

/-- All pure O-sequences of codimension `r` and socle degree `e` are unimodal. -/
def Forces (r e : ℕ) : Prop := ∀ h, IsPureO r e h → Unimodal h

section
variable {V W : Type*} [DecidableEq V] [DecidableEq W]

theorem mem_iter {S : Finset (Multiset V)} {k : ℕ} {u : Multiset V} :
    u ∈ sh^[k] S ↔ ∃ w ∈ S, u ≤ w ∧ w.card = u.card + k := by
  induction k generalizing u with
  | zero =>
    simp only [Function.iterate_zero, id_eq, add_zero]
    refine ⟨fun h => ⟨u, h, le_rfl, rfl⟩, ?_⟩
    rintro ⟨w, hw, h1, h2⟩
    rwa [Multiset.eq_of_le_of_card_le h1 h2.le]
  | succ k ih =>
    rw [Function.iterate_succ_apply', mem_sh]
    constructor
    · rintro ⟨v, hv⟩
      obtain ⟨w, hw, h1, h2⟩ := ih.1 hv
      refine ⟨w, hw, (Multiset.le_cons_self _ _).trans h1, ?_⟩
      rw [h2, Multiset.card_cons]
      ring
    · rintro ⟨w, hw, h1, h2⟩
      obtain ⟨t, rfl⟩ := Multiset.le_iff_exists_add.1 h1
      rw [Multiset.card_add] at h2
      obtain ⟨v, hv⟩ := Multiset.card_pos_iff_exists_mem.1 (by omega : 0 < t.card)
      obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem hv
      refine ⟨v, ih.2 ⟨_, hw, ?_, ?_⟩⟩
      · rw [Multiset.add_cons, ← Multiset.cons_add]
        exact Multiset.le_add_right _ _
      · rw [Multiset.card_cons] at h2 ⊢
        rw [Multiset.card_add, Multiset.card_cons]
        omega

theorem iter_map (f : V ↪ W) (S : Finset (Multiset V)) (k : ℕ) :
    sh^[k] (S.map (ren f)) = (sh^[k] S).map (ren f) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, sh_map]

theorem iter_union (S T : Finset (Multiset V)) (k : ℕ) :
    sh^[k] (S ∪ T) = sh^[k] S ∪ sh^[k] T := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ih, sh_union]

/-- All members have degree `e`. -/
def Homog (S : Finset (Multiset V)) (e : ℕ) : Prop := ∀ w ∈ S, w.card = e

/-- The number of monomials of degree `l` that divide a member of `S`. -/
def hfun (S : Finset (Multiset V)) (e l : ℕ) : ℕ := if l ≤ e then (sh^[e - l] S).card else 0

theorem mem_level {S : Finset (Multiset V)} {e l : ℕ} (hS : Homog S e) (hl : l ≤ e)
    {u : Multiset V} : u ∈ sh^[e - l] S ↔ u.card = l ∧ ∃ w ∈ S, u ≤ w := by
  rw [mem_iter]
  constructor
  · rintro ⟨w, hw, h1, h2⟩
    exact ⟨by have := hS w hw; omega, w, hw, h1⟩
  · rintro ⟨h1, w, hw, h2⟩
    exact ⟨w, hw, h2, by have := hS w hw; omega⟩

theorem level_one {S : Finset (Multiset V)} {e : ℕ} (he : 1 ≤ e) (hS : Homog S e) :
    sh^[e - 1] S = (vs S).map sing := by
  ext u
  rw [mem_level hS he]
  simp only [Finset.mem_map, sing_apply, mem_vs]
  constructor
  · rintro ⟨h1, w, hw, h2⟩
    obtain ⟨a, rfl⟩ := Multiset.card_eq_one.1 h1
    exact ⟨a, ⟨w, hw, Multiset.singleton_le.1 h2⟩, rfl⟩
  · rintro ⟨a, ⟨w, hw, h⟩, rfl⟩
    exact ⟨Multiset.card_singleton a, w, hw, Multiset.singleton_le.2 h⟩

theorem hfun_one {S : Finset (Multiset V)} {e : ℕ} (he : 1 ≤ e) (hS : Homog S e) :
    hfun S e 1 = (vs S).card := by
  rw [hfun, ite_eq_left he, level_one he hS, card_map]

end

section
variable {n : ℕ}

/-- The exponent vector of a multiset. -/
def expo (u : Multiset (Fin n)) : Fin n → ℕ := fun i => u.count i

theorem expo_injective : Function.Injective (expo (n := n)) := fun _ _ h =>
  Multiset.ext.2 fun i => congrFun h i

theorem expo_le {u w : Multiset (Fin n)} : expo u ≤ expo w ↔ u ≤ w := Multiset.le_iff_count.symm

theorem sum_expo (u : Multiset (Fin n)) : ∑ i, expo u i = u.card :=
  Multiset.sum_count_eq_card fun a _ => mem_univ a

theorem expo_surjective : Function.Surjective (expo (n := n)) := fun v =>
  ⟨∑ i, v i • {i}, funext fun j => by simp [expo, Multiset.count_sum', Multiset.count_singleton]⟩

/-- Counting the members of an order ideal in terms of generators. -/
theorem count_eq_hfun {Γ : Finset (Fin n → ℕ)} {S : Finset (Multiset (Fin n))} {e : ℕ}
    (hS : Homog S e) (h : ∀ u, expo u ∈ Γ ↔ ∃ w ∈ S, u ≤ w) (l : ℕ) :
    count Γ l = hfun S e l := by
  unfold hfun count
  split_ifs with hl
  · rw [← card_image_of_injective (sh^[e - l] S) expo_injective]
    congr 1
    ext v
    obtain ⟨u, rfl⟩ := expo_surjective v
    rw [mem_filter, mem_image, sum_expo, h]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨u, (mem_level hS hl).2 ⟨h2, h1⟩, rfl⟩
    · rintro ⟨u', h1, h2⟩
      rw [← expo_injective h2]
      exact ((mem_level hS hl).1 h1).symm
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro v hv
    obtain ⟨u, rfl⟩ := expo_surjective v
    obtain ⟨w, hw, h1⟩ := (h u).1 hv
    have := Multiset.card_le_card h1
    rw [sum_expo]
    have := hS w hw
    omega

theorem isPureO_of_gen {S : Finset (Multiset (Fin n))} {e : ℕ} (he : 1 ≤ e) (hne : S.Nonempty)
    (hS : Homog S e) : IsPureO (vs S).card e (hfun S e) := by
  set Γ : Finset (Fin n → ℕ) := S.biUnion fun w => Iic (expo w) with hΓ
  have h : ∀ u, expo u ∈ Γ ↔ ∃ w ∈ S, u ≤ w := fun u => by
    simp only [hΓ, mem_biUnion, mem_Iic, expo_le]
  refine ⟨n, _, Γ, ?_, ⟨?_, ?_, rfl⟩, fun l => (count_eq_hfun hS h l).symm, hfun_one he hS⟩
  · obtain ⟨w, hw⟩ := hne
    exact ⟨expo w, (h w).2 ⟨w, hw, le_rfl⟩⟩
  · intro a b hba ha
    simp only [hΓ, coe_biUnion, Set.mem_iUnion, mem_coe, mem_Iic] at ha ⊢
    obtain ⟨w, hw, h1⟩ := ha
    exact ⟨w, hw, hba.trans h1⟩
  · intro v hv
    obtain ⟨u, rfl⟩ := expo_surjective v
    obtain ⟨w, hw, h1⟩ := (h u).1 hv.1
    have h2 := hv.2 ((h w).2 ⟨w, hw, le_rfl⟩) (expo_le.2 h1)
    rw [sum_expo, h1.antisymm (expo_le.1 h2), hS w hw]

theorem exists_gen_of_isPureO {r e : ℕ} (he : 1 ≤ e) {h : ℕ → ℕ} (hh : IsPureO r e h) :
    ∃ S : Finset (Multiset (Fin r)), S.Nonempty ∧ Homog S e ∧ vs S = univ ∧
      ∀ l, h l = hfun S e l := by
  obtain ⟨n, t, Γ, hne, hΓ, hc, h1⟩ := hh
  set S : Finset (Multiset (Fin n)) :=
    (mon univ e).filter fun w => expo w ∈ Γ with hSd
  have hS : Homog S e := fun w hw => (mem_mon.1 (mem_filter.1 hw).1).1
  have hmem : ∀ u, expo u ∈ Γ ↔ ∃ w ∈ S, u ≤ w := fun u => by
    constructor
    · intro hu
      obtain ⟨v, h2, h3⟩ := Γ.exists_le_maximal hu
      obtain ⟨w, rfl⟩ := expo_surjective v
      have h4 := hΓ.deg_eq _ h3
      rw [sum_expo] at h4
      exact ⟨w, mem_filter.2 ⟨mem_mon.2 ⟨h4, fun a _ => mem_univ a⟩, h3.1⟩, expo_le.1 h2⟩
    · rintro ⟨w, hw, h2⟩
      exact hΓ.lower (expo_le.2 h2) (mem_filter.1 hw).2
  have hcount := count_eq_hfun hS hmem
  have hr : (vs S).card = r := by rw [← h1, hc, hcount, hfun_one he hS]
  -- rename the variables that occur
  let ε : vs S ≃ Fin r := (vs S).equivFinOfCardEq hr
  let f : Fin r ↪ Fin n := ε.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hsub : S ⊆ (mon univ e).map (ren f) := fun w hw => by
    refine Finset.mem_map.2 ⟨w.attach.map fun x => ε ⟨x.1, mem_vs.2 ⟨w, hw, x.2⟩⟩, ?_, ?_⟩
    · exact mem_mon.2 ⟨by simpa using hS w hw, fun a _ => mem_univ a⟩
    · simp [f]
  obtain ⟨S', hS', he'⟩ := subset_map_ex hsub
  have hS'e : Homog S' e := fun w hw => (mem_mon.1 (hS' hw)).1
  have hfeq : ∀ l, hfun S e l = hfun S' e l := fun l => by
    unfold hfun
    rw [he', iter_map, card_map]
  refine ⟨S', ?_, hS'e, ?_, fun l => by rw [hc, hcount, hfeq]⟩
  · rw [← Finset.map_nonempty (f := ren f), ← he']
    obtain ⟨v, hv⟩ := hne
    obtain ⟨u, rfl⟩ := expo_surjective v
    obtain ⟨w, hw, -⟩ := (hmem u).1 hv
    exact ⟨w, hw⟩
  · rw [← card_eq_iff_eq_univ, Fintype.card_fin, ← hfun_one he hS'e, ← hfeq, hfun_one he hS, hr]

end

/-! ### Falls and rises -/

/-- A fall that is followed by a rise. -/
theorem not_unimodal_of_dip {h : ℕ → ℕ} {a b c : ℕ} (hab : a < b) (hbc : b < c) (h1 : h b < h a)
    (h2 : h b < h c) : ¬ Unimodal h := fun hu => h2.not_ge (hu.le_of_lt hab.le hbc.le h1)

theorem hfun_pos {V : Type*} [DecidableEq V] {S : Finset (Multiset V)} {e l : ℕ}
    (hne : S.Nonempty) (hS : Homog S e) (hl : l ≤ e) : 0 < hfun S e l := by
  rw [hfun, ite_eq_left hl, card_pos]
  obtain ⟨w, hw⟩ := hne
  obtain ⟨u, hu⟩ := Multiset.card_pos_iff_exists_mem.1
    (by rw [Multiset.card_powersetCard, hS w hw]; exact Nat.choose_pos hl :
      0 < (Multiset.powersetCard l w).card)
  obtain ⟨h1, h2⟩ := Multiset.mem_powersetCard.1 hu
  exact ⟨u, (mem_level hS hl).2 ⟨h2, w, hw, h1⟩⟩

end PureOUnimodality
