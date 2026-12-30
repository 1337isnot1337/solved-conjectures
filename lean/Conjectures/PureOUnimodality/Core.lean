import Conjectures.PureOUnimodality.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-!
# Cores of links

Lemma 5 of the written proof. A set `Γ` of cubics is viewed as a set of triangles. Its edges are the
members of `sh Γ`, possibly loops, and its vertices are the variables that occur.

The process of the text is replaced by an induction that deletes one vertex of least degree at a time,
together with everything that no longer lies in a triangle.
-/

namespace PureOUnimodality

open Finset

set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V]

/-- The vertices of a set of edges. -/
def vs (B : Finset (Multiset V)) : Finset V := B.biUnion Multiset.toFinset

/-- The degree of a vertex. A loop counts once. -/
def dg (B : Finset (Multiset V)) (y : V) : ℕ := (B.filter (y ∈ ·)).card

/-- The number of loops. -/
def loops (B : Finset (Multiset V)) : ℕ := (B.filter fun u => u.toFinset.card = 1).card

/-- The neighbours of `y`, with `y` among them if there is a loop at `y`. -/
def nb (B : Finset (Multiset V)) (y : V) : Finset V := (vs B).filter fun z => {y, z} ∈ B

/-- `3a + 2g - 5b`. -/
def chi (Γ : Finset (Multiset V)) : ℤ :=
  3 * (vs (sh Γ)).card + 2 * Γ.card - 5 * (sh Γ).card

theorem mem_vs {B : Finset (Multiset V)} {y : V} : y ∈ vs B ↔ ∃ u ∈ B, y ∈ u := by
  simp [vs]

theorem vs_mono {B B' : Finset (Multiset V)} (h : B ⊆ B') : vs B ⊆ vs B' := fun y hy => by
  rw [mem_vs] at hy ⊢
  exact hy.imp fun u hu => ⟨h hu.1, hu.2⟩

theorem dg_mono {B B' : Finset (Multiset V)} (h : B ⊆ B') (y : V) : dg B y ≤ dg B' y :=
  card_le_card (filter_subset_filter _ h)

theorem mem_nb {B : Finset (Multiset V)} {y z : V} : z ∈ nb B y ↔ {y, z} ∈ B := by
  simp only [nb, mem_filter, mem_vs, and_iff_right_iff_imp]
  exact fun h => ⟨_, h, by simp⟩

theorem mem_nb_comm {B : Finset (Multiset V)} {y z : V} : z ∈ nb B y ↔ y ∈ nb B z := by
  rw [mem_nb, mem_nb, Multiset.pair_comm]

/-- All members have degree two. -/
def Quads (B : Finset (Multiset V)) : Prop := ∀ u ∈ B, u.card = 2

/-- All members have degree three. -/
def Cubics (Γ : Finset (Multiset V)) : Prop := ∀ u ∈ Γ, u.card = 3

theorem Cubics.sh {Γ : Finset (Multiset V)} (h : Cubics Γ) : Quads (sh Γ) := card_of_mem_sh h

theorem Cubics.mono {Γ Γ' : Finset (Multiset V)} (h : Cubics Γ) (hs : Γ' ⊆ Γ) : Cubics Γ' :=
  fun u hu => h u (hs hu)

theorem eq_pair {u : Multiset V} (hu : u.card = 2) {y : V} (hy : y ∈ u) : ∃ z, u = {y, z} := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hy
  obtain ⟨z, rfl⟩ := Multiset.card_eq_one.1 (by simpa using hu)
  exact ⟨z, rfl⟩

theorem filter_eq_image {B : Finset (Multiset V)} (hB : Quads B) (y : V) :
    B.filter (y ∈ ·) = (nb B y).image fun z => {y, z} := by
  ext u
  simp only [mem_filter, mem_image, mem_nb]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨z, rfl⟩ := eq_pair (hB u h1) h2
    exact ⟨z, h1, rfl⟩
  · rintro ⟨z, h, rfl⟩
    exact ⟨h, by simp⟩

theorem dg_eq {B : Finset (Multiset V)} (hB : Quads B) (y : V) : dg B y = (nb B y).card := by
  rw [dg, filter_eq_image hB, card_image_of_injective]
  intro a b h
  simpa [Multiset.insert_eq_cons] using h

theorem dg_pos {B : Finset (Multiset V)} {y : V} : 0 < dg B y ↔ y ∈ vs B := by
  simp only [dg, card_pos, Finset.Nonempty, mem_filter, mem_vs]

theorem card_toFinset_of_card_two {u : Multiset V} (hu : u.card = 2) :
    (u.toFinset.card : ℤ) = 2 - if u.toFinset.card = 1 then 1 else 0 := by
  have h1 := Multiset.toFinset_card_le u
  have h2 : 0 < u.toFinset.card := by
    obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.1 (by omega : 0 < u.card)
    exact card_pos.2 ⟨a, Multiset.mem_toFinset.2 ha⟩
  split_ifs <;> omega

/-- Counting edges at vertices. -/
theorem sum_dg {B : Finset (Multiset V)} (hB : Quads B) :
    ∑ y ∈ vs B, (dg B y : ℤ) = 2 * B.card - loops B := by
  have h1 : ∑ y ∈ vs B, dg B y = ∑ u ∈ B, u.toFinset.card := by
    simp only [dg]
    have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := vs B) (t := B)
      (fun y (u : Multiset V) => y ∈ u)
    simp only [bipartiteAbove, bipartiteBelow] at this
    rw [this]
    refine sum_congr rfl fun u hu => congrArg _ ?_
    ext y
    simp only [mem_filter, Multiset.mem_toFinset, and_iff_right_iff_imp]
    exact fun hy => mem_vs.2 ⟨u, hu, hy⟩
  rw [← Nat.cast_sum, h1, Nat.cast_sum, sum_congr rfl fun u hu => card_toFinset_of_card_two (hB u hu),
    sum_sub_distrib, sum_const, ← sum_filter, sum_const, loops]
  simp only [nsmul_eq_mul, mul_one]
  ring

/-- The triangles at `y` correspond to pairs of neighbours. -/
theorem erase_mem_mon {Γ : Finset (Multiset V)} (hΓ : Cubics Γ) {y : V} {γ : Multiset V} (h : γ ∈ Γ)
    (hy : y ∈ γ) : γ.erase y ∈ mon (nb (sh Γ) y) 2 := by
  obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem hy
  have hc : u.card = 2 := by simpa using hΓ _ h
  rw [Multiset.erase_cons_head, mem_mon]
  refine ⟨hc, fun z hz => ?_⟩
  obtain ⟨z', rfl⟩ := eq_pair hc hz
  rw [mem_nb, mem_sh]
  refine ⟨z', ?_⟩
  rw [Multiset.insert_eq_cons, Multiset.cons_swap, ← Multiset.insert_eq_cons z', Multiset.pair_comm]
  exact h

theorem card_at_le {Γ : Finset (Multiset V)} (hΓ : Cubics Γ) (y : V) :
    (Γ.filter (y ∈ ·)).card ≤ (dg (sh Γ) y).multichoose 2 := by
  rw [dg_eq hΓ.sh, ← card_mon]
  refine card_le_card_of_injOn (fun γ => γ.erase y)
    (fun γ hγ => erase_mem_mon hΓ (mem_filter.1 hγ).1 (mem_filter.1 hγ).2) ?_
  intro a ha b hb h
  have h' : a.erase y = b.erase y := h
  rw [← Multiset.cons_erase (mem_filter.1 ha).2, h', Multiset.cons_erase (mem_filter.1 hb).2]

section step

variable {Γ : Finset (Multiset V)} {y : V}

/-- The edges that do not contain `y` and lie only in triangles with `y`. -/
def rest (Γ : Finset (Multiset V)) (y : V) : Finset (Multiset V) :=
  (sh Γ).filter fun u => y ∉ u ∧ u ∉ sh (Γ.filter (y ∉ ·))

theorem not_mem_of_mem_sh_filter {u : Multiset V} (h : u ∈ sh (Γ.filter (y ∉ ·))) : y ∉ u := by
  obtain ⟨v, hv⟩ := mem_sh.1 h
  exact fun hy => (mem_filter.1 hv).2 (Multiset.mem_cons_of_mem hy)

theorem cons_mem_of_mem_rest {u : Multiset V} (h : u ∈ rest Γ y) : y ::ₘ u ∈ Γ := by
  obtain ⟨h1, h2, h3⟩ := mem_filter.1 h
  obtain ⟨v, hv⟩ := mem_sh.1 h1
  by_cases hy : y ∈ v ::ₘ u
  · rcases Multiset.mem_cons.1 hy with rfl | hy
    · exact hv
    · exact absurd hy h2
  · exact absurd (mem_sh.2 ⟨v, mem_filter.2 ⟨hv, hy⟩⟩) h3

theorem card_edges : (sh Γ).card = (sh (Γ.filter (y ∉ ·))).card + dg (sh Γ) y + (rest Γ y).card := by
  have h1 := card_filter_add_card_filter_not (s := sh Γ) (y ∈ ·)
  have h2 := card_filter_add_card_filter_not (s := (sh Γ).filter (y ∉ ·))
    (· ∈ sh (Γ.filter (y ∉ ·)))
  rw [filter_filter, filter_filter] at h2
  have h3 : (sh Γ).filter (fun u => y ∉ u ∧ u ∈ sh (Γ.filter (y ∉ ·))) = sh (Γ.filter (y ∉ ·)) := by
    ext u
    simp only [mem_filter]
    exact ⟨fun h => h.2.2, fun h =>
      ⟨sh_mono (filter_subset _ _) h, not_mem_of_mem_sh_filter h, h⟩⟩
  rw [h3] at h2
  rw [dg, rest]
  omega

/-- The vertices other than `y` that disappear. -/
def gone (Γ : Finset (Multiset V)) (y : V) : Finset V :=
  (vs (sh Γ)).filter fun z => z ≠ y ∧ z ∉ vs (sh (Γ.filter (y ∉ ·)))

theorem card_vertices (hy : y ∈ vs (sh Γ)) :
    (vs (sh Γ)).card = (vs (sh (Γ.filter (y ∉ ·)))).card + 1 + (gone Γ y).card := by
  have h1 := card_erase_add_one hy
  have h2 := card_filter_add_card_filter_not (s := (vs (sh Γ)).erase y)
    (· ∈ vs (sh (Γ.filter (y ∉ ·))))
  have h3 : ((vs (sh Γ)).erase y).filter (· ∈ vs (sh (Γ.filter (y ∉ ·)))) =
      vs (sh (Γ.filter (y ∉ ·))) := by
    ext z
    simp only [mem_filter, mem_erase]
    refine ⟨fun h => h.2, fun h => ⟨⟨?_, vs_mono (sh_mono (filter_subset _ _)) h⟩, h⟩⟩
    rintro rfl
    obtain ⟨u, hu, hz⟩ := mem_vs.1 h
    exact not_mem_of_mem_sh_filter hu hz
  have h4 : ((vs (sh Γ)).erase y).filter (· ∉ vs (sh (Γ.filter (y ∉ ·)))) = gone Γ y := by
    ext z
    simp only [gone, mem_filter, mem_erase]
    tauto
  rw [h3, h4] at h2
  omega

theorem mem_nb_of_mem_rest (hΓ : Cubics Γ) {u : Multiset V} (h : u ∈ rest Γ y) {z : V}
    (hz : z ∈ u) : z ∈ nb (sh Γ) y := by
  have := erase_mem_mon hΓ (cons_mem_of_mem_rest h) (Multiset.mem_cons_self y u)
  rw [Multiset.erase_cons_head] at this
  exact (mem_mon.1 this).2 z hz

/-- The edges at a vertex that disappears. -/
theorem edge_of_gone (hΓ : Cubics Γ) {z : V} (hz : z ∈ gone Γ y) {u : Multiset V} (hu : u ∈ sh Γ)
    (hzu : z ∈ u) : u = {y, z} ∨ u ∈ rest Γ y := by
  obtain ⟨h1, h2, h3⟩ := mem_filter.1 hz
  by_cases hy : y ∈ u
  · obtain ⟨t, rfl⟩ := eq_pair (hΓ.sh _ hu) hy
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hzu
    rcases hzu with h | h
    · exact absurd h h2
    · exact Or.inl (by rw [h])
  · exact Or.inr (mem_filter.2 ⟨hu, hy, fun h => h3 (mem_vs.2 ⟨u, h, hzu⟩)⟩)

theorem exists_rest_of_gone (hΓ : Cubics Γ) (hmin : ∀ z ∈ vs (sh Γ), dg (sh Γ) y ≤ dg (sh Γ) z)
    {z : V} (hz : z ∈ gone Γ y) : ∃ u ∈ rest Γ y, z ∈ u := by
  by_contra! hcon
  obtain ⟨h1, h2, h3⟩ := mem_filter.1 hz
  have key : ∀ u ∈ sh Γ, z ∈ u → u = {y, z} := fun u hu hzu =>
    (edge_of_gone hΓ hz hu hzu).resolve_right fun h => hcon u h hzu
  obtain ⟨u, hu, hzu⟩ := mem_vs.1 h1
  obtain rfl := key u hu hzu
  obtain ⟨v, hv⟩ := mem_sh.1 hu
  have h4 : ({v, z} : Multiset V) ∈ sh Γ := mem_sh.2 ⟨y, by
    rw [Multiset.insert_eq_cons, Multiset.cons_swap]; exact hv⟩
  have h5 := key _ h4 (by simp)
  obtain rfl : v = y := by simpa [Multiset.insert_eq_cons] using h5
  have h6 : ({v, v} : Multiset V) ∈ sh Γ := mem_sh.2 ⟨z, by
    simp only [Multiset.insert_eq_cons] at hv ⊢
    rw [Multiset.cons_swap z v, ← Multiset.cons_zero v, Multiset.cons_swap z v]
    exact hv⟩
  have h7 : dg (sh Γ) z ≤ 1 := by
    rw [dg]
    refine card_le_one.2 fun a ha b hb => ?_
    rw [mem_filter] at ha hb
    rw [key a ha.1 ha.2, key b hb.1 hb.2]
  have h8 : 2 ≤ dg (sh Γ) v := by
    rw [dg_eq hΓ.sh]
    exact one_lt_card.2 ⟨v, mem_nb.2 h6, z, mem_nb.2 hu, fun h => h2 h.symm⟩
  have := hmin z h1
  omega

theorem gone_subset_nb (hΓ : Cubics Γ) (hmin : ∀ z ∈ vs (sh Γ), dg (sh Γ) y ≤ dg (sh Γ) z) :
    gone Γ y ⊆ nb (sh Γ) y := fun z hz => by
  obtain ⟨u, hu, hzu⟩ := exists_rest_of_gone hΓ hmin hz
  exact mem_nb_of_mem_rest hΓ hu hzu

/-- If only the edge `zz'` disappears and both its ends do, then `y` lies in one triangle. -/
theorem lone_edge (hΓ : Cubics Γ) (hmin : ∀ z ∈ vs (sh Γ), dg (sh Γ) y ≤ dg (sh Γ) z)
    (h1 : (rest Γ y).card = 1) (h2 : (gone Γ y).card = 2) :
    dg (sh Γ) y = 2 ∧ (Γ.filter (y ∈ ·)).card ≤ 1 := by
  obtain ⟨r, hr⟩ := card_eq_one.1 h1
  obtain ⟨z, z', hne, hg⟩ := card_eq_two.1 h2
  have hz : z ∈ gone Γ y := by rw [hg]; simp
  have hz' : z' ∈ gone Γ y := by rw [hg]; simp
  have hmem : ∀ x ∈ gone Γ y, x ∈ r := fun x hx => by
    obtain ⟨u, hu, hxu⟩ := exists_rest_of_gone hΓ hmin hx
    rw [hr, mem_singleton] at hu
    rwa [← hu]
  have hrr : r ∈ rest Γ y := by rw [hr]; exact mem_singleton_self _
  obtain rfl : r = {z, z'} := by
    obtain ⟨t, rfl⟩ := eq_pair (hΓ.sh _ (mem_filter.1 hrr).1) (hmem z hz)
    have := hmem z' hz'
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at this
    rw [this.resolve_left hne.symm]
  have hy : y ∉ ({z, z'} : Multiset V) := (mem_filter.1 hrr).2.1
  have hd : dg (sh Γ) z ≤ 2 := by
    have : (sh Γ).filter (z ∈ ·) ⊆ {{y, z}, {z, z'}} := fun u hu => by
      rw [mem_filter] at hu
      have := edge_of_gone hΓ hz hu.1 hu.2
      rw [hr] at this
      simpa using this
    exact (card_le_card this).trans card_le_two
  have hsub := gone_subset_nb hΓ hmin
  have hle := (hmin z (mem_filter.1 hz).1).trans hd
  have hcard : (nb (sh Γ) y).card ≤ (gone Γ y).card := by rwa [h2, ← dg_eq hΓ.sh]
  have hN : nb (sh Γ) y = {z, z'} := by rw [← hg]; exact (eq_of_subset_of_card_le hsub hcard).symm
  refine ⟨by rw [dg_eq hΓ.sh, hN, card_pair hne], card_le_one.2 ?_⟩
  have key : ∀ γ ∈ Γ.filter (y ∈ ·), γ = y ::ₘ {z, z'} := fun γ hγ => by
    rw [mem_filter] at hγ
    have h3 := erase_mem_mon hΓ hγ.1 hγ.2
    obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem hγ.2
    rw [Multiset.erase_cons_head] at h3
    have h4 : u ∈ sh Γ := mem_sh.2 ⟨y, hγ.1⟩
    rw [hN, mem_mon] at h3
    congr 1
    obtain ⟨t, ht⟩ := Multiset.card_pos_iff_exists_mem.1 (by omega : 0 < u.card)
    have hyu : y ∉ u := fun h => by
      have := h3.2 y h
      apply hy
      simpa [Multiset.insert_eq_cons] using this
    have h5 : ∃ x ∈ gone Γ y, x ∈ u := ⟨t, by rw [hg]; exact h3.2 t ht, ht⟩
    obtain ⟨x, hx, hxu⟩ := h5
    rcases edge_of_gone hΓ hx h4 hxu with h | h
    · exact absurd (by rw [h]; simp) hyu
    · rw [hr] at h
      exact mem_singleton.1 h
  intro a ha b hb
  rw [key a ha, key b hb]

/-- Deleting a vertex of least degree at most three does not lower `chi`. -/
theorem chi_step (hΓ : Cubics Γ) (hy : y ∈ vs (sh Γ))
    (hmin : ∀ z ∈ vs (sh Γ), dg (sh Γ) y ≤ dg (sh Γ) z) (h3 : dg (sh Γ) y ≤ 3) :
    chi Γ ≤ chi (Γ.filter (y ∉ ·)) ∧ (chi Γ = chi (Γ.filter (y ∉ ·)) → rest Γ y = ∅ ∧
      dg (sh Γ) y ≠ 2 ∧ (Γ.filter (y ∈ ·)).card = (dg (sh Γ) y).multichoose 2) := by
  have e1 := card_edges (Γ := Γ) (y := y)
  have e2 := card_vertices hy
  have e3 := card_filter_add_card_filter_not (s := Γ) (y ∈ ·)
  have e4 := card_at_le hΓ y
  have e5 : (gone Γ y).card ≤ dg (sh Γ) y := by
    rw [dg_eq hΓ.sh]; exact card_le_card (gone_subset_nb hΓ hmin)
  have e6 : (gone Γ y).card ≤ 2 * (rest Γ y).card := by
    have : gone Γ y ⊆ (rest Γ y).biUnion Multiset.toFinset := fun z hz => by
      obtain ⟨u, hu, hzu⟩ := exists_rest_of_gone hΓ hmin hz
      exact mem_biUnion.2 ⟨u, hu, Multiset.mem_toFinset.2 hzu⟩
    refine (card_le_card this).trans ((card_biUnion_le_card_mul _ _ 2 fun u hu => ?_).trans
      (by rw [mul_comm]))
    exact (Multiset.toFinset_card_le u).trans (hΓ.sh u (mem_filter.1 hu).1).le
  have e7 := lone_edge hΓ hmin
  have e8 := dg_pos.2 hy
  rw [← card_eq_zero]
  unfold chi
  generalize dg (sh Γ) y = d at *
  interval_cases d <;> simp only [Nat.multichoose] at e4 ⊢ <;>
  · constructor
    · by_cases h : (rest Γ y).card = 1 ∧ (gone Γ y).card = 2
      · have := e7 h.1 h.2
        omega
      · omega
    · intro he
      by_cases h : (rest Γ y).card = 1 ∧ (gone Γ y).card = 2
      · have := e7 h.1 h.2
        omega
      · omega

end step

/-- `Γ'` is a nonempty subset of `Γ` with all degrees at least four and no smaller value of `chi`. -/
structure IsCore (Γ Γ' : Finset (Multiset V)) : Prop where
  sub : Γ' ⊆ Γ
  ne : Γ'.Nonempty
  four : ∀ y ∈ vs (sh Γ'), 4 ≤ dg (sh Γ') y
  le : chi Γ ≤ chi Γ'

theorem vs_nonempty {Γ : Finset (Multiset V)} (hΓ : Cubics Γ) (h : Γ.Nonempty) :
    (vs (sh Γ)).Nonempty := by
  obtain ⟨u, hu⟩ := sh_nonempty hΓ h
  obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.1 (by rw [hΓ.sh u hu]; omega : 0 < u.card)
  exact ⟨a, mem_vs.2 ⟨u, hu, ha⟩⟩

theorem core_or {Γ : Finset (Multiset V)} (hΓ : Cubics Γ) (hne : Γ.Nonempty) :
    (∃ Γ', IsCore Γ Γ') ∨ chi Γ < 0 ∨ chi Γ = 0 ∧ ∃ y ∈ vs (sh Γ), dg (sh Γ) y ≤ 1 := by
  induction hn : Γ.card using Nat.strong_induction_on generalizing Γ with
  | _ n ih =>
  obtain ⟨y, hy, hmin⟩ := exists_min_image _ (dg (sh Γ)) (vs_nonempty hΓ hne)
  by_cases h4 : 4 ≤ dg (sh Γ) y
  · exact Or.inl ⟨Γ, Subset.rfl, hne, fun z hz => h4.trans (hmin z hz), le_rfl⟩
  obtain ⟨h1, h2⟩ := chi_step hΓ hy hmin (by omega)
  have hsub : Γ.filter (y ∉ ·) ⊆ Γ := filter_subset _ _
  rcases (Γ.filter (y ∉ ·)).eq_empty_or_nonempty with he | hne'
  · have h0 : chi (Γ.filter (y ∉ ·)) = 0 := by rw [he]; simp [chi, vs]
    rw [h0] at h1 h2
    rcases h1.lt_or_eq with h | h
    · exact Or.inr (Or.inl h)
    refine Or.inr (Or.inr ⟨h, y, hy, ?_⟩)
    by_contra hd
    obtain ⟨h5, h6, h7⟩ := h2 h
    have h8 : dg (sh Γ) y = 3 := by omega
    have h9 : 1 < ((nb (sh Γ) y).erase y).card := by
      have := pred_card_le_card_erase (s := nb (sh Γ) y) (a := y)
      rw [← dg_eq hΓ.sh, h8] at this
      omega
    obtain ⟨z, hz, z', hz', hzz⟩ := one_lt_card.1 h9
    have h10 : (Γ.filter (y ∈ ·)).image (fun γ => γ.erase y) = mon (nb (sh Γ) y) 2 := by
      refine eq_of_subset_of_card_le (fun u hu => ?_) ?_
      · obtain ⟨γ, hγ, rfl⟩ := mem_image.1 hu
        exact erase_mem_mon hΓ (mem_filter.1 hγ).1 (mem_filter.1 hγ).2
      · rw [card_image_of_injOn, h7, card_mon, dg_eq hΓ.sh]
        intro a ha b hb h
        have h' : a.erase y = b.erase y := h
        rw [← Multiset.cons_erase (mem_filter.1 ha).2, h', Multiset.cons_erase (mem_filter.1 hb).2]
    have h11 : ({z, z'} : Multiset V) ∈ mon (nb (sh Γ) y) 2 := by
      rw [mem_mon]
      refine ⟨rfl, fun a ha => ?_⟩
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
      rcases ha with rfl | rfl
      exacts [(mem_erase.1 hz).2, (mem_erase.1 hz').2]
    rw [← h10] at h11
    obtain ⟨γ, hγ, hγ'⟩ := mem_image.1 h11
    have h12 : ({z, z'} : Multiset V) ∈ rest Γ y := by
      refine mem_filter.2 ⟨mem_sh.2 ⟨y, ?_⟩, ?_, by rw [he]; simp⟩
      · rw [← hγ', Multiset.cons_erase (mem_filter.1 hγ).2]
        exact (mem_filter.1 hγ).1
      · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, not_or]
        exact ⟨(mem_erase.1 hz).1.symm, (mem_erase.1 hz').1.symm⟩
    rw [h5] at h12
    simp at h12
  · have hlt : (Γ.filter (y ∉ ·)).card < n := by
      rw [← hn]
      refine card_lt_card (filter_ssubset.2 ?_)
      obtain ⟨u, hu, hyu⟩ := mem_vs.1 hy
      obtain ⟨v, hv⟩ := mem_sh.1 hu
      exact ⟨_, hv, by simp [hyu]⟩
    rcases ih _ hlt (hΓ.mono hsub) hne' rfl with ⟨Γ', hc⟩ | h | ⟨h, u, hu, hd⟩
    · exact Or.inl ⟨Γ', hc.sub.trans hsub, hc.ne, hc.four, h1.trans hc.le⟩
    · exact Or.inr (Or.inl (by omega))
    · rcases h1.lt_or_eq with h' | h'
      · exact Or.inr (Or.inl (by omega))
      refine Or.inr (Or.inr ⟨by omega, y, hy, ?_⟩)
      obtain ⟨h5, h6, -⟩ := h2 h'
      have h7 : (sh Γ).filter (u ∈ ·) ⊆
          insert {y, u} ((sh (Γ.filter (y ∉ ·))).filter (u ∈ ·)) := fun t ht => by
        rw [mem_filter] at ht
        rw [mem_insert, mem_filter]
        by_cases hyt : y ∈ t
        · left
          obtain ⟨s, rfl⟩ := eq_pair (hΓ.sh _ ht.1) hyt
          have huy : u ≠ y := by
            rintro rfl
            obtain ⟨t, ht, h⟩ := mem_vs.1 hu
            exact not_mem_of_mem_sh_filter ht h
          have := ht.2
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at this
          rw [this.resolve_left huy]
        · right
          refine ⟨?_, ht.2⟩
          by_contra hcon
          have : t ∈ rest Γ y := mem_filter.2 ⟨ht.1, hyt, hcon⟩
          rw [h5] at this
          simp at this
      have h8 := (card_le_card h7).trans (card_insert_le _ _)
      have h9 := hmin u (vs_mono (sh_mono hsub) hu)
      rw [dg] at hd h9
      rw [dg] at h9 h6 ⊢
      omega

/-- Lemma 5. -/
theorem exists_core {Γ : Finset (Multiset V)} (hΓ : Cubics Γ) (hne : Γ.Nonempty)
    (h2 : ∀ y ∈ vs (sh Γ), 2 ≤ dg (sh Γ) y) (h0 : 0 ≤ chi Γ) : ∃ Γ', IsCore Γ Γ' := by
  rcases core_or hΓ hne with h | h | ⟨-, y, hy, h⟩
  · exact h
  · omega
  · have := h2 y hy
    omega

end PureOUnimodality
