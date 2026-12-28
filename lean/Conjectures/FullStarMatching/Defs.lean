import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

/-!
# Full stars with a bounded matching number: definitions

`E s q m` is the largest number of triples in a triple system on `m + s` points with no full star
on `q + 1` leaves and no `s + 1` pairwise disjoint triples.
-/

namespace FullStarMatching

open Finset

section
variable {V : Type*} [DecidableEq V]

/-- The full star with center `v` and leaf set `L`: all triples `{v, x, y}` with `x ≠ y` in `L`. -/
def fullStar (v : V) (L : Finset V) : Finset (Finset V) := (L.powersetCard 2).image (insert v)

/-- Every member has three elements. -/
def IsTripleSystem (H : Finset (Finset V)) : Prop := ∀ e ∈ H, e.card = 3

/-- No center and `t` further points span a full star contained in `H`. -/
def AvoidsFullStar (t : ℕ) (H : Finset (Finset V)) : Prop :=
  ∀ v : V, ∀ L : Finset V, v ∉ L → L.card = t → ¬ fullStar v L ⊆ H

/-- Any set of pairwise disjoint members of `H` has at most `s` elements. -/
def MatchingLE (s : ℕ) (H : Finset (Finset V)) : Prop :=
  ∀ M ∈ H.powerset, (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) → M.card ≤ s

/-- Triple systems with no full star on `q + 1` leaves and matching number at most `s`. -/
def Admissible (s q : ℕ) (H : Finset (Finset V)) : Prop :=
  IsTripleSystem H ∧ AvoidsFullStar (q + 1) H ∧ MatchingLE s H

instance (H : Finset (Finset V)) : Decidable (IsTripleSystem H) := by
  unfold IsTripleSystem; infer_instance

instance [Fintype V] (t : ℕ) (H : Finset (Finset V)) : Decidable (AvoidsFullStar t H) := by
  unfold AvoidsFullStar; infer_instance

instance (s : ℕ) (H : Finset (Finset V)) : Decidable (MatchingLE s H) := by
  unfold MatchingLE; infer_instance

instance [Fintype V] (s q : ℕ) (H : Finset (Finset V)) : Decidable (Admissible s q H) := by
  unfold Admissible; infer_instance

end

/-- `E_{s,q}(m)`: the largest number of triples in an admissible system on `m + s` points. -/
def E (s q m : ℕ) : ℕ :=
  ((univ : Finset (Finset (Finset (Fin (m + s))))).filter (Admissible s q)).sup card

/-- Triple systems on `s` centers and `u` other points in which every triple contains a center and
every link is `K_{q+1}`-free. -/
def Covered (s q u : ℕ) (H : Finset (Finset (Fin s ⊕ Fin u))) : Prop :=
  IsTripleSystem H ∧ AvoidsFullStar (q + 1) H ∧ ∀ e ∈ H, ∃ a : Fin s, Sum.inl a ∈ e

instance (s q u : ℕ) (H : Finset (Finset (Fin s ⊕ Fin u))) : Decidable (Covered s q u H) := by
  unfold Covered; infer_instance

/-- The largest number of triples in a covered system. -/
def coveredMax (s q u : ℕ) : ℕ :=
  ((univ : Finset (Finset (Finset (Fin s ⊕ Fin u)))).filter (Covered s q u)).sup card

section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- Admissible systems may be moved along an equivalence of the point sets. -/
theorem Admissible.transport {W : Type*} [DecidableEq W] {s q : ℕ} (e : V ≃ W)
    {H : Finset (Finset V)} (hH : Admissible s q H) :
    ∃ H' : Finset (Finset W), Admissible s q H' ∧ H'.card = H.card := by
  let φ : Finset V ↪ Finset W := (Finset.mapEmbedding e.toEmbedding).toEmbedding
  have hφ : ∀ x, φ x = x.map e.toEmbedding := fun x => rfl
  refine ⟨H.map φ, ?_, card_map _⟩
  obtain ⟨h1, h2, h3⟩ := hH
  refine ⟨?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨g, hg, rfl⟩ := Finset.mem_map.1 hf
    rw [hφ, card_map]; exact h1 g hg
  · intro v L hv hL hsub
    refine h2 (e.symm v) (L.map e.symm.toEmbedding) ?_ (by simpa using hL) ?_
    · simpa using hv
    · intro f hf
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hf
      rw [mem_powersetCard] at hp
      have : insert v (p.map e.toEmbedding) ∈ H.map φ := by
        refine hsub (mem_image_of_mem _ (mem_powersetCard.2 ⟨?_, by simpa using hp.2⟩))
        intro x hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
        simpa using hp.1 hy
      obtain ⟨g, hg, hge⟩ := Finset.mem_map.1 this
      have : g = insert (e.symm v) p := by
        apply φ.injective
        rw [hge, hφ, map_insert]; simp
      rwa [← this]
  · intro M hM hd
    rw [mem_powerset] at hM
    obtain ⟨N, hN, rfl⟩ := Finset.subset_map_iff.1 hM
    rw [card_map]
    refine h3 N (mem_powerset.2 hN) ?_
    intro a ha b hb hab
    have := hd _ (mem_map_of_mem φ ha) _ (mem_map_of_mem φ hb) (fun h => hab (φ.injective h))
    rwa [hφ, hφ, disjoint_map] at this

theorem card_le_E {s q m : ℕ} (hV : Fintype.card V = m + s) (H : Finset (Finset V))
    (hH : Admissible s q H) : H.card ≤ E s q m := by
  obtain ⟨H', h1, h2⟩ := hH.transport (Fintype.equivFinOfCardEq hV)
  rw [← h2]; exact le_sup (f := card) (mem_filter.2 ⟨mem_univ _, h1⟩)

theorem exists_card_eq_E (s q m : ℕ) (hq : 1 ≤ q) :
    ∃ H : Finset (Finset (Fin (m + s))), Admissible s q H ∧ H.card = E s q m := by
  have hne : ((univ : Finset (Finset (Finset (Fin (m + s))))).filter (Admissible s q)).Nonempty := by
    refine ⟨∅, mem_filter.2 ⟨mem_univ _, ?_, ?_, ?_⟩⟩
    · intro e he; simp at he
    · intro v L _ hL h
      obtain ⟨p, hp, hp2⟩ := exists_subset_card_eq (show 2 ≤ L.card by omega)
      have := h (mem_image_of_mem _ (mem_powersetCard.2 ⟨hp, hp2⟩))
      simp at this
    · intro M hM _
      simp at hM; simp [hM]
  obtain ⟨H, hH, h⟩ := exists_mem_eq_sup _ hne card
  exact ⟨H, (mem_filter.1 hH).2, h.symm⟩

omit [Fintype V] in
theorem pair_mem_fullStar {v x y : V} {L : Finset V} (hx : x ∈ L) (hy : y ∈ L) (h : x ≠ y) :
    ({v, x, y} : Finset V) ∈ fullStar v L :=
  mem_image_of_mem _ (mem_powersetCard.2 ⟨by simp [insert_subset_iff, hx, hy], card_pair h⟩)

omit [Fintype V] in
theorem fullStar_subset_iff {v : V} {L : Finset V} {H : Finset (Finset V)} :
    fullStar v L ⊆ H ↔ ∀ x ∈ L, ∀ y ∈ L, x ≠ y → ({v, x, y} : Finset V) ∈ H := by
  constructor
  · intro h x hx y hy hxy
    exact h (pair_mem_fullStar hx hy hxy)
  · intro h f hf
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hf
    rw [mem_powersetCard] at hp
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hp.2
    exact h x (hp.1 (by simp)) y (hp.1 (by simp)) hxy

/-- Each member of a triple system is listed by six ordered triples. -/
theorem six_mul_card {H : Finset (Finset V)} (hH : IsTripleSystem H) :
    6 * H.card = ∑ u, ∑ v, ∑ w, if ({u, v, w} : Finset V) ∈ H then 1 else 0 := by
  have h1 : (∑ u, ∑ v, ∑ w, if ({u, v, w} : Finset V) ∈ H then 1 else 0)
      = ((univ : Finset (V × V × V)).filter (fun p => ({p.1, p.2.1, p.2.2} : Finset V) ∈ H)).card := by
    rw [card_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun u _ => ?_
    rw [Fintype.sum_prod_type]
  rw [h1, card_eq_sum_card_fiberwise (f := fun p : V × V × V => ({p.1, p.2.1, p.2.2} : Finset V))
    (t := H) (fun p hp => by simpa using hp)]
  rw [sum_const_nat (m := 6), mul_comm]
  intro e he
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.1 (hH e he)
  have : ((univ : Finset (V × V × V)).filter (fun p => ({p.1, p.2.1, p.2.2} : Finset V) ∈ H)).filter
      (fun p => ({p.1, p.2.1, p.2.2} : Finset V) = {a, b, c}) =
      {(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)} := by
    ext ⟨u, v, w⟩
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨-, h⟩
      have hu : u ∈ ({a, b, c} : Finset V) := by rw [← h]; simp
      have hv : v ∈ ({a, b, c} : Finset V) := by rw [← h]; simp
      have hw : w ∈ ({a, b, c} : Finset V) := by rw [← h]; simp
      have ha : a ∈ ({u, v, w} : Finset V) := by rw [h]; simp
      have hb : b ∈ ({u, v, w} : Finset V) := by rw [h]; simp
      have hc : c ∈ ({u, v, w} : Finset V) := by rw [h]; simp
      simp only [mem_insert, mem_singleton] at hu hv hw ha hb hc
      grind
    · intro h
      have : ({u, v, w} : Finset V) = {a, b, c} := by
        rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> ext z <;> simp only [mem_insert, mem_singleton] <;> tauto
      exact ⟨by rw [this]; exact he, this⟩
  rw [this]
  rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
    card_pair] <;> simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]

end

end FullStarMatching
