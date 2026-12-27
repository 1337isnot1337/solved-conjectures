import StarVertexMaximum

/-!
# Independence of the ambient vertex type

When the host rank is at most the clique rank, every point of a
clique belongs to a host edge. A host on the image of an embedding
therefore has exactly the cliques transported from the domain.
-/

namespace Stars
open Finset

variable {A B : Type*} [DecidableEq A] [Fintype A] [DecidableEq B] [Fintype B]

omit [DecidableEq A] [DecidableEq B] [Fintype B] in
private theorem lift_ground (f : A ↪ B) (T : Finset B) (sub : T ⊆ univ.map f) :
    ∃ S : Finset A, S.map f = T := by
  have mem : T ∈ powersetCard T.card (univ.map f) := mem_powersetCard.mpr ⟨sub, rfl⟩
  rw [powersetCard_map] at mem
  obtain ⟨S, _, eq⟩ := mem_map.mp mem
  exact ⟨S, eq⟩

private theorem count_mapped (f : A ↪ B) {j r : ℕ} (high : j+1 ≤ r) (H : Finset (Finset A)) :
    (cliques (H.map (mapEmbedding f).toEmbedding) j r).card = (cliques H j r).card := by
  let g := (mapEmbedding f).toEmbedding
  have lift (T : Finset B) (ht : T ∈ cliques (H.map g) j r) : ∃ S : Finset A, S.map f = T := by
    apply lift_ground
    intro x hx
    obtain ⟨F, xf, ft, sz⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hx)
      (show ({x} : Finset B).card ≤ j+1 by simp) (high.trans_eq (cliques_uniform _ _ _ T ht).symm)
    have hf := (mem_filter.mp ht).2 (mem_powersetCard.mpr ⟨ft, sz⟩)
    obtain ⟨Y, _, rfl⟩ := mem_map.mp hf
    exact (map_subset_map.mpr (subset_univ Y)) (singleton_subset_iff.mp xf)
  have per (S : Finset A) : S.map f ∈ cliques (H.map g) j r ↔ S ∈ cliques H j r := by
    simp only [cliques, mem_filter, mem_powersetCard, subset_univ, card_map,
      powersetCard_map, g, map_subset_map]
  have eq : cliques (H.map g) j r = (cliques H j r).map g := by
    ext T
    constructor
    · intro ht
      obtain ⟨S, rfl⟩ := lift T ht
      exact mem_map.mpr ⟨S, (per S).mp ht, rfl⟩
    intro ht
    obtain ⟨S, hs, rfl⟩ := mem_map.mp ht
    exact (per S).mpr hs
  exact (congrArg card eq).trans (card_map g)

private theorem embedded_max (f : A ↪ B) {j r : ℕ} (high : j+1 ≤ r) (D : ℕ) :
    vertexMax (univ.map f) j r D = vertexMax (univ : Finset A) j r D := by
  let g := (mapEmbedding f).toEmbedding
  have degree (H : Finset (Finset A)) (x : A) :
      linkDegree (H.map g) {f x} = linkDegree H {x} := by
    rw [linkDegree, filter_map, card_map, linkDegree]
    refine congrArg card (filter_congr fun T _ => ?_)
    change {f x} ⊆ T.map f ↔ {x} ⊆ T
    rw [← map_singleton, map_subset_map]
  apply le_antisymm
  · obtain ⟨K, u, cap, inside, count⟩ := (vertexMax_spec (univ.map f) j r D).1
    let H := K.preimage g g.injective.injOn
    have eq : H.map g = K := by
      ext T
      rw [mem_map]
      constructor
      · rintro ⟨S, hs, rfl⟩
        exact mem_preimage.mp hs
      intro h
      obtain ⟨S, rfl⟩ := lift_ground f T (inside _ h)
      exact ⟨S, mem_preimage.mpr h, rfl⟩
    refine (vertexMax_spec (univ : Finset A) j r D).2 ⟨H, ?_, ?_, fun _ _ => subset_univ _, ?_⟩
    · intro T ht
      exact (card_map (s := T) f).symm.trans (u _ (mem_preimage.mp ht))
    · intro P hp
      obtain ⟨x, rfl⟩ := card_eq_one.mp hp
      rw [← degree, eq]
      exact cap _ (card_singleton _)
    rw [← count_mapped f high, eq, count]
  obtain ⟨H, u, cap, _, count⟩ := (vertexMax_spec (univ : Finset A) j r D).1
  refine (vertexMax_spec (univ.map f) j r D).2 ⟨H.map g, ?_, ?_, ?_, (count_mapped f high H).trans count⟩
  · intro T ht
    obtain ⟨S, hs, rfl⟩ := mem_map.mp ht
    exact (card_map (s := S) f).trans (u S hs)
  · intro P hp
    obtain ⟨y, rfl⟩ := card_eq_one.mp hp
    rcases ((H.map g).filter ({y} ⊆ ·)).eq_empty_or_nonempty with empty | ⟨T, ht⟩
    · rw [linkDegree, empty]; exact Nat.zero_le _
    obtain ⟨mem, hit⟩ := mem_filter.mp ht
    obtain ⟨S, _, rfl⟩ := mem_map.mp mem
    obtain ⟨x, _, rfl⟩ := mem_map.mp (show y ∈ S.map f from singleton_subset_iff.mp hit)
    rw [degree]
    exact cap _ (card_singleton _)
  intro T ht
  obtain ⟨S, _, rfl⟩ := mem_map.mp ht
  exact map_subset_map.mpr (subset_univ _)

/-- Compute the maximum using exactly the prescribed number of labels. -/
theorem vertexMax_card (V : Finset A) {j r : ℕ} (high : j+1 ≤ r) (D : ℕ) :
    vertexMax V j r D = vertexMax (univ : Finset (Fin V.card)) j r D := by
  let f := V.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ V))
  exact (vertexMax_congr (W := univ.map f) (by rw [card_map, card_univ, Fintype.card_fin]) j r D).trans
    (embedded_max f high D)

/-- Equal-sized vertex sets give equal maxima even in different ambient types. -/
theorem vertexMax_ground {V : Finset A} {W : Finset B} (size : V.card = W.card)
    {j r : ℕ} (high : j+1 ≤ r) (D : ℕ) : vertexMax V j r D = vertexMax W j r D := by
  rw [vertexMax_card V high, vertexMax_card W high, size]

end Stars
