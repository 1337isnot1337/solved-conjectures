import Mathlib.Logic.Equiv.Fintype
import StarEqualCanonical
import StarEqualSeven

/-!
# Exactly seven types on ten points

The ordinary construction is the seventh type. The index is unique,
although the permutation witnessing it need not be.
-/

namespace Stars.Eleven.Examples
open Finset

private theorem transport (C : Finset (Fin 10)) (six : C.card = 6) :
    ∃ p : Equiv.Perm (Fin 10),
      (seven 6).map (mapEmbedding p.toEmbedding).toEmbedding =
        powersetCard 4 C ∪ powersetCard 4 (univ \ C) := by
  let A : Finset (Fin 10) := {0,1,2,3,4,5}
  have eq : A.card = C.card := by rw [six]; decide
  let e := equivOfCardEq eq
  let p := Equiv.extendSubtype e
  have mapA : A.map p.toEmbedding = C := by
    refine eq_of_subset_of_card_le ?_ (by rw [card_map, eq])
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
    exact Equiv.extendSubtype_mem e y hy
  refine ⟨p, ?_⟩
  rw [ordinary_eq, show ({6,7,8,9} : Finset (Fin 10)) = univ \ A by decide, map_union,
    ← powersetCard_map, ← powersetCard_map, map_sdiff, map_univ_equiv, mapA]

private theorem classify {E : Finset (Finset (Fin 10))} (h : NamedPattern univ E) :
    ∃ (i : Fin 7) (p : Equiv.Perm (Fin 10)),
      (seven i).map (mapEmbedding p.toEmbedding).toEmbedding = E := by
  obtain ⟨B, W, F, blocks, apart, left, cover, rest⟩ := h
  have vertices : W.card + B.card * 6 = 10 := by
    have d : (B : Set (Finset (Fin 10))).PairwiseDisjoint id := apart
    have count := card_sdiff_add_card_eq_card (subset_univ (B.biUnion id))
    rw [← left, card_biUnion d, card_univ, Fintype.card_fin] at count
    simp only [id_eq] at count
    rwa [sum_const_nat fun C hc => (blocks C hc).2] at count
  rcases rest with ⟨small, rfl⟩ | ⟨i, f, all, rfl⟩
  · obtain ⟨C, rfl⟩ := card_eq_one.mp (show B.card = 1 by omega)
    obtain ⟨p, hp⟩ := transport C (blocks C (mem_singleton_self _)).2
    refine ⟨6, p, ?_⟩
    rw [hp, cover, left, singleton_biUnion, singleton_biUnion, id_eq]
  have size : W.card = 10 := by rw [← all, card_map, card_univ, Fintype.card_fin]
  obtain rfl := card_eq_zero.mp (show B.card = 0 by omega)
  refine ⟨i.castSucc, f.equivOfFiniteSelfEmbedding, ?_⟩
  rw [seven_eq, cover, biUnion_empty, empty_union]
  rfl

/-- The degree bound leaves exactly seven optimal four-clique families
up to relabelling. Each index is realized by `seven_extremal`. -/
theorem seven_only {H : Finset (Finset (Fin 10))}
    (degree : ∀ P : Finset (Fin 10), P.card = 1 → linkDegree H P ≤ 11) :
    (cliques H 2 4).card = 16 ↔
      ∃! i : Fin 7, ∃ p : Equiv.Perm (Fin 10),
        (seven i).map (mapEmbedding p.toEmbedding).toEmbedding = cliques H 2 4 := by
  constructor
  · intro count
    obtain ⟨i, p, hp⟩ := classify ((triple_eleven_six_examples_iff degree).mp
      (by rw [count, Fintype.card_fin]; decide))
    refine ⟨i, ⟨p, hp⟩, ?_⟩
    rintro j ⟨q, hq⟩
    by_contra ne
    apply seven_nonisomorphic ne (q.trans p.symm)
    apply map_injective (mapEmbedding p.toEmbedding).toEmbedding
    rw [map_map, hp, ← hq]
    congr 1
    ext S : 1
    change (S.map (q.trans p.symm).toEmbedding).map p.toEmbedding = S.map q.toEmbedding
    rw [map_map]
    congr 1
    ext x : 1
    exact p.apply_symm_apply (q x)
  rintro ⟨i, ⟨p, eq⟩, _⟩
  rw [← eq, card_map, (seven_data i).1]

end Stars.Eleven.Examples
