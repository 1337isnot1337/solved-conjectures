import StarEqualTwinFan
import StarElevenLift
import StarElevenPairs

/-!
# A neighbour with the same closed neighbourhood

A universal point of the link graph accounts for five host triples
through x and at least five opposite triples. Any four-set through
that point meeting the exterior would require two more triples.
-/

namespace Stars.Eleven.Light
open Finset

variable {A : Type*} [DecidableEq A] {E H : Finset (Finset A)} {V C : Finset A} {x y : A}

/-- A four-set through y and an outside point z uses two distinct
host triples containing both. At most nine other triples through y
can lie inside C. -/
private theorem closed_from_ten (s : Setup E H V) (hy : y ∈ C)
    (ten : 10 ≤ ((H.filter ({y} ⊆ ·)).filter (· ⊆ C)).card) :
    insert y (nbr E y) ⊆ C := by
  refine insert_subset hy ?_
  intro z hz
  by_contra out
  obtain ⟨ne, F, hf, yf, zf⟩ := mem_nbr.mp hz
  let K := (H.filter ({y} ⊆ ·)).filter (· ⊆ C)
  let L := (powersetCard 3 F).filter ({y,z} ⊆ ·)
  have pair : ({y,z} : Finset A) ⊆ F := insert_subset yf (singleton_subset_iff.mpr zf)
  have two : L.card = 2 := by
    unfold L
    rw [card_filter_powersetCard_subset _ _ _ pair (card_le_two.trans (by decide)),
      card_pair ne.symm, s.uniform F hf]
    decide
  have dis : Disjoint K L := by
    refine disjoint_left.mpr ?_
    intro T ht h
    exact out ((mem_filter.mp ht).2 ((mem_filter.mp h).2 (by simp)))
  have sub : K ∪ L ⊆ H.filter ({y} ⊆ ·) := by
    refine union_subset (filter_subset _ _) ?_
    intro T ht
    obtain ⟨mem, both⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨?_, singleton_subset_iff.mpr (both (mem_insert_self ..))⟩
    rw [s.shadow]
    exact mem_biUnion.mpr ⟨F, hf, mem⟩
  have le := (card_le_card sub).trans (s.cap y)
  rw [card_union_of_disjoint dis, two] at le
  change 10 ≤ K.card at ten
  omega

/-- Count the two disjoint contributions to the host degree of y
inside the closed neighbourhood of x. -/
private theorem ten_inside (s : Setup E H V)
    (edges : 5 ≤ linkDegree (linkFamily H {x}) {y})
    (triangles : 5 ≤ linkDegree (linkFamily E {x}) {y}) :
    10 ≤ ((H.filter ({y} ⊆ ·)).filter (· ⊆ insert x (nbr E x))).card := by
  let P := (H.filter ({x} ⊆ ·)).filter ({y} ⊆ ·)
  let Q := (linkFamily E {x}).filter ({y} ⊆ ·)
  have first : 5 ≤ P.card := by
    have sub : (linkFamily H {x}).filter ({y} ⊆ ·) ⊆ P.image (· \ {x}) := by
      intro R hr
      obtain ⟨mem, hit⟩ := mem_filter.mp hr
      obtain ⟨T, ht, rfl⟩ := mem_image.mp mem
      exact mem_image.mpr ⟨T, mem_filter.mpr ⟨ht, hit.trans sdiff_subset⟩, rfl⟩
    exact edges.trans ((card_le_card sub).trans card_image_le)
  have dis : Disjoint P Q := by
    refine disjoint_left.mpr ?_
    intro T hp hq
    have xt := singleton_subset_iff.mp (mem_filter.mp (mem_filter.mp hp).1).2
    obtain ⟨F, _, rfl⟩ := mem_image.mp (mem_filter.mp hq).1
    exact (mem_sdiff.mp xt).2 (mem_singleton_self x)
  have sub : P ∪ Q ⊆ (H.filter ({y} ⊆ ·)).filter (· ⊆ insert x (nbr E x)) := by
    intro T ht
    rcases mem_union.mp ht with h | h
    · obtain ⟨mem, yt⟩ := mem_filter.mp h
      obtain ⟨host, xt⟩ := mem_filter.mp mem
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨host, yt⟩, s.host_nbr host (singleton_subset_iff.mp xt)⟩
    obtain ⟨mem, yt⟩ := mem_filter.mp h
    have inc : T ⊆ nbr E x := subset_biUnion_of_mem id mem
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_, yt⟩, inc.trans (subset_insert _ _)⟩
    have size := (setup_graph s x).1 T mem
    obtain ⟨F, hf, rfl⟩ := mem_image.mp mem
    rw [s.shadow]
    exact mem_biUnion.mpr ⟨F, (mem_filter.mp hf).1, mem_powersetCard.mpr ⟨sdiff_subset, size⟩⟩
  refine le_trans ?_ (card_le_card sub)
  rw [card_union_of_disjoint dis]
  exact Nat.add_le_add first triangles

/-- A point of clique degree seven with six neighbours and full host
degree has a neighbour with identical closed neighbourhood. -/
theorem has_twin [Fintype A] (s : Setup E H V) (many : linkDegree E {x} = 7)
    (full : linkDegree H {x} = 11) (six : (nbr E x).card = 6) :
    ∃ y ∈ nbr E x, insert y (nbr E y) = insert x (nbr E x) := by
  obtain ⟨u, graph⟩ := setup_graph s x
  rw [← linkFamily_card] at many full
  obtain ⟨y, hy, edges, triangles, all⟩ := twin_fan u many full six graph
  have xy : x ∈ nbr E y := by
    obtain ⟨ne, F, hf, xf, yf⟩ := mem_nbr.mp hy
    exact mem_nbr.mpr ⟨ne.symm, F, hf, yf, xf⟩
  refine ⟨y, hy, Subset.antisymm (closed_from_ten s (mem_insert_of_mem hy)
    (ten_inside s edges triangles)) (insert_subset (mem_insert_of_mem xy) ?_)⟩
  intro z hz
  by_cases eq : y = z
  · exact mem_insert.mpr (.inl eq.symm)
  obtain ⟨T, ht, pair⟩ := mem_image.mp (all z hz eq)
  have inc : ({y,z} : Finset A) ⊆ T := pair ▸ (show T \ {x} ⊆ T from sdiff_subset)
  exact s.host_nbr (mem_filter.mp ht).1 (inc (mem_insert_self ..)) (inc (by simp))

end Stars.Eleven.Light
