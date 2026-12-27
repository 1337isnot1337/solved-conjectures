import StarEqual
import StarEqualGroupIso
import StarEqualSideIso

/-!
# An explicit list of all possible degree-eleven remainders

Each ten-point remainder is a relabelling of one of the six listed
families. The equivalence concerns four-cliques, so it applies even to
hosts with additional triples.
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] {E H : Finset (Finset A)} {V : Finset A}

namespace Eleven

/-- The exceptional alternative includes the labels of the ten points. -/
def NamedRemainder (V : Finset A) (E : Finset (Finset A)) : Prop :=
  (V.card < 6 ∧ E = powersetCard 4 V) ∨
    ∃ (i : Fin 6) (f : Fin 10 ↪ A), univ.map f = V ∧
      (Examples.family i).map (mapEmbedding f).toEmbedding = E

/-- The family is the union of the complete blocks and a remainder
on exactly the points outside them. -/
def NamedPattern (V : Finset A) (E : Finset (Finset A)) : Prop :=
  ∃ (B : Finset (Finset A)) (W : Finset A) (F : Finset (Finset A)),
    (∀ C ∈ B, C ⊆ V ∧ C.card = 6) ∧
    (B : Set (Finset A)).Pairwise Disjoint ∧
    W = V \ B.biUnion id ∧ E = B.biUnion (powersetCard 4) ∪ F ∧ NamedRemainder W F

theorem Pattern.named (p : Pattern V E) : NamedPattern V E := by
  obtain ⟨B, W, F, blocks, apart, left, cover, rest⟩ := p
  refine ⟨B, W, F, blocks, apart, left, cover, ?_⟩
  rcases rest with h | ⟨ten, h⟩
  · exact Or.inl h
  right
  rcases h with ⟨L, R, M, g, m, rfl⟩ | ⟨L, R, X, M, N, P, Q, P', Q', a, rfl⟩
  · obtain ⟨i, f, _, all, eq⟩ := Examples.group_iso g ten m
    exact ⟨i, f, all, eq⟩
  obtain ⟨i, f, _, all, eq⟩ := Examples.paired_iso a
  exact ⟨i, f, all, eq⟩

theorem NamedRemainder.data (p : NamedRemainder V E) :
    Uniform E 4 ∧ (∀ T ∈ E, T ⊆ V) ∧ E.card = rounded V.card 6 4 := by
  rcases p with h | ⟨i, f, rfl, rfl⟩
  · exact Remainder.data (Or.inl h)
  obtain ⟨count, size, _⟩ := Examples.data i
  refine ⟨?_, ?_, ?_⟩
  · intro T ht
    obtain ⟨U, hu, rfl⟩ := mem_map.mp ht
    exact (card_map f).trans (size U hu)
  · intro T ht
    obtain ⟨U, _, rfl⟩ := mem_map.mp ht
    exact map_subset_map.mpr (subset_univ U)
  rw [card_map, count, card_map, card_univ, Fintype.card_fin]
  decide

theorem NamedPattern.count (p : NamedPattern V E) : E.card = rounded V.card 6 4 := by
  obtain ⟨_, _, _, blocks, apart, left, rfl, rest⟩ := p
  obtain ⟨u, sub, eq⟩ := rest.data
  exact glue_count blocks apart left u sub eq

end Eleven

variable [Fintype A]

/-- Classification by the explicit list, for every number of vertices. -/
theorem triple_eleven_six_examples_iff
    (degree : ∀ P : Finset A, P.card = 1 → linkDegree H P ≤ 11) :
    (cliques H 2 4).card = rounded (Fintype.card A) 6 4 ↔
      Eleven.NamedPattern univ (cliques H 2 4) := by
  refine ⟨fun h => ((triple_eleven_equality degree).mp h).named, fun p => ?_⟩
  simpa only [card_univ] using p.count

end Stars
