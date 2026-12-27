import StarTenDense
import StarTenPairs
import StarTenCrossing
import StarTenInternal

/-!
# Deleting six vertices at degree ten

Seven cliques through a point give a six-set with at most four missing
triples. Splitting the cliques touching it into internal and crossing
families bounds the cost of deletion, including equality.
-/

namespace Stars.Ten
open Finset

variable {A : Type*} [DecidableEq A] {E H : Finset (Finset A)} {V : Finset A} {x : A}

private theorem split_meeting (u : Uniform E 4) (C : Finset A) :
    (E.filter fun T => T ⊆ C).card + (crossing E C).card =
      (E.filter fun T => ¬ Disjoint T C).card := by
  let meet := E.filter fun T => ¬ Disjoint T C
  have inside : (meet.filter fun T => T ⊆ C) = E.filter fun T => T ⊆ C := by
    ext T
    simp only [meet, mem_filter]
    refine ⟨fun h => ⟨h.1.1, h.2⟩, ?_⟩
    rintro ⟨t, sub⟩
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < T.card by rw [u T t]; decide)
    exact ⟨⟨t, not_disjoint_iff.mpr ⟨v, hv, sub hv⟩⟩, sub⟩
  have across : (meet.filter fun T => ¬ T ⊆ C) = crossing E C := by
    ext T
    simp only [crossing, meet, mem_filter, and_assoc]
  rw [← inside, ← across]
  exact card_filter_add_card_filter_not (s := meet) (fun T => T ⊆ C)

variable [Fintype A]

/-- A six-set meeting at most fifteen cliques, with no crossing in case of equality. -/
theorem peel (degree : ∀ P : Finset A, P.card = 1 → linkDegree H P ≤ 10)
    (sub : E ⊆ cliques H 2 4) (onV : ∀ F ∈ E, F ⊆ V)
    (heavy : 7 ≤ linkDegree E {x}) :
    ∃ C ⊆ V, C.card = 6 ∧ (E.filter fun T => ¬ Disjoint T C).card ≤ 15 ∧
      (15 ≤ (E.filter fun T => ¬ Disjoint T C).card → ∀ T ∈ E, ¬ Disjoint T C → T ⊆ C) := by
  obtain ⟨C, cv, six, small⟩ := dense_six sub onV (degree {x} (card_singleton x)) heavy
  have u : Uniform E 4 := fun F h => cliques_uniform H 2 4 F (sub h)
  obtain ⟨bound, eq⟩ := count_bound small (inside_bound six sub)
    ((crossing_bound sub C).trans (outside_bound six degree))
  rw [split_meeting u C] at bound eq
  refine ⟨C, cv, six, bound, ?_⟩
  intro tight T t hit
  by_contra out
  have pos := card_pos.mpr (show (crossing E C).Nonempty from
    ⟨T, mem_filter.mpr ⟨t, hit, out⟩⟩)
  exact pos.ne' (eq tight)

end Stars.Ten
